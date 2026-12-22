#pragma once
#include <bits/stdc++.h>
using namespace std;
using ll = long long;
using ii = pair<ll, ll>;
#ifndef FER
#define FER(i, a, b) for (ll i = (a); i < (b); ++i)
#endif
#ifndef INF
#define INF (long long)1e18
#endif
#ifndef sz
#define sz(x) ll(x.size())
#endif
#ifndef all
#define all(v) (v).begin(), (v).end()
#endif
#ifndef pb
#define pb push_back
#endif
#ifndef ff
#define ff first
#endif
#ifndef ss
#define ss second
#endif
// Min-cost maximum flow on a directed graph.  Vertex labels are arbitrary;
// they are compressed internally when first seen in AddEdge/GetMaxFlow.
struct MCMF {
    enum class EdgeKind { ORIGINAL, LOWER_BOUND_TRANSFORMED, SUPER_SOURCE, SUPER_SINK, ARTIFICIAL_TS };
    enum class Backend {
        NONE, HOPCROFT_KARP, DINIC, ASSIGNMENT, GENERIC_MCMF, LOWER_UPPER, BLOSSOM,
        BFLOW_COST_SCALING, BFLOW_NETWORK_SIMPLEX
    };
    enum class BFlowBackend { COST_SCALING, NETWORK_SIMPLEX };

    static string to_string_i128(__int128 x) {
        if (x == 0) return "0";
        bool neg = x < 0;
        if (neg) x = -x;
        string s;
        while (x) {
            s += char('0' + (int)(x % 10));
            x /= 10;
        }
        if (neg) s += '-';
        reverse(all(s));
        return s;
    }
    struct edge {
        int to, rev;
        ll cap, cost;
    };
    struct raw_edge {
        int u, v;
        ll lower, cap, cost;
        int adj_index;
    };
    struct FlowResult {
        bool feasible;
        ll flow, cost;
    };
    struct DebugEdge {
        ll from, to, lower, upper, capacity, residual_capacity, flow, cost;
        ll flow_cost;
        int original_index;
        EdgeKind kind;
        // Dual certificate. Filled after SolveBFlow(); zero otherwise.
        ll potential_from = 0, potential_to = 0, reduced_cost = 0;
    };
    // Result of SolveBFlow(). cost is __int128 because the b-flow objective
    // can exceed int64 even when every edge cost fits.
    struct BFlowResult {
        bool feasible = false;
        __int128 cost = 0;
        Backend backend = Backend::BFLOW_COST_SCALING;
        vector<ll> flow;
        vector<ll> potential;
    };
    // General matching has no source/sink: the result mirrors GetMaxFlow's
    // pair, {total weight, matched pairs} instead of {flow, cost}.
    using MatchingResult = pair<ll, vector<pair<ll, ll>>>;
    struct match_edge {
        int u, v;
        ll w;
    };

    vector<vector<edge>> adj;
    struct LabelHash {
        size_t operator()(uint64_t x) const {
            static const uint64_t seed = chrono::steady_clock::now().time_since_epoch().count();
            x += seed + 0x9e3779b97f4a7c15ULL;
            x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
            x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
            return x ^ (x >> 31);
        }
    };
    unordered_map<ll, int, LabelHash> id;
    vector<ll> label;
    vector<raw_edge> input_edges;
    struct special_edge { int u, adj_index; ll capacity; EdgeKind kind; ll saved_residual = -1, saved_flow = -1; };
    vector<special_edge> transformed_extra;
    bool solved = false;
    bool has_lower = false;
    __int128 fixed_lower_cost = 0;
    FlowResult last_result{false, 0, 0};
    Backend last_backend = Backend::NONE;
    // b-flow mode: balance[v] = out(v) - in(v), default 0.  potential and
    // bflow_flow are parallel to adj / input_edges respectively.
    vector<ll> balance;
    vector<ll> potential;
    vector<ll> bflow_flow;
    bool bflow_solved = false;
    BFlowResult last_bflow;
    // Matching mode: undirected edges added with AddMatchEdge/AddEdge(u,v,w).
    vector<match_edge> match_edges;
    vector<char> match_selected;
    bool match_solved = false;
    MatchingResult match_result;

    // The argument is only a reservation hint; vertex IDs do not need to be in [0, n).
    explicit MCMF(int reserve_vertices = 0) { adj.reserve(reserve_vertices); }

    inline int node(ll label) {
        auto it = id.find(label);
        if (it != id.end()) return it->second;
        int v = sz(adj);
        id.emplace(label, v);
        adj.pb({});
        this->label.pb(label);
        balance.pb(0);
        return v;
    }

    // ==== b-flow balances ====
    // balance[v] is (flow out of v) - (flow into v).  Positive = supply.
    inline void SetBalance(ll v, ll b) {
        if (solved or bflow_solved) throw logic_error("MCMF: cannot SetBalance after solving");
        balance[node(v)] = b;
    }
    inline void AddBalance(ll v, ll b) {
        if (solved or bflow_solved) throw logic_error("MCMF: cannot AddBalance after solving");
        balance[node(v)] += b;
    }
    inline void AddSupply(ll v, ll amount) { AddBalance(v, amount); }
    inline void AddDemand(ll v, ll amount) { AddBalance(v, -amount); }

    inline void AddEdge(ll a, ll b, ll lower, ll upper, ll cost) {
        if (solved or bflow_solved) throw logic_error("MCMF: cannot AddEdge after solving");
        // Negative lowers are only meaningful for SolveBFlow(); the flow path
        // rejects them when it is actually used.
        if (lower > upper) throw invalid_argument("MCMF: require lower <= upper");
        int u = node(a), v = node(b);
        int iu = sz(adj[u]), iv = sz(adj[v]);
        input_edges.pb({u, v, lower, upper - lower, cost, iu});
        adj[u].pb({v, iv + (u == v), upper - lower, cost});
        adj[v].pb({u, iu, 0, -cost});
        has_lower |= lower != 0;
        fixed_lower_cost += (__int128)lower * cost;
    }
    inline void AddEdge(ll a, ll b, ll cap, ll cost) { AddEdge(a, b, 0, cap, cost); }
    inline void add_edge(ll a, ll b, ll lower, ll upper, ll cost) { AddEdge(a, b, lower, upper, cost); }
    inline void add_edge(ll a, ll b, ll cap, ll cost) { AddEdge(a, b, 0, cap, cost); }

    // ==== General (non-bipartite) maximum-weight matching ====
    // Matching has no source/sink, so it is a separate mode on the same object.
    // Build it with AddEdge(a, b, weight) / AddMatchEdge(a, b, weight) and call
    // GetMaxWeightMatching() with no arguments. The matched pairs are available
    // through MatchingResult, GetMatching() and the DebugEdge helpers.
    inline void AddMatchEdge(ll a, ll b, ll w) {
        if (match_solved) throw logic_error("MCMF: cannot AddMatchEdge after GetMaxWeightMatching");
        if (bflow_solved or solved) throw logic_error("MCMF: cannot mix matching with flow solves");
        if (a == b or w <= 0) return; // same convention as the matching engine
        match_edges.pb({node(a), node(b), w});
    }
    inline void AddUndirectedEdge(ll a, ll b, ll w) { AddMatchEdge(a, b, w); }
    // 3-argument overload means an undirected matching edge of this weight.
    inline void AddEdge(ll a, ll b, ll w) { AddMatchEdge(a, b, w); }


    inline vector<pair<ll, ll>> GetMatching() const {
        return match_solved ? match_result.second : vector<pair<ll, ll>>{};
    }
    // Same DebugEdge shape as GetEdges(). For matching, `cost` is the edge weight
    // and `flow`/`flow_cost` mark whether the edge belongs to the solution.
    inline vector<DebugEdge> GetMatchingEdges() const {
        vector<DebugEdge> out;
        if (!match_solved) return out;
        out.reserve(match_edges.size());
        for (int i = 0; i < sz(match_edges); ++i) {
            const match_edge &m = match_edges[i];
            ll chosen = i < sz(match_selected) ? match_selected[i] : 0;
            out.pb({label[m.u], label[m.v], 0, 1, 1, 1 - chosen, chosen,
                    m.w, chosen ? m.w : 0, i, EdgeKind::ORIGINAL});
        }
        return out;
    }
    inline ll GetMatchingWeight() const { return match_solved ? match_result.first : 0; }

    // ------------------------------------------------------------------
    // Edmonds' blossom: maximum-weight matching in a general graph.
    // Internal engine behind GetMaxWeightMatching(). State is allocated
    // lazily, so ordinary flow instances pay nothing for it.
    // ------------------------------------------------------------------
    struct blossom_edge {
        int u = 0, v = 0;
        ll w = 0;
    };
    int bn = 0, bnx = 0;
    ll max_weight = 0;
    vector<vector<blossom_edge>> g;
    vector<vector<int>> flower_from, flower;
    vector<int> match, slack, st, pa, S, vis;
    vector<ll> lab;
    deque<int> q;

    inline void blossom_init(int n) {
        bn = bnx = n;
        int m = 2 * n + 5;
        g.assign(m, vector<blossom_edge>(m));
        flower_from.assign(m, vector<int>(m, 0));
        flower.assign(m, vector<int>());
        match.assign(m, 0);
        slack.assign(m, 0);
        st.assign(m, 0);
        pa.assign(m, 0);
        S.assign(m, 0);
        vis.assign(m, 0);
        lab.assign(m, 0);
        max_weight = 0;
        for (int u = 1; u <= 2 * n; ++u)
            for (int v = 1; v <= 2 * n; ++v)
                g[u][v] = {u, v, 0};
    }

    inline void blossom_add_edge(int u, int v, ll w) {
        if (u == v or w <= 0) return;
        ++u, ++v;
        if (w > g[u][v].w) {
            g[u][v] = {u, v, w};
            g[v][u] = {v, u, w};
            max_weight = max(max_weight, w);
        }
    }

    inline ll delta(const blossom_edge &e) const {
        return lab[e.u] + lab[e.v] - 2 * e.w;
    }

    inline void update_slack(int u, int x) {
        if (!slack[x] or delta(g[u][x]) < delta(g[slack[x]][x]))
            slack[x] = u;
    }

    inline void set_slack(int x) {
        slack[x] = 0;
        for (int u = 1; u <= bn; ++u)
            if (g[u][x].w > 0 and st[u] != x and S[st[u]] == 0)
                update_slack(u, x);
    }

    inline void q_push(int x) {
        if (x <= bn) {
            q.push_back(x);
            return;
        }
        for (int y : flower[x]) q_push(y);
    }

    inline void set_st(int x, int b) {
        st[x] = b;
        if (x <= bn) return;
        for (int y : flower[x]) set_st(y, b);
    }

    inline int get_pr(int b, int xr) {
        int pr = (int)(find(all(flower[b]), xr) - flower[b].begin());
        if (pr & 1) {
            reverse(flower[b].begin() + 1, flower[b].end());
            return (int)flower[b].size() - pr;
        }
        return pr;
    }

    inline void set_match(int u, int v) {
        match[u] = g[u][v].v;
        if (u <= bn) return;
        blossom_edge e = g[u][v];
        int xr = flower_from[u][e.u];
        int pr = get_pr(u, xr);
        for (int i = 0; i < pr; ++i)
            set_match(flower[u][i], flower[u][i ^ 1]);
        set_match(xr, v);
        rotate(flower[u].begin(), flower[u].begin() + pr, flower[u].end());
    }

    inline void augment(int u, int v) {
        int xnv = st[match[u]];
        set_match(u, v);
        if (!xnv) return;
        set_match(xnv, st[pa[xnv]]);
        augment(st[pa[xnv]], xnv);
    }

    inline int get_lca(int u, int v) {
        static int timer = 0;
        ++timer;
        for (; u or v; swap(u, v)) {
            if (!u) continue;
            if (vis[u] == timer) return u;
            vis[u] = timer;
            u = st[match[u]];
            if (u) u = st[pa[u]];
        }
        return 0;
    }

    inline void add_blossom(int u, int lca, int v) {
        int b = bn + 1;
        while (b <= bnx and st[b]) ++b;
        if (b > bnx) ++bnx;

        lab[b] = 0;
        S[b] = 0;
        match[b] = match[lca];
        flower[b].clear();
        flower[b].push_back(lca);

        for (int x = u, y; x != lca; x = st[pa[y]]) {
            flower[b].push_back(x);
            flower[b].push_back(y = st[match[x]]);
            q_push(y);
        }
        reverse(flower[b].begin() + 1, flower[b].end());
        for (int x = v, y; x != lca; x = st[pa[y]]) {
            flower[b].push_back(x);
            flower[b].push_back(y = st[match[x]]);
            q_push(y);
        }

        set_st(b, b);
        for (int x = 1; x <= bnx; ++x) g[b][x].w = g[x][b].w = 0;
        for (int x = 1; x <= bn; ++x) flower_from[b][x] = 0;

        for (int xs : flower[b]) {
            for (int x = 1; x <= bnx; ++x) {
                if (g[b][x].w == 0 or delta(g[xs][x]) < delta(g[b][x])) {
                    g[b][x] = g[xs][x];
                    g[x][b] = g[x][xs];
                }
            }
            for (int x = 1; x <= bn; ++x)
                if (flower_from[xs][x]) flower_from[b][x] = xs;
        }
        set_slack(b);
    }

    inline void expand_blossom(int b) { // S[b] == 1
        for (int x : flower[b]) set_st(x, x);
        int xr = flower_from[b][g[b][pa[b]].u];
        int pr = get_pr(b, xr);

        for (int i = 0; i < pr; i += 2) {
            int xs = flower[b][i], xns = flower[b][i + 1];
            pa[xs] = g[xns][xs].u;
            S[xs] = 1;
            S[xns] = 0;
            slack[xs] = 0;
            set_slack(xns);
            q_push(xns);
        }
        S[xr] = 1;
        pa[xr] = pa[b];
        for (int i = pr + 1; i < (int)flower[b].size(); ++i) {
            int xs = flower[b][i];
            S[xs] = -1;
            set_slack(xs);
        }
        st[b] = 0;
    }

    inline bool on_found_edge(const blossom_edge &e) {
        int u = st[e.u], v = st[e.v];
        if (S[v] == -1) {
            pa[v] = e.u;
            S[v] = 1;
            int nu = st[match[v]];
            slack[v] = slack[nu] = 0;
            S[nu] = 0;
            q_push(nu);
        } else if (S[v] == 0) {
            int lca = get_lca(u, v);
            if (!lca) {
                augment(u, v);
                augment(v, u);
                return true;
            }
            add_blossom(u, lca, v);
        }
        return false;
    }

    inline bool matching() {
        fill(S.begin(), S.begin() + bnx + 1, -1);
        fill(slack.begin(), slack.begin() + bnx + 1, 0);
        q.clear();
        for (int x = 1; x <= bnx; ++x) {
            if (st[x] == x and !match[x]) {
                pa[x] = 0;
                S[x] = 0;
                q_push(x);
            }
        }
        if (q.empty()) return false;

        for (;;) {
            while (!q.empty()) {
                int u = q.front();
                q.pop_front();
                if (S[st[u]] == 1) continue;
                for (int v = 1; v <= bn; ++v) {
                    if (g[u][v].w > 0 and st[u] != st[v]) {
                        if (delta(g[u][v]) == 0) {
                            if (on_found_edge(g[u][v])) return true;
                        } else {
                            update_slack(u, st[v]);
                        }
                    }
                }
            }

            ll d = (ll)4e18;
            for (int b = bn + 1; b <= bnx; ++b)
                if (st[b] == b and S[b] == 1) d = min(d, lab[b] / 2);
            for (int x = 1; x <= bnx; ++x) {
                if (st[x] == x and slack[x]) {
                    if (S[x] == -1) d = min(d, delta(g[slack[x]][x]));
                    else if (S[x] == 0) d = min(d, delta(g[slack[x]][x]) / 2);
                }
            }

            for (int u = 1; u <= bn; ++u) {
                if (S[st[u]] == 0) {
                    if (lab[u] <= d) return false;
                    lab[u] -= d;
                } else if (S[st[u]] == 1) {
                    lab[u] += d;
                }
            }
            for (int b = bn + 1; b <= bnx; ++b) {
                if (st[b] == b) {
                    if (S[st[b]] == 0) lab[b] += 2 * d;
                    else if (S[st[b]] == 1) lab[b] -= 2 * d;
                }
            }

            q.clear();
            for (int x = 1; x <= bnx; ++x) {
                if (st[x] == x and slack[x] and st[slack[x]] != x and
                    delta(g[slack[x]][x]) == 0) {
                    if (on_found_edge(g[slack[x]][x])) return true;
                }
            }
            for (int b = bn + 1; b <= bnx; ++b)
                if (st[b] == b and S[b] == 1 and lab[b] == 0)
                    expand_blossom(b);
        }
    }

    inline pair<ll, vector<int>> blossom_solve() {
        fill(match.begin(), match.begin() + bn + 1, 0);
        bnx = bn;
        for (int u = 0; u <= bn; ++u) {
            st[u] = u;
            flower[u].clear();
        }
        for (int u = 1; u <= bn; ++u)
            for (int v = 1; v <= bn; ++v)
                flower_from[u][v] = (u == v ? u : 0);
        for (int u = 1; u <= bn; ++u) lab[u] = max_weight;

        while (matching()) {}

        ll ans = 0;
        vector<int> mate(bn, -1);
        for (int u = 1; u <= bn; ++u) {
            if (match[u] and match[u] < u) ans += g[u][match[u]].w;
            if (match[u] >= 1 and match[u] <= bn) mate[u - 1] = match[u] - 1;
        }
        return {ans, mate};
    }

    inline MatchingResult GetMaxWeightMatching() {
        if (match_solved) return match_result;
        if (bflow_solved or solved) throw logic_error("MCMF: cannot mix matching with flow solves");
        match_solved = true;
        int n = sz(adj);
        blossom_init(n);
        for (const match_edge &m : match_edges) blossom_add_edge(m.u, m.v, m.w);
        auto [weight, mate] = blossom_solve();

        // The matching engine keeps the best parallel copy, so mirror that
        // choice when marking which input edge is part of the answer.
        map<pair<int, int>, int> best;
        for (int i = 0; i < sz(match_edges); ++i) {
            int u = match_edges[i].u, v = match_edges[i].v;
            pair<int, int> key = u < v ? make_pair(u, v) : make_pair(v, u);
            auto it = best.find(key);
            if (it == best.end() or match_edges[it->second].w < match_edges[i].w) best[key] = i;
        }

        match_selected.assign(match_edges.size(), 0);
        match_result = {};
        match_result.first = weight;
        for (int u = 0; u < n; ++u) {
            int v = mate[u];
            if (v == -1 or u > v) continue;
            pair<int, int> key = u < v ? make_pair(u, v) : make_pair(v, u);
            auto it = best.find(key);
            if (it != best.end()) match_selected[it->second] = 1;
            match_result.second.pb({label[u], label[v]});
        }
        last_backend = Backend::BLOSSOM;
        return match_result;
    }

    static pair<ll, vector<int>> MaxWeightMatching(int n, const vector<tuple<int, int, ll>> &edges) {
        MCMF solver;
        for (const auto &[u, v, w] : edges) solver.AddMatchEdge(u, v, w);
        auto [weight, pairs] = solver.GetMaxWeightMatching();
        vector<int> mate(n, -1);
        for (auto [a, b] : pairs) {
            int x = (int)a, y = (int)b;
            if (0 <= x and x < n and 0 <= y and y < n) mate[x] = y, mate[y] = x;
        }
        return {weight, mate};
    }


    inline bool all_costs_are_zero() const {
        for (const raw_edge &e : input_edges) if (e.cap && e.cost) return false;
        return true;
    }

    // Fast path for arbitrary zero-cost networks.
    ii dinic_backend_indices(int s, int t, ll max_flow) {
        int n = sz(adj);
        if (s == t || max_flow == 0) return {0, 0};
        vector<int> level(n), ptr(n);
        ll flow = 0;
        while (flow < max_flow) {
            fill(all(level), -1);
            queue<int> q;
            level[s] = 0, q.push(s);
            while (!q.empty()) {
                int v = q.front();
                q.pop();
                for (const edge &e : adj[v]) if (e.cap && level[e.to] == -1) {
                    level[e.to] = level[v] + 1;
                    q.push(e.to);
                }
            }
            if (level[t] == -1) break;
            fill(all(ptr), 0);
            auto dfs = [&](auto &&self, int v, ll pushed) -> ll {
                if (!pushed || v == t) return pushed;
                for (int &i = ptr[v]; i < sz(adj[v]); ++i) {
                    edge &e = adj[v][i];
                    if (!e.cap || level[e.to] != level[v] + 1) continue;
                    ll got = self(self, e.to, min(pushed, e.cap));
                    if (!got) continue;
                    e.cap -= got;
                    adj[e.to][e.rev].cap += got;
                    return got;
                }
                return 0LL;
            };
            while (flow < max_flow) {
                ll got = dfs(dfs, s, max_flow - flow);
                if (!got) break;
                flow += got;
            }
        }
        return {flow, 0};
    }
    ii dinic_backend(ll source, ll sink, ll max_flow) {
        return dinic_backend_indices(node(source), node(sink), max_flow);
    }

    // Faster than Dinic on the canonical unit-capacity bipartite matching graph.
    optional<ii> hopcroft_karp_backend(ll source, ll sink) {
        int s = node(source), t = node(sink), N = sz(adj);
        vector<char> left(N), right(N);
        for (const raw_edge &e : input_edges) {
            if (e.cap == 0) continue;
            if (e.u == s) {
                if (e.v == t || e.cap != 1) return nullopt;
                left[e.v] = 1;
            } else if (e.v == t) {
                if (e.u == s || e.cap != 1) return nullopt;
                right[e.u] = 1;
            }
        }
        vector<int> L, R, il(N, -1), ir(N, -1);
        for (int v = 0; v < N; ++v) {
            if (left[v] && right[v]) return nullopt;
            if (left[v]) il[v] = sz(L), L.pb(v);
            if (right[v]) ir[v] = sz(R), R.pb(v);
        }
        if (L.empty() || R.empty()) return nullopt;
        for (const raw_edge &e : input_edges) {
            if (e.cap == 0 || e.u == s || e.v == t) continue;
            if (e.cap != 1 || il[e.u] < 0 || ir[e.v] < 0) return nullopt;
        }

        vector<vector<int>> g(sz(L));
        for (const raw_edge &e : input_edges) {
            if (il[e.u] >= 0 && ir[e.v] >= 0) g[il[e.u]].pb(ir[e.v]);
        }

        vector<int> ml(sz(L), -1), mr(sz(R), -1), dist(sz(L));
        auto bfs = [&]() {
            queue<int> q;
            FER(u, 0, sz(L)) {
                dist[u] = (ml[u] == -1 ? 0 : -1);
                if (ml[u] == -1) q.push(u);
            }
            bool found = false;
            while (!q.empty()) {
                int u = q.front();
                q.pop();
                for (int v : g[u]) {
                    int w = mr[v];
                    if (w == -1) found = true;
                    else if (dist[w] == -1) dist[w] = dist[u] + 1, q.push(w);
                }
            }
            return found;
        };
        auto dfs = [&](auto &&self, int u) -> bool {
            for (int v : g[u]) {
                int w = mr[v];
                if (w == -1 || (dist[w] == dist[u] + 1 && self(self, w))) {
                    ml[u] = v, mr[v] = u;
                    return true;
                }
            }
            dist[u] = -1;
            return false;
        };
        ll matching = 0;
        while (bfs()) FER(u, 0, sz(L)) if (ml[u] == -1 && dfs(dfs, u)) ++matching;
        auto push_unit = [&](int u, int v, ll edge_cost) {
            for (edge &e : adj[u]) if (e.to == v && e.cap && e.cost == edge_cost) {
                --e.cap;
                ++adj[v][e.rev].cap;
                return;
            }
            assert(false);
        };
        FER(u, 0, sz(L)) if (ml[u] != -1) {
            int x = L[u], y = R[ml[u]];
            push_unit(s, x, 0), push_unit(x, y, 0), push_unit(y, t, 0);
        }
        return ii{matching, 0};
    }

    // Exact dense assignment backend.  Dummy columns allow unmatched left nodes;
    // BONUS makes the objective lexicographic: maximize cardinality, then min cost.
    optional<ii> assignment_backend(ll source, ll sink) {
        int s = node(source), t = node(sink), N = sz(adj);
        vector<char> left(N), right(N);
        for (const raw_edge &e : input_edges) {
            if (e.cap == 0) continue;
            if (e.u == s) {
                if (e.v == t || e.cap != 1 || e.cost != 0) return nullopt;
                left[e.v] = 1;
            } else if (e.v == t) {
                if (e.u == s || e.cap != 1 || e.cost != 0) return nullopt;
                right[e.u] = 1;
            }
        }
        vector<int> L, R, il(N, -1), ir(N, -1);
        for (int v = 0; v < N; ++v) {
            if (left[v] && right[v]) return nullopt;
            if (left[v]) il[v] = sz(L), L.pb(v);
            if (right[v]) ir[v] = sz(R), R.pb(v);
        }
        if (L.empty() || R.empty()) return nullopt;

        for (const raw_edge &e : input_edges) {
            if (e.cap == 0) continue;
            if (e.u == s || e.v == t) continue;
            if (e.cap != 1 || il[e.u] < 0 || ir[e.v] < 0) return nullopt;
        }

        int n = sz(L), m = sz(R), cols = m + n;
        const long double hungarian_work = (long double)n * n * cols;
        const long double generic_work = (long double)min(n, m) * input_edges.size() * max(1.0, log2((double)adj.size()));
        // Dense assignment wins on dense/small instances.  Avoid materializing a
        // huge sparse matrix; generic SSAP is better there anyway.
        if (1LL * n * cols > 8000000LL || hungarian_work > generic_work) return nullopt;

        using i128 = __int128_t;
        i128 max_abs_cost = 0;
        for (const raw_edge &e : input_edges) {
            if (il[e.u] < 0 || ir[e.v] < 0) continue;
            max_abs_cost = max(max_abs_cost, e.cost >= 0 ? (i128)e.cost : -(i128)e.cost);
        }
        const i128 bonus128 = 2 * (i128)min(n, m) * max_abs_cost + 1;
        // Keep the dense backend compact (ll matrix); huge costs are still
        // handled exactly by the generic MCMF backend.
        if (bonus128 + max_abs_cost > (i128)1e18) return nullopt;
        const ll bonus = (ll)bonus128, BIG = (ll)4e18;
        vector<ll> a((size_t)n * cols, 0);
        auto at = [&](int i, int j) -> ll & { return a[(size_t)i * cols + j]; };
        FER(i, 0, n) FER(j, 0, m) at(i, j) = BIG;
        for (const raw_edge &e : input_edges) {
            if (il[e.u] < 0 || ir[e.v] < 0) continue;
            ll &cell = at(il[e.u], ir[e.v]);
            cell = min(cell, e.cost - bonus);
        }

        vector<ll> u(n + 1), v(cols + 1), minv(cols + 1);
        vector<int> p(cols + 1), way(cols + 1);
        vector<int> row_match(n + 1);
        // Row reduction plus greedy zero assignment: this is the important
        // Jonker-Volgenant-style initialization for dense instances.
        FER(i, 1, n + 1) {
            ll best = BIG;
            FER(j, 1, cols + 1) best = min(best, at(i - 1, j - 1));
            u[i] = best;
            FER(j, 1, cols + 1) if (!p[j] && at(i - 1, j - 1) == best) {
                p[j] = i;
                row_match[i] = j;
                break;
            }
        }
        FER(start, 1, n + 1) {
            if (row_match[start]) continue;
            p[0] = start;
            int j0 = 0;
            fill(all(minv), BIG);
            vector<char> used(cols + 1, false);
            do {
                used[j0] = true;
                int i0 = p[j0], j1 = 0;
                ll delta = BIG;
                FER(j, 1, cols + 1) if (!used[j]) {
                ll cur = at(i0 - 1, j - 1) - u[i0] - v[j];
                    if (cur < minv[j]) minv[j] = cur, way[j] = j0;
                    if (minv[j] < delta) delta = minv[j], j1 = j;
                }
                FER(j, 0, cols + 1) {
                    if (used[j]) u[p[j]] += delta, v[j] -= delta;
                    else minv[j] -= delta;
                }
                j0 = j1;
            } while (p[j0] != 0);
            do {
                int j1 = way[j0];
                p[j0] = p[j1];
                j0 = j1;
            } while (j0);
        }
        auto push_unit = [&](int u, int v, ll edge_cost) {
            for (edge &e : adj[u]) if (e.to == v && e.cap && e.cost == edge_cost) {
                --e.cap;
                ++adj[v][e.rev].cap;
                return;
            }
            assert(false);
        };
        ll flow = 0;
        i128 total_cost = 0;
        FER(j, 1, m + 1) if (p[j]) {
            int row = p[j] - 1, x = L[row], y = R[j - 1];
            ll edge_cost = at(row, j - 1) + bonus;
            push_unit(s, x, 0);
            push_unit(x, y, edge_cost);
            push_unit(y, t, 0);
            ++flow, total_cost += edge_cost;
        }
        return ii{flow, checked_ll(total_cost, "MCMF: assignment cost does not fit int64")};
    }

    static ll checked_ll(__int128 x, const char *what) {
        if (x < numeric_limits<ll>::min() || x > numeric_limits<ll>::max())
            throw overflow_error(what);
        return (ll)x;
    }

    int add_special_edge(int u, int v, ll cap, ll cost, EdgeKind kind) {
        int iu = sz(adj[u]), iv = sz(adj[v]);
        adj[u].pb({v, iv + (u == v), cap, cost});
        adj[v].pb({u, iu, 0, -cost});
        transformed_extra.pb({u, iu, cap, kind, -1, -1});
        return (int)transformed_extra.size() - 1;
    }

    // Cancels residual negative-cost cycles.  Starting from any feasible flow
    // of fixed value, absence of such a cycle is the min-cost optimality
    // criterion.  __int128 distances avoid overflow during Bellman-Ford.
    void minimize_fixed_value_cost(int active_nodes) {
        vector<__int128> d(active_nodes);
        vector<int> pv(active_nodes), pe(active_nodes);
        while (true) {
            fill(all(d), 0);
            fill(all(pv), -1);
            int x = -1;
            for (int it = 0; it < active_nodes; ++it) {
                x = -1;
                for (int u = 0; u < active_nodes; ++u) {
                    for (int j = 0; j < sz(adj[u]); ++j) {
                        const edge &e = adj[u][j];
                        if (e.to >= active_nodes || e.cap <= 0) continue;
                        __int128 nd = d[u] + (__int128)e.cost;
                        if (nd < d[e.to]) d[e.to] = nd, pv[e.to] = u, pe[e.to] = j, x = e.to;
                    }
                }
                if (x == -1) return;
            }
            for (int i = 0; i < active_nodes; ++i) x = pv[x];
            if (x < 0) throw logic_error("MCMF: negative-cycle recovery failed");
            ll add = numeric_limits<ll>::max();
            int v = x;
            do {
                int u = pv[v];
                add = min(add, adj[u][pe[v]].cap);
                v = u;
            } while (v != x);
            v = x;
            do {
                int u = pv[v], j = pe[v];
                edge &e = adj[u][j];
                e.cap -= add;
                adj[v][e.rev].cap += add;
                v = u;
            } while (v != x);
        }
    }

    ll original_cost() const {
        if (bflow_solved) return checked_ll(last_bflow.cost, "MCMF: total b-flow cost does not fit int64");
        __int128 ans = fixed_lower_cost;
        for (const raw_edge &r : input_edges) {
            const edge &e = adj[r.u][r.adj_index];
            ll variable_flow = r.cap - e.cap;
            ans += (__int128)variable_flow * r.cost;
        }
        return checked_ll(ans, "MCMF: total cost does not fit int64");
    }

    vector<DebugEdge> GetEdges() const {
        if (input_edges.empty() and match_solved) return GetMatchingEdges();
        vector<DebugEdge> out;
        out.reserve(input_edges.size());
        for (int i = 0; i < sz(input_edges); ++i) {
            const raw_edge &r = input_edges[i];
            ll real_flow, residual;
            if (bflow_solved) {
                real_flow = bflow_flow[i];
                residual = r.lower + r.cap - real_flow;
            } else {
                const edge &e = adj[r.u][r.adj_index];
                ll x = r.cap - e.cap;
                real_flow = r.lower + x;
                residual = e.cap;
            }
            ll pf = 0, pt = 0;
            if (bflow_solved and sz(potential) == sz(adj)) pf = potential[r.u], pt = potential[r.v];
            out.pb({label[r.u], label[r.v], r.lower, r.lower + r.cap, r.cap,
                    residual, real_flow, r.cost,
                    checked_ll((__int128)real_flow * r.cost, "MCMF: edge cost does not fit int64"), i,
                    EdgeKind::ORIGINAL, pf, pt, r.cost + pf - pt});
        }
        return out;
    }

    vector<DebugEdge> GetTransformedGraph() const {
        vector<DebugEdge> out = GetEdges();
        for (DebugEdge &e : out) {
            e.kind = EdgeKind::LOWER_BOUND_TRANSFORMED;
            e.flow -= e.lower; // Flow on the (upper-lower) transformed arc.
            e.flow_cost = checked_ll((__int128)e.flow * e.cost,
                                      "MCMF: transformed edge cost does not fit int64");
        }
        out.reserve(out.size() + transformed_extra.size());
        for (const special_edge &r : transformed_extra) {
            const edge &e = adj[r.u][r.adj_index];
            ll from = r.u < sz(label) ? label[r.u] : r.u;
            ll to = e.to < sz(label) ? label[e.to] : e.to;
            ll residual = r.saved_residual >= 0 ? r.saved_residual : e.cap;
            ll flow = r.saved_flow >= 0 ? r.saved_flow : r.capacity - e.cap;
            out.pb({from, to, 0, r.capacity, r.capacity, residual,
                    flow, e.cost,
                    checked_ll((__int128)flow * e.cost, "MCMF: transformed edge cost does not fit int64"),
                    -1, r.kind});
        }
        return out;
    }

    FlowResult solve_lower_bounds(ll source, ll sink) {
        last_backend = Backend::LOWER_UPPER;
        for (const raw_edge &r : input_edges)
            if (r.lower < 0) throw invalid_argument("MCMF: negative lower bound requires SolveBFlow()");
        int s = node(source), t = node(sink);
        if (s == t) throw invalid_argument("MCMF: lower-bound s and t must differ");
        const int original_nodes = sz(adj);
        vector<__int128> bal128(original_nodes, 0);
        __int128 total_capacity = 1;
        for (const raw_edge &r : input_edges) {
            bal128[r.u] -= r.lower;
            bal128[r.v] += r.lower;
            total_capacity += (__int128)r.lower + r.cap;
        }
        ll artificial_cap = checked_ll(total_capacity, "MCMF: capacity sum does not fit int64");
        int SS = sz(adj), TT = SS + 1;
        adj.resize(original_nodes + 2);
        int ts_meta = add_special_edge(t, s, artificial_cap, 0, EdgeKind::ARTIFICIAL_TS);
        __int128 demand128 = 0;
        for (int v = 0; v < original_nodes; ++v) {
            if (bal128[v] > 0) {
                ll b = checked_ll(bal128[v], "MCMF: node balance does not fit int64");
                add_special_edge(SS, v, b, 0, EdgeKind::SUPER_SOURCE), demand128 += b;
            } else if (bal128[v] < 0) {
                ll need = checked_ll(-bal128[v], "MCMF: node balance magnitude does not fit int64");
                add_special_edge(v, TT, need, 0, EdgeKind::SUPER_SINK);
            }
        }
        ll demand = checked_ll(demand128, "MCMF: total demand does not fit int64");
        ll sent = dinic_backend_indices(SS, TT, demand).ff;
        if (sent != demand) {
            solved = true;
            return last_result = {false, 0, 0};
        }
        special_edge &tsr = transformed_extra[ts_meta];
        edge &ts = adj[tsr.u][tsr.adj_index];
        ll base_flow = tsr.capacity - ts.cap;
        // SS/TT and t->s have served their purpose.  Zero both residual
        // directions, preserving all original-edge residual state.
        for (special_edge &r : transformed_extra) {
            edge &e = adj[r.u][r.adj_index];
            r.saved_residual = e.cap;
            r.saved_flow = r.capacity - e.cap;
            adj[e.to][e.rev].cap = 0;
            e.cap = 0;
        }
        ll extra = dinic_backend_indices(s, t, numeric_limits<ll>::max() - base_flow).ff;
        ll value = checked_ll((__int128)base_flow + extra, "MCMF: flow does not fit int64");
        minimize_fixed_value_cost(original_nodes);
        solved = true;
        return last_result = {true, value, original_cost()};
    }

    FlowResult Solve(ll source, ll sink, ll max_flow = INF) {
        if (bflow_solved) throw logic_error("MCMF: instance already solved as b-flow");
        if (solved) return last_result;
        if (has_lower) {
            if (max_flow != INF) throw invalid_argument("MCMF: max_flow limit is not supported with lower bounds");
            return solve_lower_bounds(source, sink);
        }
        ii p = GetMaxFlow(source, sink, max_flow);
        return last_result = {true, p.ff, p.ss};
    }
    Backend GetBackend() const { return last_backend; }
    size_t GetOriginalVertexCount() const { return label.size(); }
    size_t GetSolverVertexCount() const { return adj.size(); }
    size_t GetInputEdgeCount() const { return input_edges.size(); }
    size_t GetSolverForwardEdgeCount() const { return input_edges.size() + transformed_extra.size(); }

    // Returns {maximum s->t flow, minimum cost among all such flows}.
    // Set max_flow to stop after that much flow (useful for exact-k assignment).
    inline ii GetMaxFlow(ll source, ll sink, ll max_flow = INF) {
        if (bflow_solved) throw logic_error("MCMF: instance already solved as b-flow");
        if (solved) {
            if (!last_result.feasible) throw runtime_error("MCMF: previous solve was infeasible");
            return {last_result.flow, last_result.cost};
        }
        if (has_lower) {
            if (max_flow != INF) throw invalid_argument("MCMF: max_flow limit is not supported with lower bounds");
            FlowResult r = solve_lower_bounds(source, sink);
            if (!r.feasible) throw runtime_error("MCMF: infeasible lower/upper bounds; use Solve() to inspect feasibility");
            return {r.flow, r.cost};
        }
        if (!solved && all_costs_are_zero()) {
            if (max_flow == INF) {
                if (auto ans = hopcroft_karp_backend(source, sink)) {
                    last_backend = Backend::HOPCROFT_KARP;
                    solved = true;
                    last_result = {true, ans->ff, ans->ss};
                    return *ans;
                }
            }
            ii ans = dinic_backend(source, sink, max_flow);
            last_backend = Backend::DINIC;
            solved = true;
            last_result = {true, ans.ff, ans.ss};
            return ans;
        }
        if (!solved && max_flow == INF) {
            if (auto ans = assignment_backend(source, sink)) {
                last_backend = Backend::ASSIGNMENT;
                solved = true;
                last_result = {true, ans->ff, ans->ss};
                return *ans;
            }
        }
        int s = node(source), t = node(sink), N = sz(adj);
        last_backend = Backend::GENERIC_MCMF;
        if (s == t || max_flow == 0) {
            solved = true;
            last_result = {true, 0, 0};
            return {0, 0};
        }

        using i128 = __int128_t;
        const i128 INF128 = (i128(1) << 120);
        vector<i128> pot(N, INF128), dist(N);
        vector<int> pv(N), pe(N);

        // Initial shortest distances make every reduced residual cost non-negative,
        // including when original edges have negative costs.
        queue<int> q;
        vector<char> in_queue(N, false);
        pot[s] = 0;
        q.push(s), in_queue[s] = true;
        while (!q.empty()) {
            int v = q.front();
            q.pop(), in_queue[v] = false;
            for (const edge &e : adj[v]) if (e.cap > 0 && pot[e.to] > pot[v] + e.cost) {
                pot[e.to] = pot[v] + e.cost;
                if (!in_queue[e.to]) q.push(e.to), in_queue[e.to] = true;
            }
        }
        for (i128 &x : pot) if (x == INF128) x = 0;

        ll flow = 0;
        i128 total_cost = 0;
        while (flow < max_flow) {
            fill(all(dist), INF128);
            priority_queue<pair<i128, int>, vector<pair<i128, int>>, greater<pair<i128, int>>> pq;
            dist[s] = 0;
            pq.push({0, s});
            while (!pq.empty()) {
                auto [d, v] = pq.top();
                pq.pop();
                if (d != dist[v]) continue;
                for (int i = 0; i < sz(adj[v]); ++i) {
                    const edge &e = adj[v][i];
                    if (e.cap <= 0) continue;
                    i128 nd = d + (i128)e.cost + pot[v] - pot[e.to];
                    if (nd < dist[e.to]) {
                        dist[e.to] = nd;
                        pv[e.to] = v, pe[e.to] = i;
                        pq.push({nd, e.to});
                    }
                }
            }
            if (dist[t] == INF128) break;
            for (int v = 0; v < N; ++v) if (dist[v] != INF128) pot[v] += dist[v];

            ll add = max_flow - flow;
            for (int v = t; v != s; v = pv[v]) add = min(add, adj[pv[v]][pe[v]].cap);
            for (int v = t; v != s; v = pv[v]) {
                edge &e = adj[pv[v]][pe[v]];
                total_cost += (i128)add * e.cost;
                e.cap -= add;
                adj[v][e.rev].cap += add;
            }
            flow += add;
        }
        solved = true;
        ll answer_cost = checked_ll(total_cost, "MCMF: total cost does not fit int64");
        last_result = {true, flow, answer_cost};
        return {flow, answer_cost};
    }

    // ==== Minimum-cost b-flow ====
    // Solves the balanced circulation on the edges added with AddEdge() using
    // the balances set with SetBalance()/AddSupply()/AddDemand().  There is no
    // source/sink.  Returns primal flows and dual potentials; the same data is
    // available afterwards through GetEdges(), GetPotentials() and
    // GetBFlowCost().
    BFlowResult SolveBFlow(BFlowBackend backend = BFlowBackend::COST_SCALING) {
        if (bflow_solved) return last_bflow;
        if (solved) throw logic_error("MCMF: cannot mix flow and b-flow solves");
        if (match_solved) throw logic_error("MCMF: cannot mix matching and b-flow");

        BFlowEngine engine(sz(adj));
        for (int v = 0; v < sz(adj); ++v) engine.SetBalance(v, balance[v]);
        for (const raw_edge &r : input_edges)
            engine.AddEdge(r.u, r.v, r.lower, r.lower + r.cap, r.cost);

        auto r = engine.Solve(backend);
        bflow_solved = true;
        bflow_flow = r.flow;
        potential = r.potential;
        last_bflow.feasible = r.feasible;
        last_bflow.cost = r.cost;
        last_bflow.flow = r.flow;
        last_bflow.potential = r.potential;
        last_bflow.backend = backend == BFlowBackend::NETWORK_SIMPLEX
                                 ? Backend::BFLOW_NETWORK_SIMPLEX
                                 : Backend::BFLOW_COST_SCALING;
        last_backend = last_bflow.backend;
        return last_bflow;
    }
    inline BFlowResult SolveBFlowCostScaling() {
        return SolveBFlow(BFlowBackend::COST_SCALING);
    }
    inline BFlowResult SolveBFlowNetworkSimplex() {
        return SolveBFlow(BFlowBackend::NETWORK_SIMPLEX);
    }
    inline __int128 GetBFlowCost() const { return last_bflow.cost; }
    // Potentials are indexed by compressed node id (same order as GetEdges()).
    inline const vector<ll> &GetPotentials() const { return potential; }
    inline ll GetPotential(ll vertex_label) const {
        auto it = id.find(vertex_label);
        if (it == id.end() or it->second >= sz(potential)) return 0;
        return potential[it->second];
    }
    inline bool IsBFlowSolved() const { return bflow_solved; }

    FlowResult solve_lower_bounds_minflow(ll source, ll sink) {
        last_backend = Backend::LOWER_UPPER;
        if (solved) throw logic_error("MCMF: cannot solve twice");
        for (const raw_edge &r : input_edges)
            if (r.lower < 0) throw invalid_argument("MCMF: negative lower bound requires SolveBFlow()");
        int s = node(source), t = node(sink);
        if (s == t) throw invalid_argument("MCMF: source and sink must differ");
        const int original_nodes = sz(adj);
        vector<__int128> bal128(original_nodes, 0);
        // Upper bound for how much the original cost can vary between
        // two feasible solutions.
        __int128 cost_range = 0;
        __int128 total_capacity = 1;
        for (const raw_edge &r : input_edges) {
            bal128[r.u] -= r.lower;
            bal128[r.v] += r.lower;
            total_capacity += (__int128)r.lower + r.cap;
            if (r.cap && r.cost) {
                __int128 ac = r.cost >= 0 ? (__int128)r.cost : -(__int128)r.cost;
                cost_range += (__int128)r.cap * ac;
            }
        }
        ll artificial_cap = checked_ll(total_capacity, "MCMF: capacity sum does not fit int64");
        // One extra unit of s->t flow must be more expensive than ANY
        // possible improvement in the original edges' total cost.
        ll BIG = checked_ll(cost_range + 1, "MCMF: priority cost does not fit int64");
        int SS = sz(adj), TT = SS + 1;
        adj.resize(original_nodes + 2);
        // Flow through t -> s is exactly the value of the s -> t flow.
        // BIG makes minimizing total cost equivalent to:
        //   1) minimize s -> t flow
        //   2) among those, minimize original cost.
        int ts_meta = add_special_edge(t, s, artificial_cap, BIG, EdgeKind::ARTIFICIAL_TS);
        __int128 demand128 = 0;
        for (int v = 0; v < original_nodes; ++v) {
            if (bal128[v] > 0) {
                ll b = checked_ll(bal128[v], "MCMF: node balance does not fit int64");
                add_special_edge(SS, v, b, 0, EdgeKind::SUPER_SOURCE);
                demand128 += b;
            } else if (bal128[v] < 0) {
                ll need = checked_ll(-bal128[v], "MCMF: node balance magnitude does not fit int64");
                add_special_edge(v, TT, need, 0, EdgeKind::SUPER_SINK);
            }
        }
        ll demand = checked_ll(demand128, "MCMF: total demand does not fit int64");
        // Find any feasible circulation satisfying the lower bounds.
        ll sent = dinic_backend_indices(SS, TT, demand).ff;
        if (sent != demand) {
            solved = true;
            return last_result = {false, 0, 0};
        }
        /*
            IMPORTANT:
            Remove only the SS/TT machinery.
            DO NOT remove t -> s, because that edge is exactly what we
            are going to minimize.
        */
        for (int i = 0; i < sz(transformed_extra); ++i) {
            if (i == ts_meta) continue;
            special_edge &r = transformed_extra[i];
            edge &e = adj[r.u][r.adj_index];
            r.saved_residual = e.cap;
            r.saved_flow = r.capacity - e.cap;
            adj[e.to][e.rev].cap = 0;
            e.cap = 0;
        }
        special_edge &tsr = transformed_extra[ts_meta];
        /*
            Now the residual graph contains:
                original edges
                + artificial t -> s
            A negative cycle containing the reverse of t -> s decreases
            the s -> t flow by one.
            Since t -> s costs BIG, the minimum-cost circulation first
            minimizes that flow, and only afterwards minimizes the cost
            of the original edges.
        */
        minimize_fixed_value_cost(original_nodes);
        edge &ts = adj[tsr.u][tsr.adj_index];
        ll value = tsr.capacity - ts.cap;
        tsr.saved_residual = ts.cap;
        tsr.saved_flow = value;
        ll cost = original_cost();
        solved = true;
        return last_result = {true, value, cost};
    }

    inline ii GetMinFlow(ll source, ll sink) {
        if (bflow_solved) throw logic_error("MCMF: instance already solved as b-flow");
        if (solved) {
            if (!last_result.feasible) throw runtime_error("MCMF: previous solve was infeasible");
            return {last_result.flow, last_result.cost};
        }
        FlowResult r = solve_lower_bounds_minflow(source, sink);
        if (!r.feasible) throw runtime_error("MCMF: infeasible lower/upper bounds");
        return {r.flow, r.cost};
    }
    inline ii min_cost_max_flow(ll s, ll t, ll max_flow = INF) { return GetMaxFlow(s, t, max_flow); }

    // ==== General (non-bipartite) maximum-weight matching ====
    // Minimum-cost flow is only equivalent to matching on bipartite graphs, so
    // non-bipartite weighted matching gets its own method (Edmonds' blossom).
    // Vertices are 0-based. Returns {maximum total weight, mate}, where
    // mate[v] == -1 means v is unmatched. Non-positive weights are ignored.


    // ==== Minimum-cost b-flow engine ====
    // Balanced circulation with lower/upper bounds, negative lowers,
    // self-loops, __int128 objective and dual potentials.
    struct BFlowEngine {

        struct EdgeIn {
            int u, v;
            ll lower, upper, cost;
        };

        struct Result {
            bool feasible = false;
            __int128 cost = 0;
            vector<ll> potential;
            vector<ll> flow;
        };

        int n = 0;
        vector<ll> balance;
        vector<EdgeIn> edges;

        explicit BFlowEngine(int vertices = 0) : n(vertices), balance(vertices, 0) {}

        inline void SetBalance(int v, ll b) { balance[v] = b; }
        inline void AddBalance(int v, ll b) { balance[v] += b; }
        inline void AddSupply(int v, ll amount) { balance[v] += amount; }
        inline void AddDemand(int v, ll amount) { balance[v] -= amount; }

        inline int AddEdge(int u, int v, ll lower, ll upper, ll cost) {
            if (u < 0 or u >= n or v < 0 or v >= n) throw out_of_range("BFlowEngine: vertex out of range");
            if (lower > upper) throw invalid_argument("BFlowEngine: require lower <= upper");
            edges.pb({u, v, lower, upper, cost});
            return sz(edges) - 1;
        }

        Result Solve(BFlowBackend backend = BFlowBackend::COST_SCALING) {
            if (backend == BFlowBackend::NETWORK_SIMPLEX) return solve_network_simplex();
            return solve_cost_scaling();
        }

        inline Result SolveCostScaling() { return solve_cost_scaling(); }
        inline Result SolveNetworkSimplex() { return solve_network_simplex(); }


        // ------------------------------------------------------------------
        // Cost scaling
        // ------------------------------------------------------------------
        struct cs_edge {
            int to, rev;
            ll cap;   // forward: upper, reverse: -lower
            ll flow;
            ll cost;
            inline ll residual_cap() const { return cap - flow; }
        };

        Result solve_cost_scaling() {
            using i128 = __int128_t;
            const i128 INF128 = (i128(1) << 120);

            Result res;
            res.potential.assign(n, 0);
            res.flow.assign(sz(edges), 0);

            __int128 sum_b = 0;
            for (auto x : balance) sum_b += x;
            if (sum_b != 0) return res;
            if (sz(edges) == 0) {
                for (auto x : balance) if (x != 0) return res;
                res.feasible = true;
                return res;
            }

            vector<vector<cs_edge>> g(n);
            vector<int> fwd_v(sz(edges)), fwd_i(sz(edges));
            for (int id = 0; id < sz(edges); ++id) {
                const EdgeIn &e = edges[id];
                int s = e.u, t = e.v;
                int a = sz(g[s]), b = (s == t ? a + 1 : sz(g[t]));
                g[s].pb({t, b, e.upper, 0, e.cost});
                g[t].pb({s, a, -e.lower, 0, -e.cost});
                fwd_v[id] = s;
                fwd_i[id] = a;
            }

            vector<ll> b = balance;
            vector<i128> pot(n, 0), dist(n);
            vector<int> pv(n), pe(n);
            vector<int> excess_vs, deficit_vs;

            auto push = [&](cs_edge &e, ll amount) {
                e.flow += amount;
                g[e.to][e.rev].flow -= amount;
            };
            auto residual_cost = [&](int u, const cs_edge &e) -> i128 {
                return (i128)e.cost + pot[u] - pot[e.to];
            };

            auto saturate_negative = [&](ll delta) {
                excess_vs.clear();
                deficit_vs.clear();
                for (int u = 0; u < n; ++u) {
                    for (cs_edge &e : g[u]) {
                        ll rcap = e.residual_cap();
                        rcap -= rcap % delta;
                        i128 rcost = residual_cost(u, e);
                        // A negative residual cap is the lower-bound marker: pushing
                        // it (negative amount) raises the forward flow to its lower.
                        if (rcost < 0 or rcap < 0) {
                            push(e, rcap);
                            b[u] -= rcap;
                            b[e.to] += rcap;
                        }
                    }
                }
                for (int v = 0; v < n; ++v) {
                    if (b[v] > 0) excess_vs.pb(v);
                    else if (b[v] < 0) deficit_vs.pb(v);
                }
            };

            ll inf_flow = 1;
            for (auto x : b) {
                if (x > 0) inf_flow = max(inf_flow, x);
                else inf_flow = max(inf_flow, -x);
            }
            for (int u = 0; u < n; ++u) {
                for (const cs_edge &e : g[u]) {
                    ll r = e.residual_cap();
                    if (r > 0) inf_flow = max(inf_flow, r);
                    else inf_flow = max(inf_flow, -r);
                }
            }
            ll delta = 1;
            while (delta < inf_flow) delta *= 2;

            for (; delta; delta /= 2) {
                saturate_negative(delta);
                while (true) {
                    // dual(delta) with farthest propagated to primal
                    fill(all(dist), INF128);
                    fill(all(pv), -1);
                    fill(all(pe), -1);
                    int w = 0;
                    for (int v : excess_vs) if (b[v] >= delta) excess_vs[w++] = v;
                    excess_vs.resize(w);
                    w = 0;
                    for (int v : deficit_vs) if (b[v] <= -delta) deficit_vs[w++] = v;
                    deficit_vs.resize(w);
                    if (excess_vs.empty() or deficit_vs.empty()) break;

                    priority_queue<pair<i128, int>, vector<pair<i128, int>>, greater<pair<i128, int>>> pq;
                    for (int v : excess_vs) {
                        dist[v] = 0;
                        pq.push({0, v});
                    }
                    i128 farthest = 0;
                    int deficit_count = 0;
                    while (!pq.empty()) {
                        auto [d, u] = pq.top();
                        pq.pop();
                        if (d != dist[u]) continue;
                        farthest = d;
                        if (b[u] <= -delta) ++deficit_count;
                        if (deficit_count >= sz(deficit_vs)) break;
                        for (int j = 0; j < sz(g[u]); ++j) {
                            const cs_edge &e = g[u][j];
                            if (e.residual_cap() < delta) continue;
                            i128 rc = (i128)e.cost + pot[u] - pot[e.to];
                            i128 nd = d + rc;
                            if (nd >= dist[e.to]) continue;
                            dist[e.to] = nd;
                            pv[e.to] = u;
                            pe[e.to] = j;
                            pq.push({nd, e.to});
                        }
                    }
                    for (int v = 0; v < n; ++v) pot[v] += min(dist[v], farthest);
                    if (deficit_count == 0) break;

                    for (int t : deficit_vs) {
                        if (dist[t] > farthest) continue;
                        ll f = -b[t];
                        int v = t;
                        while (pv[v] != -1) {
                            int u = pv[v];
                            f = min(f, g[u][pe[v]].residual_cap());
                            v = u;
                        }
                        f = min(f, b[v]);
                        f -= f % delta;
                        if (f <= 0) continue;
                        for (int cur = t; pv[cur] != -1;) {
                            int u = pv[cur];
                            cs_edge &e = g[u][pe[cur]];
                            push(e, f);
                            cur = u;
                        }
                        b[t] += f;
                        b[v] -= f;
                    }
                }
            }

            for (int v = 0; v < n; ++v) {
                if (b[v] != 0) return res;
            }

            res.feasible = true;
            res.flow.assign(sz(edges), 0);
            res.cost = 0;
            for (int id = 0; id < sz(edges); ++id) {
                ll f = g[fwd_v[id]][fwd_i[id]].flow;
                res.flow[id] = f;
                res.cost += (i128)f * edges[id].cost;
            }

            // Canonical feasible potentials: shortest distances on the final
            // residual graph (no negative cycle remains at optimality).
            vector<ll> p(n, 0);
            for (int it = 0; it < n; ++it) {
                bool changed = false;
                for (int u = 0; u < n; ++u) {
                    for (const cs_edge &e : g[u]) {
                        if (e.residual_cap() <= 0) continue;
                        i128 cand = (i128)p[u] + e.cost;
                        if (cand < p[e.to]) {
                            p[e.to] = (ll)cand;
                            changed = true;
                        }
                    }
                }
                if (!changed) break;
            }
            res.potential = p;
            return res;
        }

        // ------------------------------------------------------------------
        // Primal network simplex
        // ------------------------------------------------------------------
        struct ns_arc {
            int u, v;
            ll cap;
            ll cost;
            ll flow;
            int id;
        };

        struct dsu_t {
            vector<int> p, r;
            explicit dsu_t(int n = 0) : p(n), r(n, 0) {
                for (int i = 0; i < n; ++i) p[i] = i;
            }
            int find(int x) {
                while (p[x] != x) x = p[x] = p[p[x]];
                return x;
            }
            bool unite(int a, int b) {
                a = find(a), b = find(b);
                if (a == b) return false;
                if (r[a] < r[b]) swap(a, b);
                p[b] = a;
                if (r[a] == r[b]) ++r[a];
                return true;
            }
        };

        struct dinic_t {
            struct e_t { int to, rev; ll cap; };
            vector<vector<e_t>> g;
            vector<int> level, ptr;
            explicit dinic_t(int n = 0) : g(n), level(n), ptr(n) {}
            int add(int u, int v, ll cap) {
                int a = sz(g[u]), b = sz(g[v]);
                g[u].pb({v, b, cap});
                g[v].pb({u, a, 0});
                return a;
            }
            ll dfs(int v, int t, ll pushed) {
                if (v == t or pushed == 0) return pushed;
                for (int &i = ptr[v]; i < sz(g[v]); ++i) {
                    e_t &e = g[v][i];
                    if (e.cap <= 0 or level[e.to] != level[v] + 1) continue;
                    ll got = dfs(e.to, t, min(pushed, e.cap));
                    if (got == 0) continue;
                    e.cap -= got;
                    g[e.to][e.rev].cap += got;
                    return got;
                }
                return 0;
            }
            ll max_flow(int s, int t) {
                ll flow = 0;
                while (true) {
                    fill(all(level), -1);
                    queue<int> q;
                    level[s] = 0;
                    q.push(s);
                    while (!q.empty()) {
                        int v = q.front();
                        q.pop();
                        for (const e_t &e : g[v]) {
                            if (e.cap > 0 and level[e.to] == -1) {
                                level[e.to] = level[v] + 1;
                                q.push(e.to);
                            }
                        }
                    }
                    if (level[t] == -1) break;
                    fill(all(ptr), 0);
                    while (ll got = dfs(s, t, numeric_limits<ll>::max())) flow += got;
                }
                return flow;
            }
        };

        Result solve_network_simplex() {
            Result res;
            res.potential.assign(n, 0);
            res.flow.assign(sz(edges), 0);
            // Shift lower bounds: f = lower + x, 0 <= x <= upper-lower.
            vector<ll> b = balance;
            __int128 sum_b = 0;
            for (auto x : balance) sum_b += x;
            if (sum_b != 0) return res;
            if (sz(edges) == 0) {
                for (auto x : balance) if (x != 0) return res;
                res.feasible = true;
                return res;
            }

            vector<ns_arc> arcs;
            vector<int> arc_of_edge(sz(edges), -1);
            vector<char> is_self(sz(edges), false);

            for (int id = 0; id < sz(edges); ++id) {
                const EdgeIn &e = edges[id];
                if (e.u == e.v) {
                    is_self[id] = true;
                    continue;
                }
                ll cap = e.upper - e.lower;
                b[e.u] -= e.lower;
                b[e.v] += e.lower;
                arc_of_edge[id] = sz(arcs);
                arcs.pb({e.u, e.v, cap, e.cost, 0, id});
            }

            // Feasible flow via Dinic on the shifted graph.
            int S = n, T = n + 1;
            dinic_t din(n + 2);
            vector<int> pos(sz(arcs));
            for (int i = 0; i < sz(arcs); ++i) pos[i] = din.add(arcs[i].u, arcs[i].v, arcs[i].cap);
            ll total = 0;
            for (int v = 0; v < n; ++v) {
                if (b[v] > 0) {
                    din.add(S, v, b[v]);
                    total += b[v];
                } else if (b[v] < 0) {
                    din.add(v, T, -b[v]);
                }
            }
            if (din.max_flow(S, T) != total) return res;
            for (int i = 0; i < sz(arcs); ++i) {
                arcs[i].flow = arcs[i].cap - din.g[arcs[i].u][pos[i]].cap;
            }

            // Kill free cycles (0 < flow < cap).  Afterwards the free arcs form
            // a forest, so adding tight arcs gives a feasible spanning basis.
            auto kill_free_cycles = [&]() {
                while (true) {
                    dsu_t dsu(n);
                    vector<vector<tuple<int, int, int>>> tree(n);
                    int extra = -1;
                    for (int i = 0; i < sz(arcs); ++i) {
                        ns_arc &a = arcs[i];
                        if (a.flow <= 0 or a.flow >= a.cap) continue;
                        if (dsu.find(a.u) != dsu.find(a.v)) {
                            dsu.unite(a.u, a.v);
                            tree[a.u].pb({a.v, i, 1});
                            tree[a.v].pb({a.u, i, -1});
                        } else {
                            extra = i;
                            break;
                        }
                    }
                    if (extra == -1) return;

                    int start = arcs[extra].v, target = arcs[extra].u;
                    vector<int> pv(n, -1), pe(n, -1), pd(n, 0);
                    vector<char> seen(n, 0);
                    queue<int> q;
                    q.push(start);
                    seen[start] = 1;
                    while (!q.empty() and !seen[target]) {
                        int u = q.front();
                        q.pop();
                        for (auto [v, id, dir] : tree[u]) {
                            if (seen[v]) continue;
                            seen[v] = 1;
                            pv[v] = u;
                            pe[v] = id;
                            pd[v] = dir;
                            q.push(v);
                        }
                    }
                    if (!seen[target]) throw runtime_error("BFlowEngine: free-cycle path not found");

                    ll delta = arcs[extra].cap - arcs[extra].flow;
                    for (int cur = target; cur != start; cur = pv[cur]) {
                        int id = pe[cur];
                        ll lim = pd[cur] == 1 ? arcs[id].cap - arcs[id].flow : arcs[id].flow;
                        delta = min(delta, lim);
                    }
                    arcs[extra].flow += delta;
                    for (int cur = target; cur != start; cur = pv[cur]) {
                        arcs[pe[cur]].flow += pd[cur] * delta;
                    }
                }
            };
            kill_free_cycles();

            // Build a spanning forest basis.
            vector<char> in_tree(sz(arcs), false);
            dsu_t dsu(n);
            for (int i = 0; i < sz(arcs); ++i) {
                ns_arc &a = arcs[i];
                if (a.flow <= 0 or a.flow >= a.cap) continue;
                if (!dsu.unite(a.u, a.v)) throw logic_error("BFlowEngine: free cycle survived");
                in_tree[i] = true;
            }
            for (int i = 0; i < sz(arcs); ++i) {
                ns_arc &a = arcs[i];
                if (in_tree[i] or a.cap == 0) continue;
                if (dsu.unite(a.u, a.v)) in_tree[i] = true;
            }

            vector<ll> pot(n, 0);
            vector<int> parent_v(n), parent_e(n), parent_d(n);
            vector<char> seen(n);
            vector<vector<tuple<int, int, int>>> tree(n);

            auto build_tree = [&]() {
                for (int i = 0; i < n; ++i) tree[i].clear();
                for (int i = 0; i < sz(arcs); ++i) if (in_tree[i]) {
                    ns_arc &a = arcs[i];
                    tree[a.u].pb({a.v, i, 1});
                    tree[a.v].pb({a.u, i, -1});
                }
            };

            auto compute_potential = [&]() {
                fill(all(pot), 0);
                fill(all(seen), 0);
                queue<int> q;
                for (int root = 0; root < n; ++root) {
                    if (seen[root]) continue;
                    seen[root] = 1;
                    q.push(root);
                    while (!q.empty()) {
                        int u = q.front();
                        q.pop();
                        for (auto [v, id, dir] : tree[u]) {
                            if (seen[v]) continue;
                            seen[v] = 1;
                            pot[v] = pot[u] + dir * arcs[id].cost;
                            q.push(v);
                        }
                    }
                }
            };

            // Bland's rule: smallest eligible entering arc, then smallest leaving
            // arc on ties.  It is slower than Dantzig but avoids cycling.
            const long long PIVOT_LIMIT = 20000000LL;
            long long iterations = 0;
            while (true) {
                if (++iterations > PIVOT_LIMIT) throw runtime_error("BFlowEngine: network simplex pivot limit exceeded");
                build_tree();
                compute_potential();

                int enter = -1, sign = 0;
                for (int i = 0; i < sz(arcs); ++i) {
                    if (in_tree[i] or arcs[i].cap == 0) continue;
                    ns_arc &a = arcs[i];
                    ll rc = a.cost + pot[a.u] - pot[a.v];
                    if (a.flow == 0 and rc < 0) {
                        enter = i;
                        sign = 1;
                        break;
                    }
                    if (a.flow == a.cap and rc > 0) {
                        enter = i;
                        sign = -1;
                        break;
                    }
                }
                if (enter == -1) break;

                int a = sign == 1 ? arcs[enter].u : arcs[enter].v;
                int b = sign == 1 ? arcs[enter].v : arcs[enter].u;

                fill(all(seen), 0);
                fill(all(parent_v), -1);
                fill(all(parent_e), -1);
                fill(all(parent_d), 0);
                queue<int> q;
                q.push(b);
                seen[b] = 1;
                while (!q.empty() and !seen[a]) {
                    int u = q.front();
                    q.pop();
                    for (auto [v, id, dir] : tree[u]) {
                        if (seen[v]) continue;
                        seen[v] = 1;
                        parent_v[v] = u;
                        parent_e[v] = id;
                        parent_d[v] = dir;
                        q.push(v);
                    }
                }
                if (!seen[a]) throw runtime_error("BFlowEngine: simplex path not found");

                ll delta = arcs[enter].cap;
                for (int cur = a; cur != b; cur = parent_v[cur]) {
                    int id = parent_e[cur];
                    ll lim = parent_d[cur] == 1 ? arcs[id].cap - arcs[id].flow : arcs[id].flow;
                    delta = min(delta, lim);
                }

                int leave = -1;
                if (delta < arcs[enter].cap) {
                    leave = sz(arcs);
                    for (int cur = a; cur != b; cur = parent_v[cur]) {
                        int id = parent_e[cur];
                        ll lim = parent_d[cur] == 1 ? arcs[id].cap - arcs[id].flow : arcs[id].flow;
                        if (lim == delta and id < leave) leave = id;
                    }
                }

                arcs[enter].flow += sign * delta;
                for (int cur = a; cur != b; cur = parent_v[cur]) {
                    int id = parent_e[cur];
                    arcs[id].flow += parent_d[cur] * delta;
                }

                if (leave != -1) {
                    in_tree[leave] = false;
                    in_tree[enter] = true;
                }
            }

            // Copy flows back.
            for (int id = 0; id < sz(edges); ++id) {
                if (is_self[id]) {
                    const EdgeIn &e = edges[id];
                    ll cap = e.upper - e.lower;
                    // Self-loops do not affect conservation: take the cheaper end.
                    ll x = e.cost < 0 ? cap : 0;
                    res.flow[id] = e.lower + x;
                } else {
                    int i = arc_of_edge[id];
                    res.flow[id] = edges[id].lower + arcs[i].flow;
                }
                res.cost += (__int128)res.flow[id] * edges[id].cost;
            }

            // Verify flow bounds and conservation before returning.
            vector<__int128> got(n, 0);
            for (int id = 0; id < sz(edges); ++id) {
                const EdgeIn &e = edges[id];
                if (res.flow[id] < e.lower or res.flow[id] > e.upper) return res;
                got[e.u] += res.flow[id];
                got[e.v] -= res.flow[id];
            }
            for (int v = 0; v < n; ++v) if (got[v] != balance[v]) return res;

            res.feasible = true;
            res.potential = pot;
            return res;
        }
    };

};
