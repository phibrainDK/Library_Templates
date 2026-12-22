#pragma once
#include "hashing.hpp"
// Min-cost maximum flow on a directed graph.  Vertex labels are arbitrary;
// they are compressed internally when first seen in AddEdge/GetMaxFlow.
struct MCMF {
    enum class EdgeKind { ORIGINAL, LOWER_BOUND_TRANSFORMED, SUPER_SOURCE, SUPER_SINK, ARTIFICIAL_TS };
    enum class Backend { NONE, HOPCROFT_KARP, DINIC, ASSIGNMENT, GENERIC_MCMF, LOWER_UPPER };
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
    };

    vector<vector<edge>> adj;
    unordered_map<ll, int, CustomHash> id;
    vector<ll> label;
    vector<raw_edge> input_edges;
    struct special_edge {
        int u, adj_index;
        ll capacity;
        EdgeKind kind;
        ll saved_residual = -1, saved_flow = -1;
    };
    vector<special_edge> transformed_extra;
    bool solved = false;
    bool has_lower = false;
    __int128 fixed_lower_cost = 0;
    FlowResult last_result{false, 0, 0};
    Backend last_backend = Backend::NONE;

    // The argument is only a reservation hint; vertex IDs do not need to be in [0, n).
    explicit MCMF(int reserve_vertices = 0) { adj.reserve(reserve_vertices); }

    inline int node(ll label) {
        auto it = id.find(label);
        if (it != id.end()) return it->second;
        int v = sz(adj);
        id.emplace(label, v);
        adj.pb({});
        this->label.pb(label);
        return v;
    }

    inline void AddEdge(ll a, ll b, ll lower, ll upper, ll cost) {
        if (solved) throw logic_error("MCMF: cannot AddEdge after solving");
        if (lower < 0 || upper < lower) throw invalid_argument("MCMF: require 0 <= lower <= upper");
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

    inline bool all_costs_are_zero() const {
        for (const raw_edge &e : input_edges)
            if (e.cap && e.cost) return false;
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
                for (const edge &e : adj[v])
                    if (e.cap && level[e.to] == -1) {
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
    ii dinic_backend(ll source, ll sink, ll max_flow) { return dinic_backend_indices(node(source), node(sink), max_flow); }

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
                    if (w == -1)
                        found = true;
                    else if (dist[w] == -1)
                        dist[w] = dist[u] + 1, q.push(w);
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
        while (bfs()) FER(u, 0, sz(L)) if (ml[u] == -1 && dfs(dfs, u))++ matching;
        auto push_unit = [&](int u, int v, ll edge_cost) {
            for (edge &e : adj[u])
                if (e.to == v && e.cap && e.cost == edge_cost) {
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
        auto at = [&](int i, int j) -> ll & {
            return a[(size_t)i * cols + j];
        };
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
                    if (used[j])
                        u[p[j]] += delta, v[j] -= delta;
                    else
                        minv[j] -= delta;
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
            for (edge &e : adj[u])
                if (e.to == v && e.cap && e.cost == edge_cost) {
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
        if (x < numeric_limits<ll>::min() || x > numeric_limits<ll>::max()) throw overflow_error(what);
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
        __int128 ans = fixed_lower_cost;
        for (const raw_edge &r : input_edges) {
            const edge &e = adj[r.u][r.adj_index];
            ll variable_flow = r.cap - e.cap;
            ans += (__int128)variable_flow * r.cost;
        }
        return checked_ll(ans, "MCMF: total cost does not fit int64");
    }

    vector<DebugEdge> GetEdges() const {
        vector<DebugEdge> out;
        out.reserve(input_edges.size());
        for (int i = 0; i < sz(input_edges); ++i) {
            const raw_edge &r = input_edges[i];
            const edge &e = adj[r.u][r.adj_index];
            ll x = r.cap - e.cap;
            ll real_flow = r.lower + x;
            out.pb({label[r.u], label[r.v], r.lower, r.lower + r.cap, r.cap, e.cap, real_flow, r.cost, checked_ll((__int128)real_flow * r.cost, "MCMF: edge cost does not fit int64"), i,
                    EdgeKind::ORIGINAL});
        }
        return out;
    }

    vector<DebugEdge> GetTransformedGraph() const {
        vector<DebugEdge> out = GetEdges();
        for (DebugEdge &e : out) {
            e.kind = EdgeKind::LOWER_BOUND_TRANSFORMED;
            e.flow -= e.lower;  // Flow on the (upper-lower) transformed arc.
            e.flow_cost = checked_ll((__int128)e.flow * e.cost, "MCMF: transformed edge cost does not fit int64");
        }
        out.reserve(out.size() + transformed_extra.size());
        for (const special_edge &r : transformed_extra) {
            const edge &e = adj[r.u][r.adj_index];
            ll from = r.u < sz(label) ? label[r.u] : r.u;
            ll to = e.to < sz(label) ? label[e.to] : e.to;
            ll residual = r.saved_residual >= 0 ? r.saved_residual : e.cap;
            ll flow = r.saved_flow >= 0 ? r.saved_flow : r.capacity - e.cap;
            out.pb({from, to, 0, r.capacity, r.capacity, residual, flow, e.cost, checked_ll((__int128)flow * e.cost, "MCMF: transformed edge cost does not fit int64"), -1, r.kind});
        }
        return out;
    }

    FlowResult solve_lower_bounds(ll source, ll sink) {
        last_backend = Backend::LOWER_UPPER;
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
            for (const edge &e : adj[v])
                if (e.cap > 0 && pot[e.to] > pot[v] + e.cost) {
                    pot[e.to] = pot[v] + e.cost;
                    if (!in_queue[e.to]) q.push(e.to), in_queue[e.to] = true;
                }
        }
        for (i128 &x : pot)
            if (x == INF128) x = 0;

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
            for (int v = 0; v < N; ++v)
                if (dist[v] != INF128) pot[v] += dist[v];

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
    inline ii min_cost_max_flow(ll s, ll t, ll max_flow = INF) { return GetMaxFlow(s, t, max_flow); }
};
