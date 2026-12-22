// Differential test: the matching mode inside MCMF vs brute force.
// Build (WSL): g++ -O2 -std=c++17 -Wall -Wextra weighted_blossom_test.cpp -o /tmp/wb_test
#include "../../../Templates/mcmf.hpp"

ll brute_max_weight(const vector<vector<ll>> &w, int n) {
    int full = 1 << n;
    vector<ll> dp(full, 0);
    for (int mask = 1; mask < full; ++mask) {
        int v = __builtin_ctz(mask);
        int rest = mask ^ (1 << v);
        dp[mask] = dp[rest];
        int tmp = rest;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            if (w[v][u] > 0) dp[mask] = max(dp[mask], dp[rest ^ (1 << u)] + w[v][u]);
        }
    }
    return dp[full - 1];
}

void validate_mate(const vector<vector<ll>> &w, int n, ll got, const vector<int> &mate) {
    ll sum = 0;
    FER(v, 0, n) {
        int u = mate[v];
        if (u == -1) continue;
        if (!(0 <= u and u < n) or mate[u] != v or u == v) {
            cerr << "invalid mate at " << v << "\n";
            exit(1);
        }
        if (v < u) sum += w[v][u];
    }
    if (sum != got) {
        cerr << "mate weight " << sum << " != reported " << got << "\n";
        exit(1);
    }
}

void check_instance(const vector<tuple<int, int, ll>> &edges, int n,
                    const vector<vector<ll>> &w, ll want, int tc) {
    MCMF mini;
    for (auto [u, v, c] : edges) mini.AddEdge(u, v, c);
    auto [weight, pairs] = mini.GetMaxWeightMatching();
    if (weight != want) {
        cerr << "FAIL instance tc=" << tc << " got=" << weight << " want=" << want << "\n";
        exit(1);
    }
    vector<char> used(n, false);
    ll sum = 0;
    for (auto [u, v] : pairs) {
        int a = (int)u, b = (int)v;
        if (!(0 <= a and a < n and 0 <= b and b < n) or a == b or used[a] or used[b]) {
            cerr << "FAIL invalid edge tc=" << tc << "\n";
            exit(1);
        }
        used[a] = used[b] = true;
        sum += w[a][b];
    }
    if (sum != weight) {
        cerr << "FAIL reconstruct tc=" << tc << " sum=" << sum << " weight=" << weight << "\n";
        exit(1);
    }
    if (mini.GetMatching() != pairs) {
        cerr << "FAIL GetMatching tc=" << tc << "\n";
        exit(1);
    }
    auto dbg = mini.GetEdges();
    if ((ll)dbg.size() != sz(mini.GetMatchingEdges())) {
        cerr << "FAIL GetEdges size tc=" << tc << "\n";
        exit(1);
    }
    ll dbg_weight = 0;
    int dbg_selected = 0;
    for (const auto &e : dbg) {
        if (e.flow) {
            ++dbg_selected;
            dbg_weight += e.flow_cost;
        }
    }
    if (dbg_selected != sz(pairs) or dbg_weight != weight) {
        cerr << "FAIL debug tc=" << tc << " selected=" << dbg_selected
             << " dbg_weight=" << dbg_weight << "\n";
        exit(1);
    }
}

int main() {
    mt19937_64 gen(0x9E3779B97F4A7C15ULL);
    auto rnd = [&](ll l, ll r) { return uniform_int_distribution<ll>(l, r)(gen); };

    // Hand-picked blossom cases.
    {
        vector<vector<ll>> w5(5, vector<ll>(5, 0));
        vector<tuple<int, int, ll>> five;
        FER(i, 0, 5) {
            int j = (i + 1) % 5;
            five.pb({i, j, 1});
            w5[i][j] = w5[j][i] = 1;
        }
        check_instance(five, 5, w5, 2, -1);

        vector<vector<ll>> w3(3, vector<ll>(3, 0));
        vector<tuple<int, int, ll>> tri;
        FER(i, 0, 3) FER(j, i + 1, 3) {
            tri.pb({i, j, 1});
            w3[i][j] = w3[j][i] = 1;
        }
        check_instance(tri, 3, w3, 1, -2);

        MCMF empty;
        auto [v3, m3] = MCMF::MaxWeightMatching(0, {});
        if (v3 != 0 or !m3.empty()) { cerr << "empty failed\n"; return 1; }
        (void)empty;
    }

    const int ROUNDS = 4000;
    FER(tc, 0, ROUNDS) {
        int n = (int)rnd(0, 9);
        vector<vector<ll>> w(n, vector<ll>(n, 0));
        vector<tuple<int, int, ll>> edges;
        int m = n == 0 ? 0 : (int)rnd(0, n * (n + 1) / 2 + 3);
        FER(_, 0, m) {
            int u = (int)rnd(0, n - 1);
            int v = (int)rnd(0, n - 1);
            ll c = rnd(-3, 60);
            edges.pb({u, v, c});
            if (u != v and c > 0) {
                w[u][v] = max(w[u][v], c);
                w[v][u] = w[u][v];
            }
        }

        ll want = brute_max_weight(w, n);

        auto [got2, mate2] = MCMF::MaxWeightMatching(n, edges);
        if (got2 != want) {
            cerr << "FAIL static tc=" << tc << " got=" << got2 << " want=" << want << "\n";
            return 1;
        }
        validate_mate(w, n, got2, mate2);

        check_instance(edges, n, w, want, tc);
    }
    cout << "Differential tests OK (" << ROUNDS << " random graphs)\n";

    // Timing: dense random graphs.
    auto bench = [&](int n, double density) {
        vector<tuple<int, int, ll>> edges;
        FER(u, 0, n) FER(v, u + 1, n) {
            if (uniform_real_distribution<double>(0, 1)(gen) < density)
                edges.pb({u, v, (ll)rnd(1, 1000000)});
        }
        auto t0 = chrono::steady_clock::now();
        auto [val, mate] = MCMF::MaxWeightMatching(n, edges);
        auto t1 = chrono::steady_clock::now();
        double ms = duration<double, milli>(t1 - t0).count();
        cout << "bench n=" << n << " edges=" << sz(edges) << " weight=" << val
             << " time=" << ms << "ms\n";
    };
    bench(200, 1.0);
    bench(400, 1.0);
    bench(600, 1.0);
    bench(2000, 0.004);
    return 0;
}
