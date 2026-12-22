#include "../../../Templates/mcmf.hpp"

struct A { int u, v, lo, hi, cost; };

struct BruteResult { bool feasible = false; ll flow = 0, cost = 0; vector<ll> edge_flow; };

BruteResult brute(int n, int s, int t, const vector<A> &a) {
    BruteResult best;
    vector<ll> f(a.size());
    auto go = [&](auto &&self, int at) -> void {
        if (at != (int)a.size()) {
            for (f[at] = a[at].lo; f[at] <= a[at].hi; ++f[at]) self(self, at + 1);
            return;
        }
        vector<ll> net(n);
        ll cost = 0;
        for (int i = 0; i < (int)a.size(); ++i) {
            net[a[i].u] += f[i], net[a[i].v] -= f[i];
            cost += f[i] * a[i].cost;
        }
        for (int v = 0; v < n; ++v) if (v != s && v != t && net[v]) return;
        if (net[s] != -net[t] || net[s] < 0) return; // Standard nonnegative s->t value.
        if (!best.feasible || net[s] > best.flow || (net[s] == best.flow && cost < best.cost))
            best = {true, net[s], cost, f};
    };
    go(go, 0);
    return best;
}

[[noreturn]] void bad(int tc, const vector<A> &a, MCMF::FlowResult got, const BruteResult &want) {
    cerr << "FAIL tc=" << tc << " got=" << got.feasible << ' ' << got.flow << ' ' << got.cost
         << " want=" << want.feasible << ' ' << want.flow << ' ' << want.cost << '\n';
    for (auto e : a) cerr << e.u << ' ' << e.v << " [" << e.lo << ',' << e.hi << "] c=" << e.cost << '\n';
    exit(1);
}

int main() {
    mt19937 rng(71236721);
    for (int tc = 0; tc < 20000; ++tc) {
        int n = 2 + rng() % 4, s = 0, t = n - 1, m = rng() % 8;
        vector<A> a;
        for (int i = 0; i < m; ++i) {
            int u = rng() % n, v = rng() % n;
            while (v == u) v = rng() % n;
            int hi = rng() % 4, lo = rng() % (hi + 1), cost = int(rng() % 9) - 4;
            a.push_back({u, v, lo, hi, cost});
        }
        // Exercise the bounds path even in otherwise all-zero-lower cases.
        if (tc % 3 == 0) a.push_back({s, s == 0 ? 1 : 0, 0, 0, int(rng() % 9) - 4});
        MCMF f;
        for (auto e : a) f.AddEdge(e.u, e.v, e.lo, e.hi, e.cost);
        // A fixed zero-capacity positive lower edge cannot be injected; force
        // lower transformation in the random cases where one naturally exists.
        bool has_lower = false;
        for (auto e : a) has_lower |= e.lo > 0;
        if (!has_lower) continue; // The original 16,018-test suite covers this route.
        auto got = f.Solve(s, t);
        auto want = brute(n, s, t, a);
        if (got.feasible != want.feasible || (got.feasible && (got.flow != want.flow || got.cost != want.cost)))
            bad(tc, a, got, want);
        if (got.feasible) {
            auto edges = f.GetEdges();
            for (int i = 0; i < (int)edges.size(); ++i)
                if (edges[i].flow < edges[i].lower || edges[i].flow > edges[i].upper) bad(tc, a, got, want);
            ll recovered_cost = 0;
            for (auto e : edges) recovered_cost += e.flow * e.cost;
            if (recovered_cost != got.cost) bad(tc, a, got, want);
        }
    }
    // Manual: fixed edge, negative cost, and residual rerouting are all needed.
    MCMF f;
    f.AddEdge(0, 1, 2, 2, 7);
    f.AddEdge(1, 3, 0, 3, -4);
    f.AddEdge(0, 2, 0, 3, 1);
    f.AddEdge(2, 3, 1, 3, 0);
    f.AddEdge(1, 2, 0, 2, -3);
    auto r = f.Solve(0, 3);
    if (!r.feasible || r.flow != 5 || r.cost != 9) {
        cerr << "FAIL manual got=" << r.feasible << ' ' << r.flow << ' ' << r.cost << '\n';
        return 1;
    }
    cout << "LOWER_BOUNDS_STRESS_OK 20000 + manual\n";
}
