// Differential test: MCMF b-flow (cost-scaling + network-simplex) versus
// Library Checker's reference cost-scaling solver.  Also validates the
// certificate (bounds, conservation, complementary slackness) in-process.
#include <bits/stdc++.h>
#include "../../../Templates/min_cost_b_flow.hpp"
#include "../../../../LC/library-checker-problems/graph/min_cost_b_flow/sol/correct.cpp"
using namespace std;

struct TestCase {
    int n;
    vector<long long> b;
    vector<array<long long, 5>> e;
};

static bool verify(const TestCase &tc, const MCMF::BFlowResult &r, string &why) {
    if (!r.feasible) return true;
    int n = tc.n, m = (int)tc.e.size();
    if ((int)r.flow.size() != m or (int)r.potential.size() != n) {
        why = "bad output sizes";
        return false;
    }
    vector<__int128> got(n, 0);
    __int128 z = 0;
    for (int i = 0; i < m; ++i) {
        long long s = tc.e[i][0], t = tc.e[i][1], lo = tc.e[i][2], hi = tc.e[i][3], c = tc.e[i][4];
        long long f = r.flow[i];
        if (f < lo or f > hi) {
            why = "capacity violation on edge " + to_string(i);
            return false;
        }
        got[s] += f;
        got[t] -= f;
        z += (__int128)f * c;
        __int128 rc = (__int128)c + r.potential[s] - r.potential[t];
        if (f > lo and rc > 0) {
            why = "complementary slackness (>lower) on edge " + to_string(i);
            return false;
        }
        if (f < hi and rc < 0) {
            why = "complementary slackness (<upper) on edge " + to_string(i);
            return false;
        }
        if (r.potential[s] < -1000000000000000LL or r.potential[s] > 1000000000000000LL) {
            why = "potential out of bounds";
            return false;
        }
    }
    for (int v = 0; v < n; ++v) {
        if (got[v] != tc.b[v]) {
            why = "conservation violation on vertex " + to_string(v);
            return false;
        }
    }
    if (z != r.cost) {
        why = "objective mismatch";
        return false;
    }
    return true;
}

static pair<bool, long long> reference(const TestCase &tc) {
    MinCostFlow<long long, long long> mcf;
    auto vs = mcf.add_vertices(tc.n);
    for (int v = 0; v < tc.n; ++v) {
        if (tc.b[v] > 0) mcf.add_supply(vs[v], tc.b[v]);
        else if (tc.b[v] < 0) mcf.add_demand(vs[v], -tc.b[v]);
    }
    for (auto &e : tc.e) mcf.add_edge((int)e[0], (int)e[1], e[2], e[3], e[4]);
    auto [status, value] = mcf.solve();
    return {status == Status::OPTIMAL, value};
}

int main(int argc, char **argv) {
    int iters = argc > 1 ? atoi(argv[1]) : 20000;
    mt19937_64 rng(123456789);
    int checked = 0;
    for (int it = 0; it < iters; ++it) {
        int n = 1 + (int)(rng() % 8);
        int m = (int)(rng() % 14);
        TestCase tc;
        tc.n = n;
        tc.b.assign(n, 0);
        long long range = (it % 5 == 0) ? 1000LL : 5;
        for (int i = 0; i < m; ++i) {
            long long s = rng() % n, t = rng() % n;
            long long lo = (long long)(rng() % (2 * range + 1)) - range;
            long long hi = lo + (long long)(rng() % (range + 1));
            long long c = (long long)(rng() % (2 * range + 1)) - range;
            tc.e.push_back({s, t, lo, hi, c});
        }
        for (int v = 0; v < n; ++v) tc.b[v] = (long long)(rng() % (2 * range + 1)) - range;
        long long sum = 0;
        for (auto x : tc.b) sum += x;
        tc.b[rng() % n] -= sum;
        if (it % 7 == 0) tc.b[rng() % n] += 1; // infeasible on purpose

        auto [ref_ok, ref_val] = reference(tc);
        for (int backend = 0; backend < 2; ++backend) {
            MCMF f(n);
            for (int v = 0; v < n; ++v) f.SetBalance(v, tc.b[v]);
            for (auto &e : tc.e) f.AddEdge((int)e[0], (int)e[1], e[2], e[3], e[4]);
            auto r = f.SolveBFlow(backend == 0 ? MCMF::BFlowBackend::COST_SCALING
                                              : MCMF::BFlowBackend::NETWORK_SIMPLEX);
            if (r.feasible != ref_ok or (r.feasible and r.cost != (__int128)ref_val)) {
                cout << "MISMATCH it=" << it << " backend=" << backend << " n=" << n << " m=" << m
                     << " ref_ok=" << ref_ok << " ref=" << MCMF::to_string_i128(ref_val)
                     << " got_ok=" << r.feasible << " got=" << MCMF::to_string_i128(r.cost) << "\n";
                cout << "b:";
                for (auto x : tc.b) cout << " " << x;
                cout << "\ne:";
                for (auto &e : tc.e) cout << "\n" << e[0] << " " << e[1] << " " << e[2] << " " << e[3] << " " << e[4];
                cout << "\n";
                return 1;
            }
            if (r.feasible) {
                string why;
                if (!verify(tc, r, why)) {
                    cout << "BAD CERT it=" << it << " backend=" << backend << " :: " << why << "\n";
                    return 1;
                }
            }
            ++checked;
        }
    }
    cout << "DIFF_OK " << checked << "\n";
    return 0;
}
