// API-level regression for the three MCMF modes.
#include <bits/stdc++.h>
#include "../../../Templates/mcmf.hpp"
using namespace std;

static int fails = 0;
#define CHECK(cond) do { if (!(cond)) { cout << "FAIL line " << __LINE__ << ": " #cond "\n"; ++fails; } } while (0)

int main() {
    // 1) Classic max-flow still works and defaults to balance 0 everywhere.
    {
        MCMF st(4);
        st.AddEdge(0, 1, 3, 1);
        st.AddEdge(0, 2, 2, 1);
        st.AddEdge(1, 2, 1, 1);
        st.AddEdge(1, 3, 2, 1);
        st.AddEdge(2, 3, 3, 1);
        auto [flow, cost] = st.GetMaxFlow(0, 3);
        CHECK(flow == 5);
        CHECK(cost == 11);
        CHECK(st.GetBackend() != MCMF::Backend::BFLOW_COST_SCALING);
    }

    // 2) Negative lower is rejected by the classic flow path, not by AddEdge.
    {
        MCMF st(2);
        st.AddEdge(0, 1, -2, 3, 5);
        bool threw = false;
        try {
            st.GetMaxFlow(0, 1);
        } catch (const invalid_argument &) {
            threw = true;
        }
        CHECK(threw);
    }

    // 3) b-flow: balances, negative lower, duals and GetEdges fields.
    {
        MCMF st(3);
        st.SetBalance(0, 1);
        st.SetBalance(1, -1);
        st.SetBalance(2, 0); // default, explicit for clarity
        st.AddEdge(0, 1, -2, 3, 1);
        st.AddEdge(0, 2, -5, 5, -2);
        st.AddEdge(2, 1, -5, 5, -2);
        auto r = st.SolveBFlow();
        CHECK(r.feasible);
        CHECK(r.flow[0] + r.flow[1] == 1);  // out(0) - in(0) = 1
        CHECK(r.flow[0] + r.flow[2] == 1);  // out(1) - in(1) = -1
        CHECK(st.GetPotentials().size() == 3);
        CHECK(st.GetBFlowCost() == r.cost);
        auto dbg = st.GetEdges();
        CHECK(dbg.size() == 3);
        for (int i = 0; i < 3; ++i) {
            CHECK(dbg[i].flow == r.flow[i]);
            CHECK(dbg[i].reduced_cost == dbg[i].cost + dbg[i].potential_from - dbg[i].potential_to);
        }
        bool threw = false;
        try {
            st.GetMaxFlow(0, 1);
        } catch (const logic_error &) {
            threw = true;
        }
        CHECK(threw);
    }

    // 4) Infeasible b-flow.
    {
        MCMF st(2);
        st.SetBalance(0, 1);
        st.SetBalance(1, 0);
        auto r = st.SolveBFlow();
        CHECK(!r.feasible);
    }

    // 5) Matching still independent.
    {
        MCMF match(3);
        match.AddEdge(0, 1, 10);
        match.AddEdge(1, 2, 10);
        auto [w, pairs] = match.GetMaxWeightMatching();
        CHECK(w == 10);
        CHECK(pairs.size() == 1);
    }

    if (fails == 0) cout << "MCMF_API_OK\n";
    return fails != 0;
}
