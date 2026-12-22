#include "../../Templates/mcmf.hpp"

const char *kind(MCMF::EdgeKind k) {
    switch (k) {
        case MCMF::EdgeKind::ORIGINAL: return "ORIGINAL";
        case MCMF::EdgeKind::LOWER_BOUND_TRANSFORMED: return "LOWER_TRANSFORMED";
        case MCMF::EdgeKind::SUPER_SOURCE: return "SUPER_SOURCE";
        case MCMF::EdgeKind::SUPER_SINK: return "SUPER_SINK";
        case MCMF::EdgeKind::ARTIFICIAL_TS: return "ARTIFICIAL_T_TO_S";
    }
    return "?";
}

int main() {
    MCMF st;
    st.AddEdge(0, 1, 2, 5, 3);
    st.AddEdge(1, 3, 1, 4, -2);
    st.AddEdge(0, 2, 0, 3, 1);
    st.AddEdge(2, 3, 1, 3, 0);
    st.AddEdge(1, 2, 0, 2, 4);

    auto result = st.Solve(0, 3);
    cout << "feasible=" << result.feasible << " flow=" << result.flow << " cost=" << result.cost << "\n\n";
    cout << "ORIGINAL GRAPH\n";
    for (auto e : st.GetEdges())
        cout << e.from << " -> " << e.to << " [" << e.lower << ',' << e.upper
             << "] flow=" << e.flow << " unit_cost=" << e.cost
             << " edge_cost=" << e.flow_cost << '\n';

    cout << "\nTRANSFORMED / SOLVER GRAPH\n";
    for (auto e : st.GetTransformedGraph())
        cout << kind(e.kind) << ' ' << e.from << " -> " << e.to
             << " cap=" << e.capacity << " residual=" << e.residual_capacity
             << " flow=" << e.flow << " unit_cost=" << e.cost
             << " edge_cost=" << e.flow_cost << '\n';
}
