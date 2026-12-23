#include "../../Templates/matrix_all.hpp"

template <class F>
void measure(string name, F fn) {
    auto start = chrono::steady_clock::now();
    bool ok = fn();
    chrono::duration<double, milli> dt = chrono::steady_clock::now() - start;
    if (!ok) throw runtime_error(name);
    cout << "  " << left << setw(18) << name << right << fixed << setprecision(2) << dt.count() << " ms" << endl;
}

int main(int argc, char **argv) {
    int n = argc > 1 ? stoi(argv[1]) : 500;
    int m = argc > 2 ? stoi(argv[2]) : 4096;
    if (n < 1 or m < 1) return 1;
    mt19937 rng(42);
    const int mod = 998244353;
    Matrix a(n, n);
    // L y U triangulares con diagonal unitaria, det(LU) = 1 en todo módulo.
    Matrix l(n, n), u(n, n);
    for (int i = 0; i < n; i++) {
        l[i][i] = u[i][i] = 1;
        for (int j = 0; j < i; j++) l[i][j] = rng() % 100, u[j][i] = rng() % 100;
    }
    a = mat::mul(l, u, mod);
    cout << n << " x " << n << "   mod " << mod << endl;
    measure("det", [&] { return mat::det(a, mod) == 1; });
    measure("rank", [&] { return mat::rank(a, mod) == n; });
    optional<Matrix> inv;
    measure("inverse", [&] { return (inv = mat::inverse(a, mod)).has_value(); });
    if (mat::mul(a, *inv, mod).a != mat::identity(n).a) return 2;
    const int composite = 1000000000;
    cout << n << " x " << n << "   mod " << composite << endl;
    a = mat::mul(l, u, composite);
    measure("det_any", [&] { return mat::det_any(a, composite) == 1; });
    measure("inverse_any", [&] { return (inv = mat::inverse_any(a, composite)).has_value(); });
    if (mat::mul(a, *inv, composite).a != mat::identity(n).a) return 3;

    cout << m << " x " << m << "   mod 2" << endl;
    vector<string> x(m, string(m, '0')), y = x;
    for (int i = 0; i < m; i++) {
        x[i][i] = y[i][i] = '1';
        for (int j = 0; j < i; j++) x[i][j] += rng() & 1, y[j][i] += rng() & 1;
    }
    auto bits = mat::mul_mod2(x, y);
    measure("det_mod2", [&] { return mat::det_mod2(bits) == 1; });
    measure("rank_mod2", [&] { return mat::rank_mod2(bits) == m; });
    optional<vector<string>> bin;
    measure("inverse_mod2", [&] { return (bin = mat::inverse_mod2(bits)).has_value(); });
    auto id = mat::mul_mod2(bits, *bin);
    for (int i = 0; i < m; i++)
        for (int j = 0; j < m; j++)
            if (id[i][j] != '0' + (i == j)) return 4;
    cout << "OK" << endl;
}
