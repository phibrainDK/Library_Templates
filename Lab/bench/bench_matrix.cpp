#include "../../Templates/matrix.hpp"
using namespace mat;

int main(int argc, char **argv) {
    int n = argc > 1 ? stoi(argv[1]) : 512;
    int m = argc > 2 ? stoi(argv[2]) : n, k = argc > 3 ? stoi(argv[3]) : n;
    i64 mod = argc > 4 ? stoll(argv[4]) : 998244353;
    int repeat = argc > 5 ? stoi(argv[5]) : 3;
    if (min({n, m, k, repeat}) <= 0 or mod <= 0) return 1;
    mt19937_64 rng(42);
    Matrix a(n, m), b(m, k);
    for (auto &x : a.a) x = rng() % mod;
    for (auto &x : b.a) x = rng() % mod;
    cout << n << " x " << m << " x " << k << "   mod " << mod << "   mediana de " << repeat << endl;
    auto ref = mul(a, b, mod, 0);
    if (mul(a, b, mod).a != ref.a) return 2;
    for (int d = 0; d <= 4 and (d == 0 or (min({n, m, k}) >> d) >= 64); d++) {
        vector<double> times;
        for (int t = 0; t < repeat; t++) {
            auto start = chrono::steady_clock::now();
            auto c = mul(a, b, mod, d);
            chrono::duration<double, milli> dt = chrono::steady_clock::now() - start;
            if (c.a != ref.a) return 2;
            times.push_back(dt.count());
        }
        sort(times.begin(), times.end());
        cout << "  Nivel " << d << "   " << fixed << setprecision(2) << times[repeat / 2] << " ms" << endl;
    }
}
