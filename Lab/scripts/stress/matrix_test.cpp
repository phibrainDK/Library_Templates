#include "../../../Templates/matrix.hpp"
using namespace mat;

int main() {
    mt19937_64 rng(42);
    int cases = 0;
    for (auto mod : {1LL, 2LL, 6LL, 65536LL, 998244353LL, 1000000007LL, 2147483647LL, 2147483648LL, LLONG_MAX}) {
        for (int test = 0; test < 14; test++) {
            int n = rng() % 19 + 1, m = rng() % 70 + 1, k = rng() % 75 + 1;
            if (!test) n = 5, m = 513, k = 67;
            if (test == 1) n = 1, m = 0, k = 3;
            Matrix a(n, m), b(m, k), ref(n, k);
            for (auto &x : a.a) x = test ? i64(rng()) : mod - 1;
            for (auto &x : b.a) x = test ? i64(rng()) : mod - 1;
            if (test == 2) a[0][0] = LLONG_MIN;
            for (int i = 0; i < n; i++)
                for (int j = 0; j < k; j++) {
                    __int128 sum = 0;
                    for (int t = 0; t < m; t++) sum = (sum + (__int128)a[i][t] * b[t][j]) % mod;
                    ref[i][j] = (sum + mod) % mod;
                }
            if (mod == 2 and m) {
                vector<string> x(n, string(m, '0')), y(m, string(k, '0'));
                for (int i = 0; i < n; i++)
                    for (int j = 0; j < m; j++) x[i][j] += a[i][j] & 1;
                for (int i = 0; i < m; i++)
                    for (int j = 0; j < k; j++) y[i][j] += b[i][j] & 1;
                auto z = mul_mod2(x, y);
                for (int i = 0; i < n; i++)
                    for (int j = 0; j < k; j++) assert(z[i][j] == '0' + ref[i][j]);
                cases++;
            }
            for (int d = -1; d <= 3; d++) {
                auto c = mul(a, b, mod, d);
                assert(c.n == n and c.m == k and c.a == ref.a);
                cases++;
            }
        }
    }
    cout << cases << " productos OK" << endl;
}
