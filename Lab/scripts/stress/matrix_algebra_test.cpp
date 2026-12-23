#include "../../../Templates/matrix_all.hpp"
#define sz(x) int((x).size())

// Expansión por permutaciones para contrastar determinantes pequeños.
long long brute_det(const Matrix &a, long long mod) {
    vector<int> perm(a.n);
    iota(perm.begin(), perm.end(), 0);
    __int128 ans = 0;
    do {
        __int128 term = 1;
        for (int i = 0; i < a.n; i++) {
            term = term * a[i][perm[i]] % mod;
            for (int j = 0; j < i; j++)
                if (perm[j] > perm[i]) term = -term;
        }
        ans = (ans + term) % mod;
    } while (next_permutation(perm.begin(), perm.end()));
    return (ans + mod) % mod;
}

// El coeficiente de x^(n-k) es (-1)^k por la suma de los menores principales de orden k.
vector<long long> brute_charpoly(const Matrix &a, long long mod) {
    vector<long long> f(a.n + 1);
    for (int mask = 0; mask < (1 << a.n); mask++) {
        vector<int> ids;
        for (int i = 0; i < a.n; i++)
            if (mask >> i & 1) ids.push_back(i);
        int k = sz(ids);
        Matrix sub(k, k);
        for (int i = 0; i < k; i++)
            for (int j = 0; j < k; j++) sub[i][j] = a[ids[i]][ids[j]];
        auto d = brute_det(sub, mod);
        f[a.n - k] = (f[a.n - k] + (k & 1 ? mod - d : d)) % mod;
    }
    return f;
}

int main() {
    mt19937_64 rng(42);
    Matrix tricky(2, 2);
    tricky.a = {2, 3, 3, 2};
    assert(mat::inverse_any(tricky, 6)->a == tricky.a);
    int cases = 0;
    for (auto mod : {1LL, 2LL, 6LL, 12LL, 17LL, 998244353LL, 1000000000LL, LLONG_MAX}) {
        for (int test = 0; test < 60; test++) {
            int n = test % 6;
            Matrix a(n, n);
            for (auto &x : a.a) x = (long long)rng();
            if (n and test % 4 == 0) fill_n(a[0], n, 0);
            auto d = brute_det(a, mod);
            assert(mat::det_any(a, mod) == d);
            auto inv = mat::inverse_any(a, mod);
            assert(bool(inv) == (gcd(d, mod) == 1));
            auto id = mat::identity(n);
            mat::normalize(id, mod);
            if (inv) assert(mat::mul(a, *inv, mod).a == id.a);
            if (mod == 17 or mod == 998244353 or mod == 2) {
                assert(mat::charpoly(a, mod) == brute_charpoly(a, mod));
                assert(mat::det(a, mod) == d);
                vector<mat::SparseEntry> entries;
                for (int i = 0; i < n; i++)
                    for (int j = 0; j < n; j++)
                        if (a[i][j]) entries.push_back({i, j, a[i][j]});
                if (n) {
                    entries.push_back({0, 0, -7});
                    entries.push_back({0, 0, 7});
                }
                assert(mat::det_sparse(n, entries, mod) == d);
                auto b = mat::inverse(a, mod);
                assert(bool(b) == bool(inv));
                if (b) assert(b->a == inv->a);
            }
            int e = test % 8;
            auto power = id;
            for (int i = 0; i < e; i++) power = mat::mul(power, a, mod);
            assert(mat::power(a, e, mod).a == power.a);
            cases++;
        }
    }
    for (int test = 0; test < 100; test++) {
        int n = rng() % 12, m = rng() % 15;
        Matrix a(n, m);
        for (auto &x : a.a) x = rng() % 17;
        assert(mat::transpose(mat::transpose(a)).a == a.a);
        vector<int> b(n);
        for (int i = 0; i < n; i++)
            for (int j = 0; j < m; j++) b[i] = (b[i] + a[i][j] * j) % 17;
        auto sol = mat::solve(a, b, 17);
        assert(sol.ok and sol.basis == mat::kernel(a, 17));
        int dim = int(sol.basis.size());
        assert(dim + mat::rank(a, 17) == m);
        Matrix basis(dim, m);
        for (int i = 0; i < dim; i++) copy_n(sol.basis[i].begin(), m, basis[i]);
        assert(mat::rank(basis, 17) == dim);
        for (int r = -1; r < dim; r++) {
            const auto &v = r < 0 ? sol.x : sol.basis[r];
            for (int i = 0; i < n; i++) {
                int sum = 0;
                for (int j = 0; j < m; j++) sum += a[i][j] * v[j];
                assert(sum % 17 == (r < 0 ? b[i] : 0));
            }
        }
        cases++;
    }
    assert(!mat::solve(Matrix(1, 2), vector<int>{1}, 17).ok);
    assert(mat::kernel_mod2({"110", "011"}) == vector<string>{"111"});
    assert(!mat::solve_mod2({"1", "1"}, "01").ok);
    assert(mat::solve_mod2({}, "").ok);
    for (int n : {1, 2, 7, 63, 64, 65, 129}) {
        for (int m : {0, 1, 63, 64, 65, 128, n}) {
            Matrix a(n, m);
            vector<string> bits(n, string(m, '0'));
            for (int i = 0; i < n; i++)
                for (int j = 0; j < m; j++) bits[i][j] += (a[i][j] = rng() & 1);
            assert(mat::rank_mod2(bits) == mat::rank(a, 2));
            string rhs(n, '0');
            vector<int> b(n);
            for (int i = 0; i < n; i++) rhs[i] += (b[i] = rng() & 1);
            auto sol = mat::solve_mod2(bits, rhs);
            auto ref = mat::solve(a, b, 2);
            auto basis = mat::kernel_mod2(bits);
            auto kernel = mat::kernel(a, 2);
            auto binary = [](const auto &v) {
                string s;
                for (auto x : v) s += char('0' + x);
                return s;
            };
            assert(sol.ok == ref.ok);
            assert(sz(basis) == sz(kernel));
            for (int i = 0; i < sz(basis); i++) assert(basis[i] == binary(kernel[i]));
            if (sol.ok) assert(sol.x == binary(ref.x) and sol.basis == basis);
            if (n == m) {
                assert(mat::det_mod2(bits) == mat::det(a, 2));
                auto inv = mat::inverse_mod2(bits);
                assert(bool(inv) == bool(mat::det(a, 2)));
                if (inv) {
                    auto c = mat::mul_mod2(bits, *inv);
                    for (int i = 0; i < n; i++)
                        for (int j = 0; j < n; j++) assert(c[i][j] == '0' + (i == j));
                }
            }
            cases++;
        }
    }
    cout << cases << " casos OK" << endl;
}
