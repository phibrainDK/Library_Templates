#include "../../../Templates/ntt_poly.hpp"

template <class T>
void check_batch(int count, int limit, int mode) {
    mt19937_64 rng(42 + count + mode);
    vector<pair<long long, int>> queries;
    vector<T> expected, inv(limit + 1);
    for (int i = 1; i <= limit; ++i) inv[i] = T(i).inv();
    for (int j = 0; j < count; ++j) {
        long long n = rng() % 1000000000000000001LL;
        int m = rng() % (limit + 1);
        if (mode == 1) m = limit;
        if (mode == 2) n = 1000000000000000000LL;
        if (mode == 3) n = 2LL * T::modulus + j % 13 + limit;
        if (mode == 4) m = j % 3 ? limit : 1;
        if (j % 29 == 0) n = 0;
        if (j % 31 == 0) m = -1;
        queries.emplace_back(n, m);
        T term = 1, sum = m >= 0;
        for (int i = 1; i <= m; ++i) {
            term *= T(n - i + 1) * inv[i];
            sum += term;
        }
        expected.push_back(sum);
    }
    assert(Poly<T>::binomial_prefix(queries) == expected);
}

int main() {
    check_batch<Mint>(0, 0, 0);
    check_batch<Mint>(8, 1000, 0);
    for (int mode = 0; mode < 5; ++mode) check_batch<Mint>(1100, 800, mode);
    for (auto p : {2, 67, 257, 998244353, 1000000007, 1000003, 998244353}) {
        DMint::set_mod(p);
        for (int mode = 0; mode < 5; ++mode) check_batch<DMint>(701, min(p - 1, 900), mode);
    }
    DMint::set_mod(7);
    try {
        dpoly::binomial_prefix({{10, 7}});
        assert(false);
    } catch (const domain_error &) {}
    DMint::set_mod(9);
    try {
        dpoly::binomial_prefix({{10, 3}});
        assert(false);
    } catch (const domain_error &) {}
    cout << "OK\n";
}
