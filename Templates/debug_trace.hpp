#pragma once
#define trace(...) fff(#__VA_ARGS__, __VA_ARGS__)
template <typename t>
void fff(const char *x, t &&val1) {
    cerr << x << " : " << val1 << "\n";
}
template <typename t1, typename... t2>
void fff(const char *x, t1 &&val1, t2 &&... val2) {
    const char *xd = strchr(x + 1, ',');
    cerr.write(x, xd - x) << " : " << val1 << " | ";
    fff(xd + 1, val2...);
}
