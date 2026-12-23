#pragma once
static inline int gc() {
    static char buf[1 << 16];
    static int len = 0, pos = 0;
    if (pos == len) {
        len = (int)fread(buf, 1, sizeof(buf), stdin);
        pos = 0;
        if (len <= 0) return -1;
    }
    return buf[pos++];
}
template <class T>
static inline void read(T &result) {
    int ch = gc();
    result = 0;
    while (ch != '-' and (ch < '0' or ch > '9')) {
        if (ch == -1) return;
        ch = gc();
    }
    bool minus = ch == '-';
    if (minus) ch = gc();
    while (ch >= '0' and ch <= '9') {
        int digit = ch - '0';
        result = result * 10 + (minus ? -digit : digit);
        ch = gc();
    }
}
static inline char readChar() {
    char ch = gc();
    while (ch <= ' ') ch = gc();
    return ch;
}

const int OUTSZ = 1 << 20;
static char outbuf[OUTSZ];
static int outpos = 0;
static inline void flushOut() {
    if (outpos) {
        fwrite(outbuf, 1, outpos, stdout);
        outpos = 0;
    }
}
struct FastOutput {
    ~FastOutput() { flushOut(); }
};
static FastOutput fast_output;

static inline void out(__int128 x, char end = '\n') {
    if (outpos + 41 >= OUTSZ) flushOut();
    unsigned __int128 v = x;
    if (x < 0) {
        outbuf[outpos++] = '-';
        v = -v;
    }
    char s[40];
    int n = 0;
    do {
        s[n++] = char('0' + v % 10);
        v /= 10;
    } while (v);
    while (n--) outbuf[outpos++] = s[n];
    if (end) outbuf[outpos++] = end;
}
static inline void outString(const char *s) {
    while (*s) {
        if (outpos + 1 >= OUTSZ) flushOut();
        outbuf[outpos++] = *s++;
    }
}
