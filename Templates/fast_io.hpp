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
static inline void read(ll &result) {
    bool minus = false;
    char ch;
    result = 0;
    ch = gc();
    while (ch != '-' and (ch < '0' or ch > '9')) {
        if (ch == -1) return;
        ch = gc();
    }
    if (ch == '-') {
        minus = true;
        ch = gc();
    }
    while (ch >= '0' and ch <= '9') {
        result = (result << 3) + (result << 1) + (ch - '0');
        ch = gc();
    }
    if (minus) result = -result;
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
static inline void outInt(ll x, char end) {
    if (outpos + 30 >= OUTSZ) flushOut();
    if (x == 0) {
        outbuf[outpos++] = '0';
        if (end) outbuf[outpos++] = end;
        return;
    }
    char s[32];
    int n = 0;
    while (x > 0) {
        s[n++] = char('0' + x % 10);
        x /= 10;
    }
    while (n--) outbuf[outpos++] = s[n];
    if (end) outbuf[outpos++] = end;
}
static inline void outString(const char *s) {
    while (*s) {
        if (outpos + 1 >= OUTSZ) flushOut();
        outbuf[outpos++] = *s++;
    }
}
static inline void outLL(ll x, char end) {
    if (outpos + 30 >= OUTSZ) flushOut();
    if (x < 0) {
        outbuf[outpos++] = '-';
        ll v = -(ll)x;
        char s[32];
        int n = 0;
        do {
            s[n++] = char('0' + v % 10);
            v /= 10;
        } while (v);
        while (n--) outbuf[outpos++] = s[n];
    } else {
        outInt(x, 0);
    }

    if (end) outbuf[outpos++] = end;
}
