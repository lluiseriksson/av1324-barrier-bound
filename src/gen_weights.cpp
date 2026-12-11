#include <iostream>
#include <fstream>
#include <vector>
#include <array>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <numeric>
using namespace std;

struct MinAuto {
    int nS;
    vector<uint8_t> b_wt, r_ok, r_wt;
    vector<array<int, 3>> b_nxt, r_nxt;
};

MinAuto build_min(int k) {
    vector<int> B_words, R_words;
    auto gen = [&](auto&& self, int depth, int val, int last, bool isB) -> void {
        if (depth == k) { if (isB) B_words.push_back(val); else R_words.push_back(val); return; }
        for (int c = 0; c < 3; ++c) {
            if (isB && last == 1 && c == 2) continue;
            if (!isB && last == 2 && c == 1) continue;
            self(self, depth + 1, val * 3 + c, c, isB);
        }
    };
    gen(gen, 0, 0, -1, true); gen(gen, 0, 0, -1, false);
    int nB = B_words.size(), nR = R_words.size();
    int p3 = 1; for (int i = 0; i < k - 1; ++i) p3 *= 3;
    int p3_2 = p3 / 3;
    vector<int> B_idx(p3 * 3, -1), R_idx(p3 * 3, -1);
    for (int i = 0; i < nB; ++i) B_idx[B_words[i]] = i;
    for (int i = 0; i < nR; ++i) R_idx[R_words[i]] = i;
    vector<int> B_u1(nB), B_u2(nB), R_l1(nR), R_l2(nR);
    vector<array<int, 3>> B_shift(nB), R_shift(nR);
    for (int i = 0; i < nB; ++i) {
        int w = B_words[i]; B_u1[i] = w / p3; B_u2[i] = (w / p3_2) % 3;
        int tail = w % p3, last = w % 3, cnt = 0;
        for (int c = 0; c < 3; ++c) { if (last == 1 && c == 2) continue; B_shift[i][cnt++] = B_idx[tail * 3 + c]; }
        while (cnt < 3) { B_shift[i][cnt] = B_shift[i][cnt - 1]; ++cnt; }
    }
    for (int i = 0; i < nR; ++i) {
        int w = R_words[i]; R_l1[i] = w / p3; R_l2[i] = (w / p3_2) % 3;
        int tail = w % p3, last = w % 3, cnt = 0;
        for (int c = 0; c < 3; ++c) { if (last == 2 && c == 1) continue; R_shift[i][cnt++] = R_idx[tail * 3 + c]; }
        while (cnt < 3) { R_shift[i][cnt] = R_shift[i][cnt - 1]; ++cnt; }
    }
    int total_keys = 36 * nB * nR;
    vector<int> key_to_id(total_keys, -1);
    struct St { uint8_t c0, c1, bi, ri; int ui, li; };
    vector<St> states;
    auto get_id = [&](uint8_t c0, uint8_t c1, uint8_t bi, uint8_t ri, int ui, int li) -> int {
        if (B_u1[ui] == 0) bi = 0;
        if (R_l1[li] == 0) ri = 0;
        int key = (((((int)c0 * 3 + c1) * 2 + bi) * 2 + ri) * nB + ui) * nR + li;
        int id = key_to_id[key];
        if (id == -1) { id = (int)states.size(); key_to_id[key] = id; states.push_back({c0, c1, bi, ri, ui, li}); }
        return id;
    };
    for (int ui = 0; ui < nB; ++ui)
        for (int li = 0; li < nR; ++li)
            get_id(0, 0, 0, 0, ui, li);
    for (size_t head = 0; head < states.size(); ++head) {
        auto s = states[head];
        int u1 = B_u1[s.ui], l1 = R_l1[s.li];
        uint8_t nc0 = (u1 == 0) ? (s.c0 > 0 ? s.c0 - 1 : 0) : (u1 == 1 ? max<uint8_t>(s.c0, 1) : 2);
        uint8_t nc1 = (u1 == 0) ? (s.c1 > 0 ? s.c1 - 1 : 0) : s.c1;
        uint8_t nbi = (u1 > 0) ? 1 : 0;
        for (int t = 0; t < 3; ++t) get_id(nc0, nc1, nbi, s.ri, B_shift[s.ui][t], s.li);
        if ((l1 == 0) || (l1 == 1 && s.c0 == 0) || (l1 == 2 && s.c0 == 0 && s.c1 == 0)) {
            uint8_t rc0 = 0, rc1 = (l1 == 0) ? s.c0 : (l1 == 1 ? s.c1 : 0);
            uint8_t nri = (l1 > 0) ? 1 : 0;
            for (int t = 0; t < 3; ++t) get_id(rc0, rc1, s.bi, nri, s.ui, R_shift[s.li][t]);
        }
    }
    MinAuto A; A.nS = states.size();
    A.b_wt.resize(A.nS); A.r_ok.resize(A.nS, 0); A.r_wt.resize(A.nS, 0);
    A.b_nxt.resize(A.nS); A.r_nxt.resize(A.nS);
    for (int id = 0; id < A.nS; ++id) {
        auto s = states[id];
        int u1 = B_u1[s.ui], u2 = B_u2[s.ui], l1 = R_l1[s.li], l2 = R_l2[s.li];
        uint8_t nc0 = (u1 == 0) ? (s.c0 > 0 ? s.c0 - 1 : 0) : (u1 == 1 ? max<uint8_t>(s.c0, 1) : 2);
        uint8_t nc1 = (u1 == 0) ? (s.c1 > 0 ? s.c1 - 1 : 0) : s.c1;
        uint8_t nbi = (u1 > 0) ? 1 : 0;
        if (u1 == 0) A.b_wt[id] = 0;
        else if (s.bi == 1) A.b_wt[id] = 1;
        else A.b_wt[id] = (u1 == 1 && u2 == 0) ? 3 : 2;
        for (int t = 0; t < 3; ++t) {
            int nui = B_shift[s.ui][t];
            uint8_t bi2 = (B_u1[nui] == 0) ? 0 : nbi;
            uint8_t ri2 = (R_l1[s.li] == 0) ? 0 : s.ri;
            int key = (((((int)nc0 * 3 + nc1) * 2 + bi2) * 2 + ri2) * nB + nui) * nR + s.li;
            A.b_nxt[id][t] = key_to_id[key];
        }
        if ((l1 == 0) || (l1 == 1 && s.c0 == 0) || (l1 == 2 && s.c0 == 0 && s.c1 == 0)) {
            A.r_ok[id] = 1;
            uint8_t rc0 = 0, rc1 = (l1 == 0) ? s.c0 : (l1 == 1 ? s.c1 : 0);
            uint8_t nri = (l1 > 0) ? 1 : 0;
            if (l1 == 0) A.r_wt[id] = 0;
            else if (s.ri == 1) A.r_wt[id] = 1;
            else A.r_wt[id] = (l1 == 1 && l2 == 0) ? 3 : 2;
            for (int t = 0; t < 3; ++t) {
                int nli = R_shift[s.li][t];
                uint8_t bi2 = (B_u1[s.ui] == 0) ? 0 : s.bi;
                uint8_t ri2 = (R_l1[nli] == 0) ? 0 : nri;
                int key = (((((int)rc0 * 3 + rc1) * 2 + bi2) * 2 + ri2) * nB + s.ui) * nR + nli;
                A.r_nxt[id][t] = key_to_id[key];
            }
        }
    }
    return A;
}

bool certify_int(int k, int64_t xp, int64_t xq, int64_t sp, int64_t sq, int64_t scale, const string& outpath) {
    auto A = build_min(k);
    // Exact common denominator L for {1, xq/xp, xq^2/xp^2, (xq*sq)/(xp*sp), lam=(xp+xq)/xp}
    int64_t L = lcm(xp * xp, xp * sp);
    int64_t w[4] = {
        L,
        (L / xp) * xq,
        (L / (xp * xp)) * (xq * xq),
        (L / (xp * sp)) * (xq * sq)
    };
    int64_t lam_int = (L / xp) * (xp + xq);
    cout << "k=" << k << " nS=" << A.nS << " L=" << L << " w={" << w[0] << "," << w[1] << "," << w[2] << "," << w[3] << "} lam_int=" << lam_int << "\n";

    // Power iteration in double
    double lut[4] = {(double)w[0], (double)w[1], (double)w[2], (double)w[3]};
    vector<double> k1(A.nS, 1.0), k2(A.nS, 1.0);
    for (int it = 0; it < 1500; ++it) {
        double sum = 0, hi = 0, lo = 1e30;
        for (int i = 0; i < A.nS; ++i) {
            double val = lut[A.b_wt[i]] * max({k1[A.b_nxt[i][0]], k1[A.b_nxt[i][1]], k1[A.b_nxt[i][2]]});
            if (A.r_ok[i]) val += lut[A.r_wt[i]] * max({k1[A.r_nxt[i][0]], k1[A.r_nxt[i][1]], k1[A.r_nxt[i][2]]});
            k2[i] = val;
            double r = val / k1[i]; if (r > hi) hi = r; if (r < lo) lo = r;
            sum += val;
        }
        double inv = A.nS / sum;
        for (int i = 0; i < A.nS; ++i) k1[i] = k2[i] * inv;
        if (hi - lo < 1e-13 * lam_int) break;
    }

    // Scale to positive integers (min >= 100) and run exact __int128 monotone polish!
    double mn = *min_element(k1.begin(), k1.end());
    vector<int64_t> K(A.nS);
    for (int i = 0; i < A.nS; ++i) K[i] = max<int64_t>(1, (int64_t)llround((k1[i] / mn) * scale));

    int bad = 0;
    for (int round = 0; round < 500; ++round) {
        bad = 0;
        for (int i = 0; i < A.nS; ++i) {
            int64_t mb = max({K[A.b_nxt[i][0]], K[A.b_nxt[i][1]], K[A.b_nxt[i][2]]});
            __int128 lhs = (__int128)w[A.b_wt[i]] * mb;
            if (A.r_ok[i]) {
                int64_t mr = max({K[A.r_nxt[i][0]], K[A.r_nxt[i][1]], K[A.r_nxt[i][2]]});
                lhs += (__int128)w[A.r_wt[i]] * mr;
            }
            __int128 rhs = (__int128)lam_int * K[i];
            if (lhs > rhs) {
                ++bad;
                int64_t need = (int64_t)((lhs + lam_int - 1) / lam_int);
                K[i] = need;
            }
        }
        if (bad == 0) {
            int64_t kmin = *min_element(K.begin(), K.end());
            int64_t kmax = *max_element(K.begin(), K.end());
            int tight = 0;
            for (int i = 0; i < A.nS; ++i) {
                int64_t mb = max({K[A.b_nxt[i][0]], K[A.b_nxt[i][1]], K[A.b_nxt[i][2]]});
                __int128 lhs = (__int128)w[A.b_wt[i]] * mb;
                if (A.r_ok[i]) {
                    int64_t mr = max({K[A.r_nxt[i][0]], K[A.r_nxt[i][1]], K[A.r_nxt[i][2]]});
                    lhs += (__int128)w[A.r_wt[i]] * mr;
                }
                if (lhs == (__int128)lam_int * K[i]) ++tight;
            }
            cout << "  CERTIFIED EXACT-Z in " << round << " polish rounds! Kmin=" << kmin
                 << " Kmax=" << kmax << " tight=" << tight << "/" << A.nS << "\n";
            ofstream fout(outpath);
            for (int i = 0; i < A.nS; ++i) fout << K[i] << "\n";
            return true;
        }
    }
    cout << "  FAILED to polish (remaining bad=" << bad << ")\n";
    return false;
}

int main() {
    certify_int(3, 3, 4, 21, 25, 10000, "/srv/work/pc-main/av1324-barrier-bound/data/weights_k3_34_2125.txt");
    certify_int(4, 149, 200, 837, 1000, 100000, "/srv/work/pc-main/av1324-barrier-bound/data/weights_k4_149200_8371000.txt");
    return 0;
}
