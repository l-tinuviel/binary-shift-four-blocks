/*
 * certify_dk3_cholesky.c
 *
 * Standalone zero-dependency 128-bit exact-integer spectral certification
 * (C99 with GCC/Clang `__int128` extension on 64-bit targets + libm)
 * for the modulo-3 filtered rough-number graph G_{D_k^(3)}[R_5] at
 * X = 2^16, 2^18, 2^20, 2^22, 2^24 (Paper F v1.2.0).
 *
 * Certification logic (ZERO floating-point trust in verification):
 *   - PASS scales (2^16, 2^20, 2^22):
 *       Floating-point banded Cholesky proposes an integer lower-triangular
 *       factor B = round(s * L) (s = 65536) for q*A + p_0*Delta on each of
 *       the two connected residue components n === 1, 2 (mod 3).
 *       We then verify in exact 128-bit integer arithmetic (__int128) that
 *         R = s^2 * (q*A + p*Delta) - B * B^T
 *       is strictly diagonally dominant (R_{ii} > sum_{j != i} |R_{ij}| for
 *       every vertex i). By Gershgorin's theorem R > 0 and B*B^T >= 0, so
 *       q*A + p*Delta > 0 rigorously, proving
 *         lambda_min(Delta^{-1/2} A Delta^{-1/2}) > -p/q
 *       and hence Hoffman UB < p/(p + q) < P_deg.
 *   - FAIL scales (2^18, 2^24):
 *       An explicit integer test vector F (whole-graph periodic cosine at 2^18;
 *       first-65536-integer localized mod-3=1 vector using TRUE full-graph
 *       degrees at 2^24) is evaluated in exact 128-bit integer arithmetic to
 *       certify (-F^T A F) * (2E - P_deg_num) > P_deg_num * (F^T Delta F),
 *       proving Hoffman UB >= H(F^T A F / F^T Delta F) > P_deg rigorously.
 *
 * Compile & run:
 *   gcc -O3 -Wall -Wextra -std=gnu99 certify_dk3_cholesky.c -lm -o certify_dk3_cholesky
 *   ./certify_dk3_cholesky
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void die(const char *msg) {
    fprintf(stderr, "CERTIFICATION FAILURE: %s\n", msg);
    exit(1);
}

static uint32_t *spf = NULL;
static uint8_t *omega_arr = NULL;

static void build_sieve(uint32_t limit) {
    spf = (uint32_t *)calloc((size_t)limit + 1, sizeof(uint32_t));
    omega_arr = (uint8_t *)calloc((size_t)limit + 1, sizeof(uint8_t));
    if (!spf || !omega_arr) die("Out of memory in build_sieve");
    for (uint32_t i = 2; (uint64_t)i * i <= limit; ++i) {
        if (spf[i] == 0) {
            for (uint32_t j = i * i; j <= limit; j += i) {
                if (spf[j] == 0) spf[j] = i;
            }
        }
    }
    omega_arr[1] = 0;
    for (uint32_t i = 2; i <= limit; ++i) {
        omega_arr[i] = (spf[i] == 0) ? 1 : (uint8_t)(1 + omega_arr[i / spf[i]]);
    }
}

static int make_D3(int L, int k, uint32_t *out) {
    int cnt = 0;
    for (int e = 1; e <= k; ++e) {
        for (int f = k + 1; f <= L; ++f) {
            if ((f - e) % 2 != 0) continue;
            uint32_t d = (1u << f) - (1u << e);
            int dup = 0;
            for (int i = 0; i < cnt; ++i) {
                if (out[i] == d) { dup = 1; break; }
            }
            if (!dup) out[cnt++] = d;
        }
    }
    for (int i = 0; i < cnt; ++i) {
        for (int j = i + 1; j < cnt; ++j) {
            if (out[j] < out[i]) {
                uint32_t tmp = out[i];
                out[i] = out[j];
                out[j] = tmp;
            }
        }
    }
    return cnt;
}

static int certify_block_cholesky(
    int Vc, const uint32_t *deg_c,
    const uint64_t *head_c, const uint32_t *nbr_c,
    int p_num, int q_den, double p0_float, int64_t s_scale,
    __int128 *out_min_margin, int *out_bw
) {
    int bw = 0;
    for (int i = 0; i < Vc; ++i) {
        for (uint64_t e = head_c[i]; e < head_c[i + 1]; ++e) {
            int j = (int)nbr_c[e];
            int diff = (j > i) ? (j - i) : (i - j);
            if (diff > bw) bw = diff;
        }
    }
    *out_bw = bw;
    if (bw >= 4096) die("Bandwidth exceeds 128-bit overflow safety guard (4096)");
    int stride = bw + 1;

    double *Lf = (double *)calloc((size_t)Vc * stride, sizeof(double));
    int64_t *Bi = (int64_t *)calloc((size_t)Vc * stride, sizeof(int64_t));
    uint8_t *Ab = (uint8_t *)calloc((size_t)Vc * stride, sizeof(uint8_t));
    if (!Lf || !Bi || !Ab) die("Out of memory in certify_block_cholesky");

    for (int i = 0; i < Vc; ++i) {
        for (uint64_t e = head_c[i]; e < head_c[i + 1]; ++e) {
            int j = (int)nbr_c[e];
            if (j < i) Ab[(size_t)i * stride + (i - j)] = 1;
        }
    }

    for (int i = 0; i < Vc; ++i) {
        int j0 = (i > bw) ? (i - bw) : 0;
        for (int j = j0; j < i; ++j) {
            double s = Ab[(size_t)i * stride + (i - j)] ? (double)q_den : 0.0;
            for (int k = j0; k < j; ++k) {
                s -= Lf[(size_t)i * stride + (i - k)] * Lf[(size_t)j * stride + (j - k)];
            }
            Lf[(size_t)i * stride + (i - j)] = s / Lf[(size_t)j * stride + 0];
        }
        double d = p0_float * (double)deg_c[i];
        for (int k = j0; k < i; ++k) {
            double v = Lf[(size_t)i * stride + (i - k)];
            d -= v * v;
        }
        if (!(d > 0.0) || !isfinite(d)) {
            free(Lf); free(Bi); free(Ab);
            return 0;
        }
        Lf[(size_t)i * stride + 0] = sqrt(d);
    }

    /* Strict finite + magnitude guard at the float-to-integer boundary:
       |s_scale * Lf[idx]| <= 2^24 guarantees every __int128 dot product
       (|sum| <= (bw+1)*2^48 < 2^60) and row sum stays far inside signed 128-bit range. */
    for (size_t idx = 0; idx < (size_t)Vc * stride; ++idx) {
        double scaled = Lf[idx] * (double)s_scale;
        if (!isfinite(scaled) || fabs(scaled) > 16777216.0) {
            free(Lf); free(Bi); free(Ab);
            die("Cholesky factor entry failed finite/2^24 overflow guard");
        }
        Bi[idx] = (int64_t)llround(scaled);
    }
    free(Lf);

    __int128 s2 = (__int128)s_scale * (__int128)s_scale;
    __int128 *row_offsum = (__int128 *)calloc((size_t)Vc, sizeof(__int128));
    __int128 *diag_val = (__int128 *)calloc((size_t)Vc, sizeof(__int128));
    if (!row_offsum || !diag_val) die("Out of memory in diagonal dominance check");

    for (int i = 0; i < Vc; ++i) {
        int j0 = (i > bw) ? (i - bw) : 0;
        __int128 bb_ii = 0;
        for (int k = j0; k <= i; ++k) {
            __int128 v = Bi[(size_t)i * stride + (i - k)];
            bb_ii += v * v;
        }
        diag_val[i] = s2 * (__int128)p_num * (__int128)deg_c[i] - bb_ii;

        for (int j = j0; j < i; ++j) {
            __int128 bb_ij = 0;
            for (int k = j0; k <= j; ++k) {
                bb_ij += (__int128)Bi[(size_t)i * stride + (i - k)] *
                         (__int128)Bi[(size_t)j * stride + (j - k)];
            }
            __int128 m_ij = Ab[(size_t)i * stride + (i - j)] ? (s2 * (__int128)q_den) : 0;
            __int128 r_ij = m_ij - bb_ij;
            __int128 abs_r = (r_ij >= 0) ? r_ij : -r_ij;
            row_offsum[i] += abs_r;
            row_offsum[j] += abs_r;
        }
    }

    int ok = 1;
    __int128 min_margin = ((__int128)1 << 120);
    for (int i = 0; i < Vc; ++i) {
        __int128 margin = diag_val[i] - row_offsum[i];
        if (margin < min_margin) min_margin = margin;
        if (margin <= 0) ok = 0;
    }
    *out_min_margin = min_margin;

    free(Bi); free(Ab); free(row_offsum); free(diag_val);
    return ok;
}

static void print_i128(__int128 x) {
    if (x < 0) { putchar('-'); x = -x; }
    char buf[64];
    int len = 0;
    if (x == 0) { putchar('0'); return; }
    while (x > 0) { buf[len++] = (char)('0' + (int)(x % 10)); x /= 10; }
    for (int i = len - 1; i >= 0; --i) putchar(buf[i]);
}

typedef struct {
    int exp_X;
    int exp_nD;
    uint32_t exp_V;
    uint32_t exp_P;
    uint64_t exp_E;
    uint64_t exp_Epp;
    uint64_t exp_Pdeg;
    int64_t exp_CE;
    int mode; /* 1 = Cholesky PASS, -1 = Witness FAIL */
    int p_num;
    int q_den;
    double p0_float;
} ScaleSpec;

static void verify_scale(const ScaleSpec *spec) {
    uint32_t X = 1u << spec->exp_X;
    int L = spec->exp_X / 2;
    int k = L / 2;
    uint32_t D3[128];
    int nD = make_D3(L, k, D3);
    if (nD != spec->exp_nD) die("|D_k^(3)| mismatch");

    int32_t *pos = (int32_t *)malloc((size_t)X * sizeof(int32_t));
    uint32_t *verts = (uint32_t *)malloc((size_t)X * sizeof(uint32_t));
    uint8_t *om_v = (uint8_t *)malloc((size_t)X * sizeof(uint8_t));
    if (!pos || !verts || !om_v) die("OOM in verify_scale");

    uint32_t V = 0, n_primes = 0;
    for (uint32_t off = 0; off < X; ++off) {
        uint32_t n = X + off;
        uint32_t sp = spf[n];
        int ok = 0;
        if (sp == 0) {
            ok = 1;
            n_primes++;
        } else {
            uint64_t s2 = (uint64_t)sp * sp;
            uint64_t s4 = s2 * s2;
            if (s4 > X || s4 * sp > X) ok = 1;
        }
        if (ok) {
            pos[off] = (int32_t)V;
            verts[V] = n;
            om_v[V] = omega_arr[n];
            V++;
        } else {
            pos[off] = -1;
        }
    }

    uint32_t *deg = (uint32_t *)calloc((size_t)V, sizeof(uint32_t));
    if (!deg) die("OOM deg");
    uint64_t E = 0, E_pp = 0;
    int64_t C_E = 0;
    for (int si = 0; si < nD; ++si) {
        uint32_t d = D3[si];
        for (uint32_t off = 0; off < X - d; ++off) {
            int32_t u = pos[off];
            if (u >= 0) {
                int32_t v = pos[off + d];
                if (v >= 0) {
                    deg[u]++; deg[v]++; E++;
                    if (om_v[u] == 1 && om_v[v] == 1) E_pp++;
                    int lu = (om_v[u] & 1) ? -1 : 1;
                    int lv = (om_v[v] & 1) ? -1 : 1;
                    C_E += lu * lv;
                }
            }
        }
    }
    uint64_t p_deg = 0;
    for (uint32_t i = 0; i < V; ++i) {
        if (om_v[i] == 1) p_deg += deg[i];
    }

    if (V != spec->exp_V) die("V mismatch");
    if (n_primes != spec->exp_P) die("|P| mismatch");
    if (E != spec->exp_E) die("E mismatch");
    if (E_pp != spec->exp_Epp) die("E_pp mismatch");
    if (p_deg != spec->exp_Pdeg) die("P_deg_num mismatch");
    if (C_E != spec->exp_CE) die("C_E mismatch");

    uint64_t twoE = 2 * E;
    printf("[X=2^%d] |D3|=%d V=%u |P|=%u E=%llu E_pp=%llu P_deg=%llu/%llu (%.6f) C_E=%+lld\n",
           spec->exp_X, nD, V, n_primes, (unsigned long long)E, (unsigned long long)E_pp,
           (unsigned long long)p_deg, (unsigned long long)twoE,
           (double)p_deg / (double)twoE, (long long)C_E);

    if (spec->mode == 1) {
        /* Verify exact integer Hoffman-beat arithmetic: p/(p+q) < P_deg = p_deg / (2E) */
        __int128 lhs = (__int128)spec->p_num * (__int128)(twoE - p_deg);
        __int128 rhs = (__int128)spec->q_den * (__int128)p_deg;
        if (!(lhs < rhs)) die("Certified rational t does not beat P_deg");

        for (int r3 = 1; r3 <= 2; ++r3) {
            int32_t *g2c = (int32_t *)malloc((size_t)V * sizeof(int32_t));
            if (!g2c) die("OOM g2c");
            int Vc = 0;
            for (uint32_t i = 0; i < V; ++i) {
                g2c[i] = (verts[i] % 3 == (uint32_t)r3) ? (Vc++) : -1;
            }
            uint32_t *deg_c = (uint32_t *)calloc((size_t)Vc, sizeof(uint32_t));
            uint64_t *head_c = (uint64_t *)malloc(((size_t)Vc + 1) * sizeof(uint64_t));
            if (!deg_c || !head_c) die("OOM block");
            for (uint32_t i = 0; i < V; ++i) if (g2c[i] >= 0) deg_c[g2c[i]] = deg[i];
            head_c[0] = 0;
            for (int i = 0; i < Vc; ++i) head_c[i + 1] = head_c[i] + deg_c[i];
            uint32_t *nbr_c = (uint32_t *)malloc((size_t)head_c[Vc] * sizeof(uint32_t));
            uint64_t *cur = (uint64_t *)malloc((size_t)Vc * sizeof(uint64_t));
            if (!nbr_c || !cur) die("OOM nbr_c");
            memcpy(cur, head_c, (size_t)Vc * sizeof(uint64_t));
            for (int si = 0; si < nD; ++si) {
                uint32_t d = D3[si];
                for (uint32_t off = 0; off < X - d; ++off) {
                    int32_t u = pos[off];
                    if (u >= 0 && g2c[u] >= 0) {
                        int32_t v = pos[off + d];
                        if (v >= 0) {
                            int uc = g2c[u], vc = g2c[v];
                            nbr_c[cur[uc]++] = (uint32_t)vc;
                            nbr_c[cur[vc]++] = (uint32_t)uc;
                        }
                    }
                }
            }
            free(cur); free(g2c);

            __int128 min_m = 0;
            int bw = 0;
            int ok = certify_block_cholesky(
                Vc, deg_c, head_c, nbr_c,
                spec->p_num, spec->q_den, spec->p0_float, 65536,
                &min_m, &bw
            );
            if (!ok || min_m <= 0) die("Banded integer Cholesky certification failed");
            printf("  [CERTIFIED PASS] mod3=%d (Vc=%d, bw=%d, t=%d/%d, H=%.6f < %.6f): min_int_margin=",
                   r3, Vc, bw, spec->p_num, spec->q_den,
                   (double)spec->p_num / (double)(spec->p_num + spec->q_den),
                   (double)p_deg / (double)twoE);
            print_i128(min_m);
            printf("\n");
            free(deg_c); free(head_c); free(nbr_c);
        }
    } else if (spec->exp_X == 18) {
        __int128 num = 0, den = 0;
        int64_t *F = (int64_t *)malloc((size_t)V * sizeof(int64_t));
        if (!F) die("OOM F");
        for (uint32_t i = 0; i < V; ++i) {
            double raw = 1024.0 * cos(6.2831853071795864769 * (double)((3ULL * verts[i]) % 278) / 278.0);
            if (!isfinite(raw) || fabs(raw) > 1024.5) die("2^18 witness float guard failed");
            F[i] = (int64_t)llround(raw);
            if (F[i] < -1024 || F[i] > 1024) die("2^18 witness range guard failed");
            den += (__int128)deg[i] * (__int128)F[i] * (__int128)F[i];
        }
        for (int si = 0; si < nD; ++si) {
            uint32_t d = D3[si];
            for (uint32_t off = 0; off < X - d; ++off) {
                int32_t u = pos[off];
                if (u >= 0) {
                    int32_t v = pos[off + d];
                    if (v >= 0) num += 2 * (__int128)F[u] * (__int128)F[v];
                }
            }
        }
        free(F);
        if (!(den > 0) || !(num < 0)) die("2^18 witness sign/denominator guard failed");
        if (num != -(__int128)237011260816LL || den != (__int128)393875513265LL) {
            die("2^18 witness exact published integers mismatch");
        }
        __int128 neg_num = -num;
        if (!(neg_num * (__int128)(twoE - p_deg) > (__int128)p_deg * den)) {
            die("2^18 witness failed to certify Hoffman failure");
        }
        printf("  [CERTIFIED FAIL] explicit cosine F(n)=round(1024*cos(2pi*3n/278)): "
               "num=%lld, den=%lld, ray=%.8f (H=%.6f > %.6f)\n",
               (long long)num, (long long)den, (double)num / (double)den,
               (double)neg_num / (double)(neg_num + den), (double)p_deg / (double)twoE);
    } else if (spec->exp_X == 24) {
        uint32_t W = 65536;
        int32_t *wpos = (int32_t *)malloc((size_t)W * sizeof(int32_t));
        uint32_t *wdeg = (uint32_t *)malloc((size_t)W * sizeof(uint32_t));
        if (!wpos || !wdeg) die("OOM 2^24 window");
        int Vw = 0;
        for (uint32_t off = 0; off < W; ++off) {
            int32_t u = pos[off];
            if (u >= 0 && verts[u] % 3 == 1) {
                wpos[off] = Vw;
                wdeg[Vw] = deg[u]; /* Exact full-graph degree */
                Vw++;
            } else {
                wpos[off] = -1;
            }
        }
        if (Vw != 5358) die("2^24 window vertex count Vw != 5358");
        double *x = (double *)malloc((size_t)Vw * sizeof(double));
        double *y = (double *)malloc((size_t)Vw * sizeof(double));
        double *inv_sd = (double *)malloc((size_t)Vw * sizeof(double));
        if (!x || !y || !inv_sd) die("OOM 2^24 iter");
        for (int i = 0; i < Vw; ++i) {
            if (wdeg[i] == 0) die("2^24 window vertex has zero degree");
            x[i] = 1.0 / sqrt((double)Vw);
            inv_sd[i] = 1.0 / sqrt((double)wdeg[i]);
        }
        for (int it = 0; it < 400; ++it) {
            for (int i = 0; i < Vw; ++i) y[i] = 0.0;
            for (int si = 0; si < nD; ++si) {
                uint32_t d = D3[si];
                for (uint32_t off = 0; off + d < W; ++off) {
                    int32_t u = wpos[off];
                    if (u >= 0) {
                        int32_t v = wpos[off + d];
                        if (v >= 0) {
                            double su = x[u] * inv_sd[u];
                            double sv = x[v] * inv_sd[v];
                            y[u] += sv * inv_sd[u];
                            y[v] += su * inv_sd[v];
                        }
                    }
                }
            }
            double n2 = 0.0;
            for (int i = 0; i < Vw; ++i) {
                double z = x[i] - y[i];
                y[i] = z;
                n2 += z * z;
            }
            if (!(n2 > 0.0) || !isfinite(n2)) die("2^24 power iteration norm guard failed");
            double inv = 1.0 / sqrt(n2);
            for (int i = 0; i < Vw; ++i) x[i] = y[i] * inv;
        }
        double max_f = 0.0;
        for (int i = 0; i < Vw; ++i) {
            double v = fabs(x[i] * inv_sd[i]);
            if (!isfinite(v)) die("2^24 witness nonfinite entry");
            if (v > max_f) max_f = v;
        }
        if (!(max_f > 0.0) || !isfinite(max_f)) die("2^24 witness max_f guard failed");
        int64_t *Fi = (int64_t *)malloc((size_t)Vw * sizeof(int64_t));
        if (!Fi) die("OOM Fi");
        __int128 num = 0, den = 0;
        for (int i = 0; i < Vw; ++i) {
            double raw = 4096.0 * (x[i] * inv_sd[i]) / max_f;
            if (!isfinite(raw) || fabs(raw) > 4096.5) die("2^24 witness float guard failed");
            Fi[i] = (int64_t)llround(raw);
            if (Fi[i] < -4096 || Fi[i] > 4096) die("2^24 witness range guard failed");
            den += (__int128)wdeg[i] * (__int128)Fi[i] * (__int128)Fi[i];
        }
        for (int si = 0; si < nD; ++si) {
            uint32_t d = D3[si];
            for (uint32_t off = 0; off + d < W; ++off) {
                int32_t u = wpos[off];
                if (u >= 0) {
                    int32_t v = wpos[off + d];
                    if (v >= 0) num += 2 * (__int128)Fi[u] * (__int128)Fi[v];
                }
            }
        }
        free(wpos); free(wdeg); free(x); free(y); free(inv_sd); free(Fi);
        if (!(den > 0) || !(num < 0)) die("2^24 witness sign/denominator guard failed");
        if (num != -(__int128)16231298972LL || den != (__int128)28488152230LL) {
            die("2^24 witness exact published integers mismatch");
        }
        __int128 neg_num = -num;
        if (!(neg_num * (__int128)(twoE - p_deg) > (__int128)p_deg * den)) {
            die("2^24 witness failed to certify Hoffman failure");
        }
        printf("  [CERTIFIED FAIL] localized mod3=1 window [2^24, 2^24+65536) (Vw=%d, full degrees): "
               "num=%lld, den=%lld, ray=%.8f (H=%.6f > %.6f)\n",
               Vw, (long long)num, (long long)den, (double)num / (double)den,
               (double)neg_num / (double)(neg_num + den), (double)p_deg / (double)twoE);
    }

    free(deg); free(pos); free(verts); free(om_v);
    fflush(stdout);
}

int main(void) {
    const uint32_t max_X = 1u << 24;
    build_sieve(2 * max_X);

    const ScaleSpec specs[5] = {
        {16,  8,   14981,   5709,    90972ULL,   12829ULL,    69322ULL,   216LL,  1, 156, 256, 154.368},
        {18, 10,   54470,  20390,   375562ULL,   51782ULL,   281239ULL,   144LL, -1,   0,   1,   0.0  },
        {20, 12,  201126,  73586,  1534283ULL,  204346ULL,  1122774ULL,  1203LL,  1, 147, 256, 146.176},
        {22, 15,  717327, 268216,  6126662ULL,  848473ULL,  4581041ULL, -3208LL,  1, 151, 256, 149.760},
        {24, 18, 2744550, 985818, 26842442ULL, 3445917ULL, 19283304ULL,  7350LL, -1,   0,   1,   0.0  },
    };

    for (int i = 0; i < 5; ++i) {
        verify_scale(&specs[i]);
    }

    free(spf);
    free(omega_arr);
    printf("\nALL 5 SCALES (2^16, 2^18, 2^20, 2^22, 2^24) STRICTLY CERTIFIED IN EXACT 128-BIT INTEGER ARITHMETIC.\n");
    return 0;
}
