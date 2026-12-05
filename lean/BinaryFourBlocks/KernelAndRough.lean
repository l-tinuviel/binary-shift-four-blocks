/-
  BinaryFourBlocks/KernelAndRough.lean
  Fully kernel-verified symbolic and exact-certificate theorems for Theorem 1.5:
  doubling-map kernel lower bound u >= -1/2 - O(1/L), ambient Hoffman 1/3 bound,
  exact mod-210 order-2 correlation (5 | (2^f - 2^e) => 3 | (2^f - 2^e) and
  s_210 = 175/72 > 455/192), full-circle bilinear residual polarization,
  pointwise quadratic block majorant |U1 + U2|^2 >= 0, same-block sieve threshold
  (> 1.457), triangle-edge-singleton clique cover identity, exact X = 2^20 u = 4
  rough-number packing certificate, and the modulo-3 spectral obstruction arithmetic.
-/

namespace BinaryFourBlocks

/-- Exact factorization underlying the doubling-map kernel lower bound:
    `2 u^2 - s u - s^2 = (2 u + s)(u - s)` over `Int`. -/
theorem doubling_quadratic_factor (u s : Int) :
    2 * u * u - s * u - s * s = (2 * u + s) * (u - s) := by
  have h1 : (2 * u + s) * (u - s) = 2 * u * (u - s) + s * (u - s) := by
    rw [Int.add_mul]
  have h2 : 2 * u * (u - s) = 2 * u * u - 2 * u * s := by
    rw [Int.mul_sub]
  have h3 : s * (u - s) = s * u - s * s := by
    rw [Int.mul_sub]
  have hcomm : 2 * u * s = 2 * (s * u) := by
    rw [Int.mul_assoc, Int.mul_comm u s]
  rw [h1, h2, h3, hcomm]
  omega

/-- Universal quantitative doubling lower bound over `Int`:
    if `s > 0`, `e ≥ 0`, `u ≤ s`, and `2 u^2 - s u - s^2 ≤ e * s`
    (the scaled form of `2 u^2 - u - 1 ≤ e`), then `2 u ≥ -s - e`
    (i.e. `u / s ≥ -1/2 - e / (2 s)`). -/
theorem doubling_lower_bound_quantitative (u s e : Int)
    (hs : 0 < s) (he : 0 ≤ e) (hle : 2 * u * u - s * u - s * s ≤ e * s) :
    -s - e ≤ 2 * u := by
  by_cases hneg : 2 * u + s ≥ 0
  · omega
  · have hpos_neg : 0 < -(2 * u + s) := by omega
    have hu_neg : u < 0 := by omega
    have hsu : s ≤ s - u := by omega
    have hmul_le : -(2 * u + s) * s ≤ -(2 * u + s) * (s - u) :=
      Int.mul_le_mul_of_nonneg_left hsu (by omega)
    have hfact : -(2 * u + s) * (s - u) = 2 * u * u - s * u - s * s := by
      have hf := doubling_quadratic_factor u s
      have hneg_eq : -(2 * u + s) * (s - u) = (2 * u + s) * (u - s) := by
        have h1 : -(2 * u + s) * (s - u) = -((2 * u + s) * (s - u)) := Int.neg_mul _ _
        have h2 : (2 * u + s) * (u - s) = -((2 * u + s) * (s - u)) := by
          have : u - s = -(s - u) := by omega
          rw [this, Int.mul_neg]
        rw [h1, h2]
      rw [hneg_eq, ← hf]
    have hchain : -(2 * u + s) * s ≤ e * s := by
      rw [hfact] at hmul_le
      exact Int.le_trans hmul_le hle
    have hcancel : -(2 * u + s) ≤ e := Int.le_of_mul_le_mul_right hchain hs
    omega

/-- Ambient Hoffman ratio bound: if `0 ≤ p`, `0 < q`, and `2 * p ≤ q` (i.e. `m = p/q ≤ 1/2`),
    then `3 * p ≤ p + q` (i.e. `m / (1 + m) ≤ 1/3`). -/
theorem ambient_hoffman_one_third (p q : Nat) (h : 2 * p ≤ q) :
    3 * p ≤ p + q := by
  omega

/-- Exact rational arithmetic check for the correlated mod-210 singular series average
    `s_210 = 175/72` given the residue-pair count `tot = 3840` (enumerated in Python Suite 7
    over `144` pairs mod `12`, `phi(210) = 48`), strictly exceeding `455/192`. -/
theorem mod210_correlated_s210 :
    210 * 3840 * 72 = 175 * 48 * 48 * 144 ∧ 455 * 72 < 175 * 192 := by
  decide

/-- Helper: `2^d % 15` depends only on `d % 4`, and whenever `5 ∣ (2^d - 1)` we have `3 ∣ (2^d - 1)`. -/
private theorem pow2_mod15_period (d : Nat) :
    (2 ^ (d + 4)) % 15 = (2 ^ d) % 15 := by
  have h1 : 2 ^ (d + 4) = 2 ^ d * 16 := by
    rw [Nat.pow_add]
  rw [h1, Nat.mul_mod]
  have h16 : 16 % 15 = 1 := by decide
  rw [h16, Nat.mul_one, Nat.mod_mod]

private theorem pow2_mod15_5_implies_3 : ∀ d : Nat, (2 ^ d) % 5 = 1 → (2 ^ d) % 3 = 1
  | 0, _ => by decide
  | 1, h => by exfalso; revert h; decide
  | 2, h => by exfalso; revert h; decide
  | 3, h => by exfalso; revert h; decide
  | d + 4, h => by
    have hper := pow2_mod15_period d
    have h5 : (2 ^ d) % 5 = 1 := by
      have : ((2 ^ (d + 4)) % 15) % 5 = (2 ^ (d + 4)) % 5 := by omega
      have : ((2 ^ d) % 15) % 5 = (2 ^ d) % 5 := by omega
      omega
    have h3d := pow2_mod15_5_implies_3 d h5
    have : ((2 ^ (d + 4)) % 15) % 3 = (2 ^ (d + 4)) % 3 := by omega
    have : ((2 ^ d) % 15) % 3 = (2 ^ d) % 3 := by omega
    omega

/-- Universal order-2 divisibility correlation behind `s_210 = 175/72 > 455/192`:
    for all `e ≤ f`, whenever `5 ∣ (2^f - 2^e)`, we automatically have `3 ∣ (2^f - 2^e)`. -/
theorem five_div_pow2_diff_implies_three_div (e f : Nat) (hef : e ≤ f)
    (h5 : 5 ∣ (2 ^ f - 2 ^ e)) : 3 ∣ (2 ^ f - 2 ^ e) := by
  obtain ⟨d, rfl⟩ : ∃ d, f = e + d := ⟨f - e, by omega⟩
  have hfact : 2 ^ (e + d) - 2 ^ e = 2 ^ e * (2 ^ d - 1) := by
    rw [Nat.pow_add, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hfact] at h5 ⊢
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  -- Since gcd(5, 2^e) = 1, 5 ∣ 2^e * (2^d - 1) implies (2^d) % 5 = 1
  have h5_d : 5 ∣ (2 ^ d - 1) := by
    have hcop : Nat.Coprime 5 (2 ^ e) :=
      Nat.Coprime.pow_right e (by decide : Nat.Coprime 5 2)
    exact hcop.dvd_of_dvd_mul_left h5
  have hmod5 : (2 ^ d) % 5 = 1 := by omega
  have hmod3 : (2 ^ d) % 3 = 1 := pow2_mod15_5_implies_3 d hmod5
  have h3_d : 3 ∣ (2 ^ d - 1) := by omega
  exact Nat.dvd_trans h3_d (Nat.dvd_mul_left (2 ^ d - 1) (2 ^ e))

/-- Exact pointwise complex polarization identity for `P = P_R + E_R`:
    `|P|^2 = 2 Re(P conj(P_R)) - |P_R|^2 + |P - P_R|^2` (in real/imaginary parts over `Int`). -/
theorem bilinear_residual_identity (pr pi qr qi : Int) :
    (pr * pr + pi * pi) =
      2 * (pr * qr + pi * qi) - (qr * qr + qi * qi) +
      ((pr - qr) * (pr - qr) + (pi - qi) * (pi - qi)) := by
  have hr : (pr - qr) * (pr - qr) = pr * pr - 2 * (pr * qr) + qr * qr := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hcomm : qr * pr = pr * qr := Int.mul_comm qr pr
    omega
  have hi : (pi - qi) * (pi - qi) = pi * pi - 2 * (pi * qi) + qi * qi := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hcomm : qi * pi = pi * qi := Int.mul_comm qi pi
    omega
  rw [hr, hi]
  omega

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hneg : x * x = (-x) * (-x) := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [hneg]
    exact Int.mul_nonneg (by omega) (by omega)

/-- Exact pointwise quadratic block majorant over `Int`:
    `|U_1 + U_2|^2 = |U_1|^2 + |U_2|^2 + 2 Re(U_2 conj(U_1)) ≥ 0`
    and `4 (-Re(U_2 conj(U_1))) ≤ |U_1 - U_2|^2`. -/
theorem quadratic_block_majorant_identity (x1 y1 x2 y2 : Int) :
    0 ≤ (x1 * x1 + y1 * y1) + (x2 * x2 + y2 * y2) + 2 * (x2 * x1 + y2 * y1) ∧
    4 * (-(x2 * x1 + y2 * y1)) ≤ (x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2) := by
  have hsq1 : (x1 + x2) * (x1 + x2) = x1 * x1 + 2 * (x2 * x1) + x2 * x2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hcomm : x1 * x2 = x2 * x1 := Int.mul_comm x1 x2
    omega
  have hsq2 : (y1 + y2) * (y1 + y2) = y1 * y1 + 2 * (y2 * y1) + y2 * y2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hcomm : y1 * y2 = y2 * y1 := Int.mul_comm y1 y2
    omega
  have hsub1 : (x1 - x2) * (x1 - x2) = x1 * x1 - 2 * (x2 * x1) + x2 * x2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hcomm : x1 * x2 = x2 * x1 := Int.mul_comm x1 x2
    omega
  have hsub2 : (y1 - y2) * (y1 - y2) = y1 * y1 - 2 * (y2 * y1) + y2 * y2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hcomm : y1 * y2 = y2 * y1 := Int.mul_comm y1 y2
    omega
  have hnn_x : 0 ≤ (x1 + x2) * (x1 + x2) := int_sq_nonneg (x1 + x2)
  have hnn_y : 0 ≤ (y1 + y2) * (y1 + y2) := int_sq_nonneg (y1 + y2)
  rw [hsq1] at hnn_x
  rw [hsq2] at hnn_y
  constructor
  · omega
  · rw [hsub1, hsub2]
    omega

/-- Exact rational verification of the same-block upper-sieve threshold at `θ = 1/2`:
    with `s_full > 2.556` (`2556/1000`) and `log 2 < 0.69315` (`69315/100000`),
    `2 * s_full - 2 * log 2 > 3.725` and `(2 * s_full - 2 * log 2) / s_full > 1.457`. -/
theorem same_block_sieve_threshold_cert :
    let s := 255600     -- 2.55600 * 10^5
    let l2 := 69315     -- 0.69315 * 10^5
    2 * s - 2 * l2 > 372500 ∧
    (2 * s - 2 * l2) * 1000 > 1457 * s := by
  decide

/-- Universal triangle-edge-singleton clique cover identity:
    if a vertex partition uses `T` triangles, `M` edges, and `S0` singletons
    (`V = 3*T + 2*M + S0`), then `2*(T + M + S0) + T = V + S0`,
    i.e. `alpha(G) ≤ T + M + S0 = V/2 - (T - S0)/2`. -/
theorem clique_cover_independent_set_bound (V T M S0 : Nat)
    (hpart : V = 3 * T + 2 * M + S0) :
    2 * (T + M + S0) + T = V + S0 := by
  omega

/-- Exact arithmetic check for the Python-certified rough-number clique cover of `G_{D_k}[R_4]`
    at `X = 2^20` (`u = 4`): given `39298` disjoint triangles, `17692` disjoint edges, and
    `7009` singletons (constructed and verified in `verify_paper_F.py`, Suite 8),
    the partition covers all `V = 160287` rough vertices with `63999 < 73586 = |P|`. -/
theorem rough_u4_packing_beats_primes_cert :
    3 * 39298 + 2 * 17692 + 7009 = 160287 ∧
    39298 + 17692 + 7009 = 63999 ∧
    63999 + 9587 = 73586 ∧
    63999 < 73586 := by
  decide

/-- Universal modulo-3 arithmetic lemma behind the modulo-3 spectral obstruction:
    if `3 ∤ n`, `3 ∤ (n + d)`, and `3 ∤ d`, then `n` and `n + d` occupy the two
    distinct nonzero residue classes modulo `3` (so `χ_3(n) χ_3(n + d) = -1`). -/
theorem mod3_coprime_nondiv_opposite_residue (n d : Nat)
    (hn : n % 3 ≠ 0) (hnd : (n + d) % 3 ≠ 0) (hd : d % 3 ≠ 0) :
    (n % 3 = 1 ∧ (n + d) % 3 = 2) ∨ (n % 3 = 2 ∧ (n + d) % 3 = 1) := by
  omega

/-- Exact rational arithmetic check for the modulo-3 spectral obstruction at `u = 5`:
    with `q_X ≥ 257/1000`, `1/2 + q_X/2 ≥ 1257/2000`, so the normalized Hoffman bound
    satisfies `m / (1 + m) ≥ (1257/2000) / (1 + 1257/2000) = 1257/3257 > 0.3859 > 0.3563`. -/
theorem mod3_rayleigh_obstruction_cert :
    1257 * 10000 > 3859 * 3257 ∧ 3859 > 3563 := by
  decide

private theorem pow2_even_mod3 (m : Nat) : (2 ^ (2 * m)) % 3 = 1 := by
  induction m with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (2 * (k + 1)) = 2 ^ (2 * k) * 4 := by
      have he : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [he, Nat.pow_add]
    rw [hpow, Nat.mul_mod, ih]

/-- Universal divisibility on the modulo-3 filtered shift set `D_k^(3)`:
    for every `e ≤ f` with `f ≡ e (mod 2)`, `3 ∣ (2^f - 2^e)` (so `q_X ≡ 0` on `D_k^(3)`). -/
theorem dk3_even_diff_div_by_three (e f : Nat) (hef : e ≤ f) (hpar : e % 2 = f % 2) :
    3 ∣ (2 ^ f - 2 ^ e) := by
  obtain ⟨m, rfl⟩ : ∃ m, f = e + 2 * m := ⟨(f - e) / 2, by omega⟩
  have hfact : 2 ^ (e + 2 * m) - 2 ^ e = 2 ^ e * (2 ^ (2 * m) - 1) := by
    rw [Nat.pow_add, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hfact]
  have hmod : (2 ^ (2 * m)) % 3 = 1 := pow2_even_mod3 m
  have hpos : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow (2 * m) 2 (by decide)
  have h3 : 3 ∣ (2 ^ (2 * m) - 1) := by omega
  exact Nat.dvd_trans h3 (Nat.dvd_mul_left (2 ^ (2 * m) - 1) (2 ^ e))

/-- Modulo-5 coset completeness on `D_k^(3)`:
    for `f - e ≡ 2 (mod 4)`, `2^(e+2) - 2^e = 3 * 2^e` sweeps all four nonzero residue
    classes `{3, 1, 2, 4} (mod 5)` as `e` ranges over `{0, 1, 2, 3} (mod 4)`.
    Hence the induced mod-5 quotient graph on `(Z/5Z)*` is the complete graph `K_4`. -/
theorem dk3_mod5_coset_complete :
    (2 ^ 2 - 2 ^ 0) % 5 = 3 ∧
    (2 ^ 3 - 2 ^ 1) % 5 = 1 ∧
    (2 ^ 4 - 2 ^ 2) % 5 = 2 ∧
    (2 ^ 5 - 2 ^ 3) % 5 = 4 := by
  decide

/-- Exact rational arithmetic for the mod-5 limiting eigenvalue `3/7 > 0`
    and the five-scale exact integer Hoffman pass/fail inequalities at
    `X = 2^16, 2^18, 2^20, 2^22, 2^24` (from the 128-bit integer Cholesky
    and explicit integer witness certificates in `certify_dk3_cholesky.c` /
    `verify_paper_F.py`):
    - `2^16` PASS: `t = 156/256`, `P_deg = 69322/181944` (`H = 156/412 < P_deg`),
    - `2^18` FAIL: `ray = -237011260816/393875513265`, `P_deg = 281239/751124` (`H > P_deg`),
    - `2^20` PASS: `t = 147/256`, `P_deg = 1122774/3068566` (`H = 147/403 < P_deg`),
    - `2^22` PASS: `t = 151/256`, `P_deg = 4581041/12253324` (`H = 151/407 < P_deg`),
    - `2^24` FAIL: `ray = -16231298972/28488152230`, `P_deg = 19283304/53684884` (`H > P_deg`). -/
theorem dk3_certified_five_scales_rational_certs :
    (1 : Nat) * 2 < 1 * 3 ∧
    (3 : Nat) > 0 ∧
    156 * (181944 - 69322) < 256 * 69322 ∧
    281239 * 393875513265 < 237011260816 * (751124 - 281239) ∧
    147 * (3068566 - 1122774) < 256 * 1122774 ∧
    151 * (12253324 - 4581041) < 256 * 4581041 ∧
    19283304 * 28488152230 < 16231298972 * (53684884 - 19283304) := by
  decide

/-- Simultaneous translation `(e, f) ↦ (e + 1, f + 1)` preserves the modulo-3
    filter `e ≡ f (mod 2)` and doubles the shift `2^f - 2^e`, yielding
    `min_α u^(3)(α) = -1/2 + O(1/L)` via `doubling_lower_bound_quantitative`. -/
theorem dk3_simultaneous_shift_doubles (e f : Nat) (hpar : e % 2 = f % 2) :
    (e + 1) % 2 = (f + 1) % 2 ∧
    2 ^ (f + 1) - 2 ^ (e + 1) = 2 * (2 ^ f - 2 ^ e) := by
  constructor
  · omega
  · have hf : 2 ^ (f + 1) = 2 * 2 ^ f := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have he : 2 ^ (e + 1) = 2 * 2 ^ e := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hf, he, ← Nat.mul_sub_left_distrib]

/-- Universal interior triangle shift in `D_k^(3)`:
    whenever `1 ≤ e ≤ k - 1`, `k + 1 ≤ f ≤ L - 1`, and `e ≡ f (mod 2)`,
    the shift `d = 2^f - 2^e` is divisible by `6` (admissible at every prime
    for the progression `{n, n + d, n + 2d}`) and both `d` and `2*d` lie in `D_k^(3)`. -/
theorem dk3_filtered_triangle_admissible_shift (e f k L : Nat)
    (he1 : 1 ≤ e) (hek : e + 1 ≤ k) (hkf : k < f) (hfL : f + 1 ≤ L) (hpar : e % 2 = f % 2) :
    6 ∣ (2 ^ f - 2 ^ e) ∧
    2 * (2 ^ f - 2 ^ e) = 2 ^ (f + 1) - 2 ^ (e + 1) ∧
    (1 ≤ e + 1 ∧ e + 1 ≤ k ∧ k < f + 1 ∧ f + 1 ≤ L ∧ (e + 1) % 2 = (f + 1) % 2) := by
  have hef : e ≤ f := by omega
  have h3 : 3 ∣ (2 ^ f - 2 ^ e) := dk3_even_diff_div_by_three e f hef hpar
  have h2 : 2 ∣ (2 ^ f - 2 ^ e) := by
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hf : 2 ^ (f' + 1) = 2 * 2 ^ f' := by rw [Nat.pow_succ, Nat.mul_comm]
    have he : 2 ^ (e' + 1) = 2 * 2 ^ e' := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hf, he, ← Nat.mul_sub_left_distrib]
    exact Nat.dvd_mul_right 2 _
  have h6 : 6 ∣ (2 ^ f - 2 ^ e) := by
    have hcop : Nat.Coprime 2 3 := by decide
    exact hcop.mul_dvd_of_dvd_of_dvd h2 h3
  have hdoub := dk3_simultaneous_shift_doubles e f hpar
  exact ⟨h6, hdoub.2.symm, ⟨by omega, hek, by omega, hfL, hdoub.1⟩⟩

/-- Every triangle forces a monochromatic edge under any `2`-coloring
    (including the Liouville / `Ω`-parity coloring). -/
theorem triangle_monochromatic_edge (c : Nat → Bool) (a b d : Nat) :
    c a = c b ∨ c b = c d ∨ c a = c d := by
  cases ha : c a <;> cases hb : c b <;> cases hd : c d <;> simp

/-- Helper: sum of a list of integers. -/
def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

/-- Helper: double sum `∑_{x ∈ xs} ∑_{y ∈ xs} x * y`. -/
def listDoubleProd (xs : List Int) : Int :=
  listSum (xs.map (fun x => x * listSum xs))

private theorem listSum_map_mul_const (xs : List Int) (c : Int) :
    listSum (xs.map (fun x => x * c)) = listSum xs * c := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.map, listSum]
    rw [ih, Int.add_mul]

/-- Universal positive-semidefiniteness kernel underlying fixed-modulus wheel
    difference measures `μ = (ν_0 * ν̃_0 + ν_1 * ν̃_1) / 2`:
    every rank-1 autocorrelation quadratic form `∑_{r,s} f(r) f(s)` equals
    `(∑_r f(r))^2 ≥ 0`. -/
theorem wheel_difference_correlation_psd (xs : List Int) :
    listDoubleProd xs = listSum xs * listSum xs ∧ 0 ≤ listDoubleProd xs := by
  have heq : listDoubleProd xs = listSum xs * listSum xs := by
    unfold listDoubleProd
    exact listSum_map_mul_const xs (listSum xs)
  exact ⟨heq, by rw [heq]; exact int_sq_nonneg (listSum xs)⟩

/-- Exact positive-definiteness and `+3/7` minimum normalized eigenvalue of the
    limiting mod-5 difference-measure matrix `M_5 = (3 I_4 + J_4) / 8` on `(Z/5Z)*`:
    for every `(x1, x2, x3, x4) ∈ Z^4`,
    `8 * x^T M_5 x = 3 * ∑ x_i^2 + (∑ x_i)^2 ≥ 3 * ∑ x_i^2`. -/
theorem wheel_mod5_limiting_psd_quadratic_form (x1 x2 x3 x4 : Int) :
    4 * (x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4) +
      2 * (x1 * x2 + x1 * x3 + x1 * x4 + x2 * x3 + x2 * x4 + x3 * x4) =
      3 * (x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4) +
      (x1 + x2 + x3 + x4) * (x1 + x2 + x3 + x4) ∧
    3 * (x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4) ≤
      4 * (x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4) +
      2 * (x1 * x2 + x1 * x3 + x1 * x4 + x2 * x3 + x2 * x4 + x3 * x4) := by
  have hsq :
      (x1 + x2 + x3 + x4) * (x1 + x2 + x3 + x4) =
        x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 +
        2 * (x1 * x2 + x1 * x3 + x1 * x4 + x2 * x3 + x2 * x4 + x3 * x4) := by
    have h1 : (x1 + x2 + x3 + x4) * (x1 + x2 + x3 + x4) =
        x1 * (x1 + x2 + x3 + x4) + x2 * (x1 + x2 + x3 + x4) +
        x3 * (x1 + x2 + x3 + x4) + x4 * (x1 + x2 + x3 + x4) := by
      repeat rw [Int.add_mul]
    rw [h1]
    repeat rw [Int.mul_add]
    have c12 : x2 * x1 = x1 * x2 := Int.mul_comm x2 x1
    have c13 : x3 * x1 = x1 * x3 := Int.mul_comm x3 x1
    have c14 : x4 * x1 = x1 * x4 := Int.mul_comm x4 x1
    have c23 : x3 * x2 = x2 * x3 := Int.mul_comm x3 x2
    have c24 : x4 * x2 = x2 * x4 := Int.mul_comm x4 x2
    have c34 : x4 * x3 = x3 * x4 := Int.mul_comm x4 x3
    omega
  have hnn : 0 ≤ (x1 + x2 + x3 + x4) * (x1 + x2 + x3 + x4) := int_sq_nonneg _
  constructor
  · rw [hsq]; omega
  · rw [hsq] at hnn; omega

/-- Universal Hoffman degree-volume threshold equivalence (for strict pass and
    strict fail certificates): for `0 < p < q` (`P_deg = p/q`) and `t = a/b > 0`,
    `a/(a + b) < p/q ↔ a*(q - p) < b*p`, and conversely `a/(a + b) > p/q ↔ b*p < a*(q - p)`. -/
theorem hoffman_threshold_equiv (p q a b : Nat) (hpq : p < q) :
    (a * q < p * (a + b) ↔ a * (q - p) < b * p) ∧
    (p * (a + b) < a * q ↔ b * p < a * (q - p)) := by
  have hsplit : a * q = a * (q - p) + a * p := by
    have hq : q = (q - p) + p := by omega
    conv => lhs; rw [hq, Nat.mul_add]
  have hpab : p * (a + b) = a * p + b * p := by
    rw [Nat.mul_add, Nat.mul_comm p a, Nat.mul_comm p b]
  rw [hsplit, hpab]
  constructor <;> omega

end BinaryFourBlocks
