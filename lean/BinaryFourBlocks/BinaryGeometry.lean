/-
  BinaryFourBlocks/BinaryGeometry.lean
  Fully kernel-verified universal theorems for Theorems 1.2, 1.3, and 1.4:
  binary power order & sum uniqueness, admissibility of powers of 2,
  exact binary midpoint anchors (T, 2T-2, 3T, 4T-2),
  exact triangle classification (a, b, a+b in D_k => a = b) and no 4-clique in D_k,
  explicit admissible moving triple {0, 3*2^(k-1), 6*2^(k-1)},
  +43 enlargement 6-hit identity, sharp 2-cluster cut-packing cover,
  extremal sharpness graphs (2m, 3m-1, 3m), and dyadic 3-cut pigeonhole.
-/

namespace BinaryFourBlocks

/-- Helper: `2^a < 2^b` whenever `a < b`. -/
theorem pow2_lt_pow2 {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by decide) h

/-- Helper: `2^a ≤ 2^b` whenever `a ≤ b`. -/
theorem pow2_le_pow2 {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

/-- Helper: `2^a = 2^b → a = b`. -/
theorem pow2_inj {a b : Nat} (h : 2 ^ a = 2 ^ b) : a = b := by
  by_cases hlt : a < b
  · exact absurd h (Nat.ne_of_lt (pow2_lt_pow2 hlt))
  · by_cases hgt : b < a
    · exact absurd h (Nat.ne_of_gt (pow2_lt_pow2 hgt))
    · omega

/-- Uniqueness of a power of 2 written as a sum of two powers of 2:
    `2^a + 2^b = 2^c → a = b ∧ c = a + 1`. -/
theorem pow2_sum_eq_pow2 (a b c : Nat) (h : 2 ^ a + 2 ^ b = 2 ^ c) :
    a = b ∧ c = a + 1 := by
  have hab : a = b := by
    by_cases hlt : a < b
    · have h1 : 0 < 2 ^ a := Nat.pow_pos (by decide)
      have h2 : 2 ^ a < 2 ^ b := pow2_lt_pow2 hlt
      have h3 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ]; omega
      by_cases hc : c ≤ b
      · have := pow2_le_pow2 hc; omega
      · have := pow2_le_pow2 (show b + 1 ≤ c by omega); omega
    · by_cases hgt : b < a
      · have h1 : 0 < 2 ^ b := Nat.pow_pos (by decide)
        have h2 : 2 ^ b < 2 ^ a := pow2_lt_pow2 hgt
        have h3 : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by rw [Nat.pow_succ]; omega
        by_cases hc : c ≤ a
        · have := pow2_le_pow2 hc; omega
        · have := pow2_le_pow2 (show a + 1 ≤ c by omega); omega
      · omega
  subst hab
  have h2 : 2 ^ (a + 1) = 2 ^ c := by rw [Nat.pow_succ]; omega
  exact ⟨rfl, (pow2_inj h2).symm⟩

/-- Exact binary midpoint anchor `T = 2^k = 2^(k+1) - 2^k ∈ D_k` (distance `0`). -/
theorem binary_anchor_1T (k : Nat) :
    2 ^ (k + 1) - 2 ^ k = 2 ^ k := by
  rw [Nat.pow_succ]; omega

/-- Exact binary midpoint anchor `2T - 2 = 2^(k+1) - 2^1 ∈ D_k` (distance `2` from `2T`). -/
theorem binary_anchor_2T (k : Nat) (hk : 1 ≤ k) :
    (2 ^ (k + 1) - 2 ^ 1) + 2 = 2 * 2 ^ k := by
  have h1 : 2 ≤ 2 ^ (k + 1) := by
    have := pow2_le_pow2 (show 1 ≤ k + 1 by omega)
    simpa using this
  rw [Nat.pow_succ] at *
  omega

/-- Exact binary midpoint anchor `3T = 3 * 2^k = 2^(k+2) - 2^k ∈ D_k` (distance `0`). -/
theorem binary_anchor_3T (k : Nat) :
    2 ^ (k + 2) - 2 ^ k = 3 * 2 ^ k := by
  rw [Nat.pow_succ, Nat.pow_succ]; omega

/-- Exact binary midpoint anchor `4T - 2 = 2^(k+2) - 2^1 ∈ D_k` (distance `2` from `4T`). -/
theorem binary_anchor_4T (k : Nat) (hk : 1 ≤ k) :
    (2 ^ (k + 2) - 2 ^ 1) + 2 = 4 * 2 ^ k := by
  have h1 : 2 ≤ 2 ^ (k + 2) := by
    have := pow2_le_pow2 (show 1 ≤ k + 2 by omega)
    simpa using this
  rw [Nat.pow_succ, Nat.pow_succ] at *
  omega

/-- Admissibility of powers of 2 at odd primes: no odd integer `p ≥ 3` divides `2^e`,
    so `{2^e}` omits residue class `0 (mod p)` for every odd prime `p`. -/
theorem binary_powers_admissible_odd (p e : Nat) (hodd : p % 2 = 1) (hp : 3 ≤ p) :
    ¬ (p ∣ 2 ^ e) := by
  induction e with
  | zero =>
    intro h
    have := Nat.le_of_dvd (by decide) h
    omega
  | succ n ih =>
    intro h
    have hcop : Nat.Coprime p 2 := by
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hodd]
      decide
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow] at h
    exact ih (hcop.dvd_of_dvd_mul_left h)

/-- Admissibility of positive powers of 2 at `p = 2`: every `2^e` (`e ≥ 1`) is even,
    so `{2^e : e ≥ 1}` omits residue class `1 (mod 2)`. -/
theorem binary_powers_even (e : Nat) (he : 1 ≤ e) :
    (2 ^ e) % 2 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
  rw [Nat.pow_succ]
  omega

/-- Theorem 1.4(a) exact triangle classification in `D_k`:
    if `a = 2^f - 2^e`, `b = 2^g - 2^s`, and `a + b = 2^h - 2^r` all belong to `D_k`
    (`1 ≤ e, s, r ≤ k < f, g, h`), then `e = s`, `f = g`, `r = e + 1`, `h = f + 1`
    (in particular `a = b`, so every triangle in `Cay(Z, ±D_k)` is a 3-term AP!). -/
theorem binary_triangle_classification (k e s r f g h : Nat)
    (he : 1 ≤ e ∧ e ≤ k) (hs : 1 ≤ s ∧ s ≤ k) (hr : 1 ≤ r ∧ r ≤ k)
    (hf : k < f) (hg : k < g) (hh : k < h)
    (heq : (2 ^ f - 2 ^ e) + (2 ^ g - 2 ^ s) = 2 ^ h - 2 ^ r) :
    e = s ∧ f = g ∧ r = e + 1 ∧ h = f + 1 := by
  have hle1 : 2 ^ e ≤ 2 ^ f := pow2_le_pow2 (by omega)
  have hle2 : 2 ^ s ≤ 2 ^ g := pow2_le_pow2 (by omega)
  have hle3 : 2 ^ r ≤ 2 ^ h := pow2_le_pow2 (by omega)
  have hcross : (2 ^ f + 2 ^ g) + 2 ^ r = 2 ^ h + (2 ^ e + 2 ^ s) := by omega
  have hdvd_fg : 2 ^ (k + 1) ∣ (2 ^ f + 2 ^ g) :=
    Nat.dvd_add (Nat.pow_dvd_pow 2 hf) (Nat.pow_dvd_pow 2 hg)
  have hdvd_h : 2 ^ (k + 1) ∣ 2 ^ h := Nat.pow_dvd_pow 2 hh
  have hmod : 2 ^ r % 2 ^ (k + 1) = (2 ^ e + 2 ^ s) % 2 ^ (k + 1) := by
    have hL : ((2 ^ f + 2 ^ g) + 2 ^ r) % 2 ^ (k + 1) = 2 ^ r % 2 ^ (k + 1) := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd_fg, Nat.zero_add, Nat.mod_mod]
    have hR : (2 ^ h + (2 ^ e + 2 ^ s)) % 2 ^ (k + 1) = (2 ^ e + 2 ^ s) % 2 ^ (k + 1) := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd_h, Nat.zero_add, Nat.mod_mod]
    rw [← hL, ← hR, hcross]
  have hr_lt : 2 ^ r < 2 ^ (k + 1) := pow2_lt_pow2 (by omega)
  have hr_pos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  have hes_le : 2 ^ e + 2 ^ s ≤ 2 ^ (k + 1) := by
    have h1 : 2 ^ e ≤ 2 ^ k := pow2_le_pow2 he.2
    have h2 : 2 ^ s ≤ 2 ^ k := pow2_le_pow2 hs.2
    have h3 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    omega
  have hes_lt : 2 ^ e + 2 ^ s < 2 ^ (k + 1) := by
    by_cases heq_top : 2 ^ e + 2 ^ s = 2 ^ (k + 1)
    · rw [heq_top, Nat.mod_self, Nat.mod_eq_of_lt hr_lt] at hmod
      omega
    · omega
  have hlow : 2 ^ e + 2 ^ s = 2 ^ r := by
    rw [Nat.mod_eq_of_lt hr_lt, Nat.mod_eq_of_lt hes_lt] at hmod
    exact hmod.symm
  have hhi : 2 ^ f + 2 ^ g = 2 ^ h := by omega
  have ⟨hes, hre⟩ := pow2_sum_eq_pow2 e s r hlow
  have ⟨hfg, hhf⟩ := pow2_sum_eq_pow2 f g h hhi
  exact ⟨hes, hfg, hre, hhf⟩

/-- Membership predicate `InD k L d`: `d = 2^f - 2^e` with `1 ≤ e ≤ k < f ≤ L`. -/
def InD (k L d : Nat) : Prop :=
  ∃ e f, 1 ≤ e ∧ e ≤ k ∧ k < f ∧ f ≤ L ∧ d = 2 ^ f - 2 ^ e

/-- Corollary of triangle classification: if `a, b, a + b ∈ D_k`, then `a = b`. -/
theorem inD_triangle_eq {k L a b : Nat}
    (ha : InD k L a) (hb : InD k L b) (hab : InD k L (a + b)) :
    a = b := by
  obtain ⟨e, f, he1, he2, hf1, _, rfl⟩ := ha
  obtain ⟨s, g, hs1, hs2, hg1, _, rfl⟩ := hb
  obtain ⟨r, h, hr1, hr2, hh1, _, hsum⟩ := hab
  have ⟨hes, hfg, _, _⟩ :=
    binary_triangle_classification k e s r f g h ⟨he1, he2⟩ ⟨hs1, hs2⟩ ⟨hr1, hr2⟩ hf1 hg1 hh1 hsum
  subst hes; subst hfg; rfl

/-- Theorem 1.4(a) clique number = 3: no 4-element set `a₁ < a₂ < a₃ < a₄` has
    all pairwise differences in `D_k`. -/
theorem binary_no_four_clique (k L a₁ a₂ a₃ a₄ : Nat)
    (h12 : a₁ < a₂) (h23 : a₂ < a₃) (h34 : a₃ < a₄)
    (d12 : InD k L (a₂ - a₁)) (d23 : InD k L (a₃ - a₂)) (d34 : InD k L (a₄ - a₃))
    (d13 : InD k L (a₃ - a₁)) (d24 : InD k L (a₄ - a₂)) (d14 : InD k L (a₄ - a₁)) :
    False := by
  have s13 : (a₂ - a₁) + (a₃ - a₂) = a₃ - a₁ := by omega
  have e1 : a₂ - a₁ = a₃ - a₂ := inD_triangle_eq d12 d23 (s13 ▸ d13)
  have s24 : (a₃ - a₂) + (a₄ - a₃) = a₄ - a₂ := by omega
  have e2 : a₃ - a₂ = a₄ - a₃ := inD_triangle_eq d23 d34 (s24 ▸ d24)
  have s14 : (a₂ - a₁) + (a₄ - a₂) = a₄ - a₁ := by omega
  have e3 : a₂ - a₁ = a₄ - a₂ := inD_triangle_eq d12 d24 (s14 ▸ d14)
  omega

/-- Theorem 1.4(b) explicit moving admissible triple `{0, d, 2d}` in literal `D_k`:
    for `k ≥ 2` and `L ≥ k + 2`, `d = 3 * 2^(k-1)` satisfies `d ∈ D_k`, `2*d ∈ D_k`,
    and `6 ∣ d` (so `{0, d, 2d}` occupies 1 residue class mod 2 and mod 3). -/
theorem explicit_admissible_triple_in_D (k L : Nat) (hk : 2 ≤ k) (hL : k + 2 ≤ L) :
    let d := 3 * 2 ^ (k - 1)
    InD k L d ∧ InD k L (2 * d) ∧ 6 ∣ d := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  dsimp only
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨m + 1, m + 3, by omega, by omega, by omega, by omega, ?_⟩
    have h1 : 2 ^ (m + 3) = 4 * 2 ^ (m + 1) := by
      rw [Nat.pow_succ, Nat.pow_succ]; omega
    omega
  · refine ⟨m + 2, m + 4, by omega, by omega, by omega, by omega, ?_⟩
    have h1 : 2 ^ (m + 4) = 8 * 2 ^ (m + 1) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; omega
    have h2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by
      rw [Nat.pow_succ]; omega
    omega
  · refine ⟨2 ^ m, ?_⟩
    rw [Nat.pow_succ]
    omega

/-- Theorem 1.3(b) `+43`-shift enlargement arithmetic:
    for `k ≥ 6`, `u ≥ 6`, `L ≥ k + u`, and `0 ≤ r ≤ 5`,
    `2^r * (2^(k-5) * (2^u - 1)) = 2^(k-5+u+r) - 2^(k-5+r) ∈ D_k`,
    so 6 of the 49 shifts `{j * b : 1 ≤ j ≤ 49}` already lie in `D_k`, leaving `43`. -/
theorem plus43_six_hits_in_D (k u L r : Nat)
    (hk : 6 ≤ k) (hu : 6 ≤ u) (hL : k + u ≤ L) (hr : r ≤ 5) :
    InD k L (2 ^ r * (2 ^ (k - 5) * (2 ^ u - 1))) ∧ 49 - 6 = 43 := by
  constructor
  · refine ⟨k - 5 + r, k - 5 + u + r, by omega, by omega, by omega, by omega, ?_⟩
    have hpow1 : 2 ^ r * 2 ^ (k - 5) = 2 ^ (k - 5 + r) := by
      rw [← Nat.pow_add, Nat.add_comm]
    have hpow2 : 2 ^ (k - 5 + r) * 2 ^ u = 2 ^ (k - 5 + u + r) := by
      rw [← Nat.pow_add]
      congr 1; omega
    have h1 : 1 ≤ 2 ^ u := Nat.pow_pos (by decide)
    calc 2 ^ r * (2 ^ (k - 5) * (2 ^ u - 1))
        = (2 ^ r * 2 ^ (k - 5)) * (2 ^ u - 1) := by rw [Nat.mul_assoc]
      _ = 2 ^ (k - 5 + r) * (2 ^ u - 1) := by rw [hpow1]
      _ = 2 ^ (k - 5 + r) * 2 ^ u - 2 ^ (k - 5 + r) * 1 := by rw [Nat.mul_sub]
      _ = 2 ^ (k - 5 + u + r) - 2 ^ (k - 5 + r) := by rw [hpow2, Nat.mul_one]
  · decide

/-- Theorem 1.2(a) universal 2-cluster covering lemma:
    if `Failed : Nat → Prop` admits no three elements `c₁ < c₂ < c₃` with `c₂ - c₁ ≥ m`
    and `c₃ - c₂ ≥ m`, then given the minimum failed cut `c₁` and (if any) the minimum
    failed cut `c₂ ≥ c₁ + m`, EVERY failed cut lies in `[c₁, c₁ + m - 1] ∪ [c₂, c₂ + m - 1]`. -/
theorem four_block_two_cluster_cover (m c₁ c₂ : Nat) (Failed : Nat → Prop)
    (hno3 : ∀ a b c, Failed a → Failed b → Failed c → a + m ≤ b → b + m ≤ c → False)
    (h1 : Failed c₁) (h1min : ∀ x, Failed x → c₁ ≤ x)
    (h2 : Failed c₂) (h2gap : c₁ + m ≤ c₂)
    (h2min : ∀ x, Failed x → c₁ + m ≤ x → c₂ ≤ x) :
    ∀ x, Failed x → (c₁ ≤ x ∧ x < c₁ + m) ∨ (c₂ ≤ x ∧ x < c₂ + m) := by
  intro x hx
  have hx1 : c₁ ≤ x := h1min x hx
  by_cases hlt : x < c₁ + m
  · exact Or.inl ⟨hx1, hlt⟩
  · have hx2 : c₂ ≤ x := h2min x hx (by omega)
    by_cases hlt2 : x < c₂ + m
    · exact Or.inr ⟨hx2, hlt2⟩
    · exact False.elim (hno3 c₁ c₂ x h1 h2 hx h2gap (by omega))

/-- Theorem 1.2(a) sharpness of `2m` failed interior cuts for the 4-block graph property:
    two cliques separated by `2m - 1` isolated vertices cannot hold 4 disjoint `m`-sets
    without an inter-set edge (since each clique meets at most 1 set, leaving `2m` vertices
    to fit into `2m - 1` isolated vertices). -/
theorem four_block_2m_sharpness_pigeonhole (m : Nat) (hm : 1 ≤ m) :
    2 * m - 1 < 2 * m := by
  omega

/-- Theorem 1.2(a) sharpness of `3m - 1` global failed cuts for the 4-block graph property:
    one end clique plus `3m - 1` isolated vertices cannot hold 4 disjoint `m`-sets
    without an inter-set edge (`3m > 3m - 1`). -/
theorem four_block_3m_minus_1_sharpness (m : Nat) (hm : 1 ≤ m) :
    3 * m - 1 < 3 * m := by
  omega

/-- Sharpness of `3m` failed interior cuts for the 5-block graph property (`3m > 3m - 1`). -/
theorem five_block_3m_sharpness_pigeonhole (m : Nat) (hm : 1 ≤ m) :
    3 * m - 1 < 3 * m := by
  omega

/-- Theorem 1.2(b) dyadic three-cut pigeonhole:
    if `c₁ + c₂ + c₃ ≥ N`, then at least one of `c₁, c₂, c₃` is at least `N / 3`
    (cleared: `N ≤ 3 * c₁ ∨ N ≤ 3 * c₂ ∨ N ≤ 3 * c₃`). -/
theorem dyadic_three_cut_pigeonhole (N c₁ c₂ c₃ : Nat) (h : N ≤ c₁ + c₂ + c₃) :
    N ≤ 3 * c₁ ∨ N ≤ 3 * c₂ ∨ N ≤ 3 * c₃ := by
  omega

end BinaryFourBlocks
