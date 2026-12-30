/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.NumberTheory.LogarithmicRigidity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Data.Nat.Factorization.Induction

@[expose] public section

namespace MathlibExt.NumberTheory.AdditiveFunctionBoundedDifferences

open Filter Topology

variable {f : ℕ → ℝ}

/-- An additive function on the positive integers vanishes at `1`. -/
private theorem map_one_eq_zero
    (hf : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a + f b) : f 1 = 0 := by
  have h := hf 1 1 one_pos one_pos (Nat.coprime_one_left 1)
  simp only [mul_one] at h
  linarith

/-- The squares bound: an additive function with differences bounded by `c` satisfies
`|f (n ^ 2) - 2 f n| ≤ 6 c` for every `n ≥ 1`. -/
private theorem abs_map_sq_sub_two_mul_le
    (hf : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a + f b) {c : ℝ}
    (hc : ∀ n : ℕ, 0 < n → |f (n + 1) - f n| < c) (n : ℕ) (hn : 0 < n) :
    |f (n ^ 2) - 2 * f n| ≤ 6 * c := by
  have hc0 : 0 < c := lt_of_le_of_lt (abs_nonneg _) (hc 1 one_pos)
  have hodd : ∀ k : ℕ, Odd k → |f ((k + 1) ^ 2) - 2 * f (k + 1)| < 3 * c := by
    intro k hk
    have hk0 : 0 < k := hk.pos
    have hcop : Nat.Coprime k (k + 2) := by
      rw [show k + 2 = 2 + k by omega, Nat.coprime_add_self_right]
      exact Nat.coprime_two_right.mpr hk
    have h1 := hf k (k + 2) hk0 (by omega) hcop
    have h2 := hc (k * (k + 2)) (Nat.mul_pos hk0 (by omega))
    have h3 := hc k hk0
    have h4 := hc (k + 1) (by omega)
    rw [show k + 1 + 1 = k + 2 by omega] at h4
    rw [show (k + 1) ^ 2 = k * (k + 2) + 1 by ring]
    rw [abs_lt] at h2 h3 h4 ⊢
    constructor <;> linarith
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hn'
  · have h := hodd (m + m - 1) ⟨m - 1, by omega⟩
    rw [show m + m - 1 + 1 = m + m by omega] at h
    linarith
  · have h2n := hodd (2 * n - 1) ⟨n - 1, by omega⟩
    rw [show 2 * n - 1 + 1 = 2 * n by omega] at h2n
    have h2 := hodd 1 odd_one
    have hcop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hn'
    have hsq := hf 4 (n ^ 2) (by norm_num) (pow_pos hn 2)
      (by simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using Nat.Coprime.pow 2 2 hcop)
    have hlin := hf 2 n two_pos hn hcop
    rw [show (2 * n) ^ 2 = 4 * n ^ 2 by ring, hsq, hlin] at h2n
    norm_num at h2
    rw [abs_lt] at h2 h2n
    rw [abs_le]
    constructor <;> linarith

private abbrev OnCoprimes (f : ℕ → ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a + f b

private abbrev Steps (f : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → |f (n + 1) - f n| < C

private theorem homogenize (hf : OnCoprimes f) {C : ℝ} (hc : Steps f C) :
    ∃ g : ℕ → ℝ, OnCoprimes g ∧ Steps g (13 * C) ∧
      (∀ n : ℕ, 0 < n → g (n ^ 2) = 2 * g n) ∧ ∀ n : ℕ, 0 < n → |f n - g n| ≤ 6 * C := by
  let u (n j : ℕ) := f (n ^ 2 ^ j) / 2 ^ j
  have hstep (n : ℕ) (hn : 0 < n) (j : ℕ) :
      dist (u n j) (u n (j + 1)) ≤ 6 * C / 2 / 2 ^ j := by
    have h := abs_map_sq_sub_two_mul_le hf hc (n ^ 2 ^ j) (pow_pos hn _)
    rw [← pow_mul, ← pow_succ] at h
    rw [Real.dist_eq, abs_sub_comm, show u n (j + 1) - u n j =
        (f (n ^ 2 ^ (j + 1)) - 2 * f (n ^ 2 ^ j)) / 2 / 2 ^ j by
      unfold u
      field_simp
      ring, abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    gcongr
  have hex (n : ℕ) : ∃ y : ℝ, 0 < n → Tendsto (u n) atTop (𝓝 y) := by
    by_cases hn : 0 < n
    · obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (hstep n hn))
      exact ⟨y, fun _ => hy⟩
    exact ⟨0, fun h => (hn h).elim⟩
  choose g hg using hex
  have hbound (n : ℕ) (hn : 0 < n) : |f n - g n| ≤ 6 * C := by
    simpa [Real.dist_eq, u] using dist_le_of_le_geometric_two_of_tendsto₀ (hstep n hn) (hg n hn)
  refine ⟨g, ?_, ?_, ?_, hbound⟩
  · intro a b ha hb hab
    apply tendsto_nhds_unique (hg (a * b) (by positivity))
    refine ((hg a ha).add (hg b hb)).congr fun j => ?_
    simp only [u, mul_pow, hf _ _ (pow_pos ha _) (pow_pos hb _) (hab.pow _ _), add_div]
  · intro n hn
    have h := hc n hn
    have h₁ := hbound (n + 1) (by omega)
    have h₂ := hbound n hn
    rw [abs_lt] at h ⊢
    rw [abs_le] at h₁ h₂
    constructor <;> linarith
  · intro n hn
    apply tendsto_nhds_unique (hg _ (pow_pos hn _))
    refine (((hg n hn).comp (tendsto_add_atTop_nat 1)).const_mul 2).congr fun j => ?_
    simp only [Function.comp_apply, u, ← pow_mul, pow_succ' (2 : ℕ), pow_succ' (2 : ℝ)]
    field_simp

private theorem steps_add {C : ℝ} (hc : Steps f C) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    |f (n + k) - f n| ≤ k * C := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.cast_succ, abs_le]
    have h := hc (n + k) (by omega)
    rw [abs_lt] at h
    rw [abs_le] at ih
    constructor <;> linarith

private theorem cube_estimate (hf : OnCoprimes f) {C : ℝ} (hc : Steps f C)
    (hs : ∀ n : ℕ, 0 < n → f (n ^ 2) = 2 * f n) (n : ℕ) (hn : 0 < n) (h3 : ¬3 ∣ n + 1) :
    |f (n ^ 3) - 3 * f n| ≤ 13 * C := by
  let q := n ^ 2 + 1 - n
  have hq : q + n = n ^ 2 + 1 := Nat.sub_add_cancel (by nlinarith)
  have hq0 : 0 < q := by nlinarith
  have hfac : (n + 1) * q = n ^ 3 + 1 := by nlinarith [congrArg (n * ·) hq]
  have h4 : 4 * q = (2 * n - 1) ^ 2 + 3 := by
    have hh : 2 * n - 1 + 1 = 2 * n := by omega
    nlinarith [congrArg (· ^ 2) hh]
  have hco : Nat.Coprime (n + 1) q := by
    rw [← Nat.coprime_add_mul_right_right _ _ 3,
      show q + 3 * (n + 1) = 3 + (n + 1) * (n + 1) by nlinarith,
      Nat.coprime_add_mul_left_right, Nat.coprime_comm]
    exact (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3
  have hodd : Nat.Coprime 2 q := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro hd
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, show (k + k) ^ 2 = 4 * k ^ 2 by ring] at hq
      omega
    · rw [hk, show (2 * k + 1) ^ 2 = 4 * k ^ 2 + 4 * k + 1 by ring] at hq
      omega
  have h₁ := hc (n ^ 3) (by positivity)
  rw [← hfac, hf _ _ (by omega) hq0 hco] at h₁
  have h₂ := hc n hn
  have h₃ := steps_add hc (pow_pos (by omega : 0 < 2 * n - 1) 2) 3
  rw [← h4, hf 4 q (by decide) hq0 (hodd.pow_left 2), show (4 : ℕ) = 2 ^ 2 by decide,
    hs _ two_pos, hs _ (by omega), Nat.cast_ofNat] at h₃
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℕ, k ≤ 1 ∧ Odd (n + k) := by
    rcases Nat.even_or_odd n with ⟨a, ha⟩ | ha
    · exact ⟨1, le_rfl, a, by omega⟩
    exact ⟨0, by decide, by simpa using ha⟩
  have h₄ := steps_add hc (show 0 < 2 * n - 1 by omega) (2 * k + 1)
  rw [show 2 * n - 1 + (2 * k + 1) = 2 * (n + k) by omega,
    hf _ _ two_pos (by omega) (Nat.coprime_two_left.mpr hk')] at h₄
  have h₅ := steps_add hc hn k
  have h₀ := (abs_nonneg _).trans_lt h₁
  have h₆ : (k : ℝ) * C ≤ C := mul_le_of_le_one_left h₀.le (by exact_mod_cast hk)
  rw [abs_lt] at h₁ h₂
  rw [abs_le] at h₃ h₄ h₅ ⊢
  push_cast at h₄
  constructor <;> linarith

private theorem map_cube (hf : OnCoprimes f) {C : ℝ} (hc : Steps f C)
    (hs : ∀ n : ℕ, 0 < n → f (n ^ 2) = 2 * f n) (n : ℕ) (hn : 0 < n) :
    f (n ^ 3) = 3 * f n := by
  let d (x : ℕ) := f (x ^ 3) - 3 * f x
  have hsq (x : ℕ) (hx : 0 < x) : d (x ^ 2) = 2 * d x := by
    unfold d
    rw [← pow_mul, mul_comm 2 3, pow_mul, hs _ (pow_pos hx _), hs x hx]
    ring
  have hb (x : ℕ) (hx : 0 < x) : |d (x ^ 2)| ≤ 13 * C := by
    apply cube_estimate hf hc hs _ (by positivity)
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
    have := Nat.mod_lt x (by decide : 0 < 3)
    interval_cases x % 3 <;> decide
  by_contra hne
  have hp : 0 < |d n| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (13 * C / |d n|) (by norm_num : (1 : ℝ) < 2)
  have he (j : ℕ) : d (n ^ 2 ^ j) = 2 ^ j * d n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ (2 : ℕ), pow_mul, hsq _ (by positivity), ih, pow_succ]
      ring
  have hh := hb (n ^ 2 ^ k) (by positivity)
  rw [hsq _ (by positivity), he, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
  have h0 := (abs_nonneg _).trans_lt (hc 1 one_pos)
  linarith [(div_lt_iff₀ hp).mp hk]

private theorem dense_scales : Dense (AddSubgroup.closure {Real.log 2, Real.log 3} : Set ℝ) := by
  rw [dense_addSubgroupClosure_pair_iff]
  rintro ⟨r, hr⟩
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h₃ := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have hd := r.den_pos
  rw [Rat.cast_def, div_eq_div_iff (by positivity) h₃.ne'] at hr
  have hn : 0 < (r.num : ℝ) := pos_of_mul_pos_left (hr.symm ▸ by positivity) h₃.le
  have he : (2 : ℝ) ^ r.den = 3 ^ r.num.toNat := by
    apply Real.log_injOn_pos (by change (0 : ℝ) < _; positivity) (by change (0 : ℝ) < _; positivity)
    rw [Real.log_pow, Real.log_pow, ← Int.cast_natCast r.num.toNat,
      Int.toNat_of_nonneg (by exact_mod_cast hn.le)]
    linarith
  have hn' : (2 : ℕ) ^ r.den = 3 ^ r.num.toNat := by exact_mod_cast he
  have hh := dvd_pow_self (2 : ℕ) hd.ne'
  rw [hn'] at hh
  exact (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hh)

private theorem linear_of_two_three (u : ℕ → ℝ) (h₂ : ∀ n, u (2 * n) = 2 * u n)
    (h₃ : ∀ n, u (3 * n) = 3 * u n) {C : ℝ} (hc : Steps u C) (n : ℕ) (hn : 0 < n) :
    u n = n * u 1 := by
  let S (a : ℕ) := 0 < a ∧ ∀ k : ℕ, u (a * k) = a * u k
  have h1 : S 1 := ⟨one_pos, by simp⟩
  have hmul {a b : ℕ} (ha : S a) (hb : S b) : S (a * b) := by
    refine ⟨Nat.mul_pos ha.1 hb.1, fun k => ?_⟩
    rw [mul_assoc, ha.2, hb.2, Nat.cast_mul, mul_assoc]
  have hrepr (x : ℝ) (hx : x ∈ AddSubgroup.closure {Real.log 2, Real.log 3}) :
      ∃ a b : ℕ, S a ∧ S b ∧ x = Real.log a - Real.log b := by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases (by simpa using hx : x = Real.log 2 ∨ x = Real.log 3) with rfl | rfl
      · exact ⟨2, 1, ⟨two_pos, by simpa using h₂⟩, h1, by simp⟩
      · exact ⟨3, 1, ⟨by decide, by simpa using h₃⟩, h1, by simp⟩
    | zero => exact ⟨1, 1, h1, h1, by simp⟩
    | add x y _ _ ih ih' =>
      obtain ⟨a, b, ha, hb, rfl⟩ := ih
      obtain ⟨c, d, hc, hd, rfl⟩ := ih'
      refine ⟨a * c, b * d, hmul ha hc, hmul hb hd, ?_⟩
      have := ha.1; have := hb.1; have := hc.1; have := hd.1
      rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      ring
    | neg x _ ih =>
      obtain ⟨a, b, ha, hb, rfl⟩ := ih
      exact ⟨b, a, hb, ha, by ring⟩
  by_contra hne
  have hpos : 0 < |n * u 1 - u n| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hc0 := (abs_nonneg _).trans_lt (hc 1 one_pos)
  let ε := |n * u 1 - u n| / (C + |u 1|)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨x, hx, hl, hr⟩ := dense_scales.exists_between
    (Real.log_lt_log (by positivity : (0 : ℝ) < n) (lt_add_of_pos_right (n : ℝ) hε))
  obtain ⟨a, b, ha, hb, rfl⟩ := hrepr _ hx
  have ha0 := ha.1; have hb0 := hb.1
  rw [← Real.log_div (by positivity) (by positivity), Real.log_lt_log_iff (by positivity)
    (by positivity), lt_div_iff₀ (by positivity)] at hl
  rw [← Real.log_div (by positivity) (by positivity), Real.log_lt_log_iff (by positivity)
    (by positivity), div_lt_iff₀ (by positivity)] at hr
  have hab : b * n ≤ a := by rw [mul_comm]; exact_mod_cast hl.le
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  have h := steps_add hc (Nat.mul_pos hb0 hn) k
  rw [hb.2, show u (b * n + k) = ((b * n + k : ℕ) : ℝ) * u 1 by simpa using ha.2 1] at h
  push_cast at h hr
  have h' : (b : ℝ) * |n * u 1 - u n| ≤ k * (C + |u 1|) := by
    rw [← abs_of_pos (show (0 : ℝ) < b by positivity), ← abs_mul,
      show (b : ℝ) * (n * u 1 - u n) = (b * n + k) * u 1 - b * u n - k * u 1 by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ k by positivity), mul_add]
    exact add_le_add_left h _
  have hlt : (k : ℝ) < ε * b := by linarith
  rw [show ε * b = b * |n * u 1 - u n| / (C + |u 1|) by unfold ε; ring,
    lt_div_iff₀ (by positivity)] at hlt
  exact hlt.not_ge h'

private theorem map_power (hf : OnCoprimes f) {C : ℝ} (hc : Steps f C)
    (hs : ∀ n : ℕ, 0 < n → f (n ^ 2) = 2 * f n) (p : ℕ) (hp : 0 < p) (k : ℕ) :
    f (p ^ k) = k * f p := by
  by_cases hk : k = 0
  · simp [hk, map_one_eq_zero hf]
  let u (i : ℕ) := f (p ^ i)
  have hu₂ (n : ℕ) : u (2 * n) = 2 * u n := by
    unfold u
    rw [mul_comm 2, pow_mul, hs _ (by positivity)]
  have hu₃ (n : ℕ) : u (3 * n) = 3 * u n := by
    unfold u
    rw [mul_comm 3, pow_mul, map_cube hf hc hs _ (by positivity)]
  have hu : Steps u (p * C + C + |f p|) := by
    intro n hn
    have h₁ := steps_add hc (pow_pos hp (n + 1)) p
    have h₂ := hc _ (pow_pos hp n)
    have hcop : Nat.Coprime p (p ^ n + 1) := by
      rw [show p ^ n + 1 = 1 + p * p ^ (n - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hn, add_comm], Nat.coprime_add_mul_left_right]
      exact Nat.coprime_one_right _
    rw [show p ^ (n + 1) + p = p * (p ^ n + 1) by ring,
      hf _ _ hp (by positivity) hcop] at h₁
    unfold u
    rw [abs_le] at h₁
    rw [abs_lt] at h₂ ⊢
    constructor <;> linarith [le_abs_self (f p), neg_le_abs (f p)]
  simpa [u] using linear_of_two_three u hu₂ hu₃ hu k (Nat.pos_of_ne_zero hk)

private abbrev OnProducts (f : ℕ → ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b

private theorem complete_of_square (hf : OnCoprimes f) {C : ℝ} (hc : Steps f C)
    (hs : ∀ n : ℕ, 0 < n → f (n ^ 2) = 2 * f n) : OnProducts f := by
  have hp (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 0 < n) : f (p * n) = f p + f n := by
    have hpow := map_power hf hc hs p hp.pos
    obtain ⟨m, hm⟩ := Nat.ordProj_dvd n p
    have hm0 : 0 < m := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq _ hm.symm) hn
    have hcop : Nat.Coprime p m := by
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      apply Nat.pow_succ_factorization_not_dvd hn.ne' hp
      rw [pow_succ]
      exact dvd_trans (Nat.mul_dvd_mul_left (p ^ n.factorization p) hd) (dvd_of_eq hm.symm)
    have hp0 := hp.pos
    change n = p ^ n.factorization p * m at hm
    rw [hm, ← mul_assoc, ← pow_succ', hf _ _ (by positivity) hm0 (hcop.pow_left _),
      hf _ _ (by positivity) hm0 (hcop.pow_left _), hpow, hpow, Nat.cast_succ]
    ring
  intro a b ha hb
  induction a using induction_on_primes with
  | zero => omega
  | one => simp [map_one_eq_zero hf]
  | prime_mul p a hp' ih =>
    have ha' : 0 < a := Nat.pos_of_ne_zero (right_ne_zero_of_mul ha.ne')
    rw [mul_assoc, hp p hp' _ (by positivity), hp p hp' a ha', ih ha', add_assoc]

end MathlibExt.NumberTheory.AdditiveFunctionBoundedDifferences

open MathlibExt.NumberTheory.AdditiveFunctionBoundedDifferences

namespace MathlibExt.NumberTheory.AdditiveFunctionBoundedDifferencesErdosProblem491Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #491, https://www.erdosproblems.com/491 (status
PROVED). UnsolvedMath record UM-30006898 (`EP-491`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`f` lives on the positive integers (`f 0` is unconstrained); additivity is for coprime `a, b ≥ 1`;
`O(1)` is one bound `C` for all `n ≥ 1`. Compared with the formal-conjectures statement
`ErdosProblems/491.lean` (equivalent; it states `O(1)` with `=O[atTop]`; no code imported).
-/

/-- Erdős Problem 491: if `f` is additive on the positive integers (`f (a b) = f a + f b` for
coprime `a, b`) and `|f (n + 1) - f n| < c` for all `n ≥ 1`, then `f n = c' log n + O(1)`. -/
def boundedDifferenceAdditiveIsLog : Prop :=
  ∀ f : ℕ → ℝ, (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a + f b) →
    (∃ c : ℝ, ∀ n : ℕ, 0 < n → |f (n + 1) - f n| < c) →
      ∃ c' C : ℝ, ∀ n : ℕ, 0 < n → |f n - c' * Real.log n| ≤ C

/--
Resolved true: Wirsing proved that an additive function with bounded differences `f(n + 1) - f(n)`
is `c' log n + O(1)`. Source: T. F. Bloom, Erdős Problems, Problem #491,
https://www.erdosproblems.com/491 (status PROVED); resolution: E. Wirsing, A characterization of log
n as an additive arithmetic function, Symposia Math. (1970), 45-57, erdosproblems.com/491: true,
proved by Wirsing, https://www.erdosproblems.com/491.
-/
public theorem boundedDifferenceAdditiveIsLog_holds : boundedDifferenceAdditiveIsLog := by
  intro f hf ⟨c, hc⟩
  obtain ⟨g, hg, hc', hs, hb⟩ := homogenize hf hc
  obtain ⟨A, hA⟩ := log_of_complete (complete_of_square hg hc' hs) hc'
  exact ⟨A, 6 * c, fun n hn => hA n hn ▸ hb n hn⟩

end MathlibExt.NumberTheory.AdditiveFunctionBoundedDifferencesErdosProblem491Wanted
