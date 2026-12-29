/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Real points of a ring with a distinguished subring and a pseudo-uniformizer

Let `D` be a subring of a commutative ring `A` and let `t : A`. The set `realPoints D t` consists of
the valuations of `A` with nonnegative real values which are at most `1` on `D` and take the value
`1 / 2` at `t`.

* `exists_real_valuation` coarsens a valuation of arbitrary rank to a real one, when `t` has nonzero
  value less than `1` and every element has value at most `1` after multiplication by some power of
  `t`.
* `exists_valuationSubring_of_not_isIntegral` separates an element which is not integral over `D`
  from `D` by a valuation subring of a field.
* `isIntegral_of_realPoints` and `sq_mul_mem_of_realPoints` bound the elements which have value at
  most `1` at every real point.
-/

@[expose] public section

open NNReal

namespace MathlibExt.AlgebraicGeometry.PerfectoidVDescent

/-- If `a < b` are nonnegative real numbers, then there is a rational number `q` with
`a < (1 / 2) ^ q` and `(1 / 2) ^ q < b`. -/
theorem exists_rat_rpow_btwn {a b : ℝ≥0} (hab : a < b) :
    ∃ q : ℚ, a < (1 / 2 : ℝ≥0) ^ (q : ℝ) ∧ (1 / 2 : ℝ≥0) ^ (q : ℝ) < b := by
  have hb : 0 < b := lt_of_le_of_lt zero_le hab
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  have hc : 0 < c := lt_of_le_of_lt zero_le hac
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hlog : Real.logb (1 / 2) b < Real.logb (1 / 2) c :=
    Real.logb_lt_logb_of_base_lt_one hhalf hhalf1 (by exact_mod_cast hc) (by exact_mod_cast hcb)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlog
  refine ⟨q, hac.trans ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe, NNReal.coe_rpow]
    push_cast
    have := (Real.lt_logb_iff_rpow_lt_of_base_lt_one hhalf hhalf1 (x := q)
      (by exact_mod_cast hc : (0 : ℝ) < c)).1 hq2
    simpa using this
  · rw [← NNReal.coe_lt_coe, NNReal.coe_rpow]
    push_cast
    have := (Real.logb_lt_iff_lt_rpow_of_base_lt_one hhalf hhalf1 (y := q)
      (by exact_mod_cast hb : (0 : ℝ) < b)).1 hq1
    simpa using this

-- Two rational numbers have a common denominator.
private theorem exists_common_den (q r : ℚ) :
    ∃ (n : ℕ) (a b : ℤ), 0 < n ∧ q = a / n ∧ r = b / n := by
  refine ⟨q.den * r.den, q.num * r.den, r.num * q.den, Nat.mul_pos q.den_pos r.den_pos, ?_, ?_⟩
  · have h2 : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    push_cast
    rw [mul_div_mul_right _ _ h2, Rat.num_div_den]
  · have h1 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    push_cast
    rw [mul_comm (q.den : ℚ), mul_div_mul_right _ _ h1, Rat.num_div_den]

section Exponents
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- The rational exponents `q = m / n` with `γ ^ n ≤ τ ^ m`. -/
private def exponents (τ γ : Γ) : Set ℚ := {q | γ ^ q.den ≤ τ ^ q.num}

private theorem mem_exponents_iff (τ γ : Γ) {n : ℕ} (hn : 0 < n) (m : ℤ) :
    ((m : ℚ) / n) ∈ exponents τ γ ↔ γ ^ n ≤ τ ^ m := by
  set q : ℚ := (m : ℚ) / n with hq
  have hcross : q.num * n = m * q.den := by
    have h1 : (q.num : ℚ) / q.den = m / n := by rw [Rat.num_div_den]
    have h2 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have h3 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [div_eq_div_iff h2 h3] at h1
    exact_mod_cast h1
  have e1 : (γ ^ q.den) ^ n = (γ ^ n) ^ q.den := by rw [← pow_mul, ← pow_mul, mul_comm]
  have e2 : (τ ^ q.num) ^ n = (τ ^ m) ^ q.den := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, hcross]
  change γ ^ q.den ≤ τ ^ q.num ↔ _
  rw [← pow_le_pow_iff_left₀ zero_le zero_le hn.ne', e1, e2,
    pow_le_pow_iff_left₀ zero_le zero_le q.den_nz]

variable {τ : Γ} (hτ : τ ≠ 0) (hτ1 : τ < 1)
include hτ hτ1

private theorem zpow_le_zpow_iff {m n : ℤ} : τ ^ m ≤ τ ^ n ↔ n ≤ m := by
  have h0 : 0 < τ := zero_lt_iff.mpr hτ
  exact zpow_le_zpow_iff_right_of_lt_one₀ h0 hτ1

omit hτ1 in
private theorem add_mem_exponents {γ δ : Γ} {q r : ℚ} (hq : q ∈ exponents τ γ)
    (hr : r ∈ exponents τ δ) : q + r ∈ exponents τ (γ * δ) := by
  obtain ⟨n, a, b, hn, rfl, rfl⟩ := exists_common_den q r
  rw [mem_exponents_iff _ _ hn] at hq hr
  have : (a : ℚ) / n + b / n = ((a + b : ℤ) : ℚ) / n := by push_cast; ring
  rw [this, mem_exponents_iff _ _ hn, mul_pow, zpow_add₀ hτ]
  exact mul_le_mul' hq hr

omit hτ1 in
private theorem add_notMem_exponents {γ δ : Γ} {q r : ℚ} (hq : q ∉ exponents τ γ)
    (hr : r ∉ exponents τ δ) : q + r ∉ exponents τ (γ * δ) := by
  obtain ⟨n, a, b, hn, rfl, rfl⟩ := exists_common_den q r
  rw [mem_exponents_iff _ _ hn, not_le] at hq hr
  have : (a : ℚ) / n + b / n = ((a + b : ℤ) : ℚ) / n := by push_cast; ring
  rw [this, mem_exponents_iff _ _ hn, mul_pow, zpow_add₀ hτ, not_le]
  exact mul_lt_mul'' hq hr zero_le zero_le

omit hτ hτ1 in
/-- The real number attached to `γ` when `τ` is given absolute value `1 / 2`. -/
private noncomputable def realValue (τ γ : Γ) : ℝ≥0 :=
  sInf ((fun q : ℚ ↦ (1 / 2 : ℝ≥0) ^ (q : ℝ)) '' exponents τ γ)

omit hτ hτ1 in
private theorem realValue_le {γ : Γ} {q : ℚ} (hq : q ∈ exponents τ γ) :
    realValue τ γ ≤ (1 / 2 : ℝ≥0) ^ (q : ℝ) :=
  csInf_le (OrderBot.bddBelow _) ⟨q, hq, rfl⟩

omit hτ hτ1 in
private theorem half_rpow_le_iff {x y : ℝ} : (1 / 2 : ℝ≥0) ^ x ≤ (1 / 2 : ℝ≥0) ^ y ↔ y ≤ x :=
by
  rw [← NNReal.coe_le_coe, NNReal.coe_rpow, NNReal.coe_rpow]
  push_cast
  exact Real.rpow_le_rpow_left_iff_of_base_lt_one (by norm_num) (by norm_num)

omit hτ hτ1 in
private theorem realValue_mono {γ δ : Γ} (h : γ ≤ δ) (hne : (exponents τ δ).Nonempty) :
    realValue τ γ ≤ realValue τ δ := by
  refine csInf_le_csInf (OrderBot.bddBelow _) (hne.image _) (Set.image_mono ?_)
  intro q hq
  exact (pow_le_pow_left' h _).trans hq

omit hτ hτ1 in
private theorem realValue_lt_iff {γ : Γ} (hne : (exponents τ γ).Nonempty) {b : ℝ≥0} :
    realValue τ γ < b ↔ ∃ q ∈ exponents τ γ, (1 / 2 : ℝ≥0) ^ (q : ℝ) < b := by
  rw [realValue, csInf_lt_iff (OrderBot.bddBelow _) (hne.image _)]
  simp

omit hτ1 in
private theorem realValue_mul {γ δ : Γ} (hγ : (exponents τ γ).Nonempty)
    (hδ : (exponents τ δ).Nonempty) :
    realValue τ (γ * δ) = realValue τ γ * realValue τ δ := by
  obtain ⟨q0, hq0⟩ := hγ
  obtain ⟨r0, hr0⟩ := hδ
  have hγδ : (exponents τ (γ * δ)).Nonempty := ⟨_, add_mem_exponents hτ hq0 hr0⟩
  apply le_antisymm
  · have h1 : ∀ ε : Γ, realValue τ ε =
        ⨅ q : exponents τ ε, (1 / 2 : ℝ≥0) ^ ((q : ℚ) : ℝ) := fun ε ↦ sInf_image'
    have : Nonempty (exponents τ γ) := ⟨⟨q0, hq0⟩⟩
    have : Nonempty (exponents τ δ) := ⟨⟨r0, hr0⟩⟩
    rw [h1 γ, h1 δ]
    refine NNReal.le_iInf_mul fun q ↦ NNReal.le_mul_iInf fun r ↦ ?_
    rw [← NNReal.rpow_add (by norm_num), ← Rat.cast_add]
    exact realValue_le (add_mem_exponents hτ q.2 r.2)
  · by_contra hlt
    rw [not_le, realValue_lt_iff hγδ] at hlt
    obtain ⟨r, hr, hlt⟩ := hlt
    have hδ0 : 0 < realValue τ δ := by
      rcases (zero_le : 0 ≤ realValue τ δ).eq_or_lt with h | h
      · rw [← h, mul_zero] at hlt; exact absurd hlt (not_lt.2 zero_le)
      · exact h
    have h1 : (1 / 2 : ℝ≥0) ^ (r : ℝ) / realValue τ δ < realValue τ γ := by
      rwa [div_lt_iff₀ hδ0]
    obtain ⟨q, hq1, hq2⟩ := exists_rat_rpow_btwn h1
    have hq : q ∉ exponents τ γ := fun h ↦ absurd (realValue_le h) (not_le.2 hq2)
    have hrq : r - q ∉ exponents τ δ := by
      intro h
      have h2 := realValue_le h
      rw [div_lt_iff₀ hδ0] at hq1
      have h3 : (1 / 2 : ℝ≥0) ^ (r : ℝ) =
          (1 / 2 : ℝ≥0) ^ (q : ℝ) * (1 / 2 : ℝ≥0) ^ ((r - q : ℚ) : ℝ) := by
        rw [← NNReal.rpow_add (by norm_num)]; congr 1; push_cast; ring
      rw [h3] at hq1
      exact absurd (mul_le_mul_right h2 ((1 / 2 : ℝ≥0) ^ (q : ℝ))) (not_le.2 hq1)
    have := add_notMem_exponents hτ hq hrq
    rw [add_sub_cancel] at this
    exact this hr

private theorem realValue_self : realValue τ τ = 1 / 2 := by
  apply le_antisymm
  · have h : (1 : ℚ) ∈ exponents τ τ := by simp [exponents]
    simpa using realValue_le h
  · refine le_csInf ⟨_, 1, by simp [exponents], rfl⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    have h1 : τ ^ (q.den : ℤ) ≤ τ ^ q.num := by simpa [exponents] using hq
    rw [zpow_le_zpow_iff hτ hτ1] at h1
    have h2 : q ≤ 1 := by
      rw [← Rat.num_div_den q, div_le_one (by exact_mod_cast q.den_pos)]
      exact_mod_cast h1
    have h3 := half_rpow_le_iff (x := 1) (y := q)
    rw [NNReal.rpow_one] at h3
    exact h3.2 (by exact_mod_cast h2)

private theorem realValue_one : realValue τ 1 = 1 := by
  apply le_antisymm
  · have h : (0 : ℚ) ∈ exponents τ 1 := by simp [exponents]
    simpa using realValue_le h
  · refine le_csInf ⟨_, 0, by simp [exponents], rfl⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    have h1 : τ ^ (0 : ℤ) ≤ τ ^ q.num := by simpa [exponents] using hq
    rw [zpow_le_zpow_iff hτ hτ1] at h1
    have h2 : q ≤ 0 := Rat.num_nonpos.1 h1
    have h3 := half_rpow_le_iff (x := 0) (y := q)
    rw [NNReal.rpow_zero] at h3
    exact h3.2 (by exact_mod_cast h2)

omit hτ hτ1 in
private theorem realValue_zero : realValue τ 0 = 0 := by
  have h : ∀ q : ℚ, q ∈ exponents τ 0 := fun q ↦ by
    change (0 : Γ) ^ q.den ≤ _
    rw [zero_pow q.den_nz]
    exact zero_le
  by_contra hne
  obtain ⟨q, -, hq⟩ := exists_rat_rpow_btwn (pos_iff_ne_zero.2 hne)
  exact absurd (realValue_le (h q)) (not_le.2 hq)

omit hτ1 in
private theorem exponents_nonempty {γ : Γ} {m : ℕ} (h : τ ^ m * γ ≤ 1) :
    (exponents τ γ).Nonempty := by
  refine ⟨((-m : ℤ) : ℚ) / (1 : ℕ), ?_⟩
  rw [mem_exponents_iff _ _ one_pos, pow_one, zpow_neg, zpow_natCast]
  have h0 : 0 < τ ^ m := zero_lt_iff.mpr (pow_ne_zero _ hτ)
  rwa [← one_div, le_div_iff₀ h0, mul_comm]

end Exponents

section Valuation
variable {A Γ : Type*} [CommRing A] [LinearOrderedCommGroupWithZero Γ]

/-- Let `v` be a valuation on a commutative ring `A` and let `t : A` satisfy `v t ≠ 0` and
`v t < 1`. Suppose that for every `a : A` there is a natural number `m` with `v (t ^ m * a) ≤ 1`.
Then there is a valuation `w` on `A` with nonnegative real values such that `w t = 1 / 2` and
`w a ≤ w b` whenever `v a ≤ v b`. -/
theorem exists_real_valuation (v : Valuation A Γ) (t : A) (h0 : v t ≠ 0) (h1 : v t < 1)
    (hb : ∀ a, ∃ m : ℕ, v (t ^ m * a) ≤ 1) :
    ∃ w : Valuation A ℝ≥0, w t = 1 / 2 ∧ ∀ a b, v a ≤ v b → w a ≤ w b := by
  have hne : ∀ a, (exponents (v t) (v a)).Nonempty := fun a ↦ by
    obtain ⟨m, hm⟩ := hb a
    rw [map_mul, map_pow] at hm
    exact exponents_nonempty h0 hm
  have hmono : ∀ a b, v a ≤ v b → realValue (v t) (v a) ≤ realValue (v t) (v b) :=
    fun a b h ↦ realValue_mono h (hne b)
  refine ⟨⟨⟨⟨fun a ↦ realValue (v t) (v a), ?_⟩, ?_, ?_⟩, ?_⟩, ?_, hmono⟩
  · simp [realValue_zero]
  · simp [realValue_one h0 h1]
  · intro a b
    simp only [map_mul]
    exact realValue_mul h0 (hne a) (hne b)
  · intro a b
    rcases le_max_iff.1 (v.map_add a b) with h | h
    · exact (hmono _ _ h).trans (le_max_left _ _)
    · exact (hmono _ _ h).trans (le_max_right _ _)
  · exact realValue_self h0 h1

private theorem half_rpow_pow_den (q : ℚ) :
    ((1 / 2 : ℝ≥0) ^ (q : ℝ)) ^ q.den * (1 / 2 : ℝ≥0) ^ (-q.num).toNat =
      (1 / 2 : ℝ≥0) ^ q.num.toNat := by
  have h1 : ((1 / 2 : ℝ≥0) ^ (q : ℝ)) ^ q.den = (1 / 2 : ℝ≥0) ^ q.num := by
    rw [← NNReal.rpow_natCast ((1 / 2) ^ (q : ℝ)), ← NNReal.rpow_mul, ← NNReal.rpow_intCast]
    have : (q : ℝ) * (q.den : ℕ) = q.num := by
      exact_mod_cast Rat.mul_den_eq_num q
    rw [this]
  rw [h1, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 1
  omega

/-- Let `v` be a valuation with nonnegative real values on a commutative ring, let `t` be an element
with `v t = 1 / 2`, and let `q` be a rational number with numerator `m` and denominator `n` in
lowest terms, where `n > 0`. Then `v a ≤ (1 / 2) ^ q` if and only if
`v (a ^ n * t ^ (-m).toNat) ≤ v (t ^ m.toNat)`, for every element `a`. Here `k.toNat` is `k` for an
integer `k ≥ 0` and `0` for `k < 0`. -/
theorem le_rpow_iff {v : Valuation A ℝ≥0} {t : A} (hv : v t = 1 / 2) (a : A) (q : ℚ) :
    v a ≤ (1 / 2 : ℝ≥0) ^ (q : ℝ) ↔ v (a ^ q.den * t ^ (-q.num).toNat) ≤ v (t ^ q.num.toNat) := by
  rw [map_mul, map_pow, map_pow, map_pow, hv, ← half_rpow_pow_den,
    mul_le_mul_iff_left₀ (by positivity), pow_le_pow_iff_left₀ zero_le zero_le q.den_nz]

/-- Let `v` be a valuation with nonnegative real values on a commutative ring, let `t` be an element
with `v t = 1 / 2`, and let `q` be a rational number with numerator `m` and denominator `n` in
lowest terms, where `n > 0`. Then `(1 / 2) ^ q ≤ v a` if and only if
`v (t ^ m.toNat) ≤ v (a ^ n * t ^ (-m).toNat)`, for every element `a`. Here `k.toNat` is `k` for an
integer `k ≥ 0` and `0` for `k < 0`. -/
theorem rpow_le_iff {v : Valuation A ℝ≥0} {t : A} (hv : v t = 1 / 2) (a : A) (q : ℚ) :
    (1 / 2 : ℝ≥0) ^ (q : ℝ) ≤ v a ↔ v (t ^ q.num.toNat) ≤ v (a ^ q.den * t ^ (-q.num).toNat) := by
  rw [map_mul, map_pow, map_pow, map_pow, hv, ← half_rpow_pow_den,
    mul_le_mul_iff_left₀ (by positivity), pow_le_pow_iff_left₀ zero_le zero_le q.den_nz]

/-- Let `v` and `w` be valuations with nonnegative real values on a commutative ring, and let `t` be
an element with `v t = w t = 1 / 2`. If `w a ≤ w b` whenever `v a ≤ v b`, then `w = v`. -/
theorem eq_of_mono {v w : Valuation A ℝ≥0} {t : A} (hv : v t = 1 / 2) (hw : w t = 1 / 2)
    (h : ∀ a b, v a ≤ v b → w a ≤ w b) : w = v := by
  ext1 a
  apply le_antisymm
  · by_contra hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_rpow_btwn (not_le.1 hlt)
    exact absurd ((le_rpow_iff hw a q).2 (h _ _ ((le_rpow_iff hv a q).1 hq1.le))) (not_le.2 hq2)
  · by_contra hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_rpow_btwn (not_le.1 hlt)
    exact absurd ((rpow_le_iff hw a q).2 (h _ _ ((rpow_le_iff hv a q).1 hq2.le))) (not_le.2 hq1)

end Valuation

/-! ### Elements bounded by one at every real point -/

section Bounded
universe u
variable {A : Type u} [CommRing A]

/-- If an element `x` of a commutative ring `A` is not integral over a subring `D`, then there are a
field `K`, a ring homomorphism `φ : A →+* K` and a valuation subring of `K` which contains `φ d` for
every `d ∈ D` but does not contain `φ x`. -/
theorem exists_valuationSubring_of_not_isIntegral (D : Subring A) (x : A)
    (hx : ¬ IsIntegral D x) :
    ∃ (K : Type u) (_ : Field K) (φ : A →+* K) (V : ValuationSubring K),
      (∀ d ∈ D, φ d ∈ V) ∧ φ x ∉ V := by
  classical
  let S : Submonoid A :=
    { carrier := {a | ∃ P : Polynomial D, P.Monic ∧ Polynomial.aeval x P = a}
      one_mem' := ⟨1, Polynomial.monic_one, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
        exact ⟨P * Q, hP.mul hQ, by simp⟩ }
  have h0 : (0 : A) ∉ S := by
    rintro ⟨P, hP, h⟩
    exact hx ⟨P, hP, h⟩
  obtain ⟨Q, hQ, -, hdisj⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal A) S (by
    rw [Set.disjoint_left]
    rintro a ha haS
    rw [SetLike.mem_coe, Ideal.mem_bot] at ha
    exact h0 (ha ▸ haS))
  let K := FractionRing (A ⧸ Q)
  let φ : A →+* K := (algebraMap (A ⧸ Q) K).comp (Ideal.Quotient.mk Q)
  let R : Subring K := (integralClosure (D.map φ) K).toSubring
  have hDR : ∀ d ∈ D, φ d ∈ R := fun d hd ↦
    isIntegral_algebraMap (R := D.map φ) (x := ⟨φ d, d, hd, rfl⟩)
  have hR : IsIntegrallyClosedIn R K :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure (D.map φ) K) K)
  have hxR : φ x ∉ R := by
    rintro ⟨P, hP, hPx⟩
    let ψ : D →+* D.map φ := (φ.comp D.subtype).codRestrict (D.map φ) fun d ↦ ⟨d, d.2, rfl⟩
    have hψ : Function.Surjective ψ := by
      rintro ⟨_, d, hd, rfl⟩
      exact ⟨⟨d, hd⟩, rfl⟩
    obtain ⟨P', hP', -, hP'm⟩ := Polynomial.lifts_and_degree_eq_and_monic
      ((Polynomial.mem_lifts _).2 (Polynomial.map_surjective ψ hψ P)) hP
    have h1 : φ (Polynomial.aeval x P') = 0 := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, ← hPx, ← hP', Polynomial.eval₂_map]
      rfl
    have h2 : Polynomial.aeval x P' ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact (IsFractionRing.injective (A ⧸ Q) K) (by rw [map_zero]; exact h1)
    exact Set.disjoint_left.1 hdisj h2 ⟨P', hP'm, rfl⟩
  obtain ⟨V, hV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
  exact ⟨K, inferInstance, φ, V, fun d hd ↦ hV (hDR d hd), hxV⟩

/-- The set of valuations on `A` with nonnegative real values which are at most `1` on the subring
`D` and equal to `1 / 2` at `t`. -/
def realPoints (D : Subring A) (t : A) : Set (Valuation A ℝ≥0) :=
  {v | (∀ d ∈ D, v d ≤ 1) ∧ v t = 1 / 2}

/-- Let `D` be a subring of a commutative ring `A` and let `t` be a unit of `A` such that every
element of `A` lies in `D` after multiplication by some power of `t`. If `w x ≤ 1` for every
`w ∈ realPoints D t`, then `t * x` is integral over `D`. -/
theorem isIntegral_of_realPoints {D : Subring A} {t : A} (htu : IsUnit t)
    (hb : ∀ a, ∃ m : ℕ, t ^ m * a ∈ D) {x : A} (hx : ∀ w ∈ realPoints D t, w x ≤ 1) :
    IsIntegral D (t * x) := by
  by_contra hint
  obtain ⟨K, _, φ, V, hV, hxV⟩ := exists_valuationSubring_of_not_isIntegral D (t * x) hint
  let v : Valuation A V.ValueGroup := V.valuation.comap φ
  have hv : ∀ a, v a ≤ 1 ↔ φ a ∈ V := fun a ↦ V.valuation_le_one_iff _
  have h0 : v t ≠ 0 := (htu.map v).ne_zero
  have hvx : 1 < v t * v x := by
    rw [← map_mul, ← not_le, hv]
    exact hxV
  have hb' : ∀ a, ∃ m : ℕ, v (t ^ m * a) ≤ 1 := fun a ↦ by
    obtain ⟨m, hm⟩ := hb a
    exact ⟨m, (hv _).2 (hV _ hm)⟩
  have h1 : v t < 1 := by
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨m, hm⟩ := hb' (t * x)
    rw [map_mul, map_mul, map_pow] at hm
    exact absurd hm (not_le.2 (lt_of_lt_of_le hvx (le_mul_of_one_le_left' (one_le_pow₀ hle))))
  obtain ⟨w, hwt, hw⟩ := exists_real_valuation v t h0 h1 hb'
  have hwD : w ∈ realPoints D t := by
    refine ⟨fun d hd ↦ ?_, hwt⟩
    have := hw d 1 (by rw [map_one, hv]; exact hV d hd)
    rwa [map_one] at this
  have h2 := hw 1 (t * x) (by rw [map_one, map_mul]; exact hvx.le)
  rw [map_one, map_mul, hwt] at h2
  have h3 : (1 / 2 : ℝ≥0) * w x ≤ 1 / 2 * 1 := mul_le_mul_right (hx w hwD) _
  rw [mul_one] at h3
  exact absurd (h2.trans h3) (by rw [not_le, ← NNReal.coe_lt_coe]; push_cast; norm_num)

/-- Let `D` be a subring of a commutative ring `A`, and let `t ∈ D` be such that every element of
`A` lies in `D` after multiplication by some power of `t`. If `y : A` is integral over `D`, then
there is a natural number `m` with `t ^ m * y ^ n ∈ D` for every natural number `n`. -/
theorem exists_pow_mul_mem_of_isIntegral {D : Subring A} {t : A}
    (ht : t ∈ D) (hb : ∀ a, ∃ m : ℕ, t ^ m * a ∈ D) {y : A} (hy : IsIntegral D y) :
    ∃ m : ℕ, ∀ n : ℕ, t ^ m * y ^ n ∈ D := by
  classical
  obtain ⟨s, hs⟩ := hy.fg_adjoin_singleton
  choose f hf using hb
  refine ⟨s.sup f, fun n ↦ ?_⟩
  have hyn : y ^ n ∈ Submodule.span D (s : Set A) := by
    rw [hs]
    exact pow_mem (Algebra.self_mem_adjoin_singleton D y) n
  have key : ∀ z ∈ Submodule.span D (s : Set A), t ^ s.sup f * z ∈ D := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      have h1 : f z ≤ s.sup f := Finset.le_sup hz
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h1
      rw [hk, pow_add, mul_comm (t ^ f z), mul_assoc]
      exact D.mul_mem (D.pow_mem ht _) (hf z)
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact D.add_mem ha hb
    | smul c a _ ha =>
      have : t ^ s.sup f * (c • a) = (c : A) * (t ^ s.sup f * a) := by
        rw [Subring.smul_def, smul_eq_mul]; ring
      rw [this]
      exact D.mul_mem c.2 ha
  exact key _ hyn

/-- Let `p > 1` be a natural number, let `D` be a subring of a commutative ring which contains `a`
whenever it contains `a ^ p`, and let `t ∈ D`. If `m` is a natural number with `t ^ m * y ^ n ∈ D`
for every natural number `n`, then `t * y ∈ D`. -/
theorem mul_mem_of_forall_pow {D : Subring A} {t y : A} {p : ℕ} (hp : 1 < p)
    (hroot : ∀ a, a ^ p ∈ D → a ∈ D) (ht : t ∈ D) {m : ℕ} (h : ∀ n : ℕ, t ^ m * y ^ n ∈ D) :
    t * y ∈ D := by
  have hroot' : ∀ (k : ℕ) (a : A), a ^ p ^ k ∈ D → a ∈ D := by
    intro k
    induction k with
    | zero => intro a ha; simpa using ha
    | succ k ih =>
      intro a ha
      rw [pow_succ, pow_mul] at ha
      exact ih a (hroot _ ha)
  apply hroot' m
  have h1 : m ≤ p ^ m := (Nat.lt_pow_self hp).le
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h1
  have h2 : (t * y) ^ p ^ m = t ^ k * (t ^ m * y ^ p ^ m) := by
    rw [mul_pow, ← mul_assoc, ← pow_add, add_comm k, ← hk]
  rw [h2]
  exact D.mul_mem (D.pow_mem ht _) (h _)

/-- Let `D` be a subring of a commutative ring `A` which, for some natural number `p > 1`, contains
`a` whenever it contains `a ^ p`. Let `t ∈ D` be a unit of `A` such that every element of `A` lies
in `D` after multiplication by some power of `t`. If `w x ≤ 1` for every `w ∈ realPoints D t`, then
`t ^ 2 * x ∈ D`. -/
theorem sq_mul_mem_of_realPoints {D : Subring A} {t : A} {p : ℕ} (hp : 1 < p)
    (hroot : ∀ a, a ^ p ∈ D → a ∈ D) (ht : t ∈ D) (htu : IsUnit t)
    (hb : ∀ a, ∃ m : ℕ, t ^ m * a ∈ D) {x : A} (hx : ∀ w ∈ realPoints D t, w x ≤ 1) :
    t ^ 2 * x ∈ D := by
  obtain ⟨m, hm⟩ := exists_pow_mul_mem_of_isIntegral ht hb (isIntegral_of_realPoints htu hb hx)
  have := mul_mem_of_forall_pow hp hroot ht hm
  rwa [pow_two, mul_assoc]

end Bounded

end MathlibExt.AlgebraicGeometry.PerfectoidVDescent
