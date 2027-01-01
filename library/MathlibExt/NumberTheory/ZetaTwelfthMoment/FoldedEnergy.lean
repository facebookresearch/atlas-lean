/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMoment.Rows
public import MathlibExt.Analysis.Fourier.IntegerSamples
public import MathlibExt.NumberTheory.DirichletPolynomial.DivisorSquare
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The folded energy of a family of shells

Apply the integer sampling inequality to the sum over heights before taking absolute
values. This keeps cancellation in each shifted integral. The cost of the arithmetic
coefficients is the square sum of the divisor count.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMoment

open Finset MeasureTheory Complex
open scoped SchwartzMap FourierTransform ComplexConjugate

/-- The sum of signs over the positive divisors of the absolute frequency. -/
@[expose] public def divisorSign (m : ℤ) : ℂ := ∑ h ∈ m.natAbs.divisors, (-1 : ℂ) ^ h

/-- Contribution of the nonzero frequencies up to `M` at height `t`. Both index cutoffs
are inactive in this sum. -/
@[expose] public def retained (A : 𝓢(ℝ, ℂ)) (M : ℕ) (X G t : ℝ) : ℂ :=
  ∑ m ∈ modes M, divisorSign m * 𝓕 (piece A X G 0 t) m

private lemma sign_bound (M : ℕ) :
    ∑ m ∈ modes M, ‖divisorSign m‖ ^ 2 ≤ 2 * M * (1 + Real.log M) ^ 3 := by
  have h (m : ℤ) : ‖divisorSign m‖ ≤ (m.natAbs.divisors.card : ℝ) := by
    refine (norm_sum_le _ _).trans_eq ?_
    simp
  refine (sum_le_sum fun m _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h m) 2).trans ?_
  rw [sum_modes, mul_assoc, two_mul]
  simpa using add_le_add (DirichletPolynomial.sum_card_divisors_sq_le M)
    (DirichletPolynomial.sum_card_divisors_sq_le M)

private lemma translated_sum (S : Finset ℕ) (F : ℕ → 𝓢(ℝ, ℂ)) (n : ℝ) :
    (∫ x : ℝ, (∑ i ∈ S, F i) x * conj ((∑ j ∈ S, F j) (x - n))) =
      ∑ i ∈ S, ∑ j ∈ S, ∫ x : ℝ, F i x * conj (F j (x - n)) := by
  have h (i j : ℕ) : Integrable (fun x : ℝ ↦ F i x * conj (F j (x - n))) := by
    apply (F i).integrable.mul_bdd (c := ‖(F j).toBoundedContinuousFunction‖)
    · exact (Complex.continuous_conj.comp ((F j).continuous.comp
        (continuous_id'.sub continuous_const))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x ↦ by
        rw [Complex.norm_conj]
        exact (F j).toBoundedContinuousFunction.norm_coe_le_norm (x - n)
  simp only [_root_.sum_apply, map_sum, sum_mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ h i j))]
  exact sum_congr rfl fun i _ ↦ integral_finsetSum _ (fun j _ ↦ h i j)

private lemma fourier_square (S : Finset ℕ) (F : ℕ → 𝓢(ℝ, ℂ)) (M : ℕ) (r : Finset ℤ)
    (hr : ∀ n : ℤ, n ∉ r → ∀ x : ℝ, (∑ i ∈ S, F i) x = 0 ∨ (∑ i ∈ S, F i) (x - n) = 0) :
    ∑ m ∈ modes M, ‖∑ i ∈ S, 𝓕 (F i) m‖ ^ 2 ≤
      ∑ i ∈ S, ∑ j ∈ S, ∑ n ∈ r, ‖∫ x : ℝ, F i x * conj (F j (x - n))‖ := by
  have h := (∑ i ∈ S, F i).sum_norm_sq_fourier_le (modes M) r hr
  simp only [translated_sum, Complex.re_sum] at h
  simp only [FourierTransform.fourier_sum, _root_.sum_apply] at h
  refine h.trans ?_
  rw [sum_comm]
  refine sum_le_sum fun i _ ↦ ?_
  rw [sum_comm]
  exact sum_le_sum fun j _ ↦ sum_le_sum fun n _ ↦ Complex.re_le_norm _

private lemma disjoint_shells (A : 𝓢(ℝ, ℂ)) (S : Finset ℕ) {X : ℝ} (hX : 0 < X)
    (G y : ℝ) (n : ℤ) (hn : n ∉ insert (0 : ℤ) (modes ⌊3 * X⌋₊)) (x : ℝ) :
    (∑ i ∈ S, shell A hX G 0 (height y G i)) x = 0 ∨
      (∑ i ∈ S, shell A hX G 0 (height y G i)) (x - n) = 0 := by
  have h (v : ℝ) (hv : (∑ i ∈ S, shell A hX G 0 (height y G i)) v ≠ 0) :
      X < v ∧ v < 4 * X := by
    by_contra! h
    apply hv
    rw [_root_.sum_apply]
    have hv' : v ≤ X ∨ 4 * X ≤ v := or_iff_not_imp_left.mpr fun h' ↦ h (lt_of_not_ge h')
    exact sum_eq_zero fun i _ ↦ piece_zero A hX _ _ _ hv'
  by_contra! h'
  obtain ⟨hx, hx'⟩ := h x h'.1
  obtain ⟨hv, hv'⟩ := h (x - n) h'.2
  apply hn
  rcases eq_or_ne n 0 with h0 | h0
  · exact mem_insert.mpr (Or.inl h0)
  refine mem_insert.mpr (Or.inr (mem_modes.mpr ⟨h0, Nat.le_floor ?_⟩))
  rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs, abs_le]
  constructor <;> linarith

private lemma cauchy (M : ℕ) (f : ℤ → ℂ) :
    ‖∑ m ∈ modes M, divisorSign m * f m‖ ^ 2 ≤
      (2 * M * (1 + Real.log M) ^ 3) * ∑ m ∈ modes M, ‖f m‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact (sum_mul_sq_le_sq_mul_sq _ (fun m ↦ ‖divisorSign m‖) (fun m ↦ ‖f m‖)).trans
    (mul_le_mul_of_nonneg_right (sign_bound M) (by positivity))

/-- **Folded energy at spaced heights.** For each Schwartz function `A` there exists `C > 0`
with the following property. Let `T > 0`, `X ≥ 1`, `0 < G ≤ 2X`, `M ≤ 10T/X²` and
`S ⊆ {0,…,N}`. Assume the heights `y + iG` for `i ∈ S` are at least `T/2` and have diameter
at most `D`. If `L` dominates `1`, `1 + log N`, `1 + log M` and `1 + log (3X)`, the squared
norm of the sum of `retained A M X G` over those heights is at most
`C (T/X²) L³ #S (L/G + #S (XL + √(XD))/T)`. -/
public theorem retained_energy (A : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T X G D L y : ℝ) (N M : ℕ) (S : Finset ℕ),
      0 < T → 1 ≤ X → 0 < G → G ≤ 2 * X → 1 ≤ L → 1 + Real.log N ≤ L →
      1 + Real.log (3 * X) ≤ L → 1 + Real.log M ≤ L → M ≤ 10 * T / X ^ 2 →
      (∀ i ∈ S, i ≤ N) → (∀ i ∈ S, T / 2 ≤ height y G i) →
      (∀ i ∈ S, ∀ j ∈ S, |height y G j - height y G i| ≤ D) →
      ‖∑ i ∈ S, retained A M X G (height y G i)‖ ^ 2 ≤
        C * (T / X ^ 2) * L ^ 3 * S.card *
          (L / G + S.card * ((X * L + Real.sqrt (X * D)) / T)) := by
  obtain ⟨B, hB, hrow⟩ := correlation_row A
  refine ⟨20 * B, by positivity, ?_⟩
  intro T X G D L y N M S hT hX hG hg hL hN hlog hlogM hM hS ht hD
  have hx := zero_lt_one.trans_le hX
  have hl := zero_lt_one.trans_le hL
  let F := fun i ↦ shell A hx G 0 (height y G i)
  let f := fun m : ℤ ↦ ∑ i ∈ S, 𝓕 (F i) m
  have he : ∑ i ∈ S, retained A M X G (height y G i) =
      ∑ m ∈ modes M, divisorSign m * f m := by
    unfold retained f
    rw [sum_comm]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [SchwartzMap.fourier_coe]; rfl
  have hsq : ∑ m ∈ modes M, ‖f m‖ ^ 2 ≤ S.card * (B *
      (L / G + S.card * ((X * L + Real.sqrt (X * D)) / T))) := by
    refine (fourier_square S F M _ (disjoint_shells A S hx G y)).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi ↦ hrow T X G D L y N S i hT hX hG hg hL hN hlog hS hi
      (ht i hi) (hD i hi)
  have hp : 0 ≤ 1 + Real.log M := by
    rcases M.eq_zero_or_pos with hm | hm
    · simp [hm]
    exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hm))
  rw [he]
  refine (cauchy M f).trans ((mul_le_mul ?_ hsq (by positivity)
    (by positivity : 0 ≤ 2 * (10 * T / X ^ 2) * L ^ 3)).trans_eq ?_)
  · gcongr
  · ring

end MetaMathlibExt.ZetaTwelfthMoment
