/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.PrimeWalkLaplace.ShiftedPrimes
public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic

/-!
# A circle probability for a finite set with a missing difference

Embed a nonempty set `A` in the range of length `N ≤ D |A|` into the cyclic group of
order `2 D |A|`. The zero frequency carries exactly a fraction `1/(2D)` of the total
Fourier energy. Removing that frequency and normalizing gives a probability with real
moment `-1/(2D-1)` at each missing difference smaller than `N`. The choice of modulus
makes this value independent of the set and the length.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace MathlibExt.Combinatorics.PrimeWalk
noncomputable section

variable {Q N D : ℕ} [NeZero Q] {A : Finset ℕ}

private def energy (A : Finset ℕ) (j : ZMod Q) : ℝ :=
  ‖∑ x ∈ A, ZMod.stdAddChar (j * (x : ZMod Q))‖ ^ 2

private lemma energy_zero (A : Finset ℕ) (Q : ℕ) [NeZero Q] :
    energy A (0 : ZMod Q) = (A.card : ℝ) ^ 2 := by
  simp [energy]

private lemma correlation (hA : A ⊆ range N) (hQ : 2 * N ≤ Q)
    {d : ℕ} (hd : d < N) :
    ∑ j : ZMod Q, energy A j * ((ZMod.stdAddChar j) ^ d).re =
      ∑ x ∈ A, ∑ y ∈ A, if x + d = y then (Q : ℝ) else 0 := by
  classical
  have he (j : ZMod Q) :
      (energy A j : ℂ) * (ZMod.stdAddChar j) ^ d =
        ∑ x ∈ A, ∑ y ∈ A, ZMod.stdAddChar (j * ((x : ZMod Q) + (d : ZMod Q) - (y : ZMod Q))) := by
    rw [energy, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum, sum_mul]
    apply sum_congr rfl
    intro x _
    rw [sum_mul]
    apply sum_congr rfl
    intro y _
    rw [← std_power, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have ht (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ A) :
      (∑ j : ZMod Q, ZMod.stdAddChar (j * ((x : ZMod Q) + (d : ZMod Q) - (y : ZMod Q)))) =
        if x + d = y then (Q : ℂ) else 0 := by
    have hx' := mem_range.mp (hA hx)
    have hy' := mem_range.mp (hA hy)
    have iff' : ((x : ZMod Q) + (d : ZMod Q) - (y : ZMod Q)) = 0 ↔ x + d = y := by
      rw [sub_eq_zero, ← Nat.cast_add]
      exact ⟨fun h => by
        simpa only [ZMod.val_natCast_of_lt (show x + d < Q by omega),
          ZMod.val_natCast_of_lt (show y < Q by omega)] using congrArg ZMod.val h,
        fun h => by rw [h]⟩
    simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar Q), ZMod.card, iff']
    split <;> simp
  have hsum : ∑ j : ZMod Q, (energy A j : ℂ) * (ZMod.stdAddChar j) ^ d =
      ∑ x ∈ A, ∑ y ∈ A, if x + d = y then (Q : ℂ) else 0 := by
    simp_rw [he]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [sum_comm]
    exact sum_congr rfl (ht x hx)
  simpa only [Complex.re_sum, Complex.re_ofReal_mul, apply_ite Complex.re,
    Complex.natCast_re, Complex.zero_re] using congrArg Complex.re hsum

private lemma energy_total (hA : A ⊆ range N) (hn : 0 < N) (hQ : 2 * N ≤ Q) :
    ∑ j : ZMod Q, energy A j = (A.card : ℝ) * Q := by
  have h := correlation hA hQ hn
  simpa using h

/-- Push nonnegative weights of total mass one from a positive modulus to the circle
and compute their moments using `PMF.integral_eq_sum`. -/
private lemma probability_of_weights (w : ZMod Q → ℝ) (hp : ∀ j, 0 ≤ w j)
    (ht : ∑ j, w j = 1) :
    ∃ μ : ProbabilityMeasure Circle, ∀ e p : ℕ, ∫ z, wave e p z ∂μ =
      ∑ j, w j * ((ZMod.stdAddChar j) ^ (p + e - 1)).re := by
  let ν := PMF.ofFintype (fun j => ENNReal.ofReal (w j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hp j), ht, ENNReal.ofReal_one])
  have hm := (measurable_of_countable (ZMod.toCircle (N := Q))).aemeasurable (μ := ν.toMeasure)
  refine ⟨⟨ν.toMeasure.map ZMod.toCircle, (Measure.isProbabilityMeasure_map_iff hm).mpr
    inferInstance⟩, ?_⟩
  intro e p
  change ∫ z, wave e p z ∂(ν.toMeasure.map ZMod.toCircle) = _
  rw [integral_map hm (continuous_wave e p).aestronglyMeasurable, PMF.integral_eq_sum]
  simp only [ν, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp _), smul_eq_mul, wave,
    ZMod.stdAddChar_apply]

private lemma remove_zero (hA : A ⊆ range N) (hn : 0 < N) (hQ : 2 * N ≤ Q)
    (h : Q = 2 * D * A.card) :
    ∃ μ : ProbabilityMeasure Circle, ∀ e p : ℕ, p + e - 1 < N →
      (∀ x ∈ A, x + (p + e - 1) ∉ A) → ∫ z, wave e p z ∂μ = -1 / (2 * (D : ℝ) - 1) := by
  have hd : D ≠ 0 := by rintro rfl; simp at h; omega
  have ha : A.card ≠ 0 := by intro he; rw [he, mul_zero] at h; omega
  have hd' : 1 ≤ (D : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
  have hp : 0 < 2 * (D : ℝ) - 1 := by linarith
  let C := (2 * (D : ℝ) - 1) * (A.card : ℝ) ^ 2
  have hc : 0 < C := by unfold C; positivity
  let w (j : ZMod Q) := (energy A j - if j = 0 then (A.card : ℝ) ^ 2 else 0) / C
  have hw (j) : 0 ≤ w j := by
    apply div_nonneg _ hc.le
    by_cases hj : j = 0
    · simp [hj, energy_zero]
    rw [ite_eq_right hj, sub_zero]
    exact sq_nonneg _
  have ht : ∑ j, w j = 1 := by
    simp only [w, ← sum_div, sum_sub_distrib, energy_total hA hn hQ, sum_ite_eq',
      mem_univ, ite_true, div_eq_iff hc.ne', one_mul]
    rw [h]
    unfold C
    push_cast
    ring
  obtain ⟨μ, hμ⟩ := probability_of_weights w hw ht
  refine ⟨μ, ?_⟩
  intro e p hdif hmiss
  have he := correlation hA hQ hdif
  have h0 (x) (hx : x ∈ A) :
      (∑ y ∈ A, if x + (p + e - 1) = y then (Q : ℝ) else 0) = 0 := by
    rw [sum_ite_eq, ite_eq_right (hmiss x hx)]
  rw [sum_eq_zero h0] at he
  rw [hμ]
  simp only [w, div_mul_eq_mul_div, ← sum_div, sub_mul, sum_sub_distrib, he, ite_mul,
    zero_mul, sum_ite_eq', mem_univ, ite_true, AddChar.map_zero_eq_one, one_pow, Complex.one_re,
    mul_one, zero_sub]
  rw [div_eq_div_iff hc.ne' hp.ne']
  unfold C
  ring

/-- For positive integers `D,N`, if `A ⊆ {0,...,N-1}` has `N ≤ D |A|`, there is a
probability on the circle with real moment `-1/(2D-1)` at every missing difference
`p + e - 1 < N`. The parameters `p,e` here range over all naturals. -/
public theorem finite_spectrum (hD : 0 < D) (hn : 0 < N) (hA : A ⊆ range N)
    (hd : N ≤ D * A.card) :
    ∃ μ : ProbabilityMeasure Circle, ∀ e p : ℕ, p + e - 1 < N →
      (∀ x ∈ A, x + (p + e - 1) ∉ A) → ∫ z, wave e p z ∂μ = -1 / (2 * (D : ℝ) - 1) := by
  have hq : 2 * N ≤ 2 * D * A.card := by rw [mul_assoc]; omega
  have ha : 0 < A.card := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hd; omega
  let : NeZero (2 * D * A.card) := ⟨by positivity⟩
  exact remove_zero hA hn hq rfl

end
end MathlibExt.Combinatorics.PrimeWalk
