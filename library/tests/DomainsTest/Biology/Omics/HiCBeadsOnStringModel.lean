/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.HiCBeadsOnStringModel
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

/-!
# Tests for the Poisson beads-on-a-string model of Hi-C contact counts

With unit features and coefficients `(log 6, -1, 0, 0, 0)`, the rate of two loci at distance
`d > 0` is `6 / d`.

* Two beads at distance `2`: the law gives the count `1` the probability `3 e^{-3}` and the count
  `2` the probability `(9 / 2) e^{-3}`.
* Three beads at `1`, `2`, `4` on a line: the law gives the counts `0`, `1`, `2` on the pairs
  `(0, 1)`, `(0, 2)`, `(1, 2)` the probability `9 e^{-11}`, and the count of the pair `(0, 2)` is
  Poisson with rate `2`, while that of `(0, 1)` has rate `6`.
* The mean count of the pair `(0, 2)` is `2`; at doubled distance the mean of two beads drops,
  but not when `β₁ = 0`.
* Reflecting the line leaves the law unchanged; doubling it changes the law unless the intercept
  is rescaled.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open MathlibExt.Probability.Statistics.PoissonLikelihood

namespace DomainsTest.Biology.Omics.HiCBeadsOnStringModel

open Domains.Biology.Omics.HiCBeadsOnString

/-- Unit features: every feature product has logarithm `0`. -/
def unitFeats (n : ℕ) : LocusFeatures n := ⟨fun _ => 1, fun _ => 1, fun _ => 1⟩

/-- The coefficients `(log 6, -1, 0, 0, 0)`. -/
noncomputable def coef6 : Coefficients := ⟨log 6, -1, 0, 0, 0⟩

/-- The coefficients `(log 6, 0, 0, 0, 0)`, with no distance effect. -/
noncomputable def coefFlat : Coefficients := ⟨log 6, 0, 0, 0, 0⟩

/-- With unit features and `coef6`, the rate of loci at distance `d > 0` is `6 / d`. -/
theorem contactRate_coef6 {n : ℕ} (x : Configuration n) (i j : Fin n)
    (h : 0 < dist (x i) (x j)) : contactRate (unitFeats n) coef6 x i j = 6 / dist (x i) (x j) := by
  simp only [contactRate, logRate, unitFeats, coef6, mul_one, log_one, mul_zero, add_zero]
  rw [exp_add, exp_log (by norm_num), neg_one_mul, exp_neg, exp_log h, div_eq_mul_inv]

/-- With unit features and `coefFlat`, every rate is `6`. -/
theorem contactRate_coefFlat {n : ℕ} (x : Configuration n) (i j : Fin n) :
    contactRate (unitFeats n) coefFlat x i j = 6 := by
  simp only [contactRate, logRate, unitFeats, coefFlat, mul_one, log_one, mul_zero, add_zero,
    zero_mul]
  exact exp_log (by norm_num)

/-- The unit vector along the first axis of `ℝ³`. -/
noncomputable def e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

/-- Points on the first axis are at distance `|a - b|`. -/
theorem dist_axis (a b : ℝ) : dist (a • e₀) (b • e₀) = |a - b| := by
  have he : ‖e₀‖ = 1 := by simp [e₀]
  rw [dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]

/-! ### Two loci -/

/-- Two beads at `0` and `2` on the first axis. -/
noncomputable def pairAt2 : Configuration 2 := fun i => (2 * (i : ℕ) : ℝ) • e₀

/-- Two beads at `0` and `4` on the first axis. -/
noncomputable def pairAt4 : Configuration 2 := fun i => (4 * (i : ℕ) : ℝ) • e₀

theorem dist_pairAt2 : dist (pairAt2 0) (pairAt2 1) = 2 := by
  simp only [pairAt2, dist_axis]
  norm_num

theorem dist_pairAt4 : dist (pairAt4 0) (pairAt4 1) = 4 := by
  simp only [pairAt4, dist_axis]
  norm_num

/-- The one pair `(0, 1)` of two loci. -/
def p01₂ : LocusPair 2 := ⟨(0, 1), by decide⟩

theorem univ_locusPair_two : (Finset.univ : Finset (LocusPair 2)) = {p01₂} := by decide

/-- The rate of two beads at distance `2` is `3`. -/
theorem contactRate_pairAt2 : contactRate (unitFeats 2) coef6 pairAt2 0 1 = 3 := by
  rw [contactRate_coef6 pairAt2 0 1 (by rw [dist_pairAt2]; norm_num), dist_pairAt2]
  norm_num

/-- The law of two beads at distance `2` gives the count `1` the probability `3 e^{-3}`. -/
example : (contactCountLaw (unitFeats 2) coef6 pairAt2).real {fun _ => 1} = 3 * exp (-3) := by
  rw [contactCountLaw, pi_poissonMeasure_real_singleton, univ_locusPair_two,
    Finset.prod_singleton]
  simp only [p01₂]
  rw [contactRate_pairAt2]
  norm_num
  ring

/-- The same law gives the count `2` the probability `(9 / 2) e^{-3}`, not `3 e^{-3}`. -/
example : (contactCountLaw (unitFeats 2) coef6 pairAt2).real {fun _ => 2} =
    9 / 2 * exp (-3) := by
  rw [contactCountLaw, pi_poissonMeasure_real_singleton, univ_locusPair_two,
    Finset.prod_singleton]
  simp only [p01₂]
  rw [contactRate_pairAt2]
  norm_num
  ring

/-- The mean count of two beads at distance `2` is `3`. -/
example : ∫ u, (u p01₂ : ℝ) ∂(contactCountLaw (unitFeats 2) coef6 pairAt2) = 3 := by
  rw [integral_contactCount]
  exact contactRate_pairAt2

/-- At distance `4` the mean count is smaller than at distance `2`. -/
example : ∫ u, (u p01₂ : ℝ) ∂(contactCountLaw (unitFeats 2) coef6 pairAt4) <
    ∫ u, (u p01₂ : ℝ) ∂(contactCountLaw (unitFeats 2) coef6 pairAt2) :=
  integral_contactCount_lt_of_dist_lt (unitFeats 2) (by norm_num [coef6]) p01₂
    (by simp only [p01₂]; rw [dist_pairAt2]; norm_num)
    (by simp only [p01₂]; rw [dist_pairAt2, dist_pairAt4]; norm_num)

/-- With `β₁ = 0` the mean count does not depend on the distance. -/
example : ∫ u, (u p01₂ : ℝ) ∂(contactCountLaw (unitFeats 2) coefFlat pairAt4) =
    ∫ u, (u p01₂ : ℝ) ∂(contactCountLaw (unitFeats 2) coefFlat pairAt2) := by
  rw [integral_contactCount, integral_contactCount, contactRate_coefFlat, contactRate_coefFlat]

/-- Doubling the distances changes the law: the count `1` gets the probability
`(3 / 2) e^{-3/2}` instead of `3 e^{-3}`. -/
example : contactCountLaw (unitFeats 2) coef6 pairAt4 ≠
    contactCountLaw (unitFeats 2) coef6 pairAt2 := by
  intro h
  have h1 := congrArg (fun μ : Measure (LocusPair 2 → ℕ) => μ.real {fun _ => 1}) h
  simp only [contactCountLaw, pi_poissonMeasure_real_singleton, univ_locusPair_two,
    Finset.prod_singleton, p01₂] at h1
  rw [contactRate_pairAt2, contactRate_coef6 pairAt4 0 1 (by rw [dist_pairAt4]; norm_num),
    dist_pairAt4] at h1
  norm_num at h1
  have h2 : exp (-(3 / 2) : ℝ) = 2 * exp (-3) := by linarith
  have h3 : exp (3 / 2 : ℝ) = exp (-(3 / 2)) * exp 3 := by
    rw [← exp_add]
    norm_num
  have h4 : exp (-3 : ℝ) * exp 3 = 1 := by
    rw [← exp_add]
    norm_num
  have h5 : exp (3 / 2 : ℝ) = 2 := by
    rw [h3, h2, mul_assoc, h4, mul_one]
  linarith [add_one_le_exp (3 / 2 : ℝ)]

/-! ### Three loci -/

/-- Three beads at `1`, `2` and `4` on the first axis. -/
noncomputable def line₃ : Configuration 3 := fun i => (![1, 2, 4] i : ℝ) • e₀

theorem dist_line₃_01 : dist (line₃ 0) (line₃ 1) = 1 := by
  rw [show line₃ 0 = (1 : ℝ) • e₀ from rfl, show line₃ 1 = (2 : ℝ) • e₀ from rfl, dist_axis]
  norm_num

theorem dist_line₃_02 : dist (line₃ 0) (line₃ 2) = 3 := by
  rw [show line₃ 0 = (1 : ℝ) • e₀ from rfl, show line₃ 2 = (4 : ℝ) • e₀ from rfl, dist_axis]
  norm_num

theorem dist_line₃_12 : dist (line₃ 1) (line₃ 2) = 2 := by
  rw [show line₃ 1 = (2 : ℝ) • e₀ from rfl, show line₃ 2 = (4 : ℝ) • e₀ from rfl, dist_axis]
  norm_num

theorem line₃_injective : Function.Injective line₃ := by
  intro a b hab
  have h0 : dist (line₃ a) (line₃ b) = 0 := by rw [hab, dist_self]
  simp only [line₃, dist_axis] at h0
  fin_cases a <;> fin_cases b <;> first | rfl | norm_num at h0

/-- The pair `(0, 1)` of three loci. -/
def q01 : LocusPair 3 := ⟨(0, 1), by decide⟩

/-- The pair `(0, 2)` of three loci. -/
def q02 : LocusPair 3 := ⟨(0, 2), by decide⟩

/-- The pair `(1, 2)` of three loci. -/
def q12 : LocusPair 3 := ⟨(1, 2), by decide⟩

theorem univ_locusPair_three : (Finset.univ : Finset (LocusPair 3)) = {q01, q02, q12} := by
  decide

/-- Counts `0`, `1`, `2` on the pairs `(0, 1)`, `(0, 2)`, `(1, 2)`. -/
def counts₃ (p : LocusPair 3) : ℕ := if p = q02 then 1 else if p = q12 then 2 else 0

theorem counts₃_q01 : counts₃ q01 = 0 := by decide

theorem counts₃_q02 : counts₃ q02 = 1 := by decide

theorem counts₃_q12 : counts₃ q12 = 2 := by decide

/-- The law of the three beads gives the counts `0`, `1`, `2` the product probability
`e^{-6} · 2 e^{-2} · (9 / 2) e^{-3} = 9 e^{-11}`. -/
example : (contactCountLaw (unitFeats 3) coef6 line₃).real {counts₃} = 9 * exp (-11) := by
  rw [contactCountLaw, pi_poissonMeasure_real_singleton, univ_locusPair_three,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    counts₃_q01, counts₃_q02, counts₃_q12]
  simp only [q01, q02, q12]
  rw [contactRate_coef6 line₃ 0 1 (by rw [dist_line₃_01]; norm_num),
    contactRate_coef6 line₃ 0 2 (by rw [dist_line₃_02]; norm_num),
    contactRate_coef6 line₃ 1 2 (by rw [dist_line₃_12]; norm_num), dist_line₃_01, dist_line₃_02,
    dist_line₃_12]
  rw [show (-11 : ℝ) = -(6 / 1) + -(6 / 3) + -(6 / 2) by norm_num, exp_add, exp_add]
  norm_num
  ring

/-- The count of the pair `(0, 2)` of the three beads is Poisson with rate `6 / 3 = 2`. -/
example : (contactCountLaw (unitFeats 3) coef6 line₃).map (fun u => u q02) = poissonMeasure 2 := by
  rw [contactCountLaw, (measurePreserving_eval _ q02).map_eq]
  simp only [q02]
  rw [contactRate_coef6 line₃ 0 2 (by rw [dist_line₃_02]; norm_num), dist_line₃_02]
  congr 1
  ext
  norm_num

/-- The count of the pair `(0, 1)` has rate `6`, not `2`. -/
example : (contactCountLaw (unitFeats 3) coef6 line₃).map (fun u => u q01) ≠ poissonMeasure 2 := by
  rw [contactCountLaw, (measurePreserving_eval _ q01).map_eq]
  simp only [q01]
  rw [contactRate_coef6 line₃ 0 1 (by rw [dist_line₃_01]; norm_num), dist_line₃_01]
  intro h
  have h0 := congrArg (fun μ : Measure ℕ => μ.real {0}) h
  simp only [poissonMeasure_real_singleton] at h0
  norm_num at h0

/-- The mean count of the pair `(0, 2)` is `2`. -/
example : ∫ u, (u q02 : ℝ) ∂(contactCountLaw (unitFeats 3) coef6 line₃) = 2 := by
  rw [integral_contactCount]
  simp only [q02]
  rw [contactRate_coef6 line₃ 0 2 (by rw [dist_line₃_02]; norm_num), dist_line₃_02]
  norm_num

/-! ### Invariances -/

/-- Reflecting the line through the origin leaves the law unchanged. -/
example : contactCountLaw (unitFeats 3) coef6 (fun i => -line₃ i) =
    contactCountLaw (unitFeats 3) coef6 line₃ := by
  have h := congruent_linearIsometry_add
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3))).toLinearIsometry 0 line₃
  exact contactCountLaw_eq_of_congruent _ _ (by simpa using h)

/-- Doubling the line and rescaling the intercept by `2` leaves the law unchanged. -/
example : contactCountLaw (unitFeats 3) (coef6.rescale 2) (fun i => (2 : ℝ) • line₃ i) =
    contactCountLaw (unitFeats 3) coef6 line₃ :=
  contactCountLaw_of_dist_eq_mul _ _ two_pos line₃_injective fun i j => by
    rw [dist_smul₀, Real.norm_two]

/-- Doubling the line without rescaling the intercept changes the law: the count of the pair
`(0, 2)` gets rate `1` instead of `2`. -/
example : contactCountLaw (unitFeats 3) coef6 (fun i => (2 : ℝ) • line₃ i) ≠
    contactCountLaw (unitFeats 3) coef6 line₃ := by
  intro h
  have h1 := congrArg (fun μ : Measure (LocusPair 3 → ℕ) => ∫ u, (u q02 : ℝ) ∂μ) h
  simp only [integral_contactCount, q02] at h1
  have hd : dist ((2 : ℝ) • line₃ 0) ((2 : ℝ) • line₃ 2) = 6 := by
    rw [dist_smul₀, Real.norm_two, dist_line₃_02]
    norm_num
  rw [contactRate_coef6 (fun i => (2 : ℝ) • line₃ i) 0 2 (by rw [hd]; norm_num),
    contactRate_coef6 line₃ 0 2 (by rw [dist_line₃_02]; norm_num), dist_line₃_02] at h1
  simp only [hd] at h1
  norm_num at h1

/-- Three loci with the distance coefficient `β₁ = -1` known: no map from laws to distance
matrices recovers the distances from the laws under `coef6.rescale c`, `c > 0`. -/
example : ¬ ∃ D : Measure (LocusPair 3 → ℕ) → Fin 3 → Fin 3 → ℝ,
    ∀ c : ℝ, 0 < c → ∀ x : Configuration 3, Function.Injective x →
      D (contactCountLaw (unitFeats 3) (coef6.rescale c) x) = fun i j => dist (x i) (x j) :=
  not_exists_dist_of_contactCountLaw (by norm_num) (unitFeats 3) coef6

/-- Two loci, the smallest case of the theorem. -/
example : ¬ ∃ D : Measure (LocusPair 2 → ℕ) → Fin 2 → Fin 2 → ℝ,
    ∀ c : ℝ, 0 < c → ∀ x : Configuration 2, Function.Injective x →
      D (contactCountLaw (unitFeats 2) (coef6.rescale c) x) = fun i j => dist (x i) (x j) :=
  not_exists_dist_of_contactCountLaw le_rfl (unitFeats 2) coef6

end DomainsTest.Biology.Omics.HiCBeadsOnStringModel
