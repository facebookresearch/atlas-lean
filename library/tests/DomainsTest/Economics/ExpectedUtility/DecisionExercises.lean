/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import DomainsTest.Economics.ExpectedUtility.OrdinalCardinal
public import Domains.Economics.ExpectedUtility.AffineUniqueness
public import Domains.Economics.ExpectedUtility.Allais
public import Domains.Economics.Risk.CertaintyEquivalent
public import Domains.Economics.Risk.FairInsurance
public import Domains.Economics.Risk.FirstOrderDominance
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Worked decision exercises: lotteries, risk and stochastic dominance

Supplemental worked exercises for the finite-prize decision weeks of the foundations course.
Each block checks the hand calculation of one exercise against the library's actual
preference, lottery, certainty-equivalent and insurance APIs. Lotteries are
`Convexity.StdSimplex ℝ X`; there is no re-encoded probability model.

The integration capstone `DomainsTest.Economics.ExpectedUtility.OrdinalCardinal` is reused,
not re-proved: its prize values `value = (0, 1, 2)`, the fair extreme lottery `extremes`, the
sure middle prize `middle`, the expectation preference `byExpectation`, and its results
`square_same_pure_order`, `original_tie` and `square_prefers_extremes`.

## Sources

The general results come from D. Oyama, *Microeconomics I*, lecture 5, “Choice under
Uncertainty” (May 22, 2025): Definitions 5.1–5.2 (continuity, independence), Proposition 5.1
(expected-utility representation and its positive affine uniqueness) and slides 15–17 (risk
aversion through Jensen's inequality); and from J. Levin and P. Milgrom, *Introduction to Choice
Theory* (Stanford, September 2004), §4, Definition 5 and Proposition 3 (finite representation).
The numerical exercises themselves are original to this course; the checks below are their
only source.

Not covered here: the general closed-contour form of continuity and its relation to the
Archimedean hypothesis (weeks 6–7), and the two-sided finite-lottery Jensen characterization
(week 9). The contour results below are about explicit preferences only.
-/

@[expose] public section

namespace DomainsTest.Economics.ExpectedUtility.DecisionExercises

open Convexity MathlibExt.Economics MathlibExt.Economics.ExpectedUtility MathlibExt.Economics.Risk
open DomainsTest.Economics.ExpectedUtility.OrdinalCardinal

/-- Any expectation preference is represented, as a preference on lotteries, by its own
expected utility. -/
theorem byExpectation_represents (u : Fin 3 → ℝ) :
    (byExpectation u).Represents (expectedUtility u) := fun _ _ => Iff.rfl

/-- `byExpectation u` has `u` as an expected-utility representation. -/
theorem byExpectation_isExpectedUtilityRepresentation (u : Fin 3 → ℝ) :
    IsExpectedUtilityRepresentation (byExpectation u).R u := fun _ _ => Iff.rfl

/-! ## Weeks 3 and 8: the squared utility on sure lotteries -/

section SureLotteries

/-- Sure lotteries compare exactly as the utilities of their prizes. -/
theorem byExpectation_single_iff (u : Fin 3 → ℝ) (x y : Fin 3) :
    (byExpectation u).R (.single x) (.single y) ↔ u y ≤ u x := by
  change expectedUtility u _ ≤ expectedUtility u _ ↔ _
  rw [expectedUtility_single, expectedUtility_single]

/-- The capstone's pure-order clause `square_same_pure_order`, restated as a comparison of
sure lotteries under the two expectation preferences. -/
theorem square_same_sure_order (x y : Fin 3) :
    (byExpectation value).R (.single x) (.single y) ↔
      (byExpectation fun z => value z ^ 2).R (.single x) (.single y) := by
  rw [byExpectation_single_iff, byExpectation_single_iff]
  exact square_same_pure_order y x

/-- The two expectation preferences agree on every pair of sure lotteries but are different
preferences: they disagree on the capstone's lottery comparison. -/
theorem square_agrees_on_sure_differs_on_lotteries :
    (∀ x y : Fin 3, (byExpectation value).R (.single x) (.single y) ↔
      (byExpectation fun z => value z ^ 2).R (.single x) (.single y)) ∧
    (byExpectation value).Indiff extremes middle ∧
    ¬ (byExpectation fun z => value z ^ 2).Indiff extremes middle :=
  ⟨square_same_sure_order, original_tie.2.2,
    fun h => square_prefers_extremes.2.2.2 h.2⟩

/-- Week 8, exercise 4: the squared values are not an expected-utility representation of the
ranking induced by `value`. Affine uniqueness would force `value ^ 2 = 2 * value + 0`, which
fails at the middle prize. -/
theorem square_not_isExpectedUtilityRepresentation :
    ¬ IsExpectedUtilityRepresentation (byExpectation value).R fun x => value x ^ 2 := by
  intro h
  obtain ⟨a, b, -, hab⟩ :=
    (byExpectation_isExpectedUtilityRepresentation value).exists_pos_affine h
  have h0 := hab 0
  have h1 := hab 1
  have h2 := hab 2
  norm_num [value] at h0 h1 h2
  linarith

end SureLotteries

/-! ## Week 5: an asymmetric two-point mixture -/

section Week5

/-- Weight `1/4` on the best prize and `3/4` on the worst. -/
noncomputable def quarterBest : StdSimplex ℝ (Fin 3) :=
  mix (1 / 4) (by norm_num) (by norm_num) (.single 2) (.single 0)

/-- Week 5, exercise 1: the weights are `(3/4, 0, 1/4)`. -/
theorem quarterBest_weights :
    quarterBest.weights 0 = 3 / 4 ∧ quarterBest.weights 1 = 0 ∧
      quarterBest.weights 2 = 1 / 4 := by
  simp only [quarterBest, mix_weights, StdSimplex.weights_single, Finsupp.coe_add,
    Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
  norm_num

/-- Week 5, exercise 1: expected value `1/2`, computed by linearity, and both endpoints. -/
theorem quarterBest_expectedUtility :
    expectedUtility value quarterBest = 1 / 2 ∧
      expectedUtility value (mix 1 (by norm_num) le_rfl (.single 2) (.single 0)) = 2 ∧
      expectedUtility value (mix 0 le_rfl (by norm_num) (.single 2) (.single 0)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [quarterBest, value, expectedUtility_mix, expectedUtility_single]
  · rw [mix_one, expectedUtility_single]; rfl
  · rw [mix_zero, expectedUtility_single]; rfl

/-- Week 5, exercise 3: with money prizes `0, 1, 2`, expected money is `1/2` and the expected
square is `1`, while the square of the mean is `1/4`. -/
theorem quarterBest_square_vs_square_mean :
    expectedUtility value quarterBest = 1 / 2 ∧
      expectedUtility (fun x => value x ^ 2) quarterBest = 1 ∧
      (expectedUtility value quarterBest) ^ 2 = 1 / 4 := by
  have hm : expectedUtility value quarterBest = 1 / 2 := quarterBest_expectedUtility.1
  refine ⟨hm, ?_, ?_⟩
  · norm_num [quarterBest, value, expectedUtility_mix, expectedUtility_single]
  · rw [hm]; norm_num

end Week5

/-! ## Week 6: a nonlinear ranking exhibiting the Allais choices -/

section Week6

private theorem mix_weights_apply (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (p q : StdSimplex ℝ (Fin 3))
    (x : Fin 3) : (mix α h0 h1 p q).weights x = α * p.weights x + (1 - α) * q.weights x := by
  rw [mix_weights]
  simp [smul_eq_mul]

private theorem single_weights (x y : Fin 3) :
    (StdSimplex.single x : StdSimplex ℝ (Fin 3)).weights y = if x = y then 1 else 0 := by
  simp only [StdSimplex.weights_single, Finsupp.single_apply, eq_comm (a := y) (b := x)]

/-! ### Week 6, exercise 5 (optional): closed contours without independence -/

/-- A polynomial value of lottery weights with the Allais pattern: `p₁ + (6/5) p₂ + p₁² / 10`,
where `p₁` is the chance of USD 1M (prize `1`) and `p₂` the chance of USD 5M (prize `2`). It
restates the private witness used to prove `Allais.exists_isPreferenceRelation_allais`. -/
noncomputable def allaisV (p : StdSimplex ℝ (Fin 3)) : ℝ :=
  p.weights 1 + 6 / 5 * p.weights 2 + 1 / 10 * p.weights 1 ^ 2

/-- The ranking of lotteries by `allaisV`; `allaisR p q` reads `p ≿ q`. -/
def allaisR (p q : StdSimplex ℝ (Fin 3)) : Prop :=
  allaisV q ≤ allaisV p

private theorem L1_weights : Allais.L1.weights 1 = 1 ∧ Allais.L1.weights 2 = 0 := by
  simp only [Allais.L1, mix_weights_apply, single_weights]
  norm_num

private theorem L3_weights : Allais.L3.weights 1 = 11 / 100 ∧ Allais.L3.weights 2 = 0 := by
  simp only [Allais.L3, mix_weights_apply, single_weights]
  norm_num

private theorem L4_weight1 : Allais.L4.weights 1 = 0 := by
  simp only [Allais.L4, mix_weights_apply, single_weights, Allais.riskyPart,
    StdSimplex.weights_duple]
  norm_num

/-- Week 6, exercise 5: the four values `1.1`, `1.08921`, `0.11121` and `0.12`. -/
theorem allaisV_values :
    allaisV Allais.L1 = 11 / 10 ∧ allaisV Allais.L2 = 108921 / 100000 ∧
      allaisV Allais.L3 = 11121 / 100000 ∧ allaisV Allais.L4 = 3 / 25 := by
  simp only [allaisV, L1_weights, L3_weights, L4_weight1, Allais.L2_w1, Allais.L2_w2,
    Allais.L4_w2]
  norm_num

/-- The ranking is complete and transitive, shows the Allais pattern `L₁ ≻ L₂` and `L₄ ≻ L₃`,
and therefore violates independence by `Allais.not_satisfiesIndependence_of_allais`. -/
theorem allaisR_pattern :
    IsPreferenceRelation allaisR ∧ StrictPref allaisR Allais.L1 Allais.L2 ∧
      StrictPref allaisR Allais.L4 Allais.L3 ∧ ¬ SatisfiesIndependence allaisR := by
  have hpref : IsPreferenceRelation allaisR :=
    ⟨fun p q => le_total (allaisV q) (allaisV p), fun _ _ _ h g => g.trans h⟩
  obtain ⟨h1, h2, h3, h4⟩ := allaisV_values
  have h12 : StrictPref allaisR Allais.L1 Allais.L2 := by
    simp only [StrictPref, allaisR, h1, h2]
    norm_num
  have h43 : StrictPref allaisR Allais.L4 Allais.L3 := by
    simp only [StrictPref, allaisR, h3, h4]
    norm_num
  exact ⟨hpref, h12, h43, Allais.not_satisfiesIndependence_of_allais h12 h43⟩

/-- Along every mixing segment, both contour sets of `allaisR` are closed: each is `[0, 1]`
intersected with a sublevel or superlevel set of a polynomial in the mixing weight. -/
theorem allaisR_closed_contours (p q r : StdSimplex ℝ (Fin 3)) :
    IsClosed {α : ℝ | ∃ (h0 : 0 ≤ α) (h1 : α ≤ 1), allaisR (mix α h0 h1 p q) r} ∧
      IsClosed {α : ℝ | ∃ (h0 : 0 ≤ α) (h1 : α ≤ 1), allaisR r (mix α h0 h1 p q)} := by
  let g : ℝ → ℝ := fun α => (α * p.weights 1 + (1 - α) * q.weights 1) +
    6 / 5 * (α * p.weights 2 + (1 - α) * q.weights 2) +
    1 / 10 * (α * p.weights 1 + (1 - α) * q.weights 1) ^ 2
  have hg : Continuous g := by fun_prop
  have hmix (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) : allaisV (mix α h0 h1 p q) = g α := by
    simp only [allaisV, mix_weights_apply, g]
  have hup : {α : ℝ | ∃ (h0 : 0 ≤ α) (h1 : α ≤ 1), allaisR (mix α h0 h1 p q) r} =
      Set.Icc 0 1 ∩ {α | allaisV r ≤ g α} := by
    ext α
    constructor
    · rintro ⟨h0, h1, h⟩
      refine ⟨⟨h0, h1⟩, ?_⟩
      change allaisV r ≤ g α
      rw [← hmix α h0 h1]
      exact h
    · rintro ⟨⟨h0, h1⟩, h⟩
      refine ⟨h0, h1, ?_⟩
      change allaisV r ≤ allaisV _
      rw [hmix]
      exact h
  have hlo : {α : ℝ | ∃ (h0 : 0 ≤ α) (h1 : α ≤ 1), allaisR r (mix α h0 h1 p q)} =
      Set.Icc 0 1 ∩ {α | g α ≤ allaisV r} := by
    ext α
    constructor
    · rintro ⟨h0, h1, h⟩
      refine ⟨⟨h0, h1⟩, ?_⟩
      change g α ≤ allaisV r
      rw [← hmix α h0 h1]
      exact h
    · rintro ⟨⟨h0, h1⟩, h⟩
      refine ⟨h0, h1, ?_⟩
      change allaisV _ ≤ allaisV r
      rw [hmix]
      exact h
  rw [hup, hlo]
  exact ⟨isClosed_Icc.inter (isClosed_le continuous_const hg),
    isClosed_Icc.inter (isClosed_le hg continuous_const)⟩

end Week6

/-! ## Week 7: calibrating the middle prize -/

section Week7

/-- The second Bernoulli utility `(0, 3, 4)`, with the same order of sure prizes. -/
def value' : Fin 3 → ℝ := ![0, 3, 4]

/-- Week 7, exercise 1: under `value`, the middle prize is calibrated by exactly `α = 1/2`. -/
theorem calibration_value (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    (byExpectation value).Indiff middle (mix α h0 h1 (.single 2) (.single 0)) ↔ α = 1 / 2 := by
  rw [(byExpectation_represents value).indiff_iff_eq]
  norm_num [middle, value, expectedUtility_mix, expectedUtility_single]
  constructor <;> intro h <;> linarith

/-- Week 7, exercise 1: under `value'`, the middle prize is calibrated by exactly
`α = 3/4`. -/
theorem calibration_value' (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    (byExpectation value').Indiff middle (mix α h0 h1 (.single 2) (.single 0)) ↔
      α = 3 / 4 := by
  rw [(byExpectation_represents value').indiff_iff_eq]
  norm_num [middle, value', expectedUtility_mix, expectedUtility_single]
  constructor <;> intro h <;> linarith

/-- The two utilities order the sure prizes identically, yet rank the fair best/worst mixture
against the middle prize differently: a tie under `value`, a strict preference for the middle
prize under `value'`. -/
theorem calibrations_separate :
    (∀ x y : Fin 3, (byExpectation value).R (.single x) (.single y) ↔
      (byExpectation value').R (.single x) (.single y)) ∧
    (byExpectation value).Indiff middle (mix (1 / 2) (by norm_num) (by norm_num)
      (.single 2) (.single 0)) ∧
    (byExpectation value').StrictPref middle (mix (1 / 2) (by norm_num) (by norm_num)
      (.single 2) (.single 0)) := by
  refine ⟨fun x y => ?_, (calibration_value _ _ _).2 rfl, ?_⟩
  · rw [byExpectation_single_iff, byExpectation_single_iff]
    fin_cases x <;> fin_cases y <;> norm_num [value, value']
  · rw [(byExpectation_represents value').strictPref_iff_lt]
    norm_num [middle, value', expectedUtility_mix, expectedUtility_single]

/-- The flat preference: every lottery is indifferent to every other. -/
def flat : Preference (StdSimplex ℝ (Fin 3)) :=
  ⟨fun _ _ => True, fun _ _ => Or.inl trivial, fun _ _ => trivial⟩

/-- Week 7, exercise 3: the flat preference is represented by the zero utility, and every
expected-utility representation of it is constant. -/
theorem flat_representations :
    IsExpectedUtilityRepresentation flat.R (fun _ => 0) ∧
      ∀ v : Fin 3 → ℝ, IsExpectedUtilityRepresentation flat.R v → ∀ x y, v x = v y := by
  have h0 : IsExpectedUtilityRepresentation flat.R (fun _ => 0) := fun p q => by
    simp [flat, expectedUtility]
  refine ⟨h0, fun v hv x y => ?_⟩
  obtain ⟨a, b, -, hab⟩ := h0.exists_pos_affine hv
  rw [hab x, hab y]

/-- Week 7, exercise 3: the flat preference has two distinct calibrations of the middle prize,
`α = 0` and `α = 1`, with distinct calibrating lotteries. -/
theorem flat_two_calibrations :
    flat.Indiff middle (mix 0 le_rfl zero_le_one (.single 2) (.single 0)) ∧
      flat.Indiff middle (mix 1 zero_le_one le_rfl (.single 2) (.single 0)) ∧
      mix (X := Fin 3) 0 le_rfl zero_le_one (.single 2) (.single 0) ≠
        mix 1 zero_le_one le_rfl (.single 2) (.single 0) := by
  refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ?_⟩
  rw [mix_zero, mix_one]
  intro h
  have hw := DFunLike.congr_fun (congrArg StdSimplex.weights h) 0
  simp [StdSimplex.weights_single] at hw

end Week7

/-! ## Week 8: identification, and negative affine changes -/

section Week8

/-- Week 8, exercise 1: if `(5, 8, 11) = a * (0, 1, 2) + b`, then `a = 3` and `b = 5`. -/
theorem affine_identification (a b : ℝ)
    (h : ∀ x, (![5, 8, 11] : Fin 3 → ℝ) x = a * value x + b) : a = 3 ∧ b = 5 := by
  have h0 := h 0
  have h2 := h 2
  norm_num [value] at h0 h2
  constructor <;> linarith

/-- `(5, 8, 11)` is indeed an expected-utility representation of the ranking induced by
`value`, through the positive affine clause of the library. -/
theorem affine_identification_represents :
    IsExpectedUtilityRepresentation (byExpectation value).R (![5, 8, 11] : Fin 3 → ℝ) := by
  have h := (expectedUtility_affine_invariance_and_cubic_counterexample.1
    (byExpectation_isExpectedUtilityRepresentation value) (show (0 : ℝ) < 3 by norm_num) 5).1
  have hf : (fun x => 3 * value x + 5) = (![5, 8, 11] : Fin 3 → ℝ) := by
    funext x; fin_cases x <;> norm_num [value]
  rwa [hf] at h

private theorem expectedUtility_neg {X : Type*} [Fintype X] (u : X → ℝ)
    (p : StdSimplex ℝ X) : expectedUtility (fun x => -u x) p = -expectedUtility u p := by
  simp [expectedUtility, Finset.sum_neg_distrib]

/-- Expected utility is affine under a negative change of scale too. The positive case is the
library's affine clause; it is applied to `-u`. -/
theorem expectedUtility_negAffine {X : Type*} [Fintype X] (u : X → ℝ) {a : ℝ} (ha : a < 0)
    (b : ℝ) (p : StdSimplex ℝ X) :
    expectedUtility (fun x => a * u x + b) p = a * expectedUtility u p + b := by
  have hr : IsExpectedUtilityRepresentation
      (fun p q => expectedUtility (fun x => -u x) q ≤ expectedUtility (fun x => -u x) p)
      (fun x => -u x) := fun _ _ => Iff.rfl
  have h := (expectedUtility_affine_invariance_and_cubic_counterexample.1 hr
    (neg_pos.2 ha) b).2 p
  have hf : (fun x => -a * -u x + b) = fun x => a * u x + b := by
    funext x; ring
  rw [hf, expectedUtility_neg] at h
  rw [h]; ring

/-- A negative affine change reverses every strict comparison of expected utility and keeps
every tie. -/
theorem negAffine_reverses_strict_keeps_ties {X : Type*} [Fintype X] (u : X → ℝ) {a : ℝ}
    (ha : a < 0) (b : ℝ) (p q : StdSimplex ℝ X) :
    (expectedUtility u p < expectedUtility u q ↔
      expectedUtility (fun x => a * u x + b) q < expectedUtility (fun x => a * u x + b) p) ∧
    (expectedUtility u p = expectedUtility u q ↔
      expectedUtility (fun x => a * u x + b) p = expectedUtility (fun x => a * u x + b) q) := by
  rw [expectedUtility_negAffine u ha, expectedUtility_negAffine u ha]
  constructor
  · rw [add_lt_add_iff_right, mul_lt_mul_left_of_neg ha]
  · rw [add_left_inj, mul_right_inj' ha.ne]

/-- Week 8, exercise 3: every negative affine change of `value` keeps the capstone tie
between `extremes` and `middle`, but strictly prefers the worst prize to the best, so it is not
an expected-utility representation of the ranking induced by `value`. -/
theorem negAffine_value (a b : ℝ) (ha : a < 0) :
    (byExpectation fun x => a * value x + b).Indiff extremes middle ∧
      (byExpectation fun x => a * value x + b).StrictPref (.single 0) (.single 2) ∧
      ¬ IsExpectedUtilityRepresentation (byExpectation value).R
        (fun x => a * value x + b) := by
  have hrev := negAffine_reverses_strict_keeps_ties value ha b
  have htie : expectedUtility value extremes = expectedUtility value middle :=
    original_tie.1.trans original_tie.2.1.symm
  have hlt : expectedUtility value (.single 0) < expectedUtility value (.single 2) := by
    rw [expectedUtility_single, expectedUtility_single]; norm_num [value]
  refine ⟨((byExpectation_represents _).indiff_iff_eq _ _).2 ((hrev extremes middle).2.1 htie),
    ((byExpectation_represents _).strictPref_iff_lt _ _).2 ((hrev _ _).1.1 hlt), fun h => ?_⟩
  have h20 := (h (.single 2) (.single 0)).1 hlt.le
  exact absurd h20 (not_le.2 ((hrev _ _).1.1 hlt))

end Week8

/-! ## Week 9: square-root utility, certainty equivalent and insurance -/

section Week9

/-- A fair coin over two states. -/
noncomputable def fairCoin : StdSimplex ℝ (Fin 2) :=
  mix (1 / 2) (by norm_num) (by norm_num) (.single 0) (.single 1)

/-- Wealth `0` in state `0` and `4` in state `1`. -/
def wealth04 : Fin 2 → ℝ := ![0, 4]

private theorem sqrt_four : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem expectedUtility_fairCoin (f : Fin 2 → ℝ) :
    expectedUtility f fairCoin = (f 0 + f 1) / 2 := by
  rw [fairCoin, expectedUtility_mix, expectedUtility_single, expectedUtility_single]
  ring

/-- Week 9, exercise 1: the fair `0/4` lottery has mean wealth `2` and expected square-root
utility `1`. -/
theorem fair04_mean_and_expectedUtility :
    expectedUtility wealth04 fairCoin = 2 ∧
      expectedUtility ((√·) ∘ wealth04) fairCoin = 1 := by
  rw [expectedUtility_fairCoin, expectedUtility_fairCoin]
  simp only [Function.comp_apply, wealth04, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.sqrt_zero, sqrt_four]
  norm_num

/-- Week 9, exercise 1: `1` is the unique certainty equivalent on `[0, 4]`, and the risk
premium (mean minus certainty equivalent) is `1`. -/
theorem fair04_certaintyEquivalent :
    IsCertaintyEquivalent (Set.Icc 0 4) (√·) wealth04 fairCoin 1 ∧
      (∀ c, IsCertaintyEquivalent (Set.Icc 0 4) (√·) wealth04 fairCoin c → c = 1) ∧
      expectedUtility wealth04 fairCoin - 1 = 1 := by
  have hce : IsCertaintyEquivalent (Set.Icc 0 4) (√·) wealth04 fairCoin 1 :=
    ⟨⟨zero_le_one, by norm_num⟩, by
      rw [fair04_mean_and_expectedUtility.2]; exact Real.sqrt_one⟩
  have hmono : StrictMonoOn (√· : ℝ → ℝ) (Set.Icc 0 4) :=
    fun x hx _ _ hxy => Real.sqrt_lt_sqrt hx.1 hxy
  have hz : ∀ x, wealth04 x ∈ Set.Icc (0 : ℝ) 4 := by
    intro x; fin_cases x <;> norm_num [wealth04]
  have hu := existsUnique_isCertaintyEquivalent fairCoin Real.continuous_sqrt.continuousOn
    hmono hz
  refine ⟨hce, fun c hc => hu.unique hc hce, ?_⟩
  rw [fair04_mean_and_expectedUtility.1]; norm_num

/-- The loss: `4` in state `0`, nothing in state `1`. -/
def loss : Fin 2 → ℝ := ![4, 0]

/-- Week 9, exercise 2: with wealth `4` and the loss above, buying nothing leaves the `0/4`
lottery with expected utility `1`; fair full insurance pays wealth `2` for sure, with expected
utility `√2 > 1`. -/
theorem insurance_sqrt :
    (∀ x, insuredWealth fairCoin 4 loss 0 x = wealth04 x) ∧
      (∀ x, insuredWealth fairCoin 4 loss loss x = 2) ∧
      expectedUtility ((√·) ∘ insuredWealth fairCoin 4 loss 0) fairCoin = 1 ∧
      expectedUtility ((√·) ∘ insuredWealth fairCoin 4 loss loss) fairCoin = √2 ∧
      (1 : ℝ) < √2 := by
  have hno : ∀ x, insuredWealth fairCoin 4 loss 0 x = wealth04 x := by
    intro x
    have hE : expectedUtility (0 : Fin 2 → ℝ) fairCoin = 0 := by
      rw [expectedUtility_fairCoin]; simp
    simp only [insuredWealth, hE, Pi.zero_apply]
    fin_cases x <;> norm_num [loss, wealth04]
  have hfull : ∀ x, insuredWealth fairCoin 4 loss loss x = 2 := by
    intro x
    rw [insuredWealth_self, expectedUtility_fairCoin]
    norm_num [loss]
  refine ⟨hno, hfull, ?_, ?_, ?_⟩
  · have : insuredWealth fairCoin 4 loss 0 = wealth04 := funext hno
    rw [this]; exact fair04_mean_and_expectedUtility.2
  · rw [expectedUtility_fairCoin]
    simp only [Function.comp_apply, hfull]
    ring
  · rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two

/-- The same comparison as a consequence of the library's fair-insurance theorem: square root
is concave on `[0, ∞)`, so full insurance is weakly better than no insurance. -/
theorem insurance_sqrt_of_concave :
    expectedUtility ((√·) ∘ insuredWealth fairCoin 4 loss 0) fairCoin ≤
      expectedUtility ((√·) ∘ insuredWealth fairCoin 4 loss loss) fairCoin :=
  expectedUtility_insuredWealth_le_full Real.strictConcaveOn_sqrt.concaveOn fairCoin 4 loss 0
    (fun x => by rw [insurance_sqrt.1 x]; fin_cases x <;> norm_num [wealth04])

end Week9

/-! ## Week 10: CDF tests on three ordered prizes -/

/-- Make the three-prize lottery with the given normalized nonnegative weights. -/
noncomputable def fromWeights (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
    StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg i := by simpa using hw i
  total := by simpa [Finsupp.sum_fintype] using ht

/-- The exercise lottery with weights 0.3, 0.4 and 0.3, in prize order. -/
noncomputable def lowerLottery : StdSimplex ℝ (Fin 3) :=
  fromWeights ![3 / 10, 4 / 10, 3 / 10] (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_three])

/-- The exercise lottery with weights 0.2, 0.3 and 0.5, in prize order. -/
noncomputable def upperLottery : StdSimplex ℝ (Fin 3) :=
  fromWeights ![2 / 10, 3 / 10, 5 / 10] (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_three])

/-- Total probability assigned to prizes at or below the indicated threshold. -/
def cumulative (p : StdSimplex ℝ (Fin 3)) (t : Fin 3) : ℝ :=
  ∑ x ∈ Finset.univ.filter (· ≤ t), p.weights x

/-- The two CDFs at all three thresholds, including total mass one at the last prize. -/
theorem workedCDFs (t : Fin 3) :
    cumulative upperLottery t = (![1 / 5, 1 / 2, 1] : Fin 3 → ℝ) t ∧
    cumulative lowerLottery t = (![3 / 10, 7 / 10, 1] : Fin 3 → ℝ) t := by
  fin_cases t <;>
    norm_num [cumulative, upperLottery, lowerLottery, fromWeights, Finset.sum_filter,
      Fin.sum_univ_three, Finsupp.coe_equivFunOnFinite_symm]

/-- The upper lottery first-order dominates the lower; their means are 1.3 and 1. -/
theorem workedDominance : FirstOrderDominates upperLottery lowerLottery ∧
    expectedUtility value upperLottery = 13 / 10 ∧ expectedUtility value lowerLottery = 1 := by
  refine ⟨fun t => ?_, ?_, ?_⟩
  · change cumulative upperLottery t ≤ cumulative lowerLottery t
    rw [(workedCDFs t).1, (workedCDFs t).2]
    fin_cases t <;> norm_num
  · norm_num [expectedUtility, upperLottery, fromWeights, Fin.sum_univ_three, value,
      Finsupp.coe_equivFunOnFinite_symm]
  · norm_num [expectedUtility, lowerLottery, fromWeights, Fin.sum_univ_three, value,
      Finsupp.coe_equivFunOnFinite_symm]

/-- A lottery with mean 0.9 whose CDF crosses that of the fair endpoint lottery. -/
noncomputable def lowerMean : StdSimplex ℝ (Fin 3) :=
  fromWeights ![1 / 10, 9 / 10, 0] (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_three])

/-- The fair endpoint lottery has the higher mean but neither lottery dominates the other. -/
theorem higherMean_incomparable :
    expectedUtility value lowerMean = 9 / 10 ∧ expectedUtility value extremes = 1 ∧
    ¬ FirstOrderDominates extremes lowerMean ∧ ¬ FirstOrderDominates lowerMean extremes := by
  refine ⟨?_, original_tie.1, ?_, ?_⟩
  · norm_num [expectedUtility, lowerMean, fromWeights, Fin.sum_univ_three, value,
      Finsupp.coe_equivFunOnFinite_symm]
  · intro h
    have h0 := h 0
    norm_num [Finset.sum_filter, Fin.sum_univ_three, lowerMean, fromWeights,
      Finsupp.coe_equivFunOnFinite_symm, extremes, mix_weights, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul, StdSimplex.weights_single, Finsupp.single_apply] at h0
  · intro h
    have h1 := h 1
    norm_num [Finset.sum_filter, Fin.sum_univ_three, lowerMean, fromWeights,
      Finsupp.coe_equivFunOnFinite_symm, extremes, mix_weights, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul, StdSimplex.weights_single, Finsupp.single_apply] at h1

end DomainsTest.Economics.ExpectedUtility.DecisionExercises
