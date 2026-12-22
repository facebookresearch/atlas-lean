/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.SupportEnvelope
import Mathlib.Tactic.NormNum

/-! # A two-point law where flat continuation fails

The value is `1` or `3`, each with probability `1 / 2`. The support menu offers type `1` nothing
and type `3` the item at price `2`; it is incentive compatible and individually rational between
the two support types. Its flat continuation, the item at price `2` to every type `t ≥ 3`, is not
incentive compatible on `[0, 3]`: type `5 / 2` gains `1 / 2` by reporting `3`. So
`integral_payment_le_of_concave_general` does not apply to these rules, while
`integral_payment_le_of_concave_support` does.

* Off the support the menu utility differs from the flat continuation: at the type `5 / 2` it
  is `1 / 2` (attained by the support option of type `3`), while the flat rules give `0`.
* Off the support the envelope allocation is the right derivative of the menu utility: at
  `5 / 2` both are `1`.
* The least-type lemma gives `IsIncentiveCompatibleOn.utility_nonneg_of_lowest` on an interval.
* Without individual rationality on the support the subgradient inequality fails: on
  `S = [1, 2]`, the rules `Q = 1`, `P = 3` are incentive compatible and allocate in `[0, 1]`,
  but the menu utility is `0` at `1` and `2` while the allocation at `1` is `1`.
* Without bounded options the menu utility is the real `sSup` convention `0`, not an upper bound:
  on `S = [1, ∞)` with `Q s = s` and `P s = s - 1`, the menu utility is `1 / 2` at `1 / 2` and
  `0` at `2`, while the option `2` gives type `2` the utility `3`.
* Negative control: the carrier hypothesis is needed. For the point mass at `1` and `S = {3}`,
  the constant rules that allocate the item and charge `3` at every report are incentive
  compatible and individually rational on `S`, the buyer's actual type `1` has utility `-2`,
  and the expected payment `3` exceeds `R 1 = 1` for the curve `R q = q`, which satisfies
  `c * q ≤ R q` whenever `c ≥ 0`, `q ∈ [0, 1]` and `q ≤ P[V ≥ c]`.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.ExAnteRelaxation.SupportEnvelope

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

/-- The law `(δ₁ + δ₃) / 2`. -/
private noncomputable abbrev μ : Measure ℝ :=
  (2⁻¹ : ENNReal) • Measure.dirac 1 + (2⁻¹ : ENNReal) • Measure.dirac 3

private instance : IsProbabilityMeasure μ :=
  ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

open Classical in
private theorem μ_real {s : Set ℝ} (hs : MeasurableSet s) :
    μ.real s = (if (1 : ℝ) ∈ s then (2⁻¹ : ℝ) else 0) + (if (3 : ℝ) ∈ s then 2⁻¹ else 0) := by
  have hh : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
  by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h3 : (3 : ℝ) ∈ s <;>
    simp [measureReal_def, Measure.dirac_apply' _ hs, h1, h3, ENNReal.inv_two_add_inv_two, hh]

/-- The flat continuation of the support menu: the item at price `2` from type `3` on. -/
private noncomputable def Q (t : ℝ) : ℝ := if 3 ≤ t then 1 else 0

private noncomputable def P (t : ℝ) : ℝ := if 3 ≤ t then 2 else 0

private abbrev S : Set ℝ := {1, 3}

-- Flat continuation fails: type `5 / 2` prefers the option of type `3`.
example : ¬ IsIncentiveCompatibleOn Q P 0 3 := by
  intro h
  have := h 3 ⟨by norm_num, le_rfl⟩ (5 / 2) ⟨by norm_num, by norm_num⟩
  norm_num [Q, P, truthfulUtility] at this

private theorem hIC : ∀ s ∈ S, ∀ t ∈ S, t * Q s - P s ≤ truthfulUtility Q P t := by
  simp only [S, mem_insert_iff, mem_singleton_iff]
  rintro s (rfl | rfl) t (rfl | rfl) <;> norm_num [Q, P, truthfulUtility]

private theorem hQmem (t : ℝ) : Q t ∈ Icc (0 : ℝ) 1 := by
  unfold Q; split_ifs <;> norm_num

private theorem hQ : ∀ t ∈ S, Q t ∈ Icc (0 : ℝ) 1 := fun t _ => hQmem t

-- Individual rationality on the support, from the least support type `1`.
private theorem hIR : ∀ t ∈ S, 0 ≤ truthfulUtility Q P t :=
  truthfulUtility_nonneg_of_isLeast (m := 1) hIC (fun t ht => (hQ t ht).1)
    ⟨by simp [S], fun t ht => by rcases ht with rfl | rfl <;> norm_num⟩
    (by norm_num [Q, P, truthfulUtility])

private theorem μ_compl : μ Sᶜ = 0 := by
  simp [S, Measure.dirac_apply']

private theorem μ_Iio : μ (Iio 0) = 0 := by
  simp [Measure.dirac_apply' _ measurableSet_Iio]

/-- The constant curve `3 / 2` satisfies the posted-price condition for `μ`: `c * q ≤ 3 / 2`
whenever `c ≥ 0`, `q ∈ [0, 1]` and `q ≤ μ.real [c, ∞)`. -/
private theorem μ_majorized (c : ℝ) (hc : 0 ≤ c) (q : ℝ) (_hq : q ∈ Icc (0 : ℝ) 1)
    (hcq : q ≤ μ.real (Ici c)) : c * q ≤ (fun _ : ℝ => (3 / 2 : ℝ)) q := by
  rw [μ_real measurableSet_Ici] at hcq
  simp only [mem_Ici] at hcq ⊢
  split_ifs at hcq with h1 h3 h3
  · nlinarith
  · linarith
  · nlinarith
  · nlinarith

private theorem integrable_P : Integrable P μ :=
  Integrable.of_bound (Measurable.ite measurableSet_Ici measurable_const measurable_const
    |>.aestronglyMeasurable) 2 (ae_of_all _ fun t => by unfold P; split_ifs <;> norm_num)

-- The support-only bound applies.
example : ∫ t, P t ∂μ ≤ (fun _ : ℝ => (3 / 2 : ℝ)) (∫ t, Q t ∂μ) :=
  integral_payment_le_of_concave_support μ_Iio μ_compl hIC hQ hIR integrable_P
    (concaveOn_const _ (convex_Icc 0 1)) μ_majorized

-- The menu earns `1`: type `3` buys at `2`.
example : ∫ t, P t ∂μ = 1 := by
  have : P = (Ici 3).indicator fun _ => (2 : ℝ) := by
    funext t; simp [P, Set.indicator, mem_Ici]
  rw [this, integral_indicator_const _ measurableSet_Ici, μ_real measurableSet_Ici]
  norm_num

-- The envelope interim rules agree with the menu on the support and are incentive compatible
-- at every type.
example : envelopePay S Q P 3 = 2 ∧ envelopeAlloc S Q P 3 = 1 ∧
    IsIncentiveCompatibleOn (envelopeAlloc S Q P) (envelopePay S Q P) 0 3 := by
  refine ⟨?_, ?_, isIncentiveCompatibleOn_envelope hIC hQ hIR 0 3⟩
  · rw [envelopePay_of_mem hIC hQ hIR (by simp [S])]
    norm_num [P]
  · rw [envelopeAlloc_of_mem (by simp [S])]
    norm_num [Q]

/-! ### Off the support the envelope keeps the support options -/

private theorem menuUtility_five_halves : menuUtility S Q P (5 / 2) = 1 / 2 := by
  refine le_antisymm (menuUtility_le (fun s hs => ?_) (by norm_num)) ?_
  · simp only [S, mem_insert_iff, mem_singleton_iff] at hs
    rcases hs with rfl | rfl <;> norm_num [Q, P]
  · have := le_menuUtility hIC hQ (show (3 : ℝ) ∈ S by simp [S]) (5 / 2)
    norm_num [Q, P] at this
    linarith

-- At the type `5 / 2` outside the support the envelope interim rules leave utility `1 / 2`, the
-- utility of the option of type `3`, while the flat continuation leaves `0`.
example : truthfulUtility (envelopeAlloc S Q P) (envelopePay S Q P) (5 / 2) = 1 / 2 ∧
    truthfulUtility Q P (5 / 2) = 0 := by
  refine ⟨by rw [truthfulUtility_envelope, menuUtility_five_halves], ?_⟩
  norm_num [truthfulUtility, Q, P]

-- Off the support the envelope allocation is the right derivative of the menu utility: at `5 / 2`
-- the menu utility is `t - 2` to the right, and the envelope allocation is `1`.
example : envelopeAlloc S Q P (5 / 2) = 1 := by
  have hU : ∀ y ∈ Ioi (5 / 2 : ℝ), menuUtility S Q P y = y - 2 := by
    intro y hy
    have hy' : (5 / 2 : ℝ) < y := hy
    refine le_antisymm (menuUtility_le (fun s hs => ?_) (by linarith)) ?_
    · simp only [S, mem_insert_iff, mem_singleton_iff] at hs
      rcases hs with rfl | rfl
      · norm_num [Q, P]
        linarith
      · norm_num [Q, P]
    · have := le_menuUtility hIC hQ (show (3 : ℝ) ∈ S by simp [S]) y
      norm_num [Q, P] at this
      linarith
  have h1 := hasDerivWithinAt_menuUtility hIC hQ (t := 5 / 2) (by norm_num [S])
  have h2 : HasDerivWithinAt (menuUtility S Q P) 1 (Ioi (5 / 2)) (5 / 2) := by
    refine ((hasDerivAt_id (5 / 2 : ℝ)).sub_const 2).hasDerivWithinAt.congr
      (fun y hy => hU y hy) ?_
    rw [menuUtility_five_halves]
    norm_num
  exact (uniqueDiffWithinAt_Ioi (5 / 2 : ℝ)).eq_deriv _ h1 h2

-- On an interval `[a, b]` with least element `a`, the least-type lemma gives the conclusion of
-- `IsIncentiveCompatibleOn.utility_nonneg_of_lowest` from the same hypotheses.
example {Q P : ℝ → ℝ} {a b : ℝ} (h : IsIncentiveCompatibleOn Q P a b)
    (hQ : ∀ t ∈ Icc a b, 0 ≤ Q t) (ha : 0 ≤ truthfulUtility Q P a) {t : ℝ} (ht : t ∈ Icc a b) :
    0 ≤ truthfulUtility Q P t :=
  truthfulUtility_nonneg_of_isLeast h hQ (isLeast_Icc (ht.1.trans ht.2)) ha t ht

/-! ### The subgradient inequality needs individual rationality on the support -/

private noncomputable def Q₂ (_ : ℝ) : ℝ := 1
private noncomputable def P₂ (_ : ℝ) : ℝ := 3

private theorem hIC₂ : ∀ s ∈ Icc (1 : ℝ) 2, ∀ t ∈ Icc (1 : ℝ) 2,
    t * Q₂ s - P₂ s ≤ truthfulUtility Q₂ P₂ t := by
  intro s _ t _
  norm_num [Q₂, P₂, truthfulUtility]

private theorem hQ₂ : ∀ t ∈ Icc (1 : ℝ) 2, Q₂ t ∈ Icc (0 : ℝ) 1 := by
  intro t _
  norm_num [Q₂]

private theorem menuUtility₂ {t : ℝ} (ht : t ≤ 2) : menuUtility (Icc 1 2) Q₂ P₂ t = 0 :=
  le_antisymm (menuUtility_le (fun s _ => by norm_num [Q₂, P₂]; linarith) le_rfl)
    (le_csSup (bddAbove_menu hIC₂ hQ₂ t) (Set.mem_insert _ _))

-- On `[1, 2]` the rules `Q = 1`, `P = 3` are incentive compatible with allocations in `[0, 1]`,
-- but type `1` has utility `-2`, and `menuUtility 1 + (2 - 1) * envelopeAlloc 1 ≤ menuUtility 2`
-- fails, since it reads `0 + 1 ≤ 0`.
example : truthfulUtility Q₂ P₂ 1 < 0 ∧
    ¬ (menuUtility (Icc 1 2) Q₂ P₂ 1 + (2 - 1) * envelopeAlloc (Icc 1 2) Q₂ P₂ 1 ≤
      menuUtility (Icc 1 2) Q₂ P₂ 2) := by
  refine ⟨by norm_num [truthfulUtility, Q₂, P₂], ?_⟩
  rw [menuUtility₂ (by norm_num), menuUtility₂ le_rfl,
    envelopeAlloc_of_mem (show (1 : ℝ) ∈ Icc 1 2 by norm_num)]
  norm_num [Q₂]

/-! ### Unbounded options: the menu utility is the `sSup` convention -/

private noncomputable def Q₃ (s : ℝ) : ℝ := s
private noncomputable def P₃ (s : ℝ) : ℝ := s - 1

-- On `S = [1, ∞)` with `Q s = s` and `P s = s - 1`, type `t` gets `1 + (t - 1) s` from report `s`.
-- At `t = 1 / 2` the best option is `s = 1`, with utility `1 / 2`.
example : menuUtility (Ici 1) Q₃ P₃ (1 / 2) = 1 / 2 := by
  refine le_antisymm (menuUtility_le (fun s hs => ?_) (by norm_num)) ?_
  · have : (1 : ℝ) ≤ s := hs
    norm_num [Q₃, P₃]
    linarith
  · refine le_csSup ⟨1 / 2, ?_⟩ (mem_insert_of_mem _ ⟨1, le_rfl, by norm_num [Q₃, P₃]⟩)
    rintro _ (rfl | ⟨s, hs, rfl⟩)
    · norm_num
    · have : (1 : ℝ) ≤ s := hs
      norm_num [Q₃, P₃]
      linarith

-- At `t = 2` the utilities `1 + s` are unbounded, so the menu utility is `0` and the option `2`,
-- with utility `3`, exceeds it.
example : menuUtility (Ici 1) Q₃ P₃ 2 = 0 ∧ ¬ (2 * Q₃ 2 - P₃ 2 ≤ menuUtility (Ici 1) Q₃ P₃ 2) := by
  have h : menuUtility (Ici 1) Q₃ P₃ 2 = 0 := by
    refine Real.sSup_of_not_bddAbove ?_
    rintro ⟨M, hM⟩
    have := hM (mem_insert_of_mem _ ⟨max 1 M, le_max_left _ _, rfl⟩)
    norm_num [Q₃, P₃] at this
    linarith [le_max_right 1 M]
  refine ⟨h, ?_⟩
  rw [h]
  norm_num [Q₃, P₃]

/-! ### Negative control: the support must carry the law -/

private noncomputable def Q₁ (_ : ℝ) : ℝ := 1
private noncomputable def P₁ (_ : ℝ) : ℝ := 3

-- On `S = {3}`, which does not carry the point mass at `1`, the constant rules allocating the
-- item and charging `3` at every report are incentive compatible and individually rational on
-- `S`, yet the expected payment `3` exceeds `R (∫ Q₁) = 1` for `R q = q`, which satisfies
-- `c * q ≤ R q` whenever `c ≥ 0`, `q ∈ [0, 1]` and `q ≤ P[V ≥ c]` for this point mass.
example :
    (Measure.dirac (1 : ℝ)) ({3} : Set ℝ)ᶜ ≠ 0 ∧
    (∀ s ∈ ({3} : Set ℝ), ∀ t ∈ ({3} : Set ℝ), t * Q₁ s - P₁ s ≤ truthfulUtility Q₁ P₁ t) ∧
    (∀ t ∈ ({3} : Set ℝ), 0 ≤ truthfulUtility Q₁ P₁ t) ∧
    ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => q) ∧
    (∀ c, 0 ≤ c → ∀ q ∈ Icc (0 : ℝ) 1, q ≤ (Measure.dirac (1 : ℝ)).real (Ici c) → c * q ≤ q) ∧
    (fun q : ℝ => q) (∫ t, Q₁ t ∂Measure.dirac (1 : ℝ)) < ∫ t, P₁ t ∂Measure.dirac (1 : ℝ) := by
  refine ⟨?_, ?_, ?_, (concaveOn_id (convex_Icc 0 1)), ?_, ?_⟩
  · rw [Measure.dirac_apply' _ (measurableSet_singleton 3).compl]
    simp
  · rintro s rfl t rfl; norm_num [Q₁, P₁, truthfulUtility]
  · rintro t rfl; norm_num [Q₁, P₁, truthfulUtility]
  · intro c hc q hq hcq
    rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici] at hcq
    by_cases h : c ≤ 1
    · nlinarith [hq.1]
    · have : q ≤ 0 := by simpa [Set.indicator, mem_Ici, h] using hcq
      have hq0 : q = 0 := le_antisymm this hq.1
      simp [hq0]
  · simp [Q₁, P₁]

-- The buyer's actual type `1` is not individually rational under these rules: utility `-2`.
example : truthfulUtility Q₁ P₁ 1 = -2 := by norm_num [truthfulUtility, Q₁, P₁]

/-! ### The auction form, with one bidder

The interim rules of the one-bidder mechanism `p t 0 = Q (t 0)`, `x t 0 = P (t 0)` are `Q` and
`P` themselves, so they are incentive compatible on the support `{1, 3}` and not on `[0, 3]`. -/

private noncomputable abbrev ν : Fin 1 → Measure ℝ := fun _ => μ

private theorem interim_eq (g : ℝ → ℝ) (s : ℝ) :
    (∫ t, g (Function.update t 0 s 0) ∂(Measure.pi ν)) = g s := by
  simp

example : ∫ t, ∑ i, P (t i) ∂(Measure.pi ν) ≤
    exAnteRevenue fun (_ : Fin 1) (_ : ℝ) => (3 / 2 : ℝ) := by
  have hQi : ∀ i, interimAlloc (Measure.pi ν) (fun t i => Q (t i)) i = Q := fun i => by
    funext s
    rw [Subsingleton.elim i 0]
    exact interim_eq Q s
  have hPi : ∀ i, interimPayment (Measure.pi ν) (fun t i => P (t i)) i = P := fun i => by
    funext s
    rw [Subsingleton.elim i 0]
    exact interim_eq P s
  refine integral_sum_payment_le_exAnteRevenue_support ν (fun _ => μ_Iio) (S := fun _ => S)
    (fun _ => μ_compl) (fun i => ?_) (fun t i => hQmem (t i)) (fun t => ?_) (fun i => ?_)
    (fun i => by rw [hQi, hPi]; exact hIC) (fun i => by rw [hQi, hPi]; exact hIR)
    (fun _ => concaveOn_const _ (convex_Icc 0 1)) (fun _ => μ_majorized)
    (bddAbove_exAnteValues fun _ => ⟨3 / 2, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩)
  · exact (Measurable.ite measurableSet_Ici measurable_const measurable_const).comp
      (measurable_pi_apply i)
  · simpa using (hQmem (t 0)).2
  · exact Integrable.of_bound (((Measurable.ite measurableSet_Ici measurable_const
      measurable_const).comp (measurable_pi_apply i)).aestronglyMeasurable) 2
      (ae_of_all _ fun t => by simp only [P]; split_ifs <;> norm_num)

end MathlibExtTest.GameTheory.MechanismDesign.ExAnteRelaxation.SupportEnvelope
