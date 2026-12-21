/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.InterimOfDominant
import MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction
import all MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueBound
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Simple vs. optimal mechanisms, Unit 1: Problems 1.4 and 1.5

The course lesson numbers the bidders `1` and `2`; here they are `0` and `1`. There are two
bidders, a single item, the library's `QuasilinearMechanism` with the
single-item feasible set `feasibleSet (Fin 2)` (allocations nonnegative and summing to at most
`1`, so the seller can withhold), and the interim rules `interimAlloc` and `interimPayment`
(Bochner integrals over the product of the value laws, bidder `i`'s coordinate overwritten).

**Problem 1.4: a payment slice that is not integrable.** The mechanism never allocates, and
bidder `0` receives bidder `1`'s report: `pay b 0 = -b 1`, `pay b 1 = 0`.
* It is DSIC (`IsDSIC`) and ex post individually rational (`IsIndividuallyRational`). Individual
  rationality is over nonnegative profiles only: at the real profile where bidder `1` reports
  `-1`, bidder `0` has utility `-1`.
* Under the product of two equal-revenue laws (`pareto`, the value `1/U`, density `1/v²` on
  `[1, ∞)`), the payment is not integrable jointly, and its slice at every own report `s ∈ ℝ` is
  not integrable either. The integrability hypothesis of
  `isIncentiveCompatibleOn_interim_of_isDSIC` fails, and the Bochner interim payment is `0` at
  every report.
* The subsidy `-pay t 0 = t 1` is nonnegative with infinite extended expectation, so the
  payment's extended expectation is `-∞`, while the totalized Bochner interim payment is `0`.
  That `0` is not an expected payment.

**Problem 1.5: BIC and interim IR, not DSIC.** Independent fair bits: each value law is
`(1/2) δ₀ + (1/2) δ₁`. Bidder `1` never gets the item and never pays. Bidder `0`'s allocation and
payment follow the worked table, with a report `≥ 1` read as `1` and a report `< 1` read as `0`:

| `(b₀, b₁)` | `x₀` | `t₀` |
|---|---|---|
| `(0, 0)` | `0` | `0` |
| `(0, 1)` | `1/2` | `0` |
| `(1, 0)` | `1` | `1/2` |
| `(1, 1)` | `0` | `0` |

* The interim pairs are `X₀(0) = 1/4`, `T₀(0) = 0` and `X₀(1) = 1/2`, `T₀(1) = 1/4`. More
  generally, a report `s` gets `(1/4, 0)` for `s < 1` and `(1/2, 1/4)` for `s ≥ 1`.
* BIC holds on the support `{0, 1}`. Because of the threshold at `1`, it also holds for all
  nonnegative true types against all nonnegative reports (`IsIncentiveCompatibleOn … 0 B` for
  every `B`). Interim IR holds for every nonnegative type. Bidder `1`'s interim rules are `0`.
* The mechanism is ex post individually rational, but not DSIC: at the profile `(1, 1)`, bidder
  `0` of value `1` gets `0` by reporting `1` and `1/2` by reporting `0`.
* Control: reading reports `≥ 1/4` as `1` keeps BIC on the support, but a type `1/2` then gains
  `1/8` by reporting `0`, so BIC fails on `[0, 1]`.

The general phenomenon of a jointly integrable payment with a nonintegrable slice is shown in the
tests of `AnonymousPricingOptimalBound` and `VirtualSurplusBound`; here the joint payment is not
integrable either.

The equal-revenue law `pareto` and its existing nonintegrability fact `not_integrable_id_pareto`
are reused, with `import all`, from the test module of `VirtualRevenueBound`. The reuse stays
inside this test module.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.CourseUnit1Incentives

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction (feasibleSet)
open MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueBound
  (pareto pareto_Iio_zero not_integrable_id_pareto)

/-! ## Problem 1.4 -/

/-- Never allocate; bidder `0` receives bidder `1`'s report. -/
noncomputable def subsidy : QuasilinearMechanism (Fin 2) (feasibleSet (Fin 2)) where
  alloc _ _ := 0
  pay b i := if i = 0 then -b 1 else 0
  alloc_mem _ _ := ⟨fun _ => le_rfl, by simp⟩

private lemma subsidy_utility_zero (v : ℝ) (b : Fin 2 → ℝ) (s : ℝ) :
    subsidy.utility 0 v (Function.update b 0 s) = b 1 := by
  simp [QuasilinearMechanism.utility, subsidy, Function.update]

private lemma subsidy_utility_one (v : ℝ) (b : Fin 2 → ℝ) (s : ℝ) :
    subsidy.utility 1 v (Function.update b 1 s) = 0 := by
  simp [QuasilinearMechanism.utility, subsidy]

theorem subsidy_isDSIC : subsidy.IsDSIC := by
  intro i v b' b _ _ _
  fin_cases i
  · simp only [Fin.zero_eta, subsidy_utility_zero, le_refl]
  · simp only [Fin.mk_one, subsidy_utility_one, le_refl]

theorem subsidy_isIndividuallyRational : subsidy.IsIndividuallyRational := by
  intro i v b _ hb
  fin_cases i
  · simpa only [Fin.zero_eta, subsidy_utility_zero] using hb 1
  · simp only [Fin.mk_one, subsidy_utility_one, le_refl]

/-- Individual rationality is a statement about nonnegative profiles: at the real profile where
bidder `1` reports `-1`, the truthful bidder `0` of value `1` has utility `-1`. -/
example : subsidy.utility 0 1 (Function.update (fun j => if j = 0 then 1 else -1) 0 1) = -1 := by
  rw [subsidy_utility_zero]; simp

/-- The prior: independent equal-revenue values. -/
noncomputable abbrev paretoPi : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 => pareto

private lemma not_integrable_neg_coord : ¬ Integrable (fun t : Fin 2 → ℝ => -t 1) paretoPi := by
  intro h
  have h1 : Integrable (fun t : Fin 2 → ℝ => t 1) paretoPi := by simpa using h.neg
  exact not_integrable_id_pareto
    (((measurePreserving_eval (fun _ : Fin 2 => pareto) 1).integrable_comp
      aestronglyMeasurable_id).1 h1)

/-- The joint payment of bidder `0` is not integrable. -/
theorem subsidy_pay_not_integrable : ¬ Integrable (fun t => subsidy.pay t 0) paretoPi := by
  simpa [subsidy] using not_integrable_neg_coord

/-- Bidder `0`'s payment slice at every real own report is not integrable. -/
theorem subsidy_slice_not_integrable (s : ℝ) :
    ¬ Integrable (fun t => subsidy.pay (Function.update t 0 s) 0) paretoPi := by
  have : (fun t : Fin 2 → ℝ => subsidy.pay (Function.update t 0 s) 0) = fun t => -t 1 := by
    funext t; simp [subsidy, Function.update]
  rw [this]
  exact not_integrable_neg_coord

/-- The hypothesis of the integration theorem fails on every interval of reports. -/
example (a b : ℝ) (hab : a ≤ b) :
    ¬ ∀ s ∈ Icc a b, Integrable (fun t => subsidy.pay (Function.update t 0 s) 0) paretoPi :=
  fun h => subsidy_slice_not_integrable a (h a ⟨le_rfl, hab⟩)

/-- The Bochner interim payment is `0` at every report, and so is the interim allocation. -/
theorem subsidy_interim (s : ℝ) :
    interimPayment paretoPi subsidy.pay 0 s = 0 ∧ interimAlloc paretoPi subsidy.alloc 0 s = 0 :=
  ⟨integral_undef (subsidy_slice_not_integrable s), by simp [interimAlloc, subsidy]⟩

/-- The subsidy `-pay t 0 = t 1` is nonnegative almost surely, with infinite extended
expectation. -/
theorem subsidy_lintegral_eq_top :
    ∫⁻ t, ENNReal.ofReal (-subsidy.pay t 0) ∂paretoPi = ∞ := by
  have hnn : 0 ≤ᵐ[paretoPi] fun t : Fin 2 → ℝ => t 1 := by
    have hq := (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 => pareto) 1).ae
      (measure_eq_zero_iff_ae_notMem.1 pareto_Iio_zero)
    filter_upwards [hq] with t ht
    simpa [Function.eval] using ht
  by_contra hne
  have hfin : ∫⁻ t, ENNReal.ofReal (t 1) ∂paretoPi < ∞ := by
    simpa [subsidy] using lt_top_iff_ne_top.2 hne
  exact not_integrable_neg_coord (Integrable.neg
    ⟨(measurable_pi_apply 1).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2 hfin⟩)

/-- So the interim truthful utility computed from the Bochner rules is `0` for every type,
although the bidder's subsidy has infinite expectation. -/
example (v : ℝ) :
    truthfulUtility (interimAlloc paretoPi subsidy.alloc 0)
      (interimPayment paretoPi subsidy.pay 0) v = 0 := by
  rw [truthfulUtility, (subsidy_interim v).1, (subsidy_interim v).2]; ring

/-! ## Problem 1.5 -/

/-- A fair bit: `0` or `1` with probability `1/2` each. -/
noncomputable def bit : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1

instance : IsProbabilityMeasure bit :=
  ⟨by simp [bit, ENNReal.inv_two_add_inv_two]⟩

/-- Independent fair bits. -/
noncomputable abbrev bits : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 => bit

/-- Integrating a function of bidder `1`'s value against independent fair bits. -/
private lemma integral_bits {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ t, g (t 1) ∂bits = (g 0 + g 1) / 2 := by
  have hm := measurePreserving_eval (fun _ : Fin 2 => bit) 1
  rw [← integral_map (measurable_pi_apply 1).aemeasurable (by rw [hm.map_eq]; exact
    hg.aestronglyMeasurable), hm.map_eq, bit,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- Bidder `0`'s allocation in the worked table: a report at least `θ` is read as `1`. -/
noncomputable def x0 (θ s r : ℝ) : ℝ :=
  if θ ≤ s then (if θ ≤ r then 0 else 1) else (if θ ≤ r then 1 / 2 else 0)

/-- Bidder `0`'s payment in the worked table. -/
noncomputable def t0 (θ s r : ℝ) : ℝ := if θ ≤ s then (if θ ≤ r then 0 else 1 / 2) else 0

private lemma x0_nonneg (θ s r : ℝ) : 0 ≤ x0 θ s r := by unfold x0; split_ifs <;> norm_num

private lemma x0_le_one (θ s r : ℝ) : x0 θ s r ≤ 1 := by unfold x0; split_ifs <;> norm_num

/-- The table mechanism; bidder `1` never gets the item and never pays. -/
noncomputable def table (θ : ℝ) : QuasilinearMechanism (Fin 2) (feasibleSet (Fin 2)) where
  alloc b i := if i = 0 then x0 θ (b 0) (b 1) else 0
  pay b i := if i = 0 then t0 θ (b 0) (b 1) else 0
  alloc_mem b _ := ⟨fun i => by fin_cases i <;> simp [x0_nonneg], by simp [x0_le_one]⟩

-- The four cells.
example : (table 1).alloc ![0, 0] 0 = 0 ∧ (table 1).pay ![0, 0] 0 = 0 := by
  norm_num [table, x0, t0]
example : (table 1).alloc ![0, 1] 0 = 1 / 2 ∧ (table 1).pay ![0, 1] 0 = 0 := by
  norm_num [table, x0, t0]
example : (table 1).alloc ![1, 0] 0 = 1 ∧ (table 1).pay ![1, 0] 0 = 1 / 2 := by
  norm_num [table, x0, t0]
example : (table 1).alloc ![1, 1] 0 = 0 ∧ (table 1).pay ![1, 1] 0 = 0 := by
  norm_num [table, x0, t0]

private lemma measurable_x0 (θ s : ℝ) : Measurable (x0 θ s) := by
  unfold x0
  split_ifs
  · exact Measurable.ite measurableSet_Ici measurable_const measurable_const
  · exact Measurable.ite measurableSet_Ici measurable_const measurable_const

private lemma measurable_t0 (θ s : ℝ) : Measurable (t0 θ s) := by
  unfold t0
  split_ifs
  · exact Measurable.ite measurableSet_Ici measurable_const measurable_const
  · exact measurable_const

/-- **Bidder `0`'s interim allocation**: `1/2` for a report at least `θ`, `1/4` below, when
`0 < θ ≤ 1`. -/
theorem interimAlloc_table {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (s : ℝ) :
    interimAlloc bits (table θ).alloc 0 s = if θ ≤ s then 1 / 2 else 1 / 4 := by
  have : (fun t : Fin 2 → ℝ => (table θ).alloc (Function.update t 0 s) 0) =
      fun t => x0 θ s (t 1) := by
    funext t; simp [table, Function.update]
  rw [interimAlloc, this, integral_bits (measurable_x0 θ s)]
  unfold x0
  simp only [not_le.2 h0, h1, ↓reduceIte]
  split_ifs <;> norm_num

/-- **Bidder `0`'s interim payment**, for a threshold `0 < θ ≤ 1`: `1/4` for a report at least
`θ`, `0` below. -/
theorem interimPayment_table {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (s : ℝ) :
    interimPayment bits (table θ).pay 0 s = if θ ≤ s then 1 / 4 else 0 := by
  have : (fun t : Fin 2 → ℝ => (table θ).pay (Function.update t 0 s) 0) =
      fun t => t0 θ s (t 1) := by
    funext t; simp [table, Function.update]
  rw [interimPayment, this, integral_bits (measurable_t0 θ s)]
  unfold t0
  simp only [not_le.2 h0, h1, ↓reduceIte]
  split_ifs <;> norm_num

/-- The threshold condition `θ ≤ 1` is needed for the payment formula. With `θ = 2`, a report `2`
is at least the threshold, but both fair bits of the other bidder are below it, so bidder `0`
always pays `1/2`: the interim payment is `1/2`, not `1/4`. -/
example : interimPayment bits (table 2).pay 0 2 = 1 / 2 ∧
    interimPayment bits (table 2).pay 0 2 ≠ 1 / 4 := by
  have : (fun t : Fin 2 → ℝ => (table 2).pay (Function.update t 0 2) 0) =
      fun t => t0 2 2 (t 1) := by
    funext t; simp [table, Function.update]
  have h : interimPayment bits (table 2).pay 0 2 = 1 / 2 := by
    rw [interimPayment, this, integral_bits (measurable_t0 2 2)]
    norm_num [t0]
  exact ⟨h, by rw [h]; norm_num⟩

/-- The worked interim pairs at the two types. -/
example : interimAlloc bits (table 1).alloc 0 0 = 1 / 4 ∧
    interimPayment bits (table 1).pay 0 0 = 0 ∧
    interimAlloc bits (table 1).alloc 0 1 = 1 / 2 ∧
    interimPayment bits (table 1).pay 0 1 = 1 / 4 := by
  simp only [interimAlloc_table one_pos le_rfl, interimPayment_table one_pos le_rfl]
  norm_num

/-- Bidder `1`'s interim rules are `0`. -/
theorem interim_table_one (θ s : ℝ) :
    interimAlloc bits (table θ).alloc 1 s = 0 ∧ interimPayment bits (table θ).pay 1 s = 0 := by
  simp [interimAlloc, interimPayment, table]

/-- **BIC on the support**: for true types and reports in `{0, 1}`, truthful reporting is
optimal for bidder `0`, for every threshold `0 < θ ≤ 1`. -/
theorem bic_support {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    ∀ v ∈ ({0, 1} : Set ℝ), ∀ s ∈ ({0, 1} : Set ℝ),
      v * interimAlloc bits (table θ).alloc 0 s - interimPayment bits (table θ).pay 0 s ≤
        truthfulUtility (interimAlloc bits (table θ).alloc 0)
          (interimPayment bits (table θ).pay 0) v := by
  intro v hv s hs
  rw [truthfulUtility, interimAlloc_table h0 h1, interimAlloc_table h0 h1,
    interimPayment_table h0 h1, interimPayment_table h0 h1]
  rcases hv with rfl | rfl <;> rcases hs with rfl | rfl <;>
    simp only [not_le.2 h0, h1, ↓reduceIte] <;> norm_num

/-- **BIC for all nonnegative types and reports** with the threshold `1`. -/
theorem bic_nonneg (B : ℝ) :
    IsIncentiveCompatibleOn (interimAlloc bits (table 1).alloc 0)
      (interimPayment bits (table 1).pay 0) 0 B := by
  intro s hs t ht
  rw [truthfulUtility, interimAlloc_table one_pos le_rfl, interimAlloc_table one_pos le_rfl,
    interimPayment_table one_pos le_rfl, interimPayment_table one_pos le_rfl]
  split_ifs with h1 h2 h2 <;> nlinarith [ht.1]

/-- Bidder `1` is trivially incentive compatible. -/
example (B : ℝ) : IsIncentiveCompatibleOn (interimAlloc bits (table 1).alloc 1)
    (interimPayment bits (table 1).pay 1) 0 B := by
  intro s _ t _
  simp [truthfulUtility, (interim_table_one 1 s).1, (interim_table_one 1 s).2,
    (interim_table_one 1 t).1, (interim_table_one 1 t).2]

/-- **Interim IR** for every nonnegative type. -/
theorem interimIR (v : ℝ) (hv : 0 ≤ v) :
    0 ≤ truthfulUtility (interimAlloc bits (table 1).alloc 0)
      (interimPayment bits (table 1).pay 0) v := by
  rw [truthfulUtility, interimAlloc_table one_pos le_rfl, interimPayment_table one_pos le_rfl]
  split_ifs with h <;> nlinarith

/-- Ex post individual rationality holds as well. -/
theorem table_isIndividuallyRational : (table 1).IsIndividuallyRational := by
  intro i v b hv _
  fin_cases i
  · simp only [QuasilinearMechanism.utility, table, Fin.zero_eta, ↓reduceIte,
      Function.update_self, x0, t0]
    rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    split_ifs <;> nlinarith
  · simp [QuasilinearMechanism.utility, table]

/-- **Not DSIC**: at the profile `(1, 1)`, bidder `0` of value `1` gets `0` truthfully and `1/2`
by reporting `0`. -/
theorem table_not_isDSIC : ¬ (table 1).IsDSIC := by
  intro h
  have := h 0 1 0 (fun _ => 1) zero_le_one le_rfl fun _ => zero_le_one
  norm_num [QuasilinearMechanism.utility, table, x0, t0, Function.update] at this

example : (table 1).utility 0 1 ![1, 1] = 0 ∧ (table 1).utility 0 1 ![0, 1] = 1 / 2 := by
  norm_num [QuasilinearMechanism.utility, table, x0, t0]

/-- Reports between the cells are read by the threshold: `1/2` as `0` and `5` as `1`. -/
example : interimAlloc bits (table 1).alloc 0 (1 / 2) = 1 / 4 ∧
    interimAlloc bits (table 1).alloc 0 5 = 1 / 2 := by
  simp only [interimAlloc_table one_pos le_rfl]; norm_num

/-- **Control: the threshold matters off the support.** With reports `≥ 1/4` read as `1`, BIC
still holds on `{0, 1}`, but the type `1/2` gains `1/8` by reporting `0`. -/
example : ¬ IsIncentiveCompatibleOn (interimAlloc bits (table (1 / 4)).alloc 0)
    (interimPayment bits (table (1 / 4)).pay 0) 0 1 := by
  intro h
  have := h 0 ⟨le_rfl, zero_le_one⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [truthfulUtility, interimAlloc_table (by norm_num) (by norm_num),
    interimAlloc_table (by norm_num) (by norm_num), interimPayment_table (by norm_num)
    (by norm_num), interimPayment_table (by norm_num) (by norm_num)] at this
  norm_num at this

example : ∀ v ∈ ({0, 1} : Set ℝ), ∀ s ∈ ({0, 1} : Set ℝ),
    v * interimAlloc bits (table (1 / 4)).alloc 0 s - interimPayment bits (table (1 / 4)).pay 0 s ≤
      truthfulUtility (interimAlloc bits (table (1 / 4)).alloc 0)
        (interimPayment bits (table (1 / 4)).pay 0) v :=
  bic_support (by norm_num) (by norm_num)

/-! ## Axioms

The declarations of this test module are private to it (it imports the equal-revenue law from
another test module with `import all`), so their names print with the `_private` prefix. -/

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.CourseUnit1Incentives.0.MathlibExtTest.GameTheory.MechanismDesign.CourseUnit1Incentives.subsidy_lintegral_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms subsidy_lintegral_eq_top

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.CourseUnit1Incentives.0.MathlibExtTest.GameTheory.MechanismDesign.CourseUnit1Incentives.table_not_isDSIC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms table_not_isDSIC

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.CourseUnit1Incentives.0.MathlibExtTest.GameTheory.MechanismDesign.CourseUnit1Incentives.bic_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bic_nonneg

end MathlibExtTest.GameTheory.MechanismDesign.CourseUnit1Incentives
