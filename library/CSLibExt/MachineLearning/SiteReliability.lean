/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import CSLibExt.MachineLearning.LatentVariable.GaussianMixture
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Empirical reliability at sites and in pooled encounter tables -/

@[expose] public section

namespace Cslib.MachineLearning.SiteReliability

/-- Encounter indices distinguish repeated observations with identical recorded values. -/
structure EncounterTable (ι G : Type*) where
  /-- **Encounter indices.**
  The finite set specifies which observed rows contribute.

Source: Vaicenavicius et al., [§§3.1 and 4.4](https://proceedings.mlr.press/v89/vaicenavicius19a/vaicenavicius19a.pdf#page=7),
for reliability diagrams; this field belongs to the empirical table model. -/
  encounters : Finset ι
  /-- **Site of an encounter.**
  The site label may come from an infinite type.

Source: Vaicenavicius et al., [§§3.1 and 4.4](https://proceedings.mlr.press/v89/vaicenavicius19a/vaicenavicius19a.pdf#page=7),
for reliability diagrams; this field belongs to the empirical table model. -/
  site : ι → G
  /-- **Binary-event forecast.**
  Each observed index has a recorded probability forecast.

Source: Vaicenavicius et al., [§§3.1 and 4.4](https://proceedings.mlr.press/v89/vaicenavicius19a/vaicenavicius19a.pdf#page=7),
for reliability diagrams; this field belongs to the empirical table model. -/
  forecast : ι → ℝ
  /-- **Observed binary outcome.**
  A true entry denotes an observed event.

Source: Vaicenavicius et al., [§§3.1 and 4.4](https://proceedings.mlr.press/v89/vaicenavicius19a/vaicenavicius19a.pdf#page=7),
for reliability diagrams; this field belongs to the empirical table model. -/
  outcome : ι → Bool
  /-- **Forecast range on observed rows.**
  Forecasts lie between zero and one on the finite table.

Source: Vaicenavicius et al., [§§3.1 and 4.4](https://proceedings.mlr.press/v89/vaicenavicius19a/vaicenavicius19a.pdf#page=7),
for reliability diagrams; this field belongs to the empirical table model. -/
  forecast_mem : ∀ i ∈ encounters, forecast i ∈ Set.Icc (0 : ℝ) 1

/-- `some g` restricts to site `g`; `none` pools encounters across sites. -/
noncomputable def population {ι G : Type*} (T : EncounterTable ι G)
    (g : Option G) (B : Set ℝ) : Finset ι := by
  classical
  exact T.encounters.filter fun i =>
    (match g with | none => True | some g => T.site i = g) ∧ T.forecast i ∈ B

/-- Sum of binary outcomes over the indicated encounter indices. -/
def eventSum {ι G : Type*} (T : EncounterTable ι G) (I : Finset ι) : ℝ :=
  ∑ i ∈ I, if T.outcome i then (1 : ℝ) else 0

/-- Only labels occurring in the table enter the finite pooled sums. -/
noncomputable def attainedSites {ι G : Type*} (T : EncounterTable ι G) : Finset G := by
  classical
  exact T.encounters.image T.site

/-- Data and laws for empirical reliability, calibration, and reliability-diagram bins. -/
structure EmpiricalReliability {ι G : Type*} (T : EncounterTable ι G) where
  /-- **Partial reliability profile.**
  A value, when present, is the event fraction at the queried forecast and population.

Source: Vaicenavicius et al., [§§3.1 and 4.4](https://proceedings.mlr.press/v89/vaicenavicius19a/vaicenavicius19a.pdf#page=7),
for reliability diagrams; this field belongs to the empirical table model. -/
  profile : Option G → ℝ → Option ℝ
  /-- **Calibration predicate for a population.**
  This field records exact agreement at each attained forecast.

Source: Vaicenavicius et al., [§§3.1 and 4.4](https://proceedings.mlr.press/v89/vaicenavicius19a/vaicenavicius19a.pdf#page=7),
for reliability diagrams; this field belongs to the empirical table model. -/
  calibrated : Option G → Prop
  /-- **Reliability-diagram bin point.**
  A populated bin gives a pair: mean forecast and observed event fraction.

Source: Vaicenavicius et al., [§§3.1 and 4.4](https://proceedings.mlr.press/v89/vaicenavicius19a/vaicenavicius19a.pdf#page=7),
for reliability diagrams; this field belongs to the empirical table model. -/
  binPoint : Option G → Set ℝ → Option (ℝ × ℝ)
  /-- **Bin calibration predicate.**
  This field records whether the bin has a point on the diagonal.

Source: Vaicenavicius et al., [§§3.1 and 4.4](https://proceedings.mlr.press/v89/vaicenavicius19a/vaicenavicius19a.pdf#page=7),
for reliability diagrams; this field belongs to the empirical table model. -/
  binCalibrated : Option G → Set ℝ → Prop
  profile_none : ∀ (g : Option G) (s : ℝ),
    profile g s = none ↔ (population T g {s}).card = 0
  profile_value : ∀ (g : Option G) (s v : ℝ),
    profile g s = some v ↔
      0 < (population T g {s}).card ∧
        v = eventSum T (population T g {s}) / ((population T g {s}).card : ℝ)
  calibration : ∀ (g : Option G),
    calibrated g ↔ ∀ (s : ℝ),
      0 < (population T g {s}).card → profile g s = some s
  pooled_value : ∀ (s : ℝ),
    0 < (population T none {s}).card →
      profile none s = some
        ((∑ g ∈ attainedSites T, eventSum T (population T (some g) {s})) /
          (∑ g ∈ attainedSites T, ((population T (some g) {s}).card : ℝ)))
  bin_none : ∀ (g : Option G) (B : Set ℝ),
    binPoint g B = none ↔ (population T g B).card = 0
  bin_value : ∀ (g : Option G) (B : Set ℝ) (x y : ℝ),
    binPoint g B = some (x, y) ↔
      0 < (population T g B).card ∧
        x = (∑ i ∈ population T g B, T.forecast i) /
          ((population T g B).card : ℝ) ∧
        y = eventSum T (population T g B) / ((population T g B).card : ℝ)
  bin_calibration : ∀ (g : Option G) (B : Set ℝ),
    binCalibrated g B ↔ ∃ (x : ℝ), binPoint g B = some (x, x)

end Cslib.MachineLearning.SiteReliability

end

public section

namespace Cslib.MachineLearning.SiteReliability


private theorem by_site {ι G : Type*} (T : EncounterTable ι G) (B : Set ℝ) (f : ι → ℝ) :
    ∑ g ∈ attainedSites T, ∑ i ∈ population T (some g) B, f i = ∑ i ∈ population T none B, f i := by
  classical
  have eq (g : G) : population T (some g) B =
      (population T none B).filter (fun i => T.site i = g) := by
    ext i; simp [population]; tauto
  simp_rw [eq]
  apply Finset.sum_fiberwise_of_maps_to
  intro i hi
  have h : i ∈ T.encounters ∧ T.forecast i ∈ B := by simpa [population] using hi
  exact Finset.mem_image_of_mem _ h.1

private theorem counts_by_site {ι G : Type*} (T : EncounterTable ι G) (B : Set ℝ) :
    ∑ g ∈ attainedSites T, ((population T (some g) B).card : ℝ) = (population T none B).card := by
  simpa using by_site T B (fun _ => 1)

private noncomputable def fraction {ι G : Type*} (T : EncounterTable ι G) (g : Option G) (s : ℝ) :
    Option ℝ :=
  let I := population T g {s}
  if I.card = 0 then none else some (eventSum T I / I.card)

private noncomputable def diagram {ι G : Type*} (T : EncounterTable ι G) (g : Option G)
    (B : Set ℝ) : Option (ℝ × ℝ) :=
  let I := population T g B
  if I.card = 0 then none else some ((∑ i ∈ I, T.forecast i) / I.card, eventSum T I / I.card)

/-- Empirical site reliability at attained forecast values, with pooled reliability and
calibration and the mean-forecast refinement for bins. For every finite encounter table,
construct a partial profile whose domain is precisely the scores with positive encounter
count and whose values are binary event sums divided by encounter counts. Site calibration
and pooled calibration require equality with the forecast at each attained score in their
respective populations. Pooled fractions use sums of site event totals and site counts.
Bin points pair the mean forecast with the event fraction, and bin calibration compares
these two values. No sampling law or independence assumption is imposed; indices preserve
repeated encounters, and the site-label type need not be finite.

Source: J. Vaicenavicius et al., "Evaluating model calibration in classification", AISTATS
(2019), §3.1 and §4.4, "Classical reliability diagrams". Each nonempty population gives equal
weight to its encounters; empty populations have no empirical probability law.
https://proceedings.mlr.press/v89/vaicenavicius19a/vaicenavicius19a.pdf -/
noncomputable def empirical_site_reliability {ι G : Type*} (T : EncounterTable ι G) :
    EmpiricalReliability T := by
  refine ⟨fraction T, fun g => ∀ s, 0 < (population T g {s}).card → fraction T g s = some s,
    diagram T, fun g B => ∃ x, diagram T g B = some (x, x), ?_, ?_, fun _ => Iff.rfl, ?_, ?_,
    ?_, fun _ _ => Iff.rfl⟩
  · intro g s; by_cases h : (population T g {s}).card = 0 <;> simp [fraction, h]
  · intro g s v; by_cases h : (population T g {s}).card = 0
    · simp [fraction, h]
    · simp [fraction, h, Nat.pos_of_ne_zero h, eq_comm]
  · intro s hs
    rw [fraction, ite_eq_right hs.ne', counts_by_site]
    congr 2
    exact (by_site T {s} _).symm
  · intro g B; by_cases h : (population T g B).card = 0 <;> simp [diagram, h]
  · intro g B x y; by_cases h : (population T g B).card = 0
    · simp [diagram, h]
    · simp [diagram, h, Nat.pos_of_ne_zero h, eq_comm]

-- Preserve the established name of the linked declaration.
attribute [nolint defsWithUnderscore] empirical_site_reliability

-- A default rate for an empty site is harmless only after multiplying by its zero count.
private theorem count_mul_profile {ι G : Type*} {T : EncounterTable ι G}
    (R : EmpiricalReliability T) (g : Option G) (s a : ℝ) :
    ((population T g {s}).card : ℝ) * (R.profile g s).getD a = eventSum T (population T g {s}) := by
  by_cases hc : (population T g {s}).card = 0
  · rw [(R.profile_none g s).2 hc, Finset.card_eq_zero.mp hc]; simp [eventSum]
  · have pos := Nat.pos_of_ne_zero hc
    rw [(R.profile_value g s _).2 ⟨pos, rfl⟩]; simp only [Option.getD_some]
    field_simp

/-- **Pooling removes the between-site part of squared calibration error.** At one attained
score $s$, let $q$ be its pooled event fraction. The sum over sites of count times squared
error from $s$ equals the pooled count times $(q-s)^2$ plus the sum of count times squared
deviation from $q$. The latter term vanishes exactly when every nonempty site at $s$ has
rate $q$. Empty sites have zero weight, not an observed event rate of zero.

Sources:
- J. Vaicenavicius et al., [*Evaluating model calibration in classification*, §3.1, (4), and §4.4](https://proceedings.mlr.press/v89/vaicenavicius19a/vaicenavicius19a.pdf#page=4), for calibration functions and reliability diagrams.
- A. Perez-Lebel, M. Le Morvan and G. Varoquaux, [*Beyond Calibration*, Theorem 4.1, (8), p. 5, and Proposition 4.3, p. 6](https://arxiv.org/pdf/2210.16315v3#page=6), give the between-region term and its empirical count-weighted plug-in form. Here multiplication by the pooled count yields the exact one-score identity for one binary outcome and characterizes equality. No bias correction or sampling law is assumed. -/
public theorem pooled_squared_error {ι G : Type*} {T : EncounterTable ι G}
    (R : EmpiricalReliability T) {s q : ℝ} (hq : R.profile none s = some q) :
    let w := fun g : G => ((population T (some g) {s}).card : ℝ)
    let r := fun g : G => (R.profile (some g) s).getD q
    (∑ g ∈ attainedSites T, w g * (r g - s) ^ 2) =
        (population T none {s}).card * (q - s) ^ 2 + ∑ g ∈ attainedSites T, w g * (r g - q) ^ 2 ∧
      ((∑ g ∈ attainedSites T, w g * (r g - q) ^ 2) = 0 ↔
        ∀ g ∈ attainedSites T, 0 < (population T (some g) {s}).card →
          R.profile (some g) s = some q) := by
  let w (g : G) : ℝ := (population T (some g) {s}).card
  let r (g : G) : ℝ := (R.profile (some g) s).getD q
  have total : ∑ g ∈ attainedSites T, w g = ((population T none {s}).card : ℝ) := counts_by_site T _
  have wp (g : G) : 0 ≤ w g := Nat.cast_nonneg _
  have hW : ∑ g ∈ attainedSites T, w g ≠ 0 := by
    rw [total]; exact_mod_cast ((R.profile_value ..).mp hq).1.ne'
  have mean : (∑ g ∈ attainedSites T, w g)⁻¹ * ∑ g ∈ attainedSites T, w g * r g = q := by
    have part (g : G) : w g * r g = eventSum T (population T (some g) {s}) :=
      count_mul_profile R (some g) s q
    simp_rw [part]; rw [show (∑ g ∈ attainedSites T, eventSum T (population T (some g) {s})) =
        eventSum T (population T none {s}) from by_site T {s} _, total, mul_comm, ← div_eq_mul_inv]
    exact ((R.profile_value ..).mp hq).2.symm
  dsimp only
  constructor
  · have eq := Cslib.MachineLearning.LatentVariable.GaussianMixture.sum_mul_norm_sub_sq
      (attainedSites T) w r hW s
    simp only [smul_eq_mul, mean, Real.norm_eq_abs, sq_abs] at eq
    rw [total, add_comm] at eq; exact eq
  · change (∑ g ∈ attainedSites T, w g * (r g - q)^2) = 0 ↔ _
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun g _ => mul_nonneg (wp g) (sq_nonneg _))]
    constructor
    · intro each g hg hpos
      have nz : w g ≠ 0 := (Nat.cast_pos.mpr hpos).ne'
      have eq := (mul_eq_zero.mp (each g hg)).resolve_left nz
      have z : r g = q := by nlinarith only [eq]
      rw [(R.profile_value (some g) s _).2 ⟨hpos, rfl⟩]
      simpa [r, (R.profile_value (some g) s _).2 ⟨hpos, rfl⟩] using z
    · intro each g hg
      by_cases pos : 0 < (population T (some g) {s}).card
      · simp [r, each g hg pos]
      · simp [w, Nat.eq_zero_of_not_pos pos]

/-- **Site calibration implies pooled calibration.** If each site is calibrated at every
score it actually attains, then the pooled table is calibrated at every attained score.
No common site size or independence assumption is necessary.

Source: Vaicenavicius et al., [§3.1 and §4.4](https://proceedings.mlr.press/v89/vaicenavicius19a/vaicenavicius19a.pdf#page=7),
for the meaning of calibration. This implication for site-stratified empirical tables is
proved here from the count-weighted rates. -/
public theorem calibrated_pool_of_calibrated_sites {ι G : Type*} {T : EncounterTable ι G}
    (R : EmpiricalReliability T) (h : ∀ g ∈ attainedSites T, R.calibrated (some g)) :
    R.calibrated none := by
  apply (R.calibration none).mpr; intro s hs
  rw [R.pooled_value s hs]
  have term (g : G) (hg : g ∈ attainedSites T) : eventSum T (population T (some g) {s}) =
      (population T (some g) {s}).card * s := by
    have eq := count_mul_profile R (some g) s s
    by_cases pos : 0 < (population T (some g) {s}).card
    · simpa [(R.calibration (some g)).mp (h g hg) s pos] using eq.symm
    · simpa [(R.profile_none (some g) s).mpr (Nat.eq_zero_of_not_pos pos)] using eq.symm
  rw [Finset.sum_congr rfl term, ← Finset.sum_mul, counts_by_site]
  congr 1; field_simp

/-- **Calibration at attained scores is equivalent to calibration of every nonempty bin.**
For a fixed site or the pooled population, exact calibration at every attained forecast is
equivalent to equality of the bin's mean forecast and event fraction for every nonempty bin.
A bin containing no encounters is left undefined; it is not declared calibrated.

Source: Vaicenavicius et al., [§3.1 and §4.4, “Classical reliability diagrams”](https://proceedings.mlr.press/v89/vaicenavicius19a/vaicenavicius19a.pdf#page=7),
for comparing the bin averages. The equivalence over all bins of a finite table is proved here. -/
public theorem calibrated_iff_all_bins {ι G : Type*} {T : EncounterTable ι G}
    (R : EmpiricalReliability T) (g : Option G) : R.calibrated g ↔
      ∀ B : Set ℝ, (population T g B).Nonempty → R.binCalibrated g B := by
  classical
  have atom (s : ℝ) : (∑ i ∈ population T g {s}, T.forecast i) =
      (population T g {s}).card * s := by
    calc _ = ∑ _i ∈ population T g {s}, s := Finset.sum_congr rfl fun i hi =>
              (Finset.mem_filter.mp hi).2.2
         _ = _ := by simp
  constructor
  · intro calibrated B hB
    let I := population T g B
    let S := I.image T.forecast
    have sum_by (f : ι → ℝ) : ∑ s ∈ S, ∑ i ∈ I.filter (fun j => T.forecast j = s), f i =
        ∑ i ∈ I, f i := Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem _ hi) _
    have eq (s : ℝ) (hs : s ∈ S) : I.filter (fun j => T.forecast j = s) = population T g {s} := by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
      have mem : T.forecast j ∈ B := (Finset.mem_filter.mp hj).2.2
      ext i; simp only [I, population, Finset.mem_filter, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hi, hsite, _⟩, e⟩; exact ⟨hi, hsite, e⟩
      · rintro ⟨hi, hsite, e⟩; exact ⟨⟨hi, hsite, e ▸ mem⟩, e⟩
    have correct (s : ℝ) (hs : s ∈ S) : (∑ i ∈ I.filter (fun j => T.forecast j = s), T.forecast i) =
        ∑ i ∈ I.filter (fun j => T.forecast j = s), (if T.outcome i then (1 : ℝ) else 0) := by
      rw [eq s hs, atom]
      obtain ⟨j, hj, e⟩ := Finset.mem_image.mp hs
      have pos : 0 < (population T g {s}).card := Finset.card_pos.mpr
        ⟨j, eq s hs ▸ Finset.mem_filter.mpr ⟨hj, e⟩⟩
      simpa only [(R.calibration g).mp calibrated s pos, Option.getD_some, eventSum] using
        count_mul_profile R g s s
    have totals : (∑ i ∈ I, T.forecast i) = eventSum T I := by
      exact (sum_by _).symm.trans ((Finset.sum_congr rfl correct).trans (sum_by _))
    apply (R.bin_calibration g B).mpr
    exact ⟨_, (R.bin_value g B _ _).mpr ⟨Finset.card_pos.mpr hB, rfl, by rw [← totals]⟩⟩
  · intro h; apply (R.calibration g).mpr; intro s pos
    obtain ⟨x, hx⟩ := (R.bin_calibration g {s}).mp (h {s} (Finset.card_pos.mp pos))
    obtain ⟨_, hforecast, hevent⟩ := (R.bin_value g {s} x x).mp hx
    rw [atom] at hforecast
    have nn : ((population T g {s}).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr pos).ne'
    have e : x = s := by simpa [nn] using hforecast
    exact (R.profile_value g s s).mpr ⟨pos, e ▸ hevent⟩

end Cslib.MachineLearning.SiteReliability
