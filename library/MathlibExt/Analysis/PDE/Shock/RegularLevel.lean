/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.Shock.TestLocalization
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regular level sets and the classical conservation law
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.Shock

open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable section

/-!
## Rescaled smooth profiles for a level set

The derivative of a shrinking compact pulse converges pointwise to the indicator
of the zero level. The pulse itself converges uniformly to zero.
-/

section Profile

/-- Positive scale tending to infinity. -/
def rate (n : ℕ) : ℝ := (n + 1 : ℕ)

lemma rate_one (n : ℕ) : 1 ≤ rate n := by
  unfold rate
  exact_mod_cast Nat.succ_pos n

lemma rate_pos (n : ℕ) : 0 < rate n := zero_lt_one.trans_le (rate_one n)

lemma rate_tendsto : Tendsto rate atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

lemma norm_rate (n : ℕ) : ‖rate n‖ = rate n := by
  rw [Real.norm_eq_abs, abs_of_pos (rate_pos n)]

lemma cluster {z : ℝ → ℝ} (hz : HasCompactSupport z) (a : ℝ) (ha : a ≠ 0) :
    ∀ᶠ n in atTop, z (rate n * a) = 0 := by
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn hz
    (continuousOn_id : ContinuousOn (id : ℝ → ℝ) (tsupport z))
  have hh : Tendsto (fun n => rate n * |a|) atTop atTop :=
    rate_tendsto.atTop_mul_const (abs_pos.mpr ha)
  filter_upwards [hh.eventually (eventually_gt_atTop C)] with n hn
  apply image_eq_zero_of_notMem_tsupport
  intro hx
  have hi : ‖rate n * a‖ ≤ C := hC _ hx
  rw [norm_mul, norm_rate, Real.norm_eq_abs] at hi
  exact hn.not_ge hi

lemma pulse_profile : ∃ z : ℝ → ℝ, ContDiff ℝ ∞ z ∧ HasCompactSupport z ∧ deriv z 0 = 1 := by
  obtain ⟨b, _, hc, hb, _, hone⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (univ_mem : (univ : Set ℝ) ∈ 𝓝 0)
  refine ⟨id * b, contDiff_id.mul hb, hc.mul_left, ?_⟩
  have hd := ((hasDerivAt_id (0 : ℝ)).mul ((hb.differentiable (by simp)) 0).hasDerivAt).deriv
  simpa [hone] using hd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D : Set E} {ψ : E → ℝ} {z : ℝ → ℝ}

/-- A shrinking profile whose differential is bounded independently of the scale. -/
def pulse (z : ℝ → ℝ) (ψ : E → ℝ) (n : ℕ) (x : E) : ℝ :=
  (rate n)⁻¹ * z (rate n * ψ x)

lemma pulse_smooth (hψ : ContDiffOn ℝ ∞ ψ D) (hz : ContDiff ℝ ∞ z) (n : ℕ) :
    ContDiffOn ℝ 1 (pulse z ψ n) D :=
  (contDiffOn_const.mul (hz.comp_contDiffOn (contDiffOn_const.mul hψ))).of_le (by simp)

lemma dir_pulse (hD : IsOpen D) (hψ : ContDiffOn ℝ ∞ ψ D) (hz : ContDiff ℝ ∞ z)
    {x : E} (hx : x ∈ D) (n : ℕ) (v : E) :
    dir v (pulse z ψ n) x = deriv z (rate n * ψ x) * dir v ψ x := by
  have ha := (hψ.contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp)
  have hb := ((hz.differentiable (by simp)) (rate n * ψ x)).hasDerivAt
  have hc := (hb.comp_hasFDerivAt x (ha.hasFDerivAt.const_mul (rate n))).const_mul (rate n)⁻¹
  simp only [Function.comp_apply] at hc
  unfold dir pulse
  rw [hc.fderiv]
  simp only [smul_apply, smul_eq_mul]
  rw [mul_left_comm _ (deriv z _), inv_mul_cancel_left₀ (rate_pos n).ne']

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A common dominated convergence step for compact pulses and one-sided cutoffs. -/
theorem weighted_limit [MeasureSpace E] {P : ℕ → E → ℝ} {w q : E → ℝ} {C : ℝ}
    (hw : Integrable w) (hi : ∀ n, Integrable (fun x => P n x * w x))
    (hb : ∀ n x, ‖P n x‖ ≤ C) (ht : ∀ x, Tendsto (fun n => P n x * w x) atTop (𝓝 (q x))) :
    Tendsto (fun n => ∫ x, P n x * w x) atTop (𝓝 (∫ x, q x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => C * ‖w x‖)
    (fun n => (hi n).aestronglyMeasurable) (hw.norm.const_mul C) _
    (Eventually.of_forall ht)
  intro n
  exact Eventually.of_forall fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb n x) (norm_nonneg _)

end Profile

/-!
## Geometry and integrability on one side of a level set

The positive side for the opposite defining function is the negative side.
Compactness is used only inside the ambient open set.
-/

section Level

variable {E : Type*}
variable {D : Set E} {ψ f g : E → ℝ}

/-- The open positive side relative to the domain. -/
def side (D : Set E) (ψ : E → ℝ) : Set E := {x ∈ D | 0 < ψ x}

/-- The nonnegative side relative to the domain. -/
def closedSide (D : Set E) (ψ : E → ℝ) : Set E := {x ∈ D | 0 ≤ ψ x}

/-- The zero level relative to the domain. -/
def surface (D : Set E) (ψ : E → ℝ) : Set E := {x ∈ D | ψ x = 0}

lemma side_open [TopologicalSpace E] (hD : IsOpen D) (hψ : ContinuousOn ψ D) : IsOpen (side D ψ) :=
  hψ.isOpen_inter_preimage hD isOpen_Ioi

lemma side_closed : side D ψ ⊆ closedSide D ψ :=
  fun _ h => ⟨h.1, h.2.le⟩

lemma surface_closed : surface D ψ ⊆ closedSide D ψ :=
  fun _ h => ⟨h.1, h.2.ge⟩

lemma closedSide_eq (D : Set E) (ψ : E → ℝ) :
    closedSide D ψ = side D ψ ∪ surface D ψ := by
  ext x
  simp only [closedSide, side, surface, mem_ofPred_eq, mem_union, ← and_or_left]
  exact and_congr_right' (le_iff_lt_or_eq.trans (or_congr Iff.rfl eq_comm))

lemma surface_neg (D : Set E) (ψ : E → ℝ) : surface D (-ψ) = surface D ψ := by
  ext x
  simp [surface]

lemma side_disjoint (D : Set E) (ψ : E → ℝ) : Disjoint (side D ψ) (side D (-ψ)) := by
  apply disjoint_left.mpr
  intro x hx hy
  exact hx.2.not_ge (neg_pos.mp hy.2).le

lemma away_eq (D : Set E) (ψ : E → ℝ) :
    side D ψ ∪ side D (-ψ) = D \ surface D ψ := by
  ext x
  simp only [mem_union, side, surface, mem_ofPred_eq, Pi.neg_apply, neg_pos, Set.mem_sdiff]
  constructor
  · rintro (h | h)
    · exact ⟨h.1, fun hz => h.2.ne' hz.2⟩
    · exact ⟨h.1, fun hz => h.2.ne hz.2⟩
  · rintro ⟨hx, h⟩
    rcases lt_or_gt_of_ne (show ψ x ≠ 0 from fun hz => h ⟨hx, hz⟩) with hl | hr
    · exact Or.inr ⟨hx, hl⟩
    · exact Or.inl ⟨hx, hr⟩

lemma surface_measurable [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (hD : IsOpen D) (hψ : ContinuousOn ψ D) :
    MeasurableSet (surface D ψ) := by
  have he : surface D ψ = D \ (side D ψ ∪ side D (-ψ)) := by
    rw [away_eq, sdiff_sdiff_cancel_left (show surface D ψ ⊆ D from fun _ h => h.1)]
  rw [he]
  exact hD.measurableSet.diff ((side_open hD hψ).union (side_open hD hψ.neg)).measurableSet

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma Test.integrable_side (hf : Test D f) (hD : IsOpen D)
    (hψ : ContinuousOn ψ D) (hg : ContinuousOn g (closedSide D ψ)) :
    IntegrableOn (fun x => g x * f x) (side D ψ) := by
  let K := tsupport f ∩ ψ ⁻¹' Ici 0
  have hc : IsCompact K := IsCompact.of_isClosed_subset hf.compact
    ((hψ.mono hf.inside).preimage_isClosed_of_isClosed (isClosed_tsupport f) isClosed_Ici)
    inter_subset_left
  have hs : K ⊆ closedSide D ψ := fun _ h => ⟨hf.inside h.1, h.2⟩
  have hi : Integrable (K.indicator (fun x => g x * f x)) := by
    rw [integrable_indicator_iff hc.measurableSet]
    exact ((hg.mono hs).mul hf.smooth.continuous.continuousOn).integrableOn_compact hc
  apply hi.integrableOn.congr_fun _ (side_open hD hψ).measurableSet
  intro x hx
  by_cases hx' : x ∈ tsupport f
  · exact indicator_of_mem (show x ∈ K from ⟨hx', hx.2.le⟩) _
  · simp only [indicator_of_notMem (show x ∉ K from fun h => hx' h.1),
      image_eq_zero_of_notMem_tsupport hx', mul_zero]

end Level

/-!
## Almost-everywhere regularity of a level set

The indicator of the zero level multiplied by a directional derivative has
zero distributional action. A regular level with any finite family of
transverse directions therefore has zero volume.
-/

section Null

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
variable {D : Set E} {ψ f : E → ℝ} {z : ℝ → ℝ}

lemma integral_pulse_limit (hD : IsOpen D) (hψ : ContDiffOn ℝ ∞ ψ D)
    (hz : ContDiff ℝ ∞ z) (hc : HasCompactSupport z) (hf : Test D f) :
    Tendsto (fun n => ∫ x, pulse z ψ n x * f x) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hz.continuous
  have ho : (∫ _ : E, (0 : ℝ)) = 0 := integral_zero _ _
  rw [← ho]
  apply weighted_limit (q := fun _ => 0) (C := C) hf.integrable
  · exact fun n => hf.integrable_mul hD (pulse_smooth hψ hz n).continuousOn
  · intro n x
    rw [pulse, norm_mul, norm_inv, norm_rate]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (rate_one n))).trans
      (hC _)
  · intro x
    by_cases hx : ψ x = 0
    · have ht : Tendsto (fun n => (rate n)⁻¹) atTop (𝓝 0) := rate_tendsto.inv_tendsto_atTop
      simpa [pulse, hx] using (ht.mul_const (z 0)).mul_const (f x)
    · apply tendsto_const_nhds.congr'
      filter_upwards [cluster hc _ hx] with n hn
      simp [pulse, hn]

variable [FiniteDimensional ℝ E]

theorem surface_action (hD : IsOpen D) (hψ : ContDiffOn ℝ ∞ ψ D)
    (v : E) (hf : Test D f) :
    (∫ x, (surface D ψ).indicator (dir v ψ) x * f x) = 0 := by
  obtain ⟨z, hz, hc, hone⟩ := pulse_profile
  have hh := hψ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hd := dir_continuous hD hh v
  have hdz := hz.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := hc.deriv.exists_bound_of_continuous hdz
  let P (n : ℕ) (x : E) := deriv z (rate n * ψ x)
  have ht : Tendsto (fun n => ∫ x, P n x * (dir v ψ x * f x)) atTop
      (𝓝 (∫ x, (surface D ψ).indicator (dir v ψ) x * f x)) := by
    refine weighted_limit (P := P) (C := C) (hf.integrable_mul hD hd) ?_ (fun _ _ => hC _) ?_
    · intro n
      have hP : ContinuousOn (P n) D := hdz.comp_continuousOn
        (continuousOn_const.mul hψ.continuousOn)
      simp_rw [← mul_assoc]
      exact hf.integrable_mul hD (hP.mul hd)
    · intro x
      apply tendsto_const_nhds.congr'
      by_cases hx : x ∈ D
      · by_cases he : ψ x = 0
        · exact Eventually.of_forall fun n => by
            simp [P, he, hone, indicator_of_mem (show x ∈ surface D ψ from ⟨hx, he⟩)]
        · filter_upwards [cluster hc.deriv _ he] with n hn
          simp [P, hn, indicator_of_notMem (show x ∉ surface D ψ from fun h => he h.2)]
      · exact Eventually.of_forall fun _ => by simp [hf.vanish hx]
  have hlim := (integral_pulse_limit hD hψ hz hc (hf.dir v)).neg
  rw [neg_zero] at hlim
  apply tendsto_nhds_unique ht
  apply hlim.congr'
  apply Eventually.of_forall
  intro n
  change -(∫ x, pulse z ψ n x * dir v f x) = ∫ x, P n x * (dir v ψ x * f x)
  rw [hf.ibp hD (pulse_smooth hψ hz n) v, neg_neg]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ D
  · simp only [dir_pulse hD hψ hz hx, mul_assoc, P]
  · simp [hf.vanish hx]

theorem surface_dir_zero (hD : IsOpen D) (hψ : ContDiffOn ℝ ∞ ψ D) (v : E) :
    ∀ᵐ x ∂volume, x ∈ surface D ψ → dir v ψ x = 0 := by
  let g := (surface D ψ).indicator (dir v ψ)
  have hl : LocallyIntegrableOn g D := by
    rw [locallyIntegrableOn_iff hD.isLocallyClosed]
    intro K hs hc
    have hi : IntegrableOn (dir v ψ) K :=
      ((dir_continuous hD (hψ.of_le (by simp)) v).mono hs).integrableOn_compact hc
    exact Integrable.indicator hi (surface_measurable hD hψ.continuousOn)
  have ha := hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl
    (fun f h₁ h₂ h₃ => by
      simpa only [g, smul_eq_mul, mul_comm (f _) _] using surface_action hD hψ v
        (show Test D f from ⟨h₁, h₂, h₃⟩))
  filter_upwards [ha] with x hx hm
  simpa [g, indicator_of_mem hm] using hx hm.1

theorem surface_null {ι : Type*} [Countable ι] (v : ι → E)
    (hD : IsOpen D) (hψ : ContDiffOn ℝ ∞ ψ D)
    (hreg : ∀ x ∈ surface D ψ, ∃ i, dir (v i) ψ x ≠ 0) :
    ∀ᵐ x ∂volume, x ∉ surface D ψ := by
  filter_upwards [ae_all_iff.mpr (fun i => surface_dir_zero hD hψ (v i))] with x hx hs
  obtain ⟨i, hi⟩ := hreg x hs
  exact hi (hx i hs)

end Null

/-!
## Fixed-direction conservation laws away from the interface

Spatial and temporal derivatives are treated uniformly as directional
derivatives, with any finite set of fixed directions.
-/

section Bulk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]
variable {D : Set E} {ψ f g : E → ℝ} {v : ι → E} {A : ι → E → ℝ}

/-- Flux paired with a scalar test differential. -/
def transport (v : ι → E) (A : ι → E → ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∑ i, A i x * dir (v i) f x

/-- The sum of the prescribed directional derivatives of the coefficients. -/
def divergence (v : ι → E) (A : ι → E → ℝ) (x : E) : ℝ :=
  ∑ i, dir (v i) (A i) x

lemma Test.transport_vanish (hf : Test D f) (v : ι → E) (A : ι → E → ℝ)
    {x : E} (hx : x ∉ D) : transport v A f x = 0 := by
  exact Finset.sum_eq_zero fun i _ => by rw [(hf.dir (v i)).vanish hx, mul_zero]

lemma transport_add (v : ι → E) (A : ι → E → ℝ) (hf : Test D f) (hg : Test D g) (x : E) :
    transport v A (f + g) x = transport v A f x + transport v A g x := by
  simp only [transport, dir_add _ (hf.diff x) (hg.diff x), mul_add, Finset.sum_add_distrib]

lemma transport_mul (v : ι → E) (A : ι → E → ℝ) {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    transport v A (f * g) x = f x * transport v A g x + g x * transport v A f x := by
  simp only [transport, dir_mul _ hf hg, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma transport_neg (v : ι → E) (A : ι → E → ℝ) (f : E → ℝ) (x : E) :
    transport v A (-f) x = -transport v A f x := by
  simp [transport, dir, fderiv_neg, Finset.sum_neg_distrib]

lemma transport_continuous (v : ι → E) (hD : IsOpen D) (hψ : ContDiffOn ℝ ∞ ψ D)
    (hA : ∀ i, ContinuousOn (A i) (closedSide D ψ)) :
    ContinuousOn (transport v A ψ) (closedSide D ψ) := by
  apply continuousOn_finsetSum
  exact fun i _ => (hA i).mul ((dir_continuous hD (hψ.of_le (by simp)) (v i)).mono
    (fun _ h => h.1))

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma Test.transport_side (hf : Test D f) (v : ι → E) (hD : IsOpen D)
    (hψ : ContinuousOn ψ D) (hA : ∀ i, ContinuousOn (A i) (closedSide D ψ)) :
    IntegrableOn (transport v A f) (side D ψ) :=
  integrable_finsetSum _ fun i _ => (hf.dir (v i)).integrable_side hD hψ (hA i)

variable [FiniteDimensional ℝ E]

lemma Test.transport_ibp (hf : Test D f) (v : ι → E) (hD : IsOpen D)
    (hA : ∀ i, ContDiffOn ℝ 1 (A i) D) :
    (∫ x, transport v A f x) = -(∫ x, divergence v A x * f x) := by
  have hi (i : ι) := (hf.dir (v i)).integrable_mul hD (hA i).continuousOn
  have hj (i : ι) := hf.integrable_mul hD (dir_continuous hD (hA i) (v i))
  unfold transport divergence
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hi i), integral_finsetSum _ (fun i _ => hj i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hf.ibp hD (hA i) (v i)

/-- The weak law for smooth compact tests in an open regular region is the pointwise law. -/
theorem bulk_iff (v : ι → E) (hD : IsOpen D) (hA : ∀ i, ContDiffOn ℝ 1 (A i) D) :
    (∀ f, Test D f → (∫ x, transport v A f x) = 0) ↔
      (∀ x ∈ D, divergence v A x = 0) := by
  constructor
  · intro hw
    apply fundamental hD (continuousOn_finsetSum _ (fun i _ => dir_continuous hD (hA i) (v i)))
    intro f hf
    exact neg_eq_zero.mp ((hf.transport_ibp v hD hA).symm.trans (hw f hf))
  · intro he f hf
    rw [hf.transport_ibp v hD hA, neg_eq_zero]
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ D
    · exact mul_eq_zero_of_left (he x hx) _
    · exact mul_eq_zero_of_right _ (hf.vanish hx)

end Bulk

end

end MathlibExt.Analysis.PDE.Shock
