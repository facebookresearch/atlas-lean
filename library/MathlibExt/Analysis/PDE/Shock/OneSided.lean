/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.Shock.RegularLevel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-sided weak flux bounds for continuous traces
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.Shock

open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable section

/-!
## A one-sided cutoff

The cutoff is zero on a neighborhood of the interface, approaches one on the
positive side and has nonnegative derivative as a function of the level.
-/

section Step

/-- A smooth cutoff from zero to one with its transition inside the positive side. -/
def ramp (n : ℕ) (t : ℝ) : ℝ := Real.smoothTransition (rate n * t - 1)

lemma ramp_smooth (n : ℕ) : ContDiff ℝ ∞ (ramp n) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma ramp_bound (n : ℕ) (t : ℝ) : ‖ramp n t‖ ≤ 1 := by
  rw [ramp, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

lemma ramp_nonneg (n : ℕ) (t : ℝ) : 0 ≤ deriv (ramp n) t := by
  apply Monotone.deriv_nonneg
  intro x y hxy
  exact Real.smoothTransition.monotone (sub_le_sub_right
    (mul_le_mul_of_nonneg_left hxy (rate_pos n).le) _)

lemma ramp_one {t : ℝ} (ht : 0 < t) : ∀ᶠ n in atTop, ramp n t = 1 := by
  filter_upwards [(rate_tendsto.atTop_mul_const ht).eventually (eventually_ge_atTop 2)] with n hn
  apply Real.smoothTransition.one_of_one_le
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D : Set E} {ψ f : E → ℝ} {x : E}

lemma Test.ramp (hf : Test D f) (hD : IsOpen D) (hψ : ContDiffOn ℝ ∞ ψ D) (n : ℕ) :
    Test (side D ψ) (f * (Shock.ramp n ∘ ψ)) := by
  have hh := hf.mul_on hD ((ramp_smooth n).comp_contDiffOn hψ)
  refine ⟨hh.smooth, hh.compact, ?_⟩
  intro y hy
  have hm := hh.inside hy
  refine ⟨hm, ?_⟩
  by_contra! h
  have hsmall : rate n * ψ y < 1 :=
    lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (rate_pos n).le h) zero_lt_one
  have hc : ContinuousAt (fun p => rate n * ψ p) y :=
    continuousAt_const.mul (hψ.continuousOn.continuousAt (hD.mem_nhds hm))
  refine absurd hy (notMem_tsupport_iff_eventuallyEq.mpr ?_)
  filter_upwards [hc.eventually (gt_mem_nhds hsmall)] with p hp
  have hzero : Shock.ramp n (ψ p) = 0 :=
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_lt hp))
  simp [hzero]

lemma dir_ramp (hD : IsOpen D) (hψ : ContDiffOn ℝ ∞ ψ D)
    (hx : x ∈ D) (n : ℕ) (v : E) :
    dir v (ramp n ∘ ψ) x = deriv (ramp n) (ψ x) * dir v ψ x := by
  have h := ((ramp_smooth n).differentiable (by simp)) (ψ x)
  have hg := (hψ.contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp)
  unfold dir
  rw [(h.hasDerivAt.comp_hasFDerivAt x hg.hasFDerivAt).fderiv]
  rfl

lemma dir_ramp_test (hf : Test D f) (hD : IsOpen D) (hψ : ContDiffOn ℝ ∞ ψ D)
    (hx : x ∈ D) (n : ℕ) (v : E) :
    dir v (f * (ramp n ∘ ψ)) x =
      ramp n (ψ x) * dir v f x + f x * deriv (ramp n) (ψ x) * dir v ψ x := by
  have ha := (((ramp_smooth n).comp_contDiffOn hψ).contDiffAt
    (hD.mem_nhds hx)).differentiableAt (by simp)
  rw [dir_mul _ (hf.diff x) ha, dir_ramp hD hψ hx]
  simp only [Function.comp_apply]
  ring

lemma transport_ramp_test {ι : Type*} [Fintype ι] (v : ι → E) (A : ι → E → ℝ)
    (hf : Test D f) (hD : IsOpen D) (hψ : ContDiffOn ℝ ∞ ψ D)
    (hx : x ∈ D) (n : ℕ) :
    transport v A (f * (ramp n ∘ ψ)) x =
      ramp n (ψ x) * transport v A f x + f x * deriv (ramp n) (ψ x) * transport v A ψ x := by
  simp only [transport, dir_ramp_test hf hD hψ hx, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [MeasureSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] in
lemma ramp_limit (hD : IsOpen D) (hψ : ContinuousOn ψ D)
    (hf : IntegrableOn f (side D ψ)) :
    Tendsto (fun n => ∫ x in side D ψ, ramp n (ψ x) * f x) atTop
      (𝓝 (∫ x in side D ψ, f x)) := by
  have hs := (side_open hD hψ).measurableSet
  have hm (n : ℕ) : AEStronglyMeasurable (ramp n ∘ ψ) (volume.restrict (side D ψ)) :=
    ((ramp_smooth n).continuous.comp_continuousOn
      (hψ.mono (show side D ψ ⊆ D from fun _ h => h.1))).aestronglyMeasurable hs
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun n => (hm n).mul (Integrable.aestronglyMeasurable hf)) (Integrable.norm hf)
  · intro n
    apply Eventually.of_forall
    intro x
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ramp_bound n _)
  · apply (ae_restrict_iff' hs).mpr
    apply Eventually.of_forall
    intro x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [ramp_one hx.2] with n hn
    simp [hn]

end Step

/-!
## One-sided comparison principle for the weak flux

On the positive side, a pointwise lower bound for the outward level derivative
pairing gives an upper bound on the action against a nonnegative test. The
argument only evaluates derivatives of the field away from the zero set.
-/

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
variable {ι : Type*} [Fintype ι]
variable {D : Set E} {ψ f g : E → ℝ} {v : ι → E} {A : ι → E → ℝ}

/-- Contribution of the positive side to the weak flux integral. -/
def part (D : Set E) (ψ : E → ℝ) (v : ι → E) (A : ι → E → ℝ) (f : E → ℝ) : ℝ :=
  ∫ x in side D ψ, transport v A f x

/-- Integral of the test derivative along a fixed direction on the positive side. -/
def drift (D : Set E) (ψ : E → ℝ) (w : E) (f : E → ℝ) : ℝ :=
  ∫ x in side D ψ, dir w f x

/-- A flux continuous to one side of the interface with the interior weak law. -/
structure Face (D : Set E) (ψ : E → ℝ) (v : ι → E) (A : ι → E → ℝ) : Prop where
  domain : IsOpen D
  level : ContDiffOn ℝ ∞ ψ D
  traces : ∀ i, ContinuousOn (A i) (closedSide D ψ)
  law : ∀ g, Test (side D ψ) g → (∫ x, transport v A g x) = 0

lemma Face.integrable (h : Face D ψ v A) (hf : Test D f) :
    IntegrableOn (transport v A f) (side D ψ) :=
  hf.transport_side _ h.domain h.level.continuousOn h.traces

lemma Face.add (h : Face D ψ v A) : AddOn D (part D ψ v A) := by
  intro f g hf hg
  unfold part
  simp_rw [transport_add v A hf hg]
  exact integral_add (h.integrable hf) (h.integrable hg)

lemma drift_add (D : Set E) (ψ : E → ℝ) (w : E) : AddOn D (drift D ψ w) := by
  intro f g hf hg
  unfold drift
  simp_rw [dir_add w (hf.diff _) (hg.diff _)]
  exact integral_add (hf.dir w).integrable.integrableOn (hg.dir w).integrable.integrableOn

omit [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
lemma Face.part_zero (h : Face D ψ v A) (hf : Test (side D ψ) f) :
    part D ψ v A f = 0 := by
  rw [part, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hx => hf.transport_vanish v A hx)]
  exact h.law f hf

variable [FiniteDimensional ℝ E]

lemma drift_zero (w : E) (hf : Test (side D ψ) f) : drift D ψ w f = 0 := by
  rw [drift, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hx => (hf.dir w).vanish hx)]
  exact hf.integral_dir w

/-- The sign b selects either direction of comparison with a constant multiple
of the fixed vector w. The comparison only needs to hold on the test support. -/
theorem Face.compare (h : Face D ψ v A) (w : E) (b c : ℝ) (hf : Test D f) (hf0 : 0 ≤ f)
    (hbound : ∀ x ∈ tsupport f, x ∈ side D ψ →
      0 ≤ b * (transport v A ψ x - c * dir w ψ x)) :
    b * (part D ψ v A f - c * drift D ψ w f) ≤ 0 := by
  let B (g : E → ℝ) (x : E) := b * (transport v A g x - c * dir w g x)
  have hi {g : E → ℝ} (hg : Test D g) : IntegrableOn (B g) (side D ψ) := by
    exact ((Integrable.sub (h.integrable hg)
      ((hg.dir w).integrable.integrableOn.const_mul c))).const_mul b
  have he {g : E → ℝ} (hg : Test D g) :
      (∫ x in side D ψ, B g x) = b * (part D ψ v A g - c * drift D ψ w g) := by
    unfold B part drift
    rw [integral_const_mul, integral_sub (h.integrable hg)
      ((hg.dir w).integrable.integrableOn.const_mul c), integral_const_mul]
  rw [← he hf]
  apply le_of_tendsto (ramp_limit h.domain h.level.continuousOn (hi hf))
  apply Eventually.of_forall
  intro n
  let g := f * (ramp n ∘ ψ)
  have hg : Test (side D ψ) g := hf.ramp h.domain h.level n
  have hgD := hg.mono (show side D ψ ⊆ D from fun _ hx => hx.1)
  have hs := (side_open h.domain h.level.continuousOn).measurableSet
  have hm : AEStronglyMeasurable (ramp n ∘ ψ) (volume.restrict (side D ψ)) :=
    ((ramp_smooth n).continuous.comp_continuousOn
      (h.level.continuousOn.mono (show side D ψ ⊆ D from fun _ hx => hx.1))).aestronglyMeasurable hs
  have hj : IntegrableOn (fun x => ramp n (ψ x) * B f x) (side D ψ) :=
    Integrable.mono (hi hf) (hm.mul (Integrable.aestronglyMeasurable (hi hf)))
      (Eventually.of_forall fun x => by
        change ‖ramp n (ψ x) * B f x‖ ≤ ‖B f x‖
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg (B f x)) (ramp_bound n (ψ x)))
  have hz : (∫ x in side D ψ, B g x) = 0 := by
    rw [he hgD, h.part_zero hg, drift_zero w hg, mul_zero, sub_zero, mul_zero]
  refine (integral_mono_ae hj (hi hgD) ?_).trans_eq hz
  apply (ae_restrict_iff' hs).mpr
  apply Eventually.of_forall
  intro x hx
  change ramp n (ψ x) * B f x ≤ B g x
  have hsign : 0 ≤ f x * deriv (ramp n) (ψ x) * (b * (transport v A ψ x - c * dir w ψ x)) := by
    by_cases hx' : x ∈ tsupport f
    · exact mul_nonneg (mul_nonneg (hf0 x) (ramp_nonneg n _)) (hbound x hx' hx)
    · simp [image_eq_zero_of_notMem_tsupport hx']
  unfold B g
  rw [transport_ramp_test v A hf h.domain h.level hx.1,
    dir_ramp_test hf h.domain h.level hx.1]
  linarith only [hsign]

end Comparison

/-!
## Matching one-sided weak actions

The same transverse direction is used on both sides. Its two scalar actions
are opposites, since compact tests integrate to zero after differentiation
and the omitted interface has zero volume.
-/

section Sides

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
variable {ι : Type*} [Fintype ι]
variable {D V : Set E} {ψ f : E → ℝ} {v : ι → E} {A B : ι → E → ℝ}
variable {x w : E}

/-- A is the positive trace field and B the negative trace field. -/
structure Split (D : Set E) (ψ : E → ℝ) (v : ι → E) (A B : ι → E → ℝ) : Prop where
  pos : Face D ψ v A
  neg : Face D (-ψ) v B
  regular : ∀ x ∈ surface D ψ, ∃ w : E, 0 < dir w ψ x
  null : ∀ᵐ x ∂volume, x ∉ surface D ψ

/-- Sum of the positive and negative contributions to the weak flux integral. -/
def total (D : Set E) (ψ : E → ℝ) (v : ι → E) (A B : ι → E → ℝ) (f : E → ℝ) : ℝ :=
  part D ψ v A f + part D (-ψ) v B f

lemma Split.add (h : Split D ψ v A B) : AddOn D (total D ψ v A B) := by
  intro f g hf hg
  unfold total
  rw [h.pos.add _ _ hf hg, h.neg.add _ _ hf hg]
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] in
lemma away_ae (hn : ∀ᵐ x ∂volume, x ∉ surface D ψ) :
    side D ψ ∪ side D (-ψ) =ᵐ[volume] D := by
  rw [away_eq]
  filter_upwards [hn] with x hx
  exact (show x ∈ D \ surface D ψ ↔ x ∈ D from
    ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩)

omit [Measure.IsAddHaarMeasure (volume : Measure E)] in
lemma part_outside {S : Set E} (hf : Test S f) (hdis : Disjoint S (side D ψ))
    (hs : IsOpen (side D ψ)) (v : ι → E) (A : ι → E → ℝ) : part D ψ v A f = 0 := by
  apply integral_eq_zero_of_ae
  apply (ae_restrict_iff' hs.measurableSet).mpr
  exact Eventually.of_forall fun _ hx => hf.transport_vanish _ _
    (disjoint_right.mp hdis hx)

variable [FiniteDimensional ℝ E]

lemma Split.drift_sum (h : Split D ψ v A B) (hf : Test D f) (w : E) :
    drift D ψ w f + drift D (-ψ) w f = 0 := by
  have hm := (side_open h.neg.domain h.neg.level.continuousOn).measurableSet
  have hi := (hf.dir w).integrable
  rw [drift, drift, ← setIntegral_union (side_disjoint D ψ) hm hi.integrableOn hi.integrableOn,
    setIntegral_congr_set (away_ae h.null),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx => (hf.dir w).vanish hx)]
  exact hf.integral_dir w

lemma Split.away (h : Split D ψ v A B) (w : E) (hx : x ∈ D) (hne : ψ x ≠ 0) :
    ∃ V, x ∈ V ∧ IsOpen V ∧ V ⊆ D ∧
      ∀ f, Test V f → total D ψ v A B f = 0 ∧ drift D ψ w f = 0 := by
  have hp := side_open h.pos.domain h.pos.level.continuousOn
  have hm := side_open h.neg.domain h.neg.level.continuousOn
  rcases lt_or_gt_of_ne hne with hl | hr
  · refine ⟨side D (-ψ), ⟨hx, neg_pos.mpr hl⟩, hm, fun _ hy => hy.1, ?_⟩
    intro g hg
    have hd := h.drift_sum (hg.mono (show side D (-ψ) ⊆ D from fun _ hy => hy.1)) w
    rw [drift_zero w hg, add_zero] at hd
    rw [total, part_outside hg (side_disjoint D ψ).symm hp, h.neg.part_zero hg, add_zero]
    exact ⟨rfl, hd⟩
  · refine ⟨side D ψ, ⟨hx, hr⟩, hp, fun _ hy => hy.1, ?_⟩
    intro g hg
    rw [total, part_outside hg (side_disjoint D ψ) hm, h.pos.part_zero hg, add_zero]
    exact ⟨rfl, drift_zero w hg⟩

lemma Face.strict (h : Face D ψ v A) (w : E) (b c : ℝ) (hx : x ∈ surface D ψ)
    (hs : 0 < b * (transport v A ψ x - c * dir w ψ x)) :
    ∃ V, x ∈ V ∧ IsOpen V ∧ V ⊆ D ∧ ∀ f, Test V f → 0 ≤ f →
      b * (part D ψ v A f - c * drift D ψ w f) ≤ 0 := by
  have htr := transport_continuous v h.domain h.level h.traces
  have hd := (dir_continuous h.domain (h.level.of_le (by simp)) w).mono
    (show closedSide D ψ ⊆ D from fun _ hy => hy.1)
  have hc : ContinuousOn (fun y => b * (transport v A ψ y - c * dir w ψ y)) (closedSide D ψ) :=
    continuousOn_const.mul (htr.sub (continuousOn_const.mul hd))
  have he := eventually_nhdsWithin_iff.mp
    ((hc x (surface_closed hx)).eventually (lt_mem_nhds hs))
  obtain ⟨V, hv, hopen, hmem⟩ := eventually_nhds_iff.mp he
  refine ⟨V ∩ D, ⟨hmem, hx.1⟩, hopen.inter h.domain, inter_subset_right, ?_⟩
  intro f hf hf0
  exact h.compare w b c (hf.mono inter_subset_right) hf0
    (fun y hy hside => (hv y (hf.inside hy).1 (side_closed hside)).le)

theorem Split.compare (h : Split D ψ v A B) (w : E) (b c e : ℝ) (hx : x ∈ surface D ψ)
    (hA : 0 < b * (transport v A ψ x - c * dir w ψ x))
    (hB : 0 < b * (e * dir w ψ x - transport v B ψ x)) :
    ∃ V, x ∈ V ∧ IsOpen V ∧ V ⊆ D ∧ Positive V (fun f =>
      b * ((c - e) * drift D ψ w f - total D ψ v A B f)) := by
  have hm : x ∈ surface D (-ψ) := by rwa [surface_neg]
  have hb : 0 < b * (transport v B (-ψ) x - e * dir w (-ψ) x) := by
    rw [transport_neg, show dir w (-ψ) x = -dir w ψ x by simp [dir, fderiv_neg]]
    linarith only [hB]
  obtain ⟨P, hp, hp', hpd, ha⟩ := h.pos.strict w b c hx hA
  obtain ⟨M, hm, hm', _, hb'⟩ := h.neg.strict w b e hm hb
  refine ⟨P ∩ M, ⟨hp, hm⟩, hp'.inter hm', inter_subset_left.trans hpd, ?_⟩
  intro f hf hf0
  have hi := ha f (hf.mono inter_subset_left) hf0
  have hj := hb' f (hf.mono inter_subset_right) hf0
  have hh := h.drift_sum (hf.mono (inter_subset_left.trans hpd)) w
  rw [show drift D (-ψ) w f = -drift D ψ w f by linarith only [hh]] at hj
  unfold total
  linarith only [hi, hj]

end Sides

end

end MathlibExt.Analysis.PDE.Shock
