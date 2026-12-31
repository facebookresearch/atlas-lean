/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.Shock.OneSided
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A jump criterion for finite sums of directional derivatives
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.Shock

open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable section

/-!
## Moving a small neighborhood across a regular level

A positive directional derivative at a zero gives opposite strict signs at
the endpoints of a short transverse segment. Continuity then gives a tube
of translates satisfying the same endpoint conditions.
-/

section Crossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D V : Set E} {ψ : E → ℝ} {x w : E}

lemma line_hasDerivAt (h : DifferentiableAt ℝ ψ x) (w : E) :
    HasDerivAt (fun t : ℝ => ψ (x + t • w)) (dir w ψ x) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add x
  have hd : DifferentiableAt ℝ ψ (x + (0 : ℝ) • w) := by simpa using h
  simpa [dir, Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt 0 hl

lemma cross_right (h : DifferentiableAt ℝ ψ x) (hx : ψ x = 0) (hw : 0 < dir w ψ x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ψ (x + t • w) := by
  have ht := (line_hasDerivAt h w).tendsto_slope_zero_right.eventually (lt_mem_nhds hw)
  filter_upwards [ht, self_mem_nhdsWithin] with t hlim ht0
  have ht' : 0 < t := ht0
  have hpos : 0 < t⁻¹ * ψ (x + t • w) := by
    simpa [hx, smul_eq_mul] using hlim
  exact pos_of_mul_pos_right hpos (inv_nonneg.mpr ht'.le)

lemma cross_both (h : DifferentiableAt ℝ ψ x) (hx : ψ x = 0) (hw : 0 < dir w ψ x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ψ (x + t • w) ∧ ψ (x - t • w) < 0 := by
  have hneg : 0 < dir (-w) (-ψ) x := by
    simpa [dir, fderiv_neg] using hw
  have hleft := cross_right h.neg (by simp [hx]) hneg
  simpa [smul_neg, sub_eq_add_neg] using (cross_right h hx hw).and hleft

/-- The translate y - t w is on the positive side at t = -a and on the
negative side at t = a. The whole path stays in the requested neighborhood. -/
theorem crossing (hD : IsOpen D) (hψ : ContDiffOn ℝ ∞ ψ D) (hx : x ∈ surface D ψ)
    (hw : 0 < dir w ψ x) (hV : IsOpen V) (hxV : x ∈ V) :
    ∃ a : ℝ, 0 < a ∧ ∃ U ∈ 𝓝 x,
      (∀ y ∈ U, ∀ t ∈ Icc (-a) a, y - t • w ∈ V) ∧
      (∀ y ∈ U, y - (-a) • w ∈ side D ψ) ∧ (∀ y ∈ U, y - a • w ∈ side D (-ψ)) := by
  let shift : E × ℝ → E := fun p => p.1 - p.2 • w
  have hs : Continuous shift := continuous_fst.sub (continuous_snd.smul continuous_const)
  have hx' : shift (x, 0) ∈ V := by simpa [shift] using hxV
  have hn : shift ⁻¹' V ∈ 𝓝 x ×ˢ 𝓝 (0 : ℝ) := by
    rw [← nhds_prod_eq]
    exact hs.continuousAt.preimage_mem_nhds (hV.mem_nhds hx')
  obtain ⟨U, hu, I, hi, hsub⟩ := mem_prod_iff.mp hn
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hi
  have hd := (hψ.contDiffAt (hD.mem_nhds hx.1)).differentiableAt (by simp)
  have hstay : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • w ∈ D ∧ x - t • w ∈ D := by
    have ha : Continuous (fun t : ℝ => x + t • w) := by fun_prop
    have hb : Continuous (fun t : ℝ => x - t • w) := by fun_prop
    exact ((ha.tendsto 0).eventually (hD.mem_nhds (by simpa using hx.1))).and
      ((hb.tendsto 0).eventually (hD.mem_nhds (by simpa using hx.1)))
  obtain ⟨a, ha, ⟨hp, hm⟩, hstay'⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hδ)).and ((cross_both hd hx.2 hw).and
      (hstay.filter_mono nhdsWithin_le_nhds))).exists
  have hplus : ∀ᶠ y in 𝓝 x, y - (-a) • w ∈ side D ψ := by
    have hc : Continuous (fun y : E => y - (-a) • w) := by fun_prop
    apply (hc.tendsto x).eventually
    apply (side_open hD hψ.continuousOn).mem_nhds
    simpa using (show x + a • w ∈ side D ψ from ⟨hstay'.1, hp⟩)
  have hminus : ∀ᶠ y in 𝓝 x, y - a • w ∈ side D (-ψ) := by
    have hc : Continuous (fun y : E => y - a • w) := by fun_prop
    apply (hc.tendsto x).eventually
    exact (side_open hD hψ.continuousOn.neg).mem_nhds ⟨hstay'.2, neg_pos.mpr hm⟩
  refine ⟨a, ha.1, _, (eventually_mem_set.mpr hu).and (hplus.and hminus), ?_,
    fun _ h => h.2.1, fun _ h => h.2.2⟩
  intro y hy t ht
  have ht' : t ∈ I := by
    apply hball
    rw [Metric.mem_ball, Real.dist_0_eq_abs]
    exact (abs_le.mpr ht).trans_lt ha.2
  exact hsub (show (y, t) ∈ U ×ˢ I from ⟨hy.1, ht'⟩)

end Crossing

/-!
## Differentiating the mass of a moving bump

For a finite restriction of the ambient measure, the compact support of the
bump derivative supplies a single dominating constant for every translation.
-/

section Translate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D V : Set E} {b : E → ℝ} {w : E}

/-- A test translated by the negative of a scalar multiple of a fixed vector. -/
def move (w : E) (b : E → ℝ) (t : ℝ) : E → ℝ := fun x => b (x + t • w)

lemma Test.move (hb : Test D b) {t : ℝ} (ht : ∀ x ∈ D, x - t • w ∈ V) :
    Test V (Shock.move w b t) := by
  have hc : ContDiff ℝ ∞ (fun x : E => x + t • w) := by fun_prop
  refine ⟨hb.smooth.comp hc, hb.compact.comp_homeomorph (Homeomorph.addRight (t • w)), ?_⟩
  intro x hx
  have hm : x + t • w ∈ tsupport b := tsupport_comp_subset_preimage b hc.continuous hx
  simpa using ht _ (hb.inside hm)

lemma move_dir (hb : Test D b) (w x : E) (t : ℝ) :
    dir w (move w b t) x = dir w b (x + t • w) := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) x).add_const (t • w)
  have hc := (hb.diff (x + t • w)).hasFDerivAt.comp x hd
  simp only [Function.comp_def, id] at hc
  unfold dir move
  rw [hc.fderiv]
  rfl

lemma move_diff (hb : Test D b) (w x : E) (t : ℝ) :
    HasDerivAt (fun s => move w b s x) (dir w (move w b t) x) t := by
  rw [move_dir hb]
  have hd : HasDerivAt (fun s : ℝ => x + s • w) w t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const w).const_add x
  exact (hb.diff _).hasFDerivAt.comp_hasDerivAt t hd

variable [MeasurableSpace E] [BorelSpace E]

theorem moving_mass {μ : Measure E} [IsFiniteMeasure μ] (hb : Test D b) (w : E) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, move w b s x ∂μ) (∫ x, dir w (move w b t) x ∂μ) t := by
  obtain ⟨C, hC⟩ := (hb.dir w).compact.exists_bound_of_continuous
    (hb.dir w).smooth.continuous
  have ht (s : ℝ) : Test univ (move w b s) := hb.move (fun _ _ => mem_univ _)
  have hi : Integrable (move w b t) μ :=
    (ht t).smooth.continuous.integrable_of_hasCompactSupport (ht t).compact
  have hc : Integrable (fun _ : E => C) μ := integrable_const _
  have hbound : ∀ᵐ x ∂μ, ∀ s ∈ (univ : Set ℝ), ‖dir w (move w b s) x‖ ≤ C := by
    apply Eventually.of_forall
    intro x s _
    rw [move_dir hb]
    exact hC _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => move w b s x) (F' := fun s => dir w (move w b s)) univ_mem
    (Eventually.of_forall fun s => (ht s).smooth.continuous.aestronglyMeasurable) hi
    ((ht t).dir w).smooth.continuous.aestronglyMeasurable hbound hc
    (Eventually.of_forall fun x s _ => move_diff hb w x s)).2

end Translate

/-!
## A transverse test detects a genuine jump

Translate a small nonnegative test from one side to the other. Its mass on
the positive side changes from the entire mass to zero. By the mean value
theorem at least one translated test has nonzero directional action.
-/

section Detect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
variable [FiniteDimensional ℝ E]
variable {D V : Set E} {ψ : E → ℝ} {x w : E}

theorem drift_detect (hD : IsOpen D) (hψ : ContDiffOn ℝ ∞ ψ D) (hx : x ∈ surface D ψ)
    (hw : 0 < dir w ψ x) (hV : IsOpen V) (hxV : x ∈ V) :
    ∃ f, Test V f ∧ 0 ≤ f ∧ drift D ψ w f < 0 := by
  obtain ⟨K, hc, hxi, hKV⟩ := exists_compact_between (isCompact_singleton (x := x)) hV
    (singleton_subset_iff.mpr hxV)
  obtain ⟨a, ha, U, hU, hK, hp, hm⟩ := crossing hD hψ hx hw isOpen_interior
    (hxi (mem_singleton _))
  obtain ⟨b, hbs, hbc, hbd, hbr, hbx⟩ := exists_contDiff_tsupport_subset (n := ⊤) hU
  have hb : Test U b := ⟨hbd, hbc, hbs⟩
  have htest (t : ℝ) (ht : t ∈ Icc (-a) a) : Test K (move w b t) :=
    hb.move (fun y hy => interior_subset (hK y hy t ht))
  have hleft : Test (side D ψ) (move w b (-a)) := hb.move hp
  have hright : Test (side D (-ψ)) (move w b a) := hb.move hm
  have hpos (t : ℝ) : 0 ≤ move w b t := fun y => (hbr (mem_range_self (y + t • w))).1
  let μ := (volume.restrict (side D ψ)).restrict K
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (hc.measure_lt_top (μ := volume.restrict (side D ψ))).ne
  let M (t : ℝ) := ∫ y, move w b t y ∂μ
  let M' (t : ℝ) := ∫ y, dir w (move w b t) y ∂μ
  have hdiff (t : ℝ) : HasDerivAt M (M' t) t := moving_mass hb w t
  have hab : -a < a := by linarith
  have hmass (t : ℝ) (ht : t ∈ Icc (-a) a) :
      M t = ∫ y in side D ψ, move w b t y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hy => (htest t ht).vanish hy)
  have hMleft : 0 < M (-a) := by
    rw [hmass _ (left_mem_Icc.mpr hab.le),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hy => hleft.vanish hy)]
    apply integral_pos_of_integrable_nonneg_ne_zero (x := x - (-a) • w)
      hleft.smooth.continuous hleft.integrable (hpos _)
    simp [move, hbx]
  have hMright : M a = 0 := by
    rw [hmass _ (right_mem_Icc.mpr hab.le)]
    apply integral_eq_zero_of_ae
    apply (ae_restrict_iff' (side_open hD hψ.continuousOn).measurableSet).mpr
    exact Eventually.of_forall fun _ hy => hright.vanish
      (disjoint_left.mp (side_disjoint D ψ) hy)
  obtain ⟨t, ht, hmt⟩ := exists_hasDerivAt_eq_slope M M' hab
    (continuous_iff_continuousAt.mpr fun s => (hdiff s).continuousAt).continuousOn
    (fun s _ => hdiff s)
  have htest' := htest t (Ioo_subset_Icc_self ht)
  refine ⟨move w b t, htest'.mono hKV, hpos t, ?_⟩
  have he : M' t = drift D ψ w (move w b t) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hy => (htest'.dir w).vanish hy)
  rw [← he, hmt, hMright, zero_sub]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hMleft) (sub_pos.mpr hab)

end Detect

/-!
## Equivalence of matching traces and cancellation of the two weak actions

A strict difference of normal traces can be separated by two constants.
A translated bump then detects the gap. For equal traces, compare locally
to constants on either side of the common value. The same small tolerance
works on every patch. Local positivity and then a limit remove the tolerance.
-/

section Matching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
variable [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι]
variable {D V : Set E} {ψ : E → ℝ} {v : ι → E} {A B : ι → E → ℝ}
variable {x w : E}

/-- Necessity of the jump relation at each individual interface point. -/
theorem Split.match_of_zero (h : Split D ψ v A B)
    (hz : ∀ f, Test D f → total D ψ v A B f = 0) (hx : x ∈ surface D ψ) :
    transport v A ψ x = transport v B ψ x := by
  obtain ⟨w, hw⟩ := h.regular x hx
  by_contra hne
  let a := transport v A ψ x
  let z := transport v B ψ x
  let b := a - z
  let c := ((2*a + z) / 3) / dir w ψ x
  let e := ((a + 2*z) / 3) / dir w ψ x
  have hb : b ≠ 0 := sub_ne_zero.mpr hne
  have hp : 0 < b^2 / 3 := by positivity
  have hc : c * dir w ψ x = (2*a + z) / 3 := div_mul_cancel₀ _ hw.ne'
  have he : e * dir w ψ x = (a + 2*z) / 3 := div_mul_cancel₀ _ hw.ne'
  have hA : 0 < b * (a - c * dir w ψ x) := by
    rw [hc]
    convert hp using 1
    unfold b
    ring
  have hB : 0 < b * (e * dir w ψ x - z) := by
    rw [he]
    convert hp using 1
    unfold b
    ring
  have hgap : 0 < b * (c - e) := by
    refine pos_of_mul_pos_left (b := dir w ψ x) ?_ hw.le
    rw [mul_assoc, sub_mul c e, hc, he]
    convert hp using 1
    unfold b
    ring
  obtain ⟨U, hxU, ho, hu, hpos⟩ := h.compare w b c e hx hA hB
  obtain ⟨f, hf, hf0, hn⟩ := drift_detect h.pos.domain h.pos.level hx hw ho hxU
  have hi := hpos f hf hf0
  change 0 ≤ b * ((c - e) * drift D ψ w f - total D ψ v A B f) at hi
  rw [hz f (hf.mono hu), sub_zero, ← mul_assoc] at hi
  exact (mul_neg_of_pos_of_neg hgap hn).not_ge hi

private lemma Split.tolerance (h : Split D ψ v A B)
    (hj : ∀ x ∈ surface D ψ, transport v A ψ x = transport v B ψ x)
    (hV : IsOpen V) (hs : V ⊆ D) (hw : ∀ x ∈ V, 0 < dir w ψ x)
    {b ε : ℝ} (hb : b ≠ 0) (he : 0 < ε) :
    Positive V (fun f => b * ((-2*b*ε) * drift D ψ w f - total D ψ v A B f)) := by
  apply positive_of_local
  · intro f g hf hg
    dsimp only
    rw [h.add _ _ (hf.mono hs) (hg.mono hs), drift_add _ _ _ _ _ (hf.mono hs) (hg.mono hs)]
    ring
  intro y hy
  by_cases hz : ψ y = 0
  · have hx : y ∈ surface D ψ := ⟨hs hy, hz⟩
    let c := transport v A ψ y / dir w ψ y
    have hc : c * dir w ψ y = transport v A ψ y := div_mul_cancel₀ _ (hw y hy).ne'
    have hp : 0 < b^2 * ε * dir w ψ y :=
      mul_pos (mul_pos (sq_pos_of_ne_zero hb) he) (hw y hy)
    have hA : 0 < b * (transport v A ψ y - (c - b*ε) * dir w ψ y) := by
      rw [sub_mul, hc]
      convert hp using 1
      ring
    have hB : 0 < b * ((c + b*ε) * dir w ψ y - transport v B ψ y) := by
      rw [add_mul, hc, ← hj y hx]
      convert hp using 1
      ring
    obtain ⟨U, hu, ho, _, hp'⟩ := h.compare w b (c - b*ε) (c + b*ε) hx hA hB
    rw [show c - b*ε - (c + b*ε) = -2*b*ε by ring] at hp'
    exact ⟨U ∩ V, ⟨hu, hy⟩, ho.inter hV, inter_subset_right, hp'.mono inter_subset_left⟩
  · obtain ⟨U, hu, ho, _, hz'⟩ := h.away w (hs hy) hz
    refine ⟨U ∩ V, ⟨hu, hy⟩, ho.inter hV, inter_subset_right, ?_⟩
    intro f hf _
    obtain ⟨ha, hd⟩ := hz' f (hf.mono inter_subset_left)
    simp [ha, hd]

private lemma Split.one_sign (h : Split D ψ v A B)
    (hj : ∀ x ∈ surface D ψ, transport v A ψ x = transport v B ψ x)
    {b : ℝ} (hb : b ≠ 0) :
    Positive D (fun f => b * (0 - total D ψ v A B f)) := by
  apply positive_of_local
  · intro f g hf hg
    dsimp only
    rw [h.add _ _ hf hg]
    ring
  intro y hy
  by_cases hz : ψ y = 0
  · obtain ⟨w, hw⟩ := h.regular y ⟨hy, hz⟩
    have hc := dir_continuous h.pos.domain (h.pos.level.of_le (by simp)) w
    let V := D ∩ dir w ψ ⁻¹' Ioi 0
    have ho : IsOpen V := hc.isOpen_inter_preimage h.pos.domain isOpen_Ioi
    have hv : ∀ x ∈ V, 0 < dir w ψ x := fun _ hx => hx.2
    refine ⟨V, ⟨hy, hw⟩, ho, inter_subset_left, ?_⟩
    intro f hf hf0
    have ht : Tendsto (fun ε : ℝ => b * ((-2*b*ε) * drift D ψ w f - total D ψ v A B f))
        (𝓝[>] 0) (𝓝 (b * (0 - total D ψ v A B f))) := by
      have hc' : Continuous (fun ε : ℝ => b * ((-2*b*ε) * drift D ψ w f -
          total D ψ v A B f)) :=
        continuous_const.mul (((continuous_const.mul continuous_id).mul continuous_const).sub
          continuous_const)
      simpa only [mul_zero, zero_mul] using (hc'.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact h.tolerance hj ho inter_subset_left hv hb hε f hf hf0
  · obtain ⟨U, hu, ho, hs, hz'⟩ := h.away 0 hy hz
    refine ⟨U, hu, ho, hs, ?_⟩
    intro f hf _
    simp [(hz' f hf).1]

/-- Cancellation of the two weak actions is equivalent to matching normal fluxes. -/
theorem Split.match_iff (h : Split D ψ v A B) :
    (∀ f, Test D f → total D ψ v A B f = 0) ↔
      (∀ x ∈ surface D ψ, transport v A ψ x = transport v B ψ x) := by
  refine ⟨fun hz _ hx => h.match_of_zero hz hx, ?_⟩
  intro hj
  apply zero_of_nonneg_tests h.pos.domain h.add
  intro f hf hf0
  have hp := h.one_sign hj (one_ne_zero : (1 : ℝ) ≠ 0) f hf hf0
  have hm := h.one_sign hj (neg_ne_zero.mpr one_ne_zero : (-1 : ℝ) ≠ 0) f hf hf0
  linarith only [hp, hm]

end Matching

/-!
## Scalar interface theorem for a row of a conservation law

The value on the level set is unrestricted. The true field is used in both
the weak equation and the classical residual. Only the jump condition uses
the two continuous trace fields.
-/

section Conservation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]
variable {D : Set E} {ψ f : E → ℝ} {v : ι → E} {U A B : ι → E → ℝ}

/-- One side has classical coefficients in the interior and continuous traces. -/
structure Trace (D : Set E) (ψ : E → ℝ) (U A : ι → E → ℝ) : Prop where
  smooth : ∀ i, ContDiffOn ℝ 1 (U i) (side D ψ)
  continuous : ∀ i, ContinuousOn (A i) (closedSide D ψ)
  eq : ∀ x ∈ side D ψ, ∀ i, A i x = U i x

/-- An open domain, regular interface and two one-sided traces for the same field. -/
structure Data (D : Set E) (ψ : E → ℝ) (v : ι → E) (U A B : ι → E → ℝ) : Prop where
  domain : IsOpen D
  level : ContDiffOn ℝ ∞ ψ D
  regular : ∀ x ∈ surface D ψ, ∃ i, dir (v i) ψ x ≠ 0
  pos : Trace D ψ U A
  neg : Trace D (-ψ) U B

omit [Fintype ι] in
lemma Data.transverse (h : Data D ψ v U A B) (x : E) (hx : x ∈ surface D ψ) :
    ∃ w : E, 0 < dir w ψ x := by
  obtain ⟨i, hi⟩ := h.regular x hx
  rcases lt_or_gt_of_ne hi with hl | hr
  · exact ⟨-v i, by simpa [dir] using hl⟩
  · exact ⟨v i, hr⟩

lemma Trace.transport_eq (h : Trace D ψ U A) (v : ι → E) (f : E → ℝ) :
    EqOn (transport v A f) (transport v U f) (side D ψ) := by
  intro x hx
  exact Finset.sum_congr rfl fun i _ => congrArg (fun t => t * dir (v i) f x) (h.eq x hx i)

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Vanishing weak flux against every compact scalar test. -/
def Weak (D : Set E) (v : ι → E) (U : ι → E → ℝ) : Prop :=
  ∀ f, Test D f → (∫ x in D, transport v U f x) = 0

/-- The classical conservation law off the interface. -/
def ClassicalAway (D : Set E) (ψ : E → ℝ) (v : ι → E) (U : ι → E → ℝ) : Prop :=
  ∀ x ∈ side D (-ψ) ∪ side D ψ, divergence v U x = 0

lemma Trace.integrable (h : Trace D ψ U A) (v : ι → E)
    (hd : IsOpen D) (hl : ContDiffOn ℝ ∞ ψ D) (hf : Test D f) :
    IntegrableOn (transport v U f) (side D ψ) :=
  (hf.transport_side v hd hl.continuousOn h.continuous).congr_fun (h.transport_eq v f)
    (side_open hd hl.continuousOn).measurableSet

variable [FiniteDimensional ℝ E]

omit [Fintype ι] in
lemma Data.null [Countable ι] (h : Data D ψ v U A B) : ∀ᵐ x ∂volume, x ∉ surface D ψ :=
  surface_null v h.domain h.level h.regular

lemma Data.integrable (h : Data D ψ v U A B) (hf : Test D f) :
    IntegrableOn (transport v U f) D := by
  apply IntegrableOn.congr_set_ae _ (away_ae h.null).symm
  exact integrableOn_union.mpr ⟨h.pos.integrable v h.domain h.level hf,
    h.neg.integrable v h.domain h.level.neg hf⟩

lemma Data.integral (h : Data D ψ v U A B) (hf : Test D f) :
    (∫ x in D, transport v U f x) = total D ψ v A B f := by
  have hp := (side_open h.domain h.level.continuousOn).measurableSet
  have hm : MeasurableSet (side D (-ψ)) :=
    (side_open h.domain h.level.neg.continuousOn).measurableSet
  rw [setIntegral_congr_set (away_ae h.null).symm, setIntegral_union (side_disjoint D ψ) hm
    (h.pos.integrable v h.domain h.level hf) (h.neg.integrable v h.domain h.level.neg hf),
    ← setIntegral_congr_fun hp (h.pos.transport_eq v f),
    ← setIntegral_congr_fun hm (h.neg.transport_eq v f)]
  rfl

lemma Trace.classical (h : Trace D ψ U A) (hd : IsOpen D) (hl : ContDiffOn ℝ ∞ ψ D)
    (hw : Weak D v U) : ∀ x ∈ side D ψ, divergence v U x = 0 := by
  apply (bulk_iff v (side_open hd hl.continuousOn) h.smooth).mp
  intro f hf
  have hfD := hf.mono (show side D ψ ⊆ D from fun _ hx => hx.1)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx => hfD.transport_vanish v U hx)]
  exact hw f hfD

lemma Trace.face (h : Trace D ψ U A) (hd : IsOpen D) (hl : ContDiffOn ℝ ∞ ψ D)
    (he : ∀ x ∈ side D ψ, divergence v U x = 0) :
    Face D ψ v A := by
  refine ⟨hd, hl, h.continuous, ?_⟩
  intro f hf
  have h0 := (bulk_iff v (side_open hd hl.continuousOn) h.smooth).mpr he f hf
  have heq : transport v A f = transport v U f := by
    funext x
    by_cases hx : x ∈ side D ψ
    · exact h.transport_eq v f hx
    · rw [hf.transport_vanish v A hx, hf.transport_vanish v U hx]
  rw [heq, h0]

lemma Data.split (h : Data D ψ v U A B) (he : ClassicalAway D ψ v U) :
    Split D ψ v A B :=
  ⟨h.pos.face h.domain h.level (fun x hx => he x (Or.inr hx)),
   h.neg.face h.domain h.level.neg (fun x hx => he x (Or.inl hx)), h.transverse, h.null⟩

/-- On an open finite-dimensional domain, a smooth regular level separates
two fields that are C¹ in the interiors and continuous up to their sides.
Weak conservation is equivalent to the classical laws off the level and
matching fluxes there. The field itself may take arbitrary values on the level. -/
theorem Data.weak_iff (h : Data D ψ v U A B) :
    Weak D v U ↔ ClassicalAway D ψ v U ∧
      ∀ x ∈ surface D ψ, transport v A ψ x = transport v B ψ x := by
  constructor
  · intro hw
    have he : ClassicalAway D ψ v U := by
      rintro x (hx | hx)
      · exact h.neg.classical h.domain h.level.neg hw x hx
      · exact h.pos.classical h.domain h.level hw x hx
    exact ⟨he, (h.split he).match_iff.mp (fun f hf => (h.integral hf).symm.trans (hw f hf))⟩
  · rintro ⟨he, hj⟩ f hf
    exact (h.integral hf).trans ((h.split he).match_iff.mpr hj f hf)

end Conservation

end

end MathlibExt.Analysis.PDE.Shock
