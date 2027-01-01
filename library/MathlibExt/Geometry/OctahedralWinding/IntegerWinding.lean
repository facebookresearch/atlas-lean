/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.OctahedralWinding.BoxWinding
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic

/-!
# Localizing a signed integral

At a regular value with no preimages on the boundary of the counting region,
take a differentiable density of integral one supported sufficiently close to
that value. Each inverse branch contributes its Jacobian sign by change of
variables. We remove one branch at a time, keeping the complement compact.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace MathlibExt.Geometry.OctahedralWinding

variable {n : ℕ}

/-- The filter of differentiable real weights of integral one whose supports
shrink to the point `y`. -/
@[expose] public def localized (y : Coord n) : Filter (Coord n → ℝ) :=
  comap Function.support (𝓝 y).smallSets ⊓
    𝓟 {ρ | Differentiable ℝ ρ ∧ (∫ x, ρ x) = (1 : ℝ)}

/-- The localized weights exist in every neighborhood, by
`exists_contDiff_tsupport_subset` and normalization. -/
public instance localized_neBot (y : Coord n) : (localized y).NeBot := by
  refine inf_principal_neBot_iff.mpr fun U hU => ?_
  obtain ⟨V, hV, hVU⟩ := mem_comap.mp hU
  obtain ⟨S, hS, hSV⟩ := eventually_smallSets.mp (show ∀ᶠ t in (𝓝 y).smallSets, t ∈ V from hV)
  obtain ⟨f, hs, hc, hd, hr, hy⟩ := exists_contDiff_tsupport_subset (n := 1) hS
  have hp : 0 < ∫ x, f x := hd.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hc
    (fun x => (hr ⟨x, rfl⟩).1) (by rw [hy]; exact one_ne_zero)
  refine ⟨fun x => f x / ∫ z, f z, hVU ?_, ?_,
    (integral_div _ _).trans (div_self hp.ne')⟩
  · apply hSV
    intro x hx
    exact hs (subset_tsupport f (show f x ≠ 0 from fun hz => hx (by simp [hz])))
  · simp only [div_eq_mul_inv]
    exact (hd.differentiable (by simp)).mul (differentiable_const _)

/-- Differentiability and unit integral hold eventually for localized weights. -/
public theorem localized_spec (y : Coord n) :
    ∀ᶠ ρ in localized y, Differentiable ℝ ρ ∧ (∫ x, ρ x) = 1 :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)

/-- Every neighborhood of `y` eventually contains the support of the weight. -/
public theorem localized_support {y : Coord n} {S : Set (Coord n)} (hS : S ∈ 𝓝 y) :
    ∀ᶠ ρ in localized y, Function.support ρ ⊆ S := by
  refine eventually_inf_principal.mpr (eventually_comap.mpr
    (eventually_smallSets.mpr ⟨S, hS, ?_⟩))
  exact fun _ ht _ he _ => he ▸ ht

/-- The sign used at a regular preimage. At a singular point the convention is `-1`. -/
@[expose] public def jacSign (f : Coord n → Coord n) (x : Coord n) : ℤ :=
  if 0 < (fderiv ℝ f x).det then 1 else -1

variable {f : Coord n → Coord n} {K : Set (Coord n)} {y : Coord n}

private lemma jac_cont {x : Coord n} (hf : ContDiffAt ℝ ∞ f x) :
    ContinuousAt (fun z => (fderiv ℝ f z).det) x :=
  ContinuousLinearMap.continuous_det.continuousAt.comp
    (hf.fderiv_right (m := 1) (by simp)).continuousAt

private lemma inverse_sheet {x : Coord n} (hx : K ∈ 𝓝 x)
    (hf : ContDiffAt ℝ ∞ f x) (hd : (fderiv ℝ f x).det ≠ 0) :
    ∃ U ∈ 𝓝 x, IsOpen U ∧ closure U ⊆ K ∧ InjOn f (closure U) ∧ f '' U ∈ 𝓝 (f x) ∧
      ∀ z ∈ U, (fderiv ℝ f z).det = (jacSign f x : ℝ) * |(fderiv ℝ f z).det| := by
  let L := (fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero hd
  have H : HasStrictFDerivAt f (L : Coord n →L[ℝ] Coord n) x :=
    hf.hasStrictFDerivAt (hf.differentiableAt (by simp)).hasFDerivAt (by simp)
  let e := H.toOpenPartialHomeomorph f
  have hs : ∀ᶠ z in 𝓝 x, (fderiv ℝ f z).det = (jacSign f x : ℝ) * |(fderiv ℝ f z).det| := by
    rcases hd.lt_or_gt with h | h
    · filter_upwards [(jac_cont hf).eventually (gt_mem_nhds h)] with z hz
      simp [jacSign, not_lt.mpr h.le, abs_of_neg (show (fderiv ℝ f z).det < 0 from hz)]
    · filter_upwards [(jac_cont hf).eventually (lt_mem_nhds h)] with z hz
      simp [jacSign, h, abs_of_pos (show 0 < (fderiv ℝ f z).det from hz)]
  obtain ⟨V, hV, hcl, hv⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem hx (inter_mem (e.open_source.mem_nhds H.mem_toOpenPartialHomeomorph_source) hs))
  let U := interior V
  have hU : U ∈ 𝓝 x := interior_mem_nhds.mpr hV
  have hsub := (closure_minimal (interior_subset (s := V)) hcl).trans hv
  exact ⟨U, hU, isOpen_interior, fun _ hz => (hsub hz).1,
    e.injOn.mono (fun _ hz => (hsub hz).2.1),
    by rw [← H.map_nhds_eq_of_equiv]; exact image_mem_map hU,
    fun _ hz => (hsub (subset_closure hz)).2.2⟩

/-- If a map is smooth at every point of a compact set and each preimage there
of `y` has nonzero Jacobian, there are finitely many such preimages. -/
public theorem finite_fiber (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x)
    (hd : ∀ x ∈ K, f x = y → (fderiv ℝ f x).det ≠ 0) :
    (K ∩ f ⁻¹' {y}).Finite := by
  have hc : ContinuousOn f K := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  refine (hK.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton) inter_subset_left).finite ?_
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x hx => ?_
  obtain ⟨U, hu, ho, -, hi, -⟩ := inverse_sheet univ_mem (hf x hx.1) (hd x hx.1 hx.2)
  have hxu := mem_of_mem_nhds hu
  refine ⟨U, ho, Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hxu, hx⟩)⟩
  intro z hz
  exact hi (subset_closure hz.1) (subset_closure hxu)
    ((show f z = y from hz.2.2).trans (show f x = y from hx.2).symm)

private lemma count_compact (s : Finset (Coord n)) (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (hs : ∀ x, x ∈ s ↔ x ∈ K ∧ f x = y)
    (hr : ∀ x ∈ s, K ∈ 𝓝 x ∧ (fderiv ℝ f x).det ≠ 0) :
    ∀ᶠ ρ in localized y,
      (∫ x in K, ρ (f x) * (fderiv ℝ f x).det) = ↑(∑ x ∈ s, jacSign f x) := by
  classical
  induction s using Finset.induction_on generalizing K with
  | empty =>
    have hc : ContinuousOn f K := fun x hx => (hf x hx).continuousAt.continuousWithinAt
    have h : y ∉ f '' K := by
      rintro ⟨x, hx, he⟩
      exact Finset.notMem_empty _ ((hs x).mpr ⟨hx, he⟩)
    filter_upwards [localized_support
        ((hK.image_of_continuousOn hc).isClosed.isOpen_compl.mem_nhds h)]
      with ρ hρ
    simp only [Finset.sum_empty, Int.cast_zero]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    exact mul_eq_zero_of_left (not_ne_iff.mp fun e => hρ e ⟨x, hx, rfl⟩) _
  | @insert x s hx ih =>
    have hmem := Finset.mem_insert_self x s
    obtain ⟨hKx, he⟩ := (hs x).mp hmem
    obtain ⟨U, hu, ho, hsub, hi, htarget, hsign⟩ :=
      inverse_sheet (hr x hmem).1 (hf x hKx) (hr x hmem).2
    have hxu := mem_of_mem_nhds hu
    have hUK := subset_closure.trans hsub
    have hsep (z) (hz : z ∈ s) : z ∉ closure U := fun hzc =>
      hx ((hi hzc (subset_closure hxu)
        (((hs z).mp (Finset.mem_insert_of_mem hz)).2.trans he.symm)) ▸ hz)
    have hs' (z) : z ∈ s ↔ z ∈ K \ U ∧ f z = y := by
      constructor
      · intro hz
        obtain ⟨hk, hy⟩ := (hs z).mp (Finset.mem_insert_of_mem hz)
        exact ⟨⟨hk, fun hu' => hsep z hz (subset_closure hu')⟩, hy⟩
      rintro ⟨⟨hk, hu'⟩, hy⟩
      exact (Finset.mem_insert.mp ((hs z).mpr ⟨hk, hy⟩)).resolve_left fun e => hu' (e.symm ▸ hxu)
    have hr' (z) (hz : z ∈ s) : K \ U ∈ 𝓝 z ∧ (fderiv ℝ f z).det ≠ 0 := by
      obtain ⟨hk, hd⟩ := hr z (Finset.mem_insert_of_mem hz)
      exact ⟨inter_mem hk (mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds (hsep z hz))
        (compl_subset_compl.mpr subset_closure)), hd⟩
    rw [he] at htarget
    filter_upwards [ih (hK.diff ho) (fun z hz => hf z hz.1) hs' hr', localized_support htarget,
      localized_spec y] with ρ ihρ hρ hd
    have hc : ContinuousOn (fun z => ρ (f z) * (fderiv ℝ f z).det) K := fun z hz =>
      ((hd.1.continuous.continuousAt.comp (hf z hz).continuousAt).mul
        (jac_cont (hf z hz))).continuousWithinAt
    rw [setIntegral_sdiff ho.measurableSet (hc.integrableOn_compact hK) hUK] at ihρ
    have hU : (∫ z in U, ρ (f z) * (fderiv ℝ f z).det) = (jacSign f x : ℝ) := by
      have H := integral_image_eq_integral_abs_det_fderiv_smul volume ho.measurableSet
        (f' := fderiv ℝ f) (fun z hz =>
          ((hf z (hUK hz)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
        (hi.mono subset_closure) ρ
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz => not_ne_iff.mp fun e => hz (hρ e)), hd.2] at H
      conv_rhs => rw [← mul_one (jacSign f x : ℝ), H, ← integral_const_mul]
      apply setIntegral_congr_fun ho.measurableSet
      intro z hz
      simp only [smul_eq_mul]
      conv_lhs => rw [hsign z hz]
      ring
    rw [Finset.sum_insert hx, Int.cast_add]
    linarith


/-- For a map smooth at each point of a closed box and a scalar cut continuous
there, suppose all preimages of `y` in the box with nonnegative cut are
interior to the box, strictly on the positive side, and regular. The
positive-side fiber in the box is finite and the localized masses eventually
equal its signed count. -/
public theorem regular_mass {a b : Coord n} {g : Coord n → ℝ}
    (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ f x)
    (hg : ∀ x ∈ Icc a b, ContinuousAt g x)
    (hr : ∀ x ∈ Icc a b, 0 ≤ g x → f x = y →
      Icc a b ∈ 𝓝 x ∧ 0 < g x ∧ (fderiv ℝ f x).det ≠ 0) :
    ∃ s : Finset (Coord n), (∀ x, x ∈ s ↔ x ∈ Icc a b ∧ 0 < g x ∧ f x = y) ∧
      ∀ᶠ ρ in localized y, mass a b ρ f g = ↑(∑ x ∈ s, jacSign f x) := by
  classical
  let K := Icc a b ∩ g ⁻¹' Ici 0
  have hc : ContinuousOn g (Icc a b) := fun x hx => (hg x hx).continuousWithinAt
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  have hs := finite_fiber (f := f) (y := y) hK (fun x hx => hf x hx.1)
    (fun x hx e => (hr x hx.1 hx.2 e).2.2)
  have hmem (x) : x ∈ hs.toFinset ↔ x ∈ K ∧ f x = y := hs.mem_toFinset
  refine ⟨hs.toFinset, fun x => ?_, ?_⟩
  · rw [hmem]
    exact ⟨fun h => ⟨h.1.1, (hr x h.1.1 h.1.2 h.2).2.1, h.2⟩,
      fun h => ⟨⟨h.1, h.2.1.le⟩, h.2.2⟩⟩
  have reg (x) (hx : x ∈ hs.toFinset) : K ∈ 𝓝 x ∧ (fderiv ℝ f x).det ≠ 0 := by
    obtain ⟨⟨h, h0⟩, e⟩ := (hmem x).mp hx
    obtain ⟨hk, hp, hd⟩ := hr x h h0 e
    exact ⟨inter_mem hk ((hg x h).preimage_mem_nhds (Ici_mem_nhds hp)), hd⟩
  have hb : y ∉ f '' (Icc a b ∩ g ⁻¹' {0}) := by
    rintro ⟨x, ⟨hx, h0⟩, rfl⟩
    exact (hr x hx (le_of_eq (show g x = 0 from h0).symm) rfl).2.1.ne' h0
  have hcomp := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := 0))) inter_subset_left
  have hclosed := (hcomp.image_of_continuousOn
    (f := f) (fun x hx => (hf x hx.1).continuousAt.continuousWithinAt)).isClosed
  filter_upwards [count_compact hs.toFinset hK (fun x hx => hf x hx.1) hmem reg,
    localized_support (hclosed.isOpen_compl.mem_nhds hb)] with ρ H hρ
  rw [← H, mass, ← show Icc a b ∩ K = K from inter_eq_self_of_subset_right inter_subset_left,
    ← setIntegral_indicator hK.measurableSet]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  rcases lt_trichotomy 0 (g x) with h | h | h
  · rw [indicator_of_mem (show x ∈ K from ⟨hx, h.le⟩)]
    simp [h]
  · have hz : ρ (f x) = 0 := not_ne_iff.mp fun e => hρ e ⟨x, ⟨hx, h.symm⟩, rfl⟩
    simp [indicator, hz]
  · rw [indicator_of_notMem (show x ∉ K from fun he => h.not_ge he.2)]
    simp [h.not_gt]

end MathlibExt.Geometry.OctahedralWinding
