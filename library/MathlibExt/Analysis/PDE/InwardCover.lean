/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NeumannCylinder
import MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnity
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Inward translations on a smooth bounded domain

On each patch the same translation works on the entire intersection with the domain.
Varying the translation vector in a closed unit ball allows convolution at the translated point.
-/

open Set Filter Topology Metric
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnityWanted

namespace MathlibExt.Analysis.PDE.NeumannCylinder.IsSmoothBoundedDomain

variable {n : ℕ} {U : Set (E n)}

private theorem negative_directions (L : E n →L[ℝ] ℝ) (h : L ≠ 0) :
    ∃ w : E n, ∀ v ∈ closedBall w 1, L v < 0 := by
  obtain ⟨a, ha⟩ : ∃ a, L a ≠ 0 := by
    by_contra! h'
    exact h (ContinuousLinearMap.ext h')
  let w := ((-‖L‖ - 1) / L a) • a
  have hw : L w = -‖L‖ - 1 := by
    unfold w
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ ha]
  refine ⟨w, fun v hv => ?_⟩
  have hv' : ‖v - w‖ ≤ 1 := by simpa [dist_eq_norm] using hv
  have hb := (L.le_opNorm (v - w)).trans (mul_le_of_le_one_right (norm_nonneg _) hv')
  rw [map_sub, Real.norm_eq_abs] at hb
  linarith [(abs_le.mp hb).2]

private theorem inward_at (hU : IsSmoothBoundedDomain U) (x : E n) (hx : x ∈ closure U) :
    ∃ W : Set (E n), IsOpen W ∧ x ∈ W ∧ ∃ w : E n, ∃ d : ℝ, 0 < d ∧
      ∀ y ∈ W ∩ U, ∀ t ∈ Ioc (0 : ℝ) d, ∀ v ∈ closedBall w 1, y + t • v ∈ U := by
  obtain ⟨ρ, hρ, rfl, hreg⟩ := hU.exists_definingFunction
  have hle : ρ x ≤ 0 :=
    closure_minimal (fun _ hy => le_of_lt hy) (isClosed_le hρ.continuous continuous_const) hx
  obtain ⟨w, hw⟩ : ∃ w : E n, ∀ v ∈ closedBall w 1, ρ x = 0 → fderiv ℝ ρ x v < 0 := by
    rcases hle.eq_or_lt with h | h
    · obtain ⟨w, hw⟩ := negative_directions _ (hreg x h)
      exact ⟨w, fun v hv _ => hw v hv⟩
    exact ⟨0, fun _ _ h' => (h.ne h').elim⟩
  let P (p : E n × ℝ) (v : E n) :=
    if ρ x < 0 then ρ (p.1 + p.2 • v) < 0 else fderiv ℝ ρ (p.1 + p.2 • v) v < 0
  have hop : IsOpen {z : (E n × ℝ) × E n | P z.1 z.2} := by
    have hc : Continuous (fun z : (E n × ℝ) × E n => z.1.1 + z.1.2 • z.2) := by fun_prop
    by_cases h : ρ x < 0
    · simp only [P, h]
      exact isOpen_lt (hρ.continuous.comp hc) continuous_const
    simp only [P, h]
    exact isOpen_lt (((hρ.continuous_fderiv (by simp)).comp hc).clm_apply continuous_snd)
      continuous_const
  have hh : ∀ᶠ p in 𝓝 (x, (0 : ℝ)), ∀ v ∈ closedBall w 1, P p v :=
    (isCompact_closedBall w 1).eventually_forall_of_forall_eventually (P := P)
      fun v hv => hop.mem_nhds (by
        by_cases h : ρ x < 0
        · simp [P, h]
        · simpa [P, h] using hw v hv (hle.eq_or_lt.resolve_right h))
  obtain ⟨W, hW, I, hI, hi⟩ := mem_nhds_prod_iff.mp hh
  obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.mp hI
  refine ⟨interior W, isOpen_interior, mem_interior_iff_mem_nhds.mpr hW, w, d / 2,
    half_pos hd, ?_⟩
  intro y hy t ht v hv
  let f (s : ℝ) := ρ (y + s • v)
  have hder (s : ℝ) : HasDerivAt f (fderiv ℝ ρ (y + s • v) v) s := by
    have ha : HasDerivAt (fun r : ℝ => y + r • v) v s := by
      simpa using (((hasDerivAt_id' s).smul_const v).const_add y)
    exact ((hρ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s ha)
  have hf (s : ℝ) (hs : s ∈ Icc 0 t) : P (y, s) v := by
    have hsi : s ∈ I := hsub (by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg hs.1]
      exact (hs.2.trans ht.2).trans_lt (half_lt_self hd))
    exact hi (a := (y, s)) ⟨interior_subset hy.1, hsi⟩ v hv
  by_cases h : ρ x < 0
  · simpa [P, h] using hf t (right_mem_Icc.mpr ht.1.le)
  have hdif : Differentiable ℝ f := fun s => (hder s).differentiableAt
  obtain ⟨b, hb, he⟩ := exists_deriv_eq_slope f ht.1 hdif.continuous.continuousOn
    hdif.differentiableOn
  have hneg : deriv f b < 0 := by
    rw [(hder b).deriv]
    simpa [P, h] using hf b (Ioo_subset_Icc_self hb)
  rw [he, sub_zero, div_lt_iff₀ ht.1, zero_mul] at hneg
  exact (sub_neg.mp hneg).trans (show f 0 < 0 by simpa [f] using (show ρ y < 0 from hy.2))

/-- **Finite cover by inward translations.** A smooth bounded domain `U ⊆ ℝⁿ` admits a
finite open cover of its closure, with a nonnegative smooth partition of unity on the closure
compactly supported in the respective patches. For one common `d > 0` and a direction `wᵢ`
on each patch, `y + t v ∈ U` whenever `y` belongs to the patch and to `U`, `0 < t ≤ d`,
and `‖v - wᵢ‖ ≤ 1`. -/
public theorem exists_inward_cover (hU : IsSmoothBoundedDomain U) :
    ∃ (ι : Type) (_ : Fintype ι) (W : ι → Set (E n)) (w : ι → E n) (d : ℝ)
      (φ : ι → E n → ℝ), 0 < d ∧ (∀ i, IsOpen (W i)) ∧ closure U ⊆ ⋃ i, W i ∧
      (∀ i, IsTestFunctionOn (W i) (φ i)) ∧ (∀ i x, 0 ≤ φ i x) ∧
      (∀ x ∈ closure U, ∑ i, φ i x = 1) ∧
      ∀ i, ∀ y ∈ W i ∩ U, ∀ t ∈ Ioc (0 : ℝ) d, ∀ v ∈ closedBall (w i) 1, y + t • v ∈ U := by
  choose W ho hm w d hd hw using fun x : closure U => inward_at hU x x.property
  have hc := hU.isBounded.isCompact_closure
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover W ho
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hm _⟩)
  let V (i : s) : TopologicalSpace.Opens (E n) := ⟨W i, ho i⟩
  have hcover : closure U ⊆ ⋃ i : s, (V i : Set (E n)) := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hj', hy⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨⟨j, hj'⟩, hy⟩
  obtain ⟨φ, hpos, hsupp, hone⟩ := testFunction_partitionOfUnity hc hcover
  obtain ⟨x, hx⟩ := hU.isConnected.nonempty
  obtain ⟨i, _⟩ := mem_iUnion.mp (hcover (subset_closure hx))
  obtain ⟨j, _, hj⟩ := s.exists_min_image d ⟨i, i.property⟩
  exact ⟨s, inferInstance, fun i => W i, fun i => w i, d j, fun i => φ i, hd j,
    fun i => ho i, hcover, fun i => ⟨(φ i).contDiff, (φ i).hasCompactSupport, hsupp i⟩,
    hpos, hone, fun i y hy t ht => hw i y hy t ⟨ht.1, ht.2.trans (hj i i.property)⟩⟩

end MathlibExt.Analysis.PDE.NeumannCylinder.IsSmoothBoundedDomain
