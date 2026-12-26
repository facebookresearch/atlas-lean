/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import MathlibExt.Geometry.Manifold.ExhaustionFunction

/-!
# Smooth series of kernels with compact parameters

Cut off the joint kernel near the product of a compact parameter set and a neighborhood
of the evaluation point. The derivatives in the second argument are restrictions of the
joint derivatives along a single fixed linear inclusion.
-/

open Filter Set Topology Metric
open scoped ContDiff

namespace MathlibExt.OrbitPotential

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem compact_cutoff [FiniteDimensional ℝ E] {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hsub : K ⊆ U) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ EqOn f g K := by
  obtain ⟨L, hL, hKL, _⟩ := exists_compact_between hK hU hsub
  obtain ⟨g, hg, he, hs⟩ := exists_contMDiff_eqOn_tsupport_subset (modelWithCornersSelf ℝ E)
    (n := ⊤) (f := f) hK.isClosed isOpen_interior hKL (fun p hp =>
      ⟨U, hU.mem_nhds (hsub hp), f, contMDiffOn_iff_contDiffOn.mpr hf, fun _ _ => rfl⟩)
  exact ⟨g, contMDiff_iff_contDiff.mp hg, hL.of_isClosed_subset isClosed_closure
    (hs.trans interior_subset), he.symm⟩

private theorem slice_bound {f : E × E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (k : ℕ) :
    ∃ C : ℝ, ∀ b y : E, ‖iteratedFDeriv ℝ k (fun z => f (b, z)) y‖ ≤ C := by
  obtain ⟨C, _, hC⟩ := hc.exists_bound_iteratedFDeriv hf k
  let j := ContinuousLinearMap.inr ℝ E E
  refine ⟨C * ∏ _ : Fin k, ‖j‖, fun b y => ?_⟩
  let F (p : E × E) := f ((b, 0) + p)
  have hF : ContDiff ℝ ∞ F := hf.comp (contDiff_const.add contDiff_id)
  have he : (fun z => f (b, z)) = F ∘ j := by ext; simp [F, j]
  rw [he, j.iteratedFDeriv_comp_right hF _ (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold F
  rw [iteratedFDeriv_comp_add_left]
  exact hC k le_rfl _

private theorem weighted_at [FiniteDimensional ℝ E] {U : Set (E × E)} (hU : IsOpen U)
    {f : E × E → ℝ} (hf : ContDiffOn ℝ ∞ f U) {K : Set E} (hK : IsCompact K)
    (hu : ∀ b ∈ K, ∀ y, (b, y) ∈ U) {p : ι → E} (hp : ∀ i, p i ∈ K)
    {w : ι → ℝ} (hn : ∀ i, 0 ≤ w i) (hw : Summable w) (x : E) :
    ContDiffAt ℝ 2 (fun y => ∑' i, w i * f (p i, y)) x ∧ ∀ v : E,
      HasSum (fun i => w i * fderiv ℝ (fderiv ℝ (fun z => f (p i, z))) x v v)
        (fderiv ℝ (fderiv ℝ (fun y => ∑' i, w i * f (p i, y))) x v v) := by
  obtain ⟨g, hg, hc, eq⟩ := compact_cutoff (hK.prod (isCompact_closedBall x 1)) hU
    (fun z hz => hu _ hz.1 _) hf
  let G (i : ι) (z : E) := g (p i, z)
  let u (i : ι) (z : E) := w i • G i z
  have hG (i) : ContDiff ℝ ∞ (G i) := hg.comp (contDiff_const.prodMk contDiff_id)
  have hdiff (i) : ContDiff ℝ ∞ (u i) := (hG i).const_smul _
  choose C hC using slice_bound hg hc
  have hv (k : ℕ) (_ : (k : ℕ∞) ≤ ⊤) : Summable (fun i => w i * C k) := hw.mul_right _
  have hbd (k : ℕ) (i y) (_ : (k : ℕ∞) ≤ ⊤) : ‖iteratedFDeriv ℝ k (u i) y‖ ≤ w i * C k := by
    unfold u
    rw [iteratedFDeriv_const_smul_apply' ((hG i).of_le (by simp)).contDiffAt,
      norm_smul, Real.norm_of_nonneg (hn _)]
    exact mul_le_mul_of_nonneg_left (hC k _ _) (hn _)
  have H := contDiff_tsum (v := fun k i => w i * C k) hdiff hv hbd
  have he : ∀ᶠ z in 𝓝 x, ∀ i, f (p i, z) = G i z := by
    filter_upwards [closedBall_mem_nhds x zero_lt_one] with z hz i
    exact eq (show (p i, z) ∈ K ×ˢ closedBall x 1 from ⟨hp i, hz⟩)
  have heq : (fun y => ∑' i, w i * f (p i, y)) =ᶠ[𝓝 x] (fun y => ∑' i, u i y) := by
    filter_upwards [he] with z hz
    exact tsum_congr fun i => by simp [u, hz]
  refine ⟨(H.of_le (by simp)).contDiffAt.congr_of_eventuallyEq heq, fun v => ?_⟩
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ (fun _ => v)
  have hs : Summable fun i => iteratedFDeriv ℝ 2 (u i) x :=
    .of_norm_bounded (hv 2 le_top) fun i => hbd _ _ _ le_top
  have hsum := L.hasSum hs.hasSum
  rw [← iteratedFDeriv_tsum_apply (v := fun k i => w i * C k) hdiff hv hbd le_top,
    ← (heq.iteratedFDeriv ℝ 2).self_of_nhds] at hsum
  have heval (i) : (L ∘ (fun i => iteratedFDeriv ℝ 2 (u i) x)) i =
      w i * fderiv ℝ (fderiv ℝ (fun z => f (p i, z))) x v v := by
    have hh : (fun z => f (p i, z)) =ᶠ[𝓝 x] G i := he.mono fun _ h => h i
    change (iteratedFDeriv ℝ 2 (u i) x) (fun _ => v) = _
    unfold u
    rw [iteratedFDeriv_const_smul_apply' ((hG i).of_le (by simp)).contDiffAt,
      ← (hh.iteratedFDeriv ℝ 2).self_of_nhds, smul_apply, iteratedFDeriv_two_apply]
    rfl
  rw [show fderiv ℝ (fderiv ℝ (fun y => ∑' i, w i * f (p i, y))) x v v =
    L (iteratedFDeriv ℝ 2 (fun y => ∑' i, w i * f (p i, y)) x) from
      (iteratedFDeriv_two_apply _ _ (fun _ => v)).symm, ← funext heval]
  exact hsum

/-- A smooth kernel with parameters in a compact set and nonnegative summable weights gives
a twice continuously differentiable series. Its directional Hessian is the sum of those of
the weighted terms. The open domain need only contain the indicated parameter slices. -/
public theorem weighted_series [FiniteDimensional ℝ E] {U : Set (E × E)} (hU : IsOpen U)
    {f : E × E → ℝ} (hf : ContDiffOn ℝ ∞ f U) {K : Set E} (hK : IsCompact K)
    (hu : ∀ b ∈ K, ∀ y, (b, y) ∈ U) {p : ι → E} (hp : ∀ i, p i ∈ K)
    {w : ι → ℝ} (hn : ∀ i, 0 ≤ w i) (hw : Summable w) :
    ContDiff ℝ 2 (fun y => ∑' i, w i * f (p i, y)) ∧ ∀ x v : E,
      HasSum (fun i => w i * fderiv ℝ (fderiv ℝ (fun z => f (p i, z))) x v v)
        (fderiv ℝ (fderiv ℝ (fun y => ∑' i, w i * f (p i, y))) x v v) := by
  have h := weighted_at hU hf hK hu hp hn hw
  exact ⟨contDiff_iff_contDiffAt.mpr fun x => (h x).1, fun x => (h x).2⟩

end MathlibExt.OrbitPotential
