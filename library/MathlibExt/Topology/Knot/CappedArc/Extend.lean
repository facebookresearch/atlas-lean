/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Knot.CappedArc.SmallMap
public import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Ambient isotopy along a straight interpolation

A scalar projection with nonzero derivative provides a local parameter near
each point of a smooth embedded loop. Compactness excludes other branches.
Glue the resulting extensions of the displacement field using
`exists_contMDiffMap_forall_mem_convex_of_local`, imposing zero outside a ball.
-/

@[expose] public section

namespace MathlibExt.Topology.Knot.CappedArc

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open Set Filter _root_.Topology
open scoped ContDiff RealInnerProductSpace Manifold

/-- A smooth regular loop in three-space, periodic of period one and injective
on every half-open parameter interval of length one. -/
structure SmoothLoop (f : ℝ → R3) : Prop where
  smooth : ContDiff ℝ ∞ f
  periodic : Function.Periodic f 1
  regular : ∀ x, deriv f x ≠ 0
  simple : ∀ x y, x < y → y < x + 1 → f x ≠ f y

/-- A smooth ambient isotopy of three-space takes `f` to `g` at time one,
pointwise in their real parameter. -/
def Carries (f g : ℝ → R3) : Prop :=
  ∃ h : AmbientIsotopy, ∀ t, h.H 1 (f t) = g t

variable {f g u : ℝ → R3}

/-- If a smooth ambient isotopy takes `f` to `g` pointwise at time one, there is a smooth
ambient isotopy taking `g` to `f` pointwise at time one. -/
theorem Carries.symm (h : Carries f g) : Carries g f := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun t => by rw [← he t]; exact e.inv_left _ _⟩

/-- If smooth ambient isotopies take `f` to `g` and `g` to `u` pointwise at time one, there is a
smooth ambient isotopy taking `f` to `u` pointwise at time one. -/
theorem Carries.trans (h : Carries f g) (k : Carries g u) : Carries f u := by
  obtain ⟨e, he⟩ := h
  obtain ⟨d, hd⟩ := k
  exact ⟨e.comp d, fun t => (congrArg (d.H 1) (he t)).trans (hd t)⟩

private theorem localField (hf : SmoothLoop f) (hu : ContDiff ℝ ∞ u)
    (hp : Function.Periodic u 1) (t : ℝ) :
    ∃ V : R3 → R3, ∀ᶠ y in 𝓝 (f t), ContDiffAt ℝ ∞ V y ∧
      ∀ s, f s = y → V y = u s := by
  let L := innerSL ℝ (deriv f t)
  let w := L ∘ f
  have hw : ContDiff ℝ ∞ w := L.contDiff.comp hf.smooth
  have dw (s) : HasDerivAt w ⟪deriv f t, deriv f s⟫ s := by
    simpa [w, L, Function.comp_def] using (hasDerivAt_const s (deriv f t)).inner ℝ
      ((hf.smooth.differentiable (by norm_num)) s).hasDerivAt
  have hn : ⟪deriv f t, deriv f t⟫ ≠ 0 := inner_self_ne_zero.mpr (hf.regular t)
  have dh := (dw t).hasFDerivAt_equiv hn
  let e := hw.contDiffAt.toOpenPartialHomeomorph w dh (by norm_num)
  have ht : t ∈ e.source := hw.contDiffAt.mem_toOpenPartialHomeomorph_source dh (by norm_num)
  have et : L (f t) ∈ e.target := e.map_source ht
  have hne : ∀ᶠ z in 𝓝 (L (f t)), ⟪deriv f t, deriv f (e.symm z)⟫ ≠ 0 := by
    have h : ContinuousAt (fun z => ⟪deriv f t, deriv f (e.symm z)⟫) (L (f t)) :=
      continuousAt_const.inner ((hf.smooth.continuous_deriv (by norm_num)).continuousAt.comp
        (e.continuousAt_symm et))
    apply h.eventually_ne
    change ⟪deriv f t, deriv f (e.symm (e t))⟫ ≠ 0
    rwa [e.left_inv ht]
  let K := Icc (t - 1 / 2) (t - 1 / 2 + 1) ∩ e.sourceᶜ
  have ck : IsCompact (f '' K) :=
    (isCompact_Icc.inter_right e.open_source.isClosed_compl).image hf.smooth.continuous
  have avoid : f t ∉ f '' K := by
    rintro ⟨x, ⟨⟨h, h'⟩, hx⟩, he⟩
    rcases lt_trichotomy x t with hxt | rfl | htx
    · exact hf.simple x t hxt (by linarith) he
    · exact hx ht
    · exact hf.simple t x htx (by linarith) he.symm
  refine ⟨u ∘ e.symm ∘ L, ?_⟩
  filter_upwards [ck.isClosed.isOpen_compl.mem_nhds avoid,
    L.continuous.continuousAt.eventually (e.open_target.eventually_mem et),
    L.continuous.continuousAt.eventually hne] with y hy hyt hne'
  refine ⟨hu.contDiffAt.comp y ((e.contDiffAt_symm_deriv hne' hyt (dw _) hw.contDiffAt).comp y
    L.contDiff.contDiffAt), ?_⟩
  rintro s rfl
  obtain ⟨n, h, _⟩ := existsUnique_sub_zsmul_mem_Ico zero_lt_one s (t - 1 / 2)
  have hx : s - n • (1 : ℝ) ∈ e.source := by
    by_contra he
    exact hy ⟨_, ⟨Ico_subset_Icc_self h, he⟩, hf.periodic.sub_zsmul_eq n⟩
  change u (e.symm (L (f s))) = u s
  rw [← hf.periodic.sub_zsmul_eq (x := s) n]
  exact (congrArg u (e.left_inv hx)).trans (hp.sub_zsmul_eq n)

/-- A smooth period-one vector field along a smooth embedded regular loop
of period one extends to a compactly supported smooth field on three-space. -/
theorem SmoothLoop.extend (hf : SmoothLoop f) (hu : ContDiff ℝ ∞ u)
    (hp : Function.Periodic u 1) :
    ∃ V : R3 → R3, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧ ∀ t, V (f t) = u t := by
  have hc : IsCompact (range f) := by
    rw [← hf.periodic.image_Icc zero_lt_one 0]
    exact isCompact_Icc.image hf.smooth.continuous
  obtain ⟨R, hR⟩ := hc.isBounded.subset_ball 0
  let T := fun x : R3 => {v : R3 | (∀ s, f s = x → v = u s) ∧ (x ∉ Metric.ball 0 R → v = 0)}
  have ht : ∀ x, Convex ℝ (T x) := by
    intro x v hv w hw a b _ _ hab
    constructor
    · intro s hs
      rw [hv.1 s hs, hw.1 s hs, ← add_smul, hab, one_smul]
    · intro hx
      rw [hv.2 hx, hw.2 hx, smul_zero, smul_zero, add_zero]
  obtain ⟨V, hV⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, R3)
    (n := ⊤) ht (by
      intro x
      by_cases hx : x ∈ range f
      · obtain ⟨t, rfl⟩ := hx
        obtain ⟨v, hv⟩ := localField hf hu hp t
        have h := hv.and (Metric.isOpen_ball.eventually_mem (hR (mem_range_self t)))
        exact ⟨_, h, v, contMDiffOn_iff_contDiffOn.mpr fun _ hy =>
          hy.1.1.contDiffWithinAt, fun _ hy => ⟨hy.1.2, fun hn => (hn hy.2).elim⟩⟩
      · exact ⟨_, hc.isClosed.isOpen_compl.mem_nhds hx, fun _ => 0,
          contMDiffOn_const, fun _ hy => ⟨fun s e => (hy ⟨s, e⟩).elim, fun _ => rfl⟩⟩)
  exact ⟨V, contMDiff_iff_contDiff.mp V.contMDiff,
    HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx =>
      (hV x).2 (fun h => hx (Metric.ball_subset_closedBall h)), fun t => (hV _).1 t rfl⟩

/-- If all straight interpolants between two parametrizations in three-space,
including the endpoints, are smooth embedded regular loops of period one,
a smooth ambient isotopy takes the first to the second pointwise. -/
theorem carries_lineMap (h : ∀ s ∈ Icc (0 : ℝ) 1,
    SmoothLoop (fun t => AffineMap.lineMap (f t) (g t) s)) : Carries f g := by
  let w := fun (s t : ℝ) => AffineMap.lineMap (f t) (g t) s
  have w₀ : w 0 = f := by ext1; simp [w]
  have w₁ : w 1 = g := by ext1; simp [w]
  have hf : SmoothLoop f := w₀ ▸ (show SmoothLoop (w 0) from h 0 (by simp))
  have hg : SmoothLoop g := w₁ ▸ (show SmoothLoop (w 1) from h 1 (by simp))
  suffices Carries (w 0) (w 1) by rwa [w₀, w₁] at this
  refine isPreconnected_Icc.induction₂ (fun x y => Carries (w x) (w y)) ?_
    (fun _ _ _ _ _ _ => Carries.trans) (fun _ _ _ _ => Carries.symm)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  intro s hs
  obtain ⟨U, hu, hk, e⟩ := (h s hs).extend (hg.smooth.sub hf.smooth) (hg.periodic.sub hf.periodic)
  have ht : Tendsto (fun r => r - s) (𝓝[Icc (0 : ℝ) 1] s) (𝓝 0) :=
    sub_self s ▸ (tendsto_id.mono_left nhdsWithin_le_nhds).sub_const s
  filter_upwards [ht.eventually (eventually_isotopy hu hk)] with r hr
  obtain ⟨d, hd⟩ := hr
  refine ⟨d, fun t => ?_⟩
  rw [hd, show U (w s t) = g t - f t from e t]
  simp only [w, AffineMap.lineMap_apply_module]
  module

end MathlibExt.Topology.Knot.CappedArc
