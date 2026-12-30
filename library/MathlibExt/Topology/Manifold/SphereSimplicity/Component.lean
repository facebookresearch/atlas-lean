/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Connected.Basic

/-!
# Paths of homeomorphisms through the one-point compactification

For homeomorphisms of a Hausdorff space with a weakly locally compact parameter
space, joint continuity in both directions survives one-point compactification.
We use the topology induced by both maps into the compact-open function space.
-/

public noncomputable section

namespace MathlibExt.Topology.Manifold.SphereSimplicity

open Set Filter OnePoint _root_.Topology

variable {E X T : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace T]

/-- The homomorphism obtained by transporting `Homeomorph.onePointCongr` along `c`. -/
def plane (c : OnePoint E ≃ₜ X) : (E ≃ₜ E) →* (X ≃ₜ X) where
  toFun f := (c.symm.trans f.onePointCongr).trans c
  map_one' := by
    apply Homeomorph.ext
    intro x
    obtain ⟨y, rfl⟩ := c.surjective x
    simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, Homeomorph.one_apply]
    cases y <;> rfl
  map_mul' f g := by
    apply Homeomorph.ext
    intro x
    simp only [Homeomorph.trans_apply, Homeomorph.mul_apply, Homeomorph.symm_apply_apply]
    cases c.symm x <;> rfl

@[simp] theorem plane_coe (c : OnePoint E ≃ₜ X) (f : E ≃ₜ E) (x : E) :
    plane c f (c x) = c (f x) := by
  change c (f.onePointCongr (c.symm (c x))) = _
  rw [c.symm_apply_apply]
  rfl

@[simp] theorem plane_infty (c : OnePoint E ≃ₜ X) (f : E ≃ₜ E) :
    plane c f (c ∞) = c ∞ := by
  change c (f.onePointCongr (c.symm (c ∞))) = _
  rw [c.symm_apply_apply]
  rfl

private lemma family_compact [T2Space E] [WeaklyLocallyCompactSpace T] (f : T → E ≃ₜ E)
    (hf : Continuous (fun p : T × E => f p.1 p.2))
    (hg : Continuous (fun p : T × E => (f p.1).symm p.2)) :
    Continuous (fun p : T × OnePoint E => (f p.1).onePointCongr p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, y⟩
  revert y
  rw [OnePoint.forall]
  constructor
  · change Tendsto _ _ (𝓝 (∞ : OnePoint E))
    rw [hasBasis_nhds_infty.tendsto_right_iff]
    rintro K ⟨_, hk⟩
    obtain ⟨L, hl, ht⟩ := exists_compact_mem_nhds t
    let A := (fun p : T × E => (f p.1).symm p.2) '' (L ×ˢ K)
    have ha : IsCompact A := (hl.prod hk).image hg
    filter_upwards [prod_mem_nhds ht (hasBasis_nhds_infty.mem_of_mem ⟨ha.isClosed, ha⟩)]
      with ⟨s, z⟩ ⟨hs, hz⟩
    rcases hz with ⟨x, hx, rfl⟩ | rfl
    · exact Or.inl ⟨f s x, fun h => hx ⟨(s, f s x), ⟨hs, h⟩, (f s).symm_apply_apply x⟩, rfl⟩
    exact Or.inr rfl
  · intro x
    apply (IsOpenEmbedding.id.prodMap isOpenEmbedding_coe).continuousAt_iff
      (x := (t, x)) |>.mp
    exact (continuous_coe.comp hf).continuousAt

variable [TopologicalSpace (X ≃ₜ X)]

/-- The pair of forward and inverse maps in the product of the compact-open spaces. -/
@[expose] def observes (X : Type*) [TopologicalSpace X] (h : X ≃ₜ X) : C(X, X) × C(X, X) :=
  (h, h.symm)

variable (ht : IsInducing (observes X))

include ht in
theorem plane_mem_component [T2Space E] [WeaklyLocallyCompactSpace T] [PreconnectedSpace T]
    (c : OnePoint E ≃ₜ X) (f : T → E ≃ₜ E) (a b : T) (ha : f a = 1)
    (hf : Continuous (fun p : T × E => f p.1 p.2))
    (hg : Continuous (fun p : T × E => (f p.1).symm p.2)) :
    plane c (f b) ∈ connectedComponent 1 := by
  have hc : Continuous (fun t => plane c (f t)) := by
    apply ht.continuous_iff.mpr
    have h₁ : Continuous (fun t => (plane c (f t) : C(X, X))) := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact c.continuous.comp ((family_compact f hf hg).comp
        (continuous_fst.prodMk (c.symm.continuous.comp continuous_snd)))
    have h₂ : Continuous (fun t => ((plane c (f t)).symm : C(X, X))) := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact c.continuous.comp ((family_compact (fun t => (f t).symm) hg hf).comp
        (continuous_fst.prodMk (c.symm.continuous.comp continuous_snd)))
    exact h₁.prodMk h₂
  exact (isPreconnected_range hc).subset_connectedComponent
    ⟨a, by simp [ha]⟩ (mem_range_self b)

variable [LocallyCompactSpace X]

include ht in
theorem joint_eval :
    Continuous (fun p : (X ≃ₜ X) × X => p.1 p.2) ∧
    Continuous (fun p : (X ≃ₜ X) × X => p.1.symm p.2) :=
  ⟨(show Continuous (fun x : C(X, X) × X => x.1 x.2) from continuous_eval).comp
      ((ht.continuous.fst.comp continuous_fst).prodMk continuous_snd),
   (show Continuous (fun x : C(X, X) × X => x.1 x.2) from continuous_eval).comp
      ((ht.continuous.snd.comp continuous_fst).prodMk continuous_snd)⟩

include ht in
theorem component_subset (N : Subgroup (X ≃ₜ X)) (h : (N : Set (X ≃ₜ X)) ∈ 𝓝 1) :
    connectedComponent 1 ⊆ (N : Set (X ≃ₜ X)) := by
  have : ContinuousMul (X ≃ₜ X) := by
    constructor
    apply ht.continuous_iff.mpr
    exact ((ht.continuous.fst.comp continuous_fst).compCM
      (ht.continuous.fst.comp continuous_snd)).prodMk
        ((ht.continuous.snd.comp continuous_snd).compCM (ht.continuous.snd.comp continuous_fst))
  have ho := N.isOpen_of_mem_nhds h
  have cl : IsClopen (N : Set (X ≃ₜ X)) := ⟨N.isClosed_of_isOpen ho, ho⟩
  exact cl.connectedComponent_subset N.one_mem

end MathlibExt.Topology.Manifold.SphereSimplicity
