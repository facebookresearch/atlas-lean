/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import MathlibExt.Geometry.Manifold.VectorBundle.LocalFrameCoeff

/-!
# Tests for regularity of sections through local frame coefficients

These examples apply the criteria of
`MathlibExt.Geometry.Manifold.VectorBundle.LocalFrameCoeff` to the frame induced by a local
trivialisation and a basis (smooth, pointwise and continuous versions), to an arbitrary subset of
a frame domain, to the empty set, and to the concrete one-element frame given by `exp` on the
trivial real line bundle over `ℝ`.
-/

@[expose] public section

open Bundle Module
open scoped Manifold ContDiff Topology

namespace MathlibExtTest.Geometry.Manifold.VectorBundle.LocalFrameCoeff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {ι : Type*} (b : Basis ι ℝ F)
  (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)) [MemTrivializationAtlas e]

-- The smooth criterion applies to the frame induced by a trivialisation and a basis.
example [ContMDiffVectorBundle ∞ F V I] (t : (x : M) → V x) :
    CMDiff[e.baseSet] ∞ (T% t) ↔
      ∀ i, CMDiff[e.baseSet] ∞
        ((LinearMap.piApply ((e.isLocalFrameOn_localFrame_baseSet I ∞ b).coeff i)) t) :=
  (e.isLocalFrameOn_localFrame_baseSet I ∞ b).contMDiffOn_iff_coeff

-- The pointwise criterion, at a point of the base set of the trivialisation.
example [ContMDiffVectorBundle 2 F V I] (t : (x : M) → V x) {x : M} (hx : x ∈ e.baseSet) :
    CMDiffAt 2 (T% t) x ↔
      ∀ i, CMDiffAt 2
        ((LinearMap.piApply ((e.isLocalFrameOn_localFrame_baseSet I 2 b).coeff i)) t) x :=
  (e.isLocalFrameOn_localFrame_baseSet I 2 b).contMDiffAt_iff_coeff (e.open_baseSet.mem_nhds hx)

-- The continuous criterion needs no smoothness assumption on the bundle.
example (t : (x : M) → V x) :
    ContinuousOn (T% t) e.baseSet ↔
      ∀ i, ContinuousOn
        ((LinearMap.piApply ((e.isLocalFrameOn_localFrame_baseSet I 0 b).coeff i)) t)
        e.baseSet :=
  (e.isLocalFrameOn_localFrame_baseSet I 0 b).continuousOn_iff_coeff

-- Necessity on a subset of a frame domain, which need not be open.
example [ContMDiffVectorBundle ∞ F V I] {s : ι → (x : M) → V x} {u w : Set M}
    (hs : IsLocalFrameOn I F ∞ s u) (hwu : w ⊆ u) (t : (x : M) → V x)
    (ht : CMDiff[w] ∞ (T% t)) (i : ι) :
    CMDiff[w] ∞ ((LinearMap.piApply ((hs.mono hwu).coeff i)) t) :=
  (hs.mono hwu).contMDiffOn_coeff ht i

-- Edge case: on the empty set every family of sections is a frame, and the criterion is
-- trivially true.
example [ContMDiffVectorBundle ∞ F V I] {s : ι → (x : M) → V x}
    (hs : IsLocalFrameOn I F ∞ s ∅) (t : (x : M) → V x) (i : ι) :
    CMDiff[∅] ∞ ((LinearMap.piApply (hs.coeff i)) t) :=
  hs.contMDiffOn_coeff (contMDiffOn_empty) i

end General

section Exponential

/-- The trivial real line bundle over `ℝ` with the nowhere-vanishing section `exp` as a
one-element frame. -/
private noncomputable def expFrame : Unit → (x : ℝ) → Trivial ℝ ℝ x := fun _ x ↦ Real.exp x

private theorem contMDiff_trivial_section {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun x : ℝ ↦ TotalSpace.mk' ℝ (E := Trivial ℝ ℝ) x (f x)) := by
  intro x
  rw [(trivializationAt ℝ (Trivial ℝ ℝ) x).contMDiffAt_section_iff
    (FiberBundle.mem_baseSet_trivializationAt' x)]
  exact hf.contMDiff.contMDiffAt

private theorem isLocalFrameOn_expFrame : IsLocalFrameOn 𝓘(ℝ) ℝ ∞ expFrame Set.univ where
  linearIndependent {x} _ := by
    rw [linearIndependent_unique_iff]
    exact (Real.exp_pos x).ne'
  generating {x} _ := by
    rw [top_le_iff, Set.range_unique, Submodule.span_singleton_eq_top_iff]
    refine fun v ↦ ⟨v / Real.exp x, ?_⟩
    simp [expFrame, div_mul_cancel₀ _ (Real.exp_pos x).ne']
  contMDiffOn _ := (contMDiff_trivial_section Real.contDiff_exp).contMDiffOn

-- A concrete use of necessity: for every smooth section `t` of the trivial line bundle,
-- its coefficient `t / exp` in the exponential frame is smooth.
example (t : (x : ℝ) → Trivial ℝ ℝ x) (ht : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ)) ∞ (T% t)) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x ↦ (t x : ℝ) / Real.exp x) := by
  have hc := isLocalFrameOn_expFrame.contMDiffOn_coeff (contMDiffOn_univ.2 ht) ()
  rw [contMDiffOn_univ] at hc
  refine hc.congr fun x ↦ ?_
  have hsum := isLocalFrameOn_expFrame.coeff_sum_eq t (Set.mem_univ x)
  simp only [Finset.univ_unique, Finset.sum_singleton, expFrame, smul_eq_mul] at hsum
  rw [div_eq_iff (Real.exp_pos x).ne']
  exact hsum

end Exponential

end MathlibExtTest.Geometry.Manifold.VectorBundle.LocalFrameCoeff
