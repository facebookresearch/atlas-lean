/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic

/-!
# A smooth inverse around a compact set

Let a map from a real Banach space to a real normed space be smooth on
an open neighborhood of a compact set, injective on the set, and have
invertible derivative there. Continuity at each point of the set and
local injectivity give an open neighborhood of injectivity. Shrink it
to where the derivative is invertible, and compare the inverse there
to each local inverse.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace MathlibExt.Geometry.OctahedralWinding

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K D : Set E} {f : E → F}

/-- Let a map from a real Banach space to a real normed space be smooth
on an open set containing a compact set. Injectivity
on the compact set and invertibility of the derivative there yield an open
neighborhood in the given open set with open image and a left inverse
smooth at every image point. This uses `Set.InjOn.exists_isOpen_superset`
and `ContDiffAt.to_localInverse`. -/
public theorem compact_inverse (hK : IsCompact K) (hD : IsOpen D) (hKD : K ⊆ D)
    (hf : ∀ x ∈ D, ContDiffAt ℝ ∞ f x) (hi : InjOn f K)
    (hd : ∀ x ∈ K, (fderiv ℝ f x).IsInvertible) :
    ∃ (U : Set E) (g : F → E), IsOpen U ∧ K ⊆ U ∧ U ⊆ D ∧ IsOpen (f '' U) ∧
      LeftInvOn g f U ∧ ∀ x ∈ U, ContDiffAt ℝ ∞ g (f x) := by
  have hd' (x : E) (hx : x ∈ D) (e : E ≃L[ℝ] F) (he : (e : E →L[ℝ] F) = fderiv ℝ f x) :
      HasFDerivAt f (e : E →L[ℝ] F) x := by
    rw [he]
    exact ((hf x hx).differentiableAt (by simp)).hasFDerivAt
  have loc (x) (hx : x ∈ K) : ∃ V ∈ 𝓝 x, InjOn f V := by
    obtain ⟨e, he⟩ := hd x hx
    have h := (hf x (hKD hx)).hasStrictFDerivAt (hd' x (hKD hx) e he) (by simp)
    let L := h.toOpenPartialHomeomorph f
    exact ⟨L.source, L.open_source.mem_nhds h.mem_toOpenPartialHomeomorph_source, L.injOn⟩
  obtain ⟨W, hW, hw, hiw⟩ := hi.exists_isOpen_superset hK
    (fun x hx => (hf x (hKD hx)).continuousAt) loc
  let U := W ∩ D ∩ {x | (fderiv ℝ f x).IsInvertible}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx, hd⟩
    have hc := ((hf x hx.2).fderiv_right (m := ∞) (by simp)).continuousAt
    exact inter_mem ((hW.inter hD).mem_nhds hx)
      (hc (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hd))
  let g := Function.invFunOn f U
  have hg : LeftInvOn g f U :=
    (hiw.mono (show U ⊆ W from fun _ hx => hx.1.1)).leftInvOn_invFunOn
  refine ⟨U, g, ho, fun x hx => ⟨⟨hw hx, hKD hx⟩, hd x hx⟩, fun _ hx => hx.1.2, ?_, hg, ?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨e, he⟩ := hx.2
    have h := (hf x hx.1.2).hasStrictFDerivAt (hd' x hx.1.2 e he) (by simp)
    rw [← h.map_nhds_eq_of_equiv]
    exact image_mem_map (ho.mem_nhds hx)
  · intro x hx
    obtain ⟨e, he⟩ := hx.2
    have h := (hf x hx.1.2).hasStrictFDerivAt (hd' x hx.1.2 e he) (by simp)
    apply ((hf x hx.1.2).to_localInverse (hd' x hx.1.2 e he) (by simp)).congr_of_eventuallyEq
    rw [← h.map_nhds_eq_of_equiv]
    unfold EventuallyEq
    rw [eventually_map]
    filter_upwards [ho.mem_nhds hx, h.eventually_left_inverse] with y hy hy'
    exact (hg hy).trans hy'.symm

end MathlibExt.Geometry.OctahedralWinding
