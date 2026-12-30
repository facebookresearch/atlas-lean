/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.OrbitEmbedding
public import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Int.Interval

/-! # The affine action on finite subsets of the integers

Symmetric difference with the forward half-line identifies finite sets with its finite
modifications. Transporting bounded-displacement permutations across this identification
yields an action by permutations followed by finite toggles.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

open Set
open scoped symmDiff

private theorem finite_crossing (g : wobblingGroup) :
    ((g.val '' Ici (0 : ℤ)) ∆ Ici 0).Finite := by
  obtain ⟨B, hB⟩ := g.property
  apply (finite_Icc (-(B : ℤ)) (B : ℤ)).subset
  intro z hz
  have h := hB (g.val.symm z)
  rw [g.val.apply_symm_apply] at h
  simp only [mem_symmDiff, mem_image_equiv, mem_Ici, mem_Icc] at hz ⊢
  omega

/-- The finite set of sites whose membership in the forward half-line changes under `g`. -/
noncomputable def halfLineOffset (g : wobblingGroup) : Finset ℤ := (finite_crossing g).toFinset

private noncomputable def shifted (g : wobblingGroup) (E : Finset ℤ) : Finset ℤ :=
  E.map g.val.toEmbedding ∆ halfLineOffset g

private def cut (E : Finset ℤ) := (E : Set ℤ) ∆ Ici 0

private theorem cut_injective : Function.Injective cut := by
  intro A B h
  apply Finset.coe_injective
  have he := congrArg (fun S : Set ℤ => S ∆ Ici 0) h
  simpa only [cut, symmDiff_symmDiff_cancel_right] using he

private theorem cut_shifted (g : wobblingGroup) (E : Finset ℤ) :
    cut (shifted g E) = g.val '' cut E := by
  rw [cut, shifted, Finset.coe_symmDiff, Finset.coe_map, halfLineOffset, Set.Finite.coe_toFinset,
    cut, Set.image_symmDiff g.val.injective, symmDiff_assoc, symmDiff_symmDiff_cancel_right]
  rfl

private theorem shifted_one (E : Finset ℤ) : shifted 1 E = E := by
  apply cut_injective
  rw [cut_shifted]
  exact image_id _

private theorem shifted_mul (g h : wobblingGroup) (E : Finset ℤ) :
    shifted (g * h) E = shifted g (shifted h E) := by
  apply cut_injective
  simp only [cut_shifted, image_image]
  rfl

/-- A bounded-displacement permutation acts on finite modifications of the forward half-line,
represented by the finite set of sites where membership differs. -/
noncomputable def halfLineAction : wobblingGroup →* Equiv.Perm (Finset ℤ) where
  toFun g :=
    { toFun := shifted g, invFun := shifted g⁻¹
      left_inv := fun E => by rw [← shifted_mul, inv_mul_cancel, shifted_one]
      right_inv := fun E => by rw [← shifted_mul, mul_inv_cancel, shifted_one] }
  map_one' := Equiv.ext shifted_one
  map_mul' g h := Equiv.ext (shifted_mul g h)

/-- The explicit action maps `E` by `g` and toggles exactly the half-line offset of `g`. -/
theorem halfLineAction_apply (g : wobblingGroup) (E : Finset ℤ) :
    halfLineAction g E = E.map g.val.toEmbedding ∆ halfLineOffset g := by
  unfold halfLineAction
  rfl

/-- An element fixing `E` in the affine action preserves membership in its modified half-line. -/
theorem halfLineAction_mem_iff_of_fixed (g : wobblingGroup) {E : Finset ℤ}
    (hg : halfLineAction g E = E) {z : ℤ} :
    g.val z ∈ (E : Set ℤ) ∆ Ici 0 ↔ z ∈ (E : Set ℤ) ∆ Ici 0 := by
  have he : cut E = g.val '' cut E := (congrArg cut hg).symm.trans (cut_shifted g E)
  change g.val z ∈ cut E ↔ _
  conv_lhs => rw [he]
  exact g.val.injective.mem_set_image

end MathlibExt.GroupTheory.JuschenkoMonod
