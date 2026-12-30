/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.EvenTower

/-! # Commutators of tower permutations on intersecting clopen subbases

Tower permutations preserve each fiber. A commutator of permutations defined on two
subbases therefore acts on their intersection by the corresponding permutation commutator
and fixes the remaining fibers.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod.ClopenTower

open Set Equiv

variable {X I : Type*} [TopologicalSpace X] {T : X ≃ₜ X} (t : ClopenTower T I)

/-- The tower on a clopen part of the base with all level times unchanged. -/
@[expose] def onBase (V : Set X) (hc : IsClopen V) (hs : V ⊆ t.base) : ClopenTower T I where
  base := V
  clopen := hc
  time := t.time
  separated _ _ h := (t.separated h).mono (image_mono hs) (image_mono hs)

private theorem onBase_point [Finite I] (V : Set X) (hc : IsClopen V) (hs : V ⊆ t.base)
    (σ : Perm I) (i : I) {x : X} (hx : x ∈ t.base) [Decidable (x ∈ V)] :
    ((t.onBase V hc hs).permHom σ).val ((T ^ t.time i) x) =
      (T ^ t.time (if x ∈ V then σ i else i)) x := by
  by_cases hv : x ∈ V
  · simp only [hv, ↓reduceIte]
    exact (t.onBase V hc hs).permHom_level σ i hv
  · simp only [hv, ↓reduceIte]
    apply (t.onBase V hc hs).permHom_outside
    intro hm
    obtain ⟨j, y, hy, he⟩ := mem_iUnion.mp hm
    by_cases hij : i = j
    · subst j
      exact hv ((T ^ t.time i).injective he ▸ hy)
    · exact disjoint_left.mp (t.separated hij) (mem_image_of_mem _ hx) ⟨y, hs hy, he⟩

private theorem onBase_out [Finite I] (V : Set X) (hc : IsClopen V) (hs : V ⊆ t.base)
    (σ : Perm I) {x : X} (hx : x ∉ ⋃ i, t.level i) : ((t.onBase V hc hs).permHom σ).val x = x := by
  apply (t.onBase V hc hs).permHom_outside
  exact fun hm => hx (iUnion_mono (fun _ => image_mono hs) hm)

/-- Two permutations restricted to clopen subbases act by their commutator word on the
intersection. This equality uses the group law of the topological full group. -/
theorem intersection_word [Finite I] (A B : Set X) (ha : IsClopen A) (hb : IsClopen B)
    (sa : A ⊆ t.base) (sb : B ⊆ t.base) (f g : Perm I) :
    let L := (t.onBase A ha sa).permHom
    let R := (t.onBase B hb sb).permHom
    R g * L (f⁻¹) * R (g⁻¹) * L f =
      (t.onBase (A ∩ B) (ha.inter hb) (fun _ hy => sa hy.1)).permHom (g * f⁻¹ * g⁻¹ * f) := by
  classical
  dsimp only
  apply Subtype.ext
  apply Homeomorph.ext
  intro x
  simp only [Subgroup.coe_mul, Homeomorph.mul_apply]
  by_cases h : x ∈ ⋃ i, t.level i
  · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp h
    refine Eq.trans ?_ (t.onBase_point (A ∩ B) (ha.inter hb) (inter_subset_left.trans sa)
      (g * f⁻¹ * g⁻¹ * f) i hy).symm
    simp only [t.onBase_point _ _ _ _ _ hy]
    by_cases hA : y ∈ A <;> by_cases hB : y ∈ B <;> simp [hA, hB]
  · refine Eq.trans ?_ (t.onBase_out (A ∩ B) (ha.inter hb) (inter_subset_left.trans sa)
      (g * f⁻¹ * g⁻¹ * f) h).symm
    simp only [t.onBase_out _ _ _ _ h]

end MathlibExt.GroupTheory.JuschenkoMonod.ClopenTower
