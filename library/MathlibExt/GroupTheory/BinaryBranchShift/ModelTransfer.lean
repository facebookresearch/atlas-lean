/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.PowerDescent
public import MathlibExt.GroupTheory.BinaryBranchShift.FiniteIndexModels

/-!
# Passing to a finite-index model

On a 2-group with a finite-index model, consider an automorphism of fourth power one.
Intersect the four translates of a finite-index subgroup to restrict the automorphism
to a model. The inverse image of an isolated subgroup is isolated under the
restriction. Once the original isolated subgroup has finite index, fixed cosets settle
the question.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Subgroup MonoidHom

variable {A C : Type} [Group A] [Group C] {s : MulAut A} {t : MulAut C}

/-- Restrict a fourth-power identity along an injective homomorphism
whose range is closed under the given automorphism. -/
theorem Fourth.restrict (hs : Fourth s) (f : C →* A) (hi : Function.Injective f)
    (hf : ∀ x, s (f x) ∈ f.range) :
    ∃ t : MulAut C, Fourth t ∧ ∀ x, f (t x) = s (f x) := by
  have hl (x : C) : ∃ y, f y = s (f x) := hf x
  choose u hu using hl
  have h4 (x : C) : u (u (u (u x))) = x :=
    hi (by rw [hu, hu, hu, hu, hs (f x)])
  let e : MulAut C :=
    { toFun := u
      invFun := fun x => u (u (u x))
      left_inv := h4
      right_inv := h4
      map_mul' := fun x y => hi (by rw [hu, map_mul, map_mul, map_mul, hu, hu]) }
  exact ⟨e, h4, hu⟩

/-- Pull back isolation along an intertwining homomorphism. -/
theorem Isolated.comap {B : Subgroup A} (hb : Isolated s B) (f : C →* A)
    (h : ∀ x, f (t x) = s (f x)) : Isolated t (B.comap f) where
  invariant x := by rw [mem_comap, mem_comap, h, hb.invariant]
  reflect x hx := by
    apply hb.reflect
    rwa [mem_comap, map_mul, map_inv, h] at hx

private lemma stable_inside (hs : Fourth s) (K : Subgroup A) [K.FiniteIndex] :
    ∃ L : Subgroup A, L.FiniteIndex ∧ L ≤ K ∧ ∀ x ∈ L, s x ∈ L := by
  let f := s.toMonoidHom
  let L := K ⊓ (K ⊓ (K ⊓ K.comap f).comap f).comap f
  refine ⟨L, inferInstance, inf_le_left, fun x hx => ?_⟩
  exact ⟨hx.2.1, hx.2.2.1, hx.2.2.2, show s (s (s (s x))) ∈ K by rw [hs x]; exact hx.1⟩

private theorem stable_embedding (hs : Fourth s) (f : C →* A) (g : C →* Γ)
    (hf : Embeds f) (hg : Embeds g) :
    ∃ (K : Subgroup Γ) (_ : K.FiniteIndex) (j : K →* A),
      Embeds j ∧ ∀ x, s (j x) ∈ j.range := by
  have := hf.2
  obtain ⟨L, hL, hl, he⟩ := stable_inside hs f.range
  let E := L.comap f
  let u := f.comp E.subtype
  let v := g.comp E.subtype
  have hu : Embeds u := hf.comp (embeds_subtype E)
  have hv : Embeds v := hg.comp (embeds_subtype E)
  let e := MulEquiv.ofBijective v.rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr hv.1, v.rangeRestrict_surjective⟩
  let j : v.range →* A := u.comp e.symm.toMonoidHom
  have hr : j.range = L := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact (e.symm x).property
    · intro y hy
      obtain ⟨x, rfl⟩ := hl hy
      let z : E := ⟨x, hy⟩
      exact ⟨e z, show u (e.symm (e z)) = u z by rw [e.symm_apply_apply]⟩
  refine ⟨v.range, hv.2, j, ⟨hu.1.comp e.symm.injective, by rw [hr]; exact hL⟩, ?_⟩
  intro x
  rw [hr]
  exact he _ (e.symm x).property

/-- On a 2-group with a finite-index model or a finite underlying set,
an isolated subgroup for a fourth-power identity is the whole group. -/
theorem Isolated.of_model {B : Subgroup A} (hb : Isolated s B) (hs : Fourth s)
    (hp : IsPGroup 2 A) (hm : Model A) : B = ⊤ := by
  rcases hm with ht | ⟨C, c, f, g, hf, hg⟩
  · exact hb.top hs hp
  obtain ⟨K, hK, j, hj, he⟩ := stable_embedding hs f g hf hg
  obtain ⟨t, ht, hu⟩ := hs.restrict j hj.1 he
  have hk := (hb.comap j hu).binary ht
  have := hj.2
  have : B.FiniteIndex := by
    apply finiteIndex_of_le (H := j.range)
    rintro _ ⟨x, rfl⟩
    exact show x ∈ B.comap j by rw [hk]; exact mem_top x
  exact hb.top hs hp

end MathlibExt.GroupTheory.BinaryBranchShift
