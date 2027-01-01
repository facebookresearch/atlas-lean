/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Schreier

/-!
# Precomposition on finite 2-group images

The image of a pair of homomorphisms is a finite 2-group. Testing surjectivity
in this group reduces equality of the pair to a question about characters.
-/

namespace CoxeterMatrix.ArtinGroup.Braid

open Subgroup

variable {P F : Type} [Group P] [Group F] [Finite F]

private theorem onto (ψ : P →* P) (h : ∀ (Q : Type) [Group Q], Nat.card Q = 2 →
    ∀ f : P →* Q, (∀ x, f (ψ x) = 1) → ∀ x, f x = 1)
    (hp : IsPGroup 2 F) (f : P →* F) (hs : Function.Surjective f) :
    Function.Surjective (f.comp ψ) := by
  have hi := hp.isNilpotent
  rw [← MonoidHom.range_eq_top]
  by_contra hn
  obtain ⟨M, hm, hl⟩ := (eq_top_or_exists_le_coatom _).resolve_left hn
  have hidx := hp.isCoatom_iff_index_eq_prime.mp hm
  have : M.Normal := Subgroup.normal_of_index_eq_two hidx
  have hh := h (F ⧸ M) hidx ((QuotientGroup.mk' M).comp f) fun x =>
    (QuotientGroup.eq_one_iff _).mpr (hl ⟨x, rfl⟩)
  apply hm.1
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := hs y
  exact (QuotientGroup.eq_one_iff _).mp (hh x)

private theorem inject (ψ : P →* P) (h : ∀ (Q : Type) [Group Q], Nat.card Q = 2 →
    ∀ f : P →* Q, (∀ x, f (ψ x) = 1) → ∀ x, f x = 1)
    (hp : IsPGroup 2 F) : Function.Injective (fun f : P →* F => f.comp ψ) := by
  intro a b hab
  let f := a.prod b
  have hprod : IsPGroup 2 (F × F) := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hp
    exact IsPGroup.of_card (n := n + n) (by rw [Nat.card_prod, hn, pow_add])
  have hs := onto ψ h (hprod.to_subgroup f.range) f.rangeRestrict f.rangeRestrict_surjective
  ext x
  obtain ⟨z, hz⟩ := hs (f.rangeRestrict x)
  have he : (a (ψ z), b (ψ z)) = (a x, b x) := congrArg Subtype.val hz
  have hh : a (ψ z) = b (ψ z) := DFunLike.congr_fun hab z
  exact (congrArg Prod.fst he).symm.trans (hh.trans (congrArg Prod.snd he))

/-- Let `P` be finitely generated and `ψ` an endomorphism such that no nontrivial
homomorphism to a group of order two vanishes on its image. Every homomorphism
from `P` to a finite 2-group kills the kernel of `ψ`. -/
public theorem detect [Group.FG P] (ψ : P →* P) (h : ∀ (Q : Type) [Group Q], Nat.card Q = 2 →
    ∀ f : P →* Q, (∀ x, f (ψ x) = 1) → ∀ x, f x = 1)
    (hp : IsPGroup 2 F) (f : P →* F) (x : P) (hx : ψ x = 1) : f x = 1 := by
  have : Finite (P →* F) := by
    obtain ⟨s, hs, hf⟩ := Group.fg_iff.mp (inferInstance : Group.FG P)
    have : Finite s := hf
    refine Finite.of_injective (fun g : P →* F => fun y : s => g y) ?_
    intro a b h
    exact MonoidHom.eq_of_eqOn_dense hs fun y hy => congrFun h ⟨y, hy⟩
  obtain ⟨g, hg⟩ := Finite.surjective_of_injective (inject ψ h hp) f
  rw [← hg]
  exact (congrArg g hx).trans (map_one g)

end CoxeterMatrix.ArtinGroup.Braid
