/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.Tactic

/-!
# Translated prime-field roots of an Artin–Schreier polynomial

## References

* J. S. Milne, *Fields and Galois Theory*, v5.10, Example 2.9.
-/

namespace IntermediateField
open Polynomial
open scoped IntermediateField

/-- **The translates of one Artin–Schreier root give its splitting field.**
Let $F$ have prime characteristic $p$, and let $\alpha^p-\alpha=a$ in an extension $L/F$.
The $p$ roots of $X^p-X-a$ in $L$ are exactly $\alpha+i$ for $i\in\mathbb F_p$, each with
a unique index. The subfield $F(\alpha)$ is a splitting field. This includes the case
where the original equation already has a root in $F$.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10, Example 2.9, p. 29. -/
public theorem artin_schreier_root_translation_splitting {F L : Type*} [Field F] [Field L]
    [Algebra F L] (p : ℕ) [Fact p.Prime] [CharP F p] [CharP L p] (a : F) (α : L)
    (hα : α ^ p - α = algebraMap F L a) :
    let f : F[X] := X ^ p - X - C a
    f.IsSplittingField F F⟮α⟯ ∧ ∃ e : ZMod p ≃ f.rootSet L,
      ∀ i, (e i).val = α + (ZMod.castHom (dvd_refl p) L) i := by
  classical
  intro f
  let ι := ZMod.castHom (dvd_refl p) L
  let ιF := ZMod.castHom (dvd_refl p) F
  have comp : (algebraMap F L).comp ιF = ι := RingHom.ext_zmod _ _
  have base (i : ZMod p) : (ι i)^p=ι i := by rw [←map_pow,ZMod.pow_card]
  have gt := (Fact.out : Nat.Prime p).one_lt
  have mon : f.Monic := by dsimp [f]; monicity!; simp [gt.le,gt.not_ge]
  have root (z : L) : z ∈ f.rootSet L ↔ z^p-z=algebraMap F L a := by
    rw [mon.mem_rootSet]; simp [f,sub_eq_zero]
  let t (i : ZMod p) := α+ι i
  have roots (i) : t i ∈ f.rootSet L := by
    apply (root _).mpr; simp only [t,add_pow_char,base]; linear_combination hα
  have inj : Function.Injective t := fun i j h => ι.injective (add_left_cancel h)
  have all (z : L) (hz : z ∈ f.rootSet L) : ∃ i, t i=z := by
    have H : (z-α)^p=z-α := by rw [sub_pow_char]; linear_combination (root z).mp hz - hα
    have hbot := (Subfield.mem_bot_iff_pow_eq_self (F := L) (p := p)).mpr H
    have hbot : z-α ∈ ι.fieldRange := (bot_le : (⊥ : Subfield L) ≤ ι.fieldRange) hbot
    obtain ⟨i,hi⟩ := hbot; exact ⟨i,by dsimp [t]; rw [hi]; ring⟩
  let e : ZMod p ≃ f.rootSet L := Equiv.ofBijective (fun i => ⟨t i,roots i⟩)
    ⟨fun _ _ h => inj (congrArg Subtype.val h),fun z => by
      obtain ⟨i,h⟩ := all z z.2; exact ⟨i,Subtype.ext h⟩⟩
  have sp : (f.map (algebraMap F L)).Splits := by
    have H := (Polynomial.splits_X_pow_char_sub_X L p).comp_X_sub_C α
    convert H using 1
    simp [f,sub_comp,pow_comp,sub_pow_char,←map_pow,←hα]; ring
  have field : F⟮α⟯ = adjoin F (f.rootSet L) := by
    apply le_antisymm
    · exact adjoin_simple_le_iff.mpr (subset_adjoin F _ ((root α).mpr hα))
    · apply adjoin_le_iff.mpr; intro z hz; obtain ⟨i,rfl⟩ := all z hz
      exact F⟮α⟯.add_mem (mem_adjoin_simple_self F α) (show ι i ∈ F⟮α⟯ by
        rw [←comp]; exact algebraMap_mem _ _)
  refine ⟨?_,e,fun _ => rfl⟩; rw [field]; exact adjoin_rootSet_isSplittingField sp

end IntermediateField
