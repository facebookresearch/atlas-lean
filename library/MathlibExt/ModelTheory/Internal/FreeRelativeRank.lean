/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.Internal.CoefficientDiagram
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import MathlibExt.GroupTheory.FreeGroup.ResiduallyFinite
import MathlibExt.GroupTheory.ResiduallyFinite.Hopfian

/-! # Rank decrease for a noninjective map of free groups

A free group that is a proper quotient of a free group of rank `n` has rank less than `n`; the case
of equal rank is that free groups of finite rank are Hopfian.
-/

@[expose] public section

namespace Palette.Internal.Diagram
open Monoid
variable {r m n : ℕ} {α G : Type} [Group G]

private lemma finite_or_embeds (α : Type) [Fintype α] (β : Type) :
    Nonempty (α ↪ β) ∨ ∃ k < Fintype.card α, Nonempty (β ≃ Fin k) := by
  classical
  cases finite_or_infinite β with
  | inl h =>
    let _ := Fintype.ofFinite β
    rcases le_or_gt (Fintype.card α) (Fintype.card β) with e | e
    · exact Or.inl (Function.Embedding.nonempty_of_card_le e)
    · exact Or.inr ⟨_,e,⟨Fintype.equivFin β⟩⟩
  | inr h =>
    exact Or.inl ⟨((Fintype.equivFin α).toEmbedding.trans Fin.valEmbedding).trans
      (Infinite.natEmbedding β)⟩

/-- A proper free quotient of a finitely generated free group has strictly lower rank. -/
private lemma rank_strict [Fintype α] [IsFreeGroup G]
    (f : FreeGroup α →* G) (hs : Function.Surjective f) (hn : ¬ Function.Injective f) :
    ∃ k < Fintype.card α, Nonempty (G ≃* F k) := by
  classical
  rcases finite_or_embeds α (IsFreeGroup.Generators G) with ⟨⟨i⟩⟩ | ⟨k,hk,⟨e⟩⟩
  · let p := Function.extend i FreeGroup.of (1 : IsFreeGroup.Generators G → FreeGroup α)
    let g : G →* FreeGroup α := IsFreeGroup.lift p
    let j := FreeGroup.lift (fun a => (IsFreeGroup.of (i a) : G))
    have hgj : g.comp j = MonoidHom.id _ := by
      ext a
      rw [MonoidHom.comp_apply,show j (FreeGroup.of a) = IsFreeGroup.of (i a)
        from FreeGroup.lift_apply_of,show g (IsFreeGroup.of (i a)) = p (i a)
        from IsFreeGroup.lift_of _ _,MonoidHom.id_apply]
      exact i.injective.extend_apply _ _ _
    have hg : Function.Surjective g := fun y => ⟨j y, DFunLike.congr_fun hgj y⟩
    have hinj := MonoidHom.injective_of_surjective_of_fg_of_residuallyFinite (g.comp f)
      (hg.comp hs)
    exact False.elim (hn (fun _ _ he => hinj (congrArg g he)))
  · exact ⟨k,hk,⟨((IsFreeGroup.basis G).reindex e).repr⟩⟩

/-- The homomorphism on formal words given by a coefficient map and the variables' images. -/
def substHom (a : F r →* G) (y : Fin m → G) : Formal r m →* G :=
  CoprodI.lift (fun i => match i with
    | false => a
    | true => FreeGroup.lift y)

/-- The coefficient restriction of the substitution homomorphism. -/
@[simp] lemma subst_base (a : F r →* G) (y : Fin m → G) (x : F r) :
    substHom a y (base r m x) = a x := by rw [substHom,base,CoprodI.lift_of]

/-- The variable images of the substitution homomorphism. -/
@[simp] lemma subst_sym (a : F r →* G) (y : Fin m → G) (i : Fin m) :
    substHom a y (sym r i) = y i := by
  rw [substHom,sym,vars,CoprodI.lift_of]; exact FreeGroup.lift_apply_of

/-- Two homomorphisms on formal words agreeing on coefficients and variables agree everywhere. -/
lemma hom_ext {a b : Formal r m →* G} (ha : ∀ x, a (base r m x) = b (base r m x))
    (hb : ∀ i, a (sym r i) = b (sym r i)) : a = b := by
  apply CoprodI.ext_hom
  intro i
  cases i
  · exact MonoidHom.ext ha
  · change a.comp (vars r m) = b.comp (vars r m)
    ext i
    exact hb i

/-- Formal words on two finite alphabets form the free group on their disjoint union. -/
private lemma equiv_formal (r m : ℕ) : Nonempty (FreeGroup (Fin r ⊕ Fin m) ≃* Formal r m) := by
  let f := FreeGroup.lift (Sum.elim (base r m ∘ FreeGroup.of) (sym r))
  let g := substHom (FreeGroup.map (Sum.inl : Fin r → Fin r ⊕ Fin m))
    (fun i : Fin m => FreeGroup.of (.inr i))
  have hgf : g.comp f = MonoidHom.id _ := by
    ext i; cases i <;> simp [f,g]
  have hfg : f.comp g = MonoidHom.id _ := by
    apply hom_ext
    · have hb : f.comp (FreeGroup.map (Sum.inl : Fin r → Fin r ⊕ Fin m)) = base r m := by
        ext i; simp [f]
      intro x
      rw [MonoidHom.comp_apply,MonoidHom.id_apply]
      unfold g; rw [subst_base]; exact DFunLike.congr_fun hb x
    · intro i; simp [f,g]
  exact ⟨MonoidHom.toMulEquiv f g hgf hfg⟩

/-- A noninjective map from formal words to a free group has image of rank below `r + m`. -/
theorem range_rank [IsFreeGroup G] (f : Formal r m →* G) (hn : ¬ Function.Injective f) :
    ∃ k < r + m, Nonempty (f.range ≃* F k) := by
  obtain ⟨e⟩ := equiv_formal r m
  have hbad : ¬ Function.Injective (f.rangeRestrict.comp e.toMonoidHom) := by
    intro hi
    apply hn
    intro x y he
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    exact congrArg e (hi (show f.rangeRestrict (e a) = f.rangeRestrict (e b) from Subtype.ext he))
  simpa using rank_strict _ (f.rangeRestrict_surjective.comp e.surjective) hbad

private abbrev Two := Multiplicative (ZMod 2)

/-- If a free group of rank `n < r + m` contains a split copy of `F r`, then every endomorphism that
kills this copy has a free image of rank less than `m`. -/
theorem complement_rank [IsFreeGroup G] (e : G ≃* F n) (i : F r →* G)
    (p : G →* F r) (hp : ∀ a, p (i a) = a) (q : G →* G) (hq : ∀ a, q (i a) = 1)
    (hn : n < r + m) : ∃ k < m, Nonempty (q.range ≃* F k) := by
  classical
  rcases finite_or_embeds (Fin m) (IsFreeGroup.Generators q.range) with ⟨⟨j⟩⟩ | ⟨k,hk,⟨u⟩⟩
  · let beta := fun b : Fin m → Two => IsFreeGroup.lift
      (Function.extend j b (1 : IsFreeGroup.Generators q.range → Two))
    let make := fun t : (Fin r → Two) × (Fin m → Two) =>
      ((FreeGroup.lift t.1).comp p) * ((beta t.2).comp q.rangeRestrict)
    have hi : Function.Injective make := by
      rintro ⟨a,b⟩ ⟨c,d⟩ h
      have hor : ∀ z : F r, q.rangeRestrict (i z) = 1 := fun z => Subtype.ext (hq z)
      have eac : a = c := by
        funext z
        simpa [make,hp,hor] using DFunLike.congr_fun h (i (FreeGroup.of z))
      subst c
      have hbd : beta b = beta d := by
        apply MonoidHom.ext
        intro z
        obtain ⟨w,rfl⟩ := q.rangeRestrict_surjective z
        exact mul_left_cancel (a := (FreeGroup.lift a) (p w)) (DFunLike.congr_fun h w)
      have eq : b = d := by
        funext z
        have hx := DFunLike.congr_fun hbd (IsFreeGroup.of (j z))
        unfold beta at hx
        rwa [IsFreeGroup.lift_of,IsFreeGroup.lift_of,j.injective.extend_apply,
          j.injective.extend_apply] at hx
      exact Prod.ext rfl eq
    let code := fun t => FreeGroup.lift.symm ((make t).comp e.symm.toMonoidHom)
    have hcode : Function.Injective code := by
      intro t t' he
      have hx := FreeGroup.lift.symm.injective he
      apply hi
      ext g
      simpa using DFunLike.congr_fun hx (e g)
    have hcard := Fintype.card_le_of_injective code hcode
    have htwo : Fintype.card Two = 2 := by decide
    simp only [Fintype.card_prod,Fintype.card_fun,htwo,Fintype.card_fin,← pow_add] at hcard
    exact False.elim ((Nat.not_le.mpr (Nat.pow_lt_pow_right (by decide : 1 < 2) hn)) hcard)
  · exact ⟨k,by simpa using hk,⟨((IsFreeGroup.basis q.range).reindex u).repr⟩⟩

end Palette.Internal.Diagram
