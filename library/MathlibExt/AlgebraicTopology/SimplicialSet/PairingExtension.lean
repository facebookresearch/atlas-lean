/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PairingCore
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankNat
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RelativeCellComplex
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Extension of maps along a regular pairing

Let `A` be a subcomplex of a simplicial set `X` with a regular pairing of the simplices of `X` which
do not belong to `A`. A lifting problem of `A.ι` against a map `p` has a solution as soon as the
horns attached by the pairing can be filled (`SSet.Subcomplex.PairingCore.exists_lift`). The
condition on a horn, `SSet.Subcomplex.CellLift`, only concerns the maps which extend the given map
on `A`. Hence it applies to horns which can be filled because of a property of the given map on `A`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

public section

open CategoryTheory Limits Opposite Simplicial

universe u

namespace SSet.Subcomplex

variable {X : SSet.{u}} {A : X.Subcomplex} {U V : SSet.{u}} (p : U ⟶ V)
  (f : (A : SSet.{u}) ⟶ U) (g : X ⟶ V)

/- Let `y` be a simplex of `X` of dimension `d + 1`. Every map `w` from the horn `Λ[d + 1, i]`
which lifts `y ≫ g` along `p`, and which agrees with `f` on the simplices sent by `y` to `A`,
extends to a lift `Δ[d + 1] ⟶ U` of `y ≫ g`. -/
@[expose]
def CellLift (d : ℕ) (i : Fin (d + 2)) (y : X _⦋d + 1⦌) : Prop :=
  ∀ w : (Λ[d + 1, i] : SSet.{u}) ⟶ U, w ≫ p = Λ[d + 1, i].ι ≫ yonedaEquiv.symm y ≫ g →
    (∀ (m : SimplexCategoryᵒᵖ) (x : (Λ[d + 1, i] : SSet.{u}).obj m)
      (hA : (yonedaEquiv.symm y).app m x.1 ∈ A.obj m), w.app m x = f.app m ⟨_, hA⟩) →
    ∃ l : Δ[d + 1] ⟶ U, Λ[d + 1, i].ι ≫ l = w ∧ l ≫ p = yonedaEquiv.symm y ≫ g

namespace Pairing

variable {p f g} (P : A.Pairing) [P.IsRegular]

private lemma exists_step (F : P.RankFunction ℕ)
    (h : ∀ x : P.II, CellLift p f g x.1.dim ((P.isUniquelyCodimOneFace x).index rfl)
      ((P.p x).1.cast (P.isUniquelyCodimOneFace x).dim_eq).simplex)
    (j : ℕ) (a : (F.filtration j : SSet.{u}) ⟶ U) (ha : a ≫ p = (F.filtration j).ι ≫ g)
    (ha' : homOfLE (F.le_filtration j) ≫ a = f) :
    ∃ b : (F.filtration (j + 1) : SSet.{u}) ⟶ U,
      homOfLE (F.filtration_monotone (Nat.le_succ j)) ≫ b = a ∧
        b ≫ p = (F.filtration (j + 1)).ι ≫ g := by
  have key : ∀ c : F.Cell j, ∃ l : Δ[c.dim + 1] ⟶ U,
      c.horn.ι ≫ l = c.mapHorn ≫ a ∧ l ≫ p = c.map ≫ g := by
    intro c
    refine h c.s (c.mapHorn ≫ a) ?_ ?_
    · rw [Category.assoc, ha, RankFunction.Cell.mapHorn_ι_assoc]; rfl
    · intro m x hA
      rw [← ha']; rfl
  choose l hl hl' using key
  have w : F.t j ≫ a = F.m j ≫ Sigma.desc l := by
    ext c : 1
    simp [hl]
  refine ⟨(F.isPushout j).desc a (Sigma.desc l) w, (F.isPushout j).inl_desc _ _ _, ?_⟩
  apply (F.isPushout j).hom_ext
  · rw [(F.isPushout j).inl_desc_assoc, ha]; rfl
  · rw [(F.isPushout j).inr_desc_assoc]
    ext c : 1
    simp only [Sigma.ι_comp_desc_assoc, hl', RankFunction.Cell.ι_b_assoc]; rfl

private lemma exists_lift (hf : f ≫ p = A.ι ≫ g)
    (h : ∀ x : P.II, CellLift p f g x.1.dim ((P.isUniquelyCodimOneFace x).index rfl)
      ((P.p x).1.cast (P.isUniquelyCodimOneFace x).dim_eq).simplex) :
    ∃ F : X ⟶ U, A.ι ≫ F = f ∧ F ≫ p = g := by
  let F := P.rankFunction
  let S (j : ℕ) := {a : (F.filtration j : SSet.{u}) ⟶ U //
    a ≫ p = (F.filtration j).ι ≫ g ∧ homOfLE (F.le_filtration j) ≫ a = f}
  have hstep (j : ℕ) (a : S j) : ∃ b : S (j + 1),
      homOfLE (F.filtration_monotone (Nat.le_succ j)) ≫ b.1 = a.1 := by
    obtain ⟨b, hb, hb'⟩ := P.exists_step F h j a.1 a.2.1 a.2.2
    exact ⟨⟨b, hb', by rw [← a.2.2, ← hb]; rfl⟩, hb⟩
  choose next hnext using hstep
  have h0 : F.filtration 0 = A := F.filtration_bot
  let a₀ : S 0 := ⟨homOfLE h0.le ≫ f, by rw [Category.assoc, hf]; rfl, by
    change homOfLE (le_refl A) ≫ f = f
    exact Category.id_comp f⟩
  let s : ∀ j, S j := fun j => Nat.rec a₀ next j
  let H := F.relativeCellComplex
  let c : Cocone H.F := ⟨U, NatTrans.ofSequence (fun j => (s j).1) fun j =>
    (hnext j (s j)).trans (Category.comp_id _).symm⟩
  have hc : ∀ j, H.incl.app j ≫ H.isColimit.desc c = (s j).1 := fun j => H.isColimit.fac c j
  refine ⟨H.isColimit.desc c, ?_, ?_⟩
  · rw [← (s 0).2.2, ← hc 0]; rfl
  · apply H.isColimit.hom_ext
    intro j
    change H.incl.app j ≫ H.isColimit.desc c ≫ p = H.incl.app j ≫ g
    rw [← Category.assoc, hc, (s j).2.1]; rfl

end Pairing

/- Let `P` be a regular pairing core for a subcomplex `A` of `X`. A lifting problem of `A.ι`
against `p`, given by `f` and `g`, has a solution if the horn attached by every type (II) simplex of
`P` can be filled in the sense of `CellLift`. -/
theorem PairingCore.exists_lift {p : U ⟶ V} {f : (A : SSet.{u}) ⟶ U} {g : X ⟶ V} (P : A.PairingCore)
    [P.IsRegular] (hf : f ≫ p = A.ι ≫ g)
    (h : ∀ s : P.ι, CellLift p f g (P.dim s) (P.index s) (P.simplex s)) :
    ∃ F : X ⟶ U, A.ι ≫ F = f ∧ F ≫ p = g := by
  refine P.pairing.exists_lift hf fun x => ?_
  obtain ⟨s, rfl⟩ := P.equivII.surjective x
  have e₁ : (P.pairing.isUniquelyCodimOneFace (P.equivII s)).index rfl = P.index s := by simp
  have e₂ : ∀ (y : P.I) (_ : y = P.equivI s) (hd : y.1.dim = P.dim s + 1),
      (y.1.cast hd).simplex = P.simplex s := by
    rintro _ rfl hd; rfl
  have e₃ := e₂ _ (P.pairing_p_equivII s) (P.pairing.isUniquelyCodimOneFace (P.equivII s)).dim_eq
  have := h s
  rw [← e₁, ← e₃] at this
  exact this

end SSet.Subcomplex
