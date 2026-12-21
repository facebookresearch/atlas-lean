/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic

/-!
# An explicit failure of surjectivity for restriction in degree one

For trivial coefficients the first cohomology is calculated by homomorphisms. Every
transposition must map to zero in the group of order three, whereas the alternating
subgroup of degree three is itself cyclic of order three.

## References

* William Stein, *Algebraic Number Theory, a Computational Approach*, Example 11.3.2,
  p. 125, <https://wstein.org/books/ant/ant.pdf>.
-/

namespace MathlibExt.NumberTheory

open groupCohomology CategoryTheory

private abbrev S := Equiv.Perm (Fin 3)
private abbrev A := alternatingGroup (Fin 3)
private abbrev C := ZMod 3

private lemma permZero (f : Additive S →+ C) (g : S) : f (Additive.ofMul g)=0 := by
  induction g using Equiv.Perm.swap_induction_on with
  | one => exact f.map_zero
  | swap_mul g i j _ ih =>
    let t := Equiv.swap i j; let u := Additive.ofMul t
    have z : u+u=0 := Equiv.swap_mul_self i j
    have v := congrArg f z; rw [map_add,map_zero] at v
    have small : ∀ a : C, a+a=0 → a=0 := by decide
    change f (u+Additive.ofMul g)=0; rw [map_add,small _ v,ih,add_zero]

private lemma homCard : Nat.card (Additive A →+ C)=3 := by
  have ca : Nat.card A=3 := by
    rw [nat_card_alternatingGroup,Nat.card_eq_fintype_card,Fintype.card_fin]; decide
  have cyc : IsCyclic A := isCyclic_of_prime_card ca
  have cc : IsAddCyclic (Additive A) := inferInstance
  let e : C ≃+ Additive A := by
    have E := zmodAddCyclicAddEquiv cc
    rwa [show Nat.card (Additive A)=3 from ca] at E
  let E : (Additive A →+ C) ≃ (C →+ C) :=
    { toFun := fun f ↦ f.comp e.toAddMonoidHom
      invFun := fun f ↦ f.comp e.symm.toAddMonoidHom
      left_inv := fun f ↦ by ext x; simp
      right_inv := fun f ↦ by ext x; simp }
  let v : (C →+ C) ≃ C :=
    { toFun := fun f ↦ f 1
      invFun := fun a ↦ AddMonoidHom.mulRight a
      left_inv := fun f ↦ by
        ext x; obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
        change (n:C)*f 1=f (n:C); rw [← zsmul_eq_mul,← map_zsmul]; simp
      right_inv := fun x ↦ one_mul x }
  rw [Nat.card_congr (E.trans v),Nat.card_eq_fintype_card,ZMod.card]

/-- **Restriction from the symmetric group on three letters need not be onto in degree one.**
Let $S=S_3$, $A=A_3$, and give $C=\mathbb Z/3\mathbb Z$ the trivial action. Both
$H^1(S/A,C)$ and $H^1(S,C)$ are trivial, while $H^1(A,C)$ has three elements.
The restriction to the whole cohomology of $A$, not to its invariant subgroup, is not onto.

Source: William Stein, *Algebraic Number Theory, a Computational Approach*, Example 11.3.2,
p. 125, <https://wstein.org/books/ant/ant.pdf>. -/
public theorem three_letter_cohomology_restriction :
    let G := Equiv.Perm (Fin 3); let H := alternatingGroup (Fin 3)
    let V := Rep.trivial ℤ G (ZMod 3); let W := Rep.trivial ℤ (G ⧸ H) (ZMod 3)
    let R := (resNatTrans ℤ H.subtype 1).app V
    Nat.card (H1 W) = 1 ∧ Nat.card (H1 V) = 1 ∧
      Nat.card (H1 (Rep.trivial ℤ H (ZMod 3))) = 3 ∧ ¬ Function.Surjective R := by
  intro G H V W R
  have card (B : Type) [Group B] : Nat.card (H1 (Rep.trivial ℤ B C))=Nat.card (Additive B →+ C) :=
    Nat.card_congr (H1IsoOfIsTrivial (Rep.trivial ℤ B C)).toLinearEquiv.toEquiv
  have z : Subsingleton (Additive S →+ C) := ⟨fun f h ↦ by
    ext x; exact (permZero f x).trans (permZero h x).symm⟩
  have zq : Subsingleton (Additive (S ⧸ A) →+ C) := ⟨fun f h ↦ by
    apply AddMonoidHom.ext; intro x
    obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (x : S ⧸ A)
    have f0 := permZero (f.comp (QuotientGroup.mk' A).toAdditive) g
    have h0 := permZero (h.comp (QuotientGroup.mk' A).toAdditive) g
    change f (Additive.ofMul (x:S ⧸ A)) = h (Additive.ofMul (x:S ⧸ A))
    rw [← hg]; exact f0.trans h0.symm⟩
  have cG : Nat.card (H1 V)=1 := (card G).trans Nat.card_unique
  have cH : Nat.card (H1 (Rep.trivial ℤ H C))=3 := (card H).trans homCard
  refine ⟨(card _).trans Nat.card_unique,cG,cH,?_⟩
  intro sur
  have small : Subsingleton (H1 V) := (Nat.card_eq_one_iff_unique.mp cG).1
  change Function.Surjective (R : H1 V → H1 (Rep.trivial ℤ H C)) at sur
  have small' : Subsingleton (H1 (Rep.trivial ℤ H C)) := ⟨fun x y ↦ by
    obtain ⟨u,rfl⟩ := sur x; obtain ⟨v,rfl⟩ := sur y
    exact congrArg R (@Subsingleton.elim (H1 V) small u v)⟩
  have : Nat.card (H1 (Rep.trivial ℤ H C))=1 := Nat.card_unique
  omega

end MathlibExt.NumberTheory
