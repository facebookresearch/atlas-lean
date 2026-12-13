/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.TorOrders.Left
public import MathlibExt.Algebra.Category.ModuleCat.FlatTensorAcyclic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic

/-!
# Integral first Tor has no elements of infinite order
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.LeftDerivedDelta
namespace ModuleCat.TorOrders
variable {R : Type} [CommRing R]

private abbrev torsionRow (B : ModuleCat.{0} R) :=
  let N := Submodule.torsion R B
  ShortComplex.mk (ModuleCat.ofHom N.subtype) (ModuleCat.ofHom N.mkQ) (by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact (Submodule.Quotient.mk_eq_zero N).mpr x.property)

private lemma torsionSES (B : ModuleCat.{0} R) : (torsionRow B).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_mkQ _) Subtype.val_injective
    (Submodule.mkQ_surjective _)

private lemma lift_torsion [IsDedekindDomain R] (A B : ModuleCat.{0} R)
    (x : ((Tor (ModuleCat R) 1).obj A).obj B) :
    ∃ y, ((Tor (ModuleCat R) 1).obj A).map (torsionRow B).f y = x := by
  let S := torsionRow B
  obtain ⟨_, he⟩ := LDexact_B ((tensoringLeft _).obj A) 1 S (torsionSES B)
  have hz : IsZero (((Tor (ModuleCat R) 1).obj A).obj S.X₃) :=
    FlatTensorAcyclic.isZero_leftDerived_obj R A (ModuleCat.of R (B ⧸ Submodule.torsion R B)) 0
  exact (ModuleCat.epi_iff_surjective _).mp (he.epi_f (hz.eq_of_tgt _ _)) x

private lemma finite_order {G : Type*} [AddCommGroup G] [m : Module ℤ G]
    (b : Submodule.torsion ℤ G) : IsOfFinAddOrder b := by
  have eq : m = AddCommGroup.toIntModule G := Subsingleton.elim ..
  subst m
  apply (Function.Injective.isOfFinAddOrder_iff
    (f := (Submodule.torsion ℤ G).toAddSubgroup.subtype) Subtype.val_injective).mp
  change b.val ∈ AddCommGroup.torsion G
  rw [← Submodule.torsion_int]; exact b.property

/-- **First Tor of arbitrary abelian groups is torsion.**
Every element of $\operatorname{Tor}^{\mathbb Z}_1(A,B)$ has finite additive order. Neither
input needs to be finitely generated or of bounded exponent. Passing from $B$ to its
torsion-free quotient kills first Tor, so each class lifts from the torsion subgroup of $B$.
In that group every such lifted class has the order of a torsion element.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.A, Exercise 6, printed p. 267. The torsion-subgroup reduction is Proposition 3A.5(3–4),
printed pp. 265–266. -/
lemma all_torsion (A B : ModuleCat.{0} ℤ) (x : ((Tor (ModuleCat ℤ) 1).obj A).obj B) :
    IsOfFinAddOrder x := by
  obtain ⟨y, rfl⟩ := lift_torsion A B x
  obtain ⟨b, hb⟩ := second_order A (torsionRow B).X₁ y
  have hy : IsOfFinAddOrder y :=
    addOrderOf_pos_iff.mp (hb ▸ addOrderOf_pos_iff.mpr (finite_order b))
  exact AddCommGroup.le_comap_torsion
    (((Tor (ModuleCat ℤ) 1).obj A).map (torsionRow B).f).hom.toAddMonoidHom hy

end ModuleCat.TorOrders
