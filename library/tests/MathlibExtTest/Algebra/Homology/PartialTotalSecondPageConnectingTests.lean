/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalSecondPage.FirstPageCoordinates
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Tactic

/-!
# Signed coordinates and the first-page row shape

A signed coordinate square is tested with multiplication by two and three over the integers
and the injective inclusion into the first factor of an integer pair. The negative sign is
observable on the element one. The row embeddings are also tested at the zero boundary and
at positive horizontal and vertical degrees of the first-page shape.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂
open HomologicalComplex₂.PartialTotalSecondPageInternal

namespace MathlibExtTest.PartialTotalSecondPageConnecting

private abbrev E := ModuleCat.{0} ℤ
private abbrev N : E := ModuleCat.of ℤ ℤ
private abbrev P : E := ModuleCat.of ℤ (ℤ × ℤ)

private def inclusion : N ⟶ P := ModuleCat.ofHom
  { toFun := fun x => (x, 0)
    map_add' := by intro x y; simp
    map_smul' := by intro r x; simp }

private instance : Mono inclusion :=
  (ModuleCat.mono_iff_injective inclusion).2 (by
    intro x y h
    exact congrArg Prod.fst h)

private def a : N ⟶ N := ModuleCat.ofHom ((-6 : ℤ) • LinearMap.id)
private def b : N ⟶ N := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
private def f : N ⟶ N := ModuleCat.ofHom ((3 : ℤ) • LinearMap.id)

private theorem signed_coordinate : a = (-1 : ℤˣ) • (b ≫ f) := by
  let u : N ⟶ P := a ≫ inclusion
  let v : N ⟶ P := b ≫ f ≫ inclusion
  have hc : u = (-1 : ℤˣ) • v := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hu : u.hom x = ((-6 : ℤ) * x, (0 : ℤ)) :=
      (ModuleCat.comp_apply a inclusion x).trans rfl
    have hv : v.hom x = ((3 : ℤ) * (2 * x), (0 : ℤ)) :=
      (ModuleCat.comp_apply b (f ≫ inclusion) x).trans
        ((ModuleCat.comp_apply f inclusion (b.hom x)).trans rfl)
    have hunit : (-1 : ℤˣ) • v = (-1 : ℤ) • v :=
      Units.smul_def (-1 : ℤˣ) v
    have hs : ((-1 : ℤˣ) • v).hom x = -(v.hom x) := by
      rw [hunit, ModuleCat.hom_zsmul, neg_one_zsmul, LinearMap.neg_apply]
    rw [hu, hs, hv]
    change ((-6 : ℤ) * x, 0) = (-(3 * (2 * x)), 0)
    congr 1
    ring
  exact partialTotalCycleCoordinateComm (-1 : ℤˣ) hc a b f inclusion rfl rfl

example : a = (-1 : ℤˣ) • (b ≫ f) := signed_coordinate

example : a.hom 1 = -6 := by rfl

example : (b ≫ f).hom 1 = 6 := by rfl

example : a ≠ b ≫ f := by
  intro h
  have hv := congrArg (fun g : N ⟶ N => g.hom 1) h
  change (-6 : ℤ) = 6 at hv
  norm_num at hv

example : (partialTotalFirstPageRowEmbedding 0).f 0 = (0, 0) := rfl

example : (partialTotalFirstPageRowEmbedding 0).f 1 = (1, 0) := rfl

example : (partialTotalFirstPageRowEmbedding 1).f 0 = (0, 1) := rfl

example : (partialTotalFirstPageRowEmbedding 1).f 2 = (2, 1) := rfl

end MathlibExtTest.PartialTotalSecondPageConnecting
