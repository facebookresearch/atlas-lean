/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ExactFactor
public import Mathlib.Algebra.Homology.HomologySequence

/-! An exact row of homology connecting maps forces a zero transition. -/

@[expose] public section

open CategoryTheory Limits HomologicalComplex

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- In an exact short complex whose first differential is zero, the second
differential is a monomorphism. -/
lemma Exact.mono_second_of_first_eq_zero {S : ShortComplex C}
    (hS : S.Exact) (hf : S.f = 0) : Mono S.g := by
  have hlift : Epi (kernel.lift S.g S.f S.zero) := hS.epi_kernelLift
  have hker : kernel.ι S.g = 0 := by
    apply (@CategoryTheory.cancel_epi C _ _ _ _
      (kernel.lift S.g S.f S.zero) hlift _ _).1
    simp only [kernel.lift_ι, hf, Limits.comp_zero]
  constructor
  intro Z a b hab
  have hw : (a - b) ≫ S.g = 0 := by
    simp only [Preadditive.sub_comp, hab, sub_self]
  have hsub : a - b = 0 := by
    rw [← kernel.lift_ι S.g (a - b) hw, hker, Limits.comp_zero]
  exact sub_eq_zero.mp hsub

namespace ShortExact

/-- A zero preceding homology transition makes the next transition zero when
the next connecting morphism and the top projection realize an exact row. -/
lemma homology_transition_eq_zero_of_exact_row
    {ι : Type*} {c : ComplexShape ι}
    {K₀ K₁ K₂ R₀ R₁ : HomologicalComplex C c}
    {a : K₀ ⟶ K₁} {b : K₁ ⟶ R₀}
    {c' : K₁ ⟶ K₂} {d : K₂ ⟶ R₁}
    (w₀ : a ≫ b = 0) (w₁ : c' ≫ d = 0)
    (h₀ : (ShortComplex.mk a b w₀).ShortExact)
    (h₁ : (ShortComplex.mk c' d w₁).ShortExact)
    (i j : ι) (hij : c.Rel i j)
    (hprev : HomologicalComplex.homologyMap a j = 0)
    {Z : C} (vNext : R₁.homology i ⟶ R₀.homology j)
    (v : R₀.homology j ⟶ Z) (wv : vNext ≫ v = 0)
    (hrow : (ShortComplex.mk vNext v wv).Exact)
    (hδ : h₁.δ i j hij ≫ HomologicalComplex.homologyMap b j = vNext)
    (hp : HomologicalComplex.homologyMap b j ≫ v = 0) :
    HomologicalComplex.homologyMap c' j = 0 := by
  have hab : HomologicalComplex.homologyMap a j ≫ HomologicalComplex.homologyMap b j = 0 := by
    rw [← HomologicalComplex.homologyMap_comp, w₀, HomologicalComplex.homologyMap_zero]
  have hprevExact : (ShortComplex.mk (HomologicalComplex.homologyMap a j)
      (HomologicalComplex.homologyMap b j) hab).Exact :=
    h₀.homology_exact₂ j
  have hb : Mono (HomologicalComplex.homologyMap b j) :=
    hprevExact.mono_second_of_first_eq_zero hprev
  exact @CategoryTheory.ShortComplex.Exact.factor_comp_eq_zero C _ _ _ hrow _ _
    (HomologicalComplex.homologyMap b j) hb hp
    (h₁.δ i j hij) hδ (HomologicalComplex.homologyMap c' j) (h₁.δ_comp i j hij)

end ShortExact

end CategoryTheory.ShortComplex
