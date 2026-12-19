/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplitPointFunctorComponentCriteria
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# Noninjective and invertible scalar actions on endpoint quotients

Let R=ℤ/8, C=ModuleCat R, V=R, and S the standard split row V → V ⊞ V → V with splitting s.
Write Q_s(P)=Hom(P,S₂)/ker(- ≫ S.g). The natural transformation scalarFamily(a) acts by
multiplication by a on every module. Its quotient action ā_{s,P} is induced by the middle
component. Composition is diagrammatic. Scalar 4 kills a nonzero scalar-2 endpoint point;
scalar 3 is its own inverse and gives a bijective quotient action.

The quotient records endpoint Hom maps, not homology of the split row. All maps and scalar
values are defined in this file.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OriginalSplitPointZModEightFunctorControl

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open CategoryTheory.ShortComplex.Splitting

abbrev R := ZMod 8
abbrev C := ModuleCat.{0} R
abbrev V : C := ModuleCat.of R R
abbrev S : ShortComplex C :=
  ShortComplex.mk (biprod.inl : V ⟶ V ⊞ V) (biprod.snd : V ⊞ V ⟶ V) (by simp)
abbrev splitting : S.Splitting := Splitting.ofHasBinaryBiproduct V V

/-- Scalar multiplication is the natural coefficient-family transformation.

\((\operatorname{scalarFamily}(a))_M=a\,1_M\quad(M\in\operatorname{Mod}_{\mathbb Z/8})\).

Source: derived here. -/
def scalarFamily (a : R) : 𝟭 C ⟶ 𝟭 C where
  app M := ModuleCat.ofHom (a • LinearMap.id)
  naturality f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (f.hom.map_smul a x).symm

/-- The endpoint point is scalar two on the free rank-one module.

\(\operatorname{twoPoint}=2\,1_V\).

Source: derived here. -/
def twoPoint : V ⟶ V := ModuleCat.ofHom ((2 : R) • LinearMap.id)

/-- The endpoint point is nonzero by its unit value.

\(\operatorname{twoPoint}\ne0\).

Source: derived here. -/
theorem twoPoint_ne_zero : twoPoint ≠ 0 := by
  intro h
  have hx := congrArg (fun a : V ⟶ V => a.hom (1 : R)) h
  norm_num [twoPoint] at hx

/-- The scalar-four endpoint coefficient kills the scalar-two point.

\(\operatorname{twoPoint}\star(\operatorname{scalarFamily}(4))_V=0\).

Source: derived here. -/
theorem twoPoint_comp_four : twoPoint ≫ (scalarFamily 4).app V = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (4 : R) • ((2 : R) • x) = 0
  rw [smul_smul]
  norm_num

/-- The scalar-four point quotient map is not injective.

\(\overline{\operatorname{scalarFamily}(4)}_{s,V}\text{ is not injective}\).

Source: derived here. -/
theorem fourFunctorQuotient_not_injective :
    ¬ Function.Injective
      (originalPointQuotientFunctorTransformation splitting (scalarFamily 4) V) := by
  apply originalPointQuotientFunctorTransformation_not_injective_of_endpoint
  intro hi
  have hz : twoPoint = 0 := by
    apply hi
    rw [twoPoint_comp_four, Limits.zero_comp]
  exact twoPoint_ne_zero hz

/-- Every scalar-three endpoint coefficient is its own inverse over ZMod eight.

\((\operatorname{scalarFamily}(3))_M\star(\operatorname{scalarFamily}(3))_M=1_M\).

Source: derived here. -/
theorem scalarThree_comp_self (M : C) :
    (scalarFamily 3).app M ≫ (scalarFamily 3).app M = 𝟙 M := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (3 : R) • ((3 : R) • x) = x
  rw [smul_smul]
  norm_num

/-- The scalar-three endpoint coefficient is invertible.

\((\operatorname{scalarFamily}(3))_M\text{ is invertible}\).

Source: derived here. -/
theorem scalarThree_isIso (M : C) : IsIso ((scalarFamily 3).app M) := by
  refine ⟨(scalarFamily 3).app M, ?_, ?_⟩
  · exact scalarThree_comp_self M
  · exact scalarThree_comp_self M

/-- The scalar-three fixed-source point quotient map is bijective.

\(\overline{\operatorname{scalarFamily}(3)}_{s,V}\text{ is bijective}\).

Source: derived here. -/
theorem threeFunctorQuotient_bijective :
    Function.Bijective
      (originalPointQuotientFunctorTransformation splitting (scalarFamily 3) V) := by
  letI := scalarThree_isIso V
  exact originalPointQuotientFunctorTransformation_bijective_of_isIso_last _ _ _

end OriginalSplitPointZModEightFunctorControl
