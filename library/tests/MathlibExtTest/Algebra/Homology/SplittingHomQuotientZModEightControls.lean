/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplittingHomQuotientComponentCriteria
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# Noninjective and invertible scalar actions on endHom quotients

Let R=ℤ/8, C=ModuleCat R, V=R, and S the standard split row V → V ⊞ V → V with splitting s.
Write Q_S(P)=Hom(P,S₂)/ker(- ≫ S.g). The natural transformation scalarFamily(a) acts by
multiplication by a on every module. Its quotient action ā_{s,P} is induced by the middle
component. Composition is diagrammatic. Scalar 4 kills a nonzero scalar-2 morphism to the third
object;
scalar 3 is its own inverse and gives a bijective quotient action.

-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace SplittingHomQuotientZModEightControls

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open CategoryTheory.ShortComplex.Splitting

abbrev R := ZMod 8
abbrev C := ModuleCat.{0} R
abbrev V : C := ModuleCat.of R R
abbrev S : ShortComplex C :=
  ShortComplex.mk (biprod.inl : V ⟶ V ⊞ V) (biprod.snd : V ⊞ V ⟶ V) (by simp)
abbrev splitting : S.Splitting := Splitting.ofHasBinaryBiproduct V V

/-- Scalar multiplication is the natural natural-family transformation.

\((\operatorname{scalarFamily}(a))_M=a\,1_M\quad(M\in\operatorname{Mod}_{\mathbb Z/8})\).

Source: derived here. -/
def scalarFamily (a : R) : 𝟭 C ⟶ 𝟭 C where
  app M := ModuleCat.ofHom (a • LinearMap.id)
  naturality M N f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (f.hom.map_smul a x).symm

/-- The morphism to the third object is scalar two on the free rank-one module.

\(\operatorname{twoPoint}=2\,1_V\).

Source: derived here. -/
def twoPoint : V ⟶ V := ModuleCat.ofHom ((2 : R) • LinearMap.id)

/-- The morphism to the third object is nonzero by its unit value.

\(\operatorname{twoPoint}\ne0\).

Source: derived here. -/
theorem twoPoint_ne_zero : twoPoint ≠ 0 := by
  intro h
  have hx := congrArg (fun a : V ⟶ V => a.hom (1 : R)) h
  change (2 : R) • (1 : R) = 0 at hx
  exact (by decide : (2 : R) • (1 : R) ≠ 0) hx

/-- The scalar-four endpoint scalar kills the scalar-two morphism.

\(\operatorname{twoPoint}\star(\operatorname{scalarFamily}(4))_V=0\).

Source: derived here. -/
theorem twoPoint_comp_four : twoPoint ≫ (scalarFamily 4).app V = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (4 : R) • ((2 : R) • x) = 0
  rw [smul_smul, show (4 : R) * (2 : R) = 0 from by decide, zero_smul]

/-- The scalar-four Hom quotient map is not injective.

\(\overline{\operatorname{scalarFamily}(4)}_{s,V}\text{ is not injective}\).

Source: derived here. -/
theorem fourFunctorQuotient_not_injective :
    ¬ Function.Injective
      (homQuotientNatTrans (S := S) (scalarFamily 4) V) := by
  apply homQuotientNatTrans_not_injective_of_endpoint splitting
  intro hi
  have hz : twoPoint = 0 := by
    apply hi
    dsimp only
    rw [twoPoint_comp_four, Limits.zero_comp]
  exact twoPoint_ne_zero hz

/-- Every scalar-three endpoint scalar is its own inverse over ZMod eight.

\((\operatorname{scalarFamily}(3))_M\star(\operatorname{scalarFamily}(3))_M=1_M\).

Source: derived here. -/
theorem scalarThree_comp_self (M : C) :
    (scalarFamily 3).app M ≫ (scalarFamily 3).app M = 𝟙 M := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (3 : R) • ((3 : R) • x) = x
  rw [smul_smul, show (3 : R) * (3 : R) = 1 from by decide, one_smul]

/-- The scalar-three endpoint scalar is invertible.

\((\operatorname{scalarFamily}(3))_M\text{ is invertible}\).

Source: derived here. -/
theorem scalarThree_isIso (M : C) : IsIso ((scalarFamily 3).app M) := by
  refine ⟨(scalarFamily 3).app M, ?_, ?_⟩
  · exact scalarThree_comp_self M
  · exact scalarThree_comp_self M

/-- The scalar-three fixed-source Hom quotient map is bijective.

\(\overline{\operatorname{scalarFamily}(3)}_{s,V}\text{ is bijective}\).

Source: derived here. -/
theorem threeFunctorQuotient_bijective :
    Function.Bijective
      (homQuotientNatTrans (S := S) (scalarFamily 3) V) := by
  letI := scalarThree_isIso V
  exact homQuotientNatTrans_bijective_of_isIso_last splitting (scalarFamily 3) V

end SplittingHomQuotientZModEightControls
