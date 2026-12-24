/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplittingHomQuotientComposition
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# Scalar source maps on a split Mod6 row

Let V be the module ℤ/6, and S the standard split row V → V ⊞ V → V with splitting s. Write
Q_S(V)=Hom(V,S₂)/ker(- ≫ S.g) and ε_s([x])=x ≫ S.g. Composition is diagrammatic. The maps
two, three and five multiply by 2, 3 and 5; middle=three ≫ s.s. The nonzero class [middle] is
killed by precomposition with two, whereas precomposition with five is injective.

-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace SplittingHomQuotientModSixControls

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open CategoryTheory.ShortComplex.Splitting

abbrev R := ZMod 6
abbrev C := ModuleCat.{0} R
abbrev V : C := ModuleCat.of R R
abbrev S : ShortComplex C :=
  ShortComplex.mk (biprod.inl : V ⟶ V ⊞ V) (biprod.snd : V ⊞ V ⟶ V) (by simp)
abbrev splitting : S.Splitting := Splitting.ofHasBinaryBiproduct V V

/-- The morphism to the third object is multiplication by three.

\(\operatorname{three}(x)=3x\quad(x\in\mathbb Z/6)\).

Source: derived here. -/
def three : V ⟶ V := ModuleCat.ofHom ((3 : R) • LinearMap.id)

/-- The source scalar is multiplication by two.

\(\operatorname{two}(x)=2x\quad(x\in\mathbb Z/6)\).

Source: derived here. -/
def two : V ⟶ V := ModuleCat.ofHom ((2 : R) • LinearMap.id)

/-- The source scalar five has its Mod6 module scalar action.

\(\operatorname{five}(x)=5x\quad(x\in\mathbb Z/6)\).

Source: derived here. -/
def five : V ⟶ V := ModuleCat.ofHom ((5 : R) • LinearMap.id)

/-- The morphism to the middle object is the section lift of scalar three.

\(\operatorname{middle}=\operatorname{three}\star\sigma\).

Source: derived here. -/
def middle : V ⟶ S.X₂ := three ≫ splitting.s

/-- The Mod6 morphism to the third object is nonzero.

\(\operatorname{three}\ne0\).

Source: derived here. -/
theorem three_ne_zero : three ≠ 0 := by
  intro h
  have hx := congrArg (fun f : V ⟶ V => f.hom (1 : R)) h
  change (3 : R) • (1 : R) = 0 at hx
  exact (by decide : (3 : R) • (1 : R) ≠ 0) hx

/-- The Hom quotient reader retains the nonzero endpoint three.

\(\epsilon_{s,V}([\operatorname{middle}])=\operatorname{three}\).

Source: derived here. -/
theorem middle_quotient_reader :
    homQuotientEquiv splitting V
      (QuotientAddGroup.mk middle : (V ⟶ S.X₂) ⧸ ((Preadditive.rightComp V S.g)).ker) =
      three := by
  rw [homQuotientEquiv_mk, middle]
  exact comp_section_comp_g splitting V three

/-- The Hom quotient class of the morphism to the middle object is nonzero.

\([\operatorname{middle}]\ne0\).

Source: derived here. -/
theorem middle_quotient_ne_zero :
    (QuotientAddGroup.mk middle : (V ⟶ S.X₂) ⧸ ((Preadditive.rightComp V S.g)).ker) ≠ 0 := by
  intro h
  have hx := congrArg (homQuotientEquiv splitting V) h
  rw [middle_quotient_reader, map_zero] at hx
  exact three_ne_zero hx

/-- The source scalar two kills the endpoint three.

\(\operatorname{two}\star\operatorname{three}=0\).

Source: derived here. -/
theorem two_comp_three : two ≫ three = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (3 : R) • ((2 : R) • x) = 0
  rw [smul_smul, show (3 : R) * (2 : R) = 0 from by decide, zero_smul]

/-- The source quotient map of coefficient two kills the nonzero middle class.

\(U_{\operatorname{two}}([\operatorname{middle}])=0\).

Source: derived here. -/
theorem two_precomp_quotient_zero :
    homQuotientPrecomp (S := S) two
      (QuotientAddGroup.mk middle : (V ⟶ S.X₂) ⧸ ((Preadditive.rightComp V S.g)).ker) = 0 := by
  rw [homQuotientPrecomp_mk]
  apply (homQuotientEquiv splitting V).injective
  rw [homQuotientEquiv_mk, map_zero, middle, ← Category.assoc,
    two_comp_three, Limits.zero_comp, Limits.zero_comp]

/-- The source scalar five is its own inverse.

\(\operatorname{five}\star\operatorname{five}=1_V\).

Source: derived here. -/
theorem five_comp_five : five ≫ five = 𝟙 V := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (5 : R) • ((5 : R) • x) = x
  rw [smul_smul, show (5 : R) * (5 : R) = 1 from by decide, one_smul]

/-- The source quotient map of five reflects every quotient class equality.

\(U_{\operatorname{five}}\text{ is injective}\).

Source: derived here. -/
theorem five_precomp_quotient_injective :
    Function.Injective (homQuotientPrecomp (S := S) five) := by
  intro x y h
  have hw := congrArg (homQuotientPrecomp (S := S) five) h
  rw [homQuotientPrecomp_comp, homQuotientPrecomp_comp,
    five_comp_five] at hw
  rw [homQuotientPrecomp_id, homQuotientPrecomp_id] at hw
  exact hw

end SplittingHomQuotientModSixControls
