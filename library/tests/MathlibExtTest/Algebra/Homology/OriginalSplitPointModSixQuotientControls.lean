/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplitPointQuotientComposition
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# Scalar source maps on a split Mod6 row

Let V be the module ℤ/6, and S the standard split row V → V ⊞ V → V with splitting s. Write
Q_s(V)=Hom(V,S₂)/ker(- ≫ S.g) and ε_s([x])=x ≫ S.g. Composition is diagrammatic. The maps
two, three and five multiply by 2, 3 and 5; middle=three ≫ s.s. The nonzero class [middle] is
killed by precomposition with two, whereas precomposition with five is injective.

The quotient records endpoint Hom maps, not homology of the split row. All maps and scalar
values are defined in this file.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OriginalSplitPointModSixQuotientControls

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open CategoryTheory.ShortComplex.Splitting

abbrev R := ZMod 6
abbrev C := ModuleCat.{0} R
abbrev V : C := ModuleCat.of R R
abbrev S : ShortComplex C :=
  ShortComplex.mk (biprod.inl : V ⟶ V ⊞ V) (biprod.snd : V ⊞ V ⟶ V) (by simp)
abbrev splitting : S.Splitting := Splitting.ofHasBinaryBiproduct V V

/-- The endpoint point is multiplication by three.

\(\operatorname{three}(x)=3x\quad(x\in\mathbb Z/6)\).

Source: derived here. -/
def three : V ⟶ V := ModuleCat.ofHom ((3 : R) • LinearMap.id)

/-- The source coefficient is multiplication by two.

\(\operatorname{two}(x)=2x\quad(x\in\mathbb Z/6)\).

Source: derived here. -/
def two : V ⟶ V := ModuleCat.ofHom ((2 : R) • LinearMap.id)

/-- The source coefficient five has its Mod6 module scalar action.

\(\operatorname{five}(x)=5x\quad(x\in\mathbb Z/6)\).

Source: derived here. -/
def five : V ⟶ V := ModuleCat.ofHom ((5 : R) • LinearMap.id)

/-- The preformed middle point is the supplied section lift of scalar three.

\(\operatorname{middle}=\operatorname{three}\star\sigma\).

Source: derived here. -/
def middle : V ⟶ S.X₂ := three ≫ splitting.s

/-- The Mod6 endpoint point is nonzero.

\(\operatorname{three}\ne0\).

Source: derived here. -/
theorem three_ne_zero : three ≠ 0 := by
  intro h
  have hx := congrArg (fun f : V ⟶ V => f.hom (1 : R)) h
  norm_num [three] at hx

/-- The point quotient reader retains the nonzero endpoint three.

\(\epsilon_{s,V}([\operatorname{middle}])=\operatorname{three}\).

Source: derived here. -/
theorem middle_quotient_reader :
    originalPointQuotientEquiv splitting V
      (QuotientAddGroup.mk middle : (V ⟶ S.X₂) ⧸ (originalPointLastMap splitting V).ker) =
      three := by
  rw [originalPointQuotientEquiv_mk, middle]
  exact originalPoint_section_lift splitting V three

/-- The point quotient class of the preformed middle point is nonzero.

\([\operatorname{middle}]\ne0\).

Source: derived here. -/
theorem middle_quotient_ne_zero :
    (QuotientAddGroup.mk middle : (V ⟶ S.X₂) ⧸ (originalPointLastMap splitting V).ker) ≠ 0 := by
  intro h
  have hx := congrArg (originalPointQuotientEquiv splitting V) h
  rw [middle_quotient_reader, map_zero] at hx
  exact three_ne_zero hx

/-- The source coefficient two kills the endpoint three.

\(\operatorname{two}\star\operatorname{three}=0\).

Source: derived here. -/
theorem two_comp_three : two ≫ three = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (3 : R) • ((2 : R) • x) = 0
  rw [smul_smul]
  norm_num

/-- The source quotient map of coefficient two kills the nonzero middle class.

\(U_{\operatorname{two}}([\operatorname{middle}])=0\).

Source: derived here. -/
theorem two_source_quotient_zero :
    originalPointQuotientPrecompose splitting two
      (QuotientAddGroup.mk middle : (V ⟶ S.X₂) ⧸ (originalPointLastMap splitting V).ker) = 0 := by
  rw [originalPointQuotientPrecompose_mk]
  apply (originalPointQuotientEquiv splitting V).injective
  rw [originalPointQuotientEquiv_mk, map_zero, middle, ← Category.assoc,
    two_comp_three, Limits.zero_comp]

/-- The source coefficient five is its own inverse.

\(\operatorname{five}\star\operatorname{five}=1_V\).

Source: derived here. -/
theorem five_comp_five : five ≫ five = 𝟙 V := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (5 : R) • ((5 : R) • x) = x
  rw [smul_smul]
  norm_num

/-- The source quotient map of five reflects every original quotient class equality.

\(U_{\operatorname{five}}\text{ is injective}\).

Source: derived here. -/
theorem five_source_quotient_injective :
    Function.Injective (originalPointQuotientPrecompose splitting five) := by
  intro x y h
  have hw := congrArg (originalPointQuotientPrecompose splitting five) h
  rw [originalPointQuotientPrecompose_comp, originalPointQuotientPrecompose_comp,
    five_comp_five] at hw
  simpa only [originalPointQuotientPrecompose_id] using hw

end OriginalSplitPointModSixQuotientControls
