/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplittingHomQuotientFunctor
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public meta import Mathlib.Tactic.NormNum

/-!
# A nonzero integer morphism class killed by tensoring

Let S be the standard split row ℤ → ℤ ⊞ ℤ → ℤ with splitting s, and H=- ⊗ ℤ/2. Write
Q_S(ℤ)=Hom(ℤ,S₂)/ker(- ≫ S.g) and ε_s([x])=x ≫ S.g. Composition is diagrammatic. Set
twice=2·1_ℤ and middlePoint=twice ≫ s.s. The class [middlePoint] is nonzero and its
functor image vanishes, while the mapped split row remains short exact.

-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace SplittingHomQuotientTensorControls

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex MonoidalCategory
open CategoryTheory.ShortComplex.Splitting

abbrev C := ModuleCat.{0} ℤ
abbrev Z : C := ModuleCat.of ℤ ℤ
abbrev T : C := ModuleCat.of ℤ (ZMod 2)
abbrev H : C ⥤ C := tensorRight T
abbrev S : ShortComplex C :=
  ShortComplex.mk (biprod.inl : Z ⟶ Z ⊞ Z) (biprod.snd : Z ⊞ Z ⟶ Z) (by simp)
abbrev splitting : S.Splitting := Splitting.ofHasBinaryBiproduct Z Z

/-- The morphism to the third object is multiplication by two on the integers.

\(\operatorname{twice}(x)=2x\quad(x\in\mathbb Z)\).

Source: derived here. -/
def twice : Z ⟶ Z := 𝟙 Z + 𝟙 Z

/-- The morphism to the middle object is its split section lift.

\(\operatorname{middlePoint}=\operatorname{twice}\star\sigma\).

Source: derived here. -/
def middlePoint : Z ⟶ S.X₂ := twice ≫ splitting.s

/-- The Hom quotient reader retains the twice-identity endpoint.

\(\epsilon_{s,\mathbb Z}([\operatorname{middlePoint}])=\operatorname{twice}\).

Source: derived here. -/
theorem quotient_reader :
    homQuotientEquiv splitting Z
      (QuotientAddGroup.mk middlePoint :
        (Z ⟶ S.X₂) ⧸ ((Preadditive.rightComp Z S.g)).ker) = twice := by
  rw [homQuotientEquiv_mk, middlePoint]
  exact comp_section_comp_g splitting Z twice

/-- The morphism to the third object is nonzero on the integer unit.

\(\operatorname{twice}\ne0\).

Source: derived here. -/
theorem twice_ne_zero : twice ≠ 0 := by
  intro h
  have hx := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) h
  norm_num [twice] at hx

/-- The Hom quotient class is nonzero before the functor.

\([\operatorname{middlePoint}]\ne0\).

Source: derived here. -/
theorem quotient_class_ne_zero :
    (QuotientAddGroup.mk middlePoint :
      (Z ⟶ S.X₂) ⧸ ((Preadditive.rightComp Z S.g)).ker) ≠ 0 := by
  intro h
  have hx := congrArg (homQuotientEquiv splitting Z) h
  rw [quotient_reader, map_zero] at hx
  exact twice_ne_zero hx

/-- The tensor-right coefficient kills the morphism to the third object.

\(H(\operatorname{twice})=0\quad(H=-\otimes\mathbb Z/2)\).

Source: derived here. -/
theorem tensor_twice_zero : H.map twice = 0 := by
  rw [twice, H.map_add, H.map_id]
  apply (cancel_mono (λ_ T).hom).mp
  simp only [Preadditive.add_comp, Category.id_comp, Limits.zero_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (λ_ T).hom.hom x + (λ_ T).hom.hom x = 0
  rw [← two_mul, show (2 : ZMod 2) = 0 from by decide, zero_mul]

/-- The mapped Hom quotient reader becomes zero under the functor.

\(\epsilon_{s_H,H(\mathbb Z)}([H(\operatorname{middlePoint})])=0\).

Source: derived here. -/
theorem tensorPoint_reader_zero :
    homQuotientEquiv (splitting.map H) (H.obj Z)
      (QuotientAddGroup.mk (H.map middlePoint) :
        (H.obj Z ⟶ H.obj S.X₂) ⧸ ((Preadditive.rightComp (H.obj Z) (H.map S.g))).ker) = 0 := by
  rw [homQuotient_map_reader, quotient_reader, tensor_twice_zero]

/-- The coefficient kills the Hom quotient class.

\([H(\operatorname{middlePoint})]=0\).

Source: derived here. -/
theorem tensorPoint_class_zero :
    (QuotientAddGroup.mk (H.map middlePoint) :
      (H.obj Z ⟶ H.obj S.X₂) ⧸ ((Preadditive.rightComp (H.obj Z) (H.map S.g))).ker) = 0 := by
  apply (homQuotientEquiv (splitting.map H) (H.obj Z)).injective
  rw [tensorPoint_reader_zero, map_zero]

/-- The same mapped split row retains short exactness.

\(H(S_\bullet)\text{ is short exact}\).

Source: derived here. -/
theorem tensor_split_shortExact : (S.map H).ShortExact := (splitting.map H).shortExact

end SplittingHomQuotientTensorControls
