/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFInverseUnit
public import MathlibExt.AlgebraicGeometry.DFPresentedKernel
import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.GradedSections

/-!
# Deligne–Faltings charts of the inverse image

On simultaneous presentations the symmetry and the associativity equations are
the original chart equations applied to two or three source sections.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

namespace MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure

open EtaleMonoidInverseImage

universe u

variable {X T Y Z : Scheme.{u}} {A : MonoidSheaf X} {D : Structure A}
  {f : T ⟶ X} [HasInverseImage f] {V : T.Etale}
  {a b c : Label ((monoidPullback f).obj A) V} {p : Y ⟶ V.left} {q : Z ⟶ V.left}
  {P Q : Neighborhood ((p ≫ V.hom) ≫ f)}

open TestSection CoherentCurveLinearSeries GeometricHiggsFamilies
open AlgebraicLineBundleFamilies LineBundleTaskContracts NativeTensorComparisons

namespace BasisAt

private theorem swap (s : D.BasisAt f a p P) (t : D.BasisAt f b p P) :
    TestSection.map p (eqToHom (congrArg (D.inverseLine f (V := V)) (mul_comm b a)))
      (t.prod s).target = (s.prod t).target := by
  apply target_cast _ _ (mul_comm b a) (mul_comm t.label s.label)
  have h := congrArg (fun φ => Hom.app φ ⊤ (localTensor _ _ ⊤ s.vec t.vec))
    ((D.chart P.1).symmetry s.label t.label)
  simp only [Hom.comp_app, ConcreteCategory.comp_apply, FractionDescent.swap_elem] at h
  exact h.symm

private theorem assoc (s : D.BasisAt f a p P) (t : D.BasisAt f b p P) (u : D.BasisAt f c p P) :
    TestSection.map p (eqToHom (congrArg (D.inverseLine f (V := V)) (mul_assoc a b c).symm))
      (s.prod (t.prod u)).target = ((s.prod t).prod u).target := by
  apply target_cast _ _ (mul_assoc a b c).symm (mul_assoc s.label t.label u.label).symm
  have he := (D.chart P.1).associativity s.label t.label u.label
  rw [← tripleLeft_comp_tensorAssociator_hom, Category.assoc (tripleLeft _ _ _ _)] at he
  have h := congrArg (fun φ => Hom.app φ ⊤
    (localTensor _ _ ⊤ (localTensor _ _ ⊤ s.vec t.vec) u.vec))
    ((cancel_epi (tripleLeft _ _ _ _)).mp he)
  simp only [Hom.comp_app, ConcreteCategory.comp_apply, localTensor_assoc, localTensor_map,
    Hom.id_app, ConcreteCategory.id_apply] at h
  exact h.symm

end BasisAt

variable (D f)

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Multiplication of two inverse-image lines
agrees with swapping the tensor factors and multiplying in reverse order, after transporting
along commutativity of the labels. -/
theorem inverse_symmetry (a b : Label ((monoidPullback f).obj A) V) :
    (D.inverseMultiplication f a b).hom =
      (tensorSwap V.left (D.inverseLine f a) (D.inverseLine f b)).hom ≫
      (D.inverseMultiplication f b a).hom ≫
        eqToHom (congrArg (D.inverseLine f (V := V)) (mul_comm b a)) := by
  refine (D.productMatch f a b).hom_ext ?_ (D.isLine_inverseLine f _)
  rintro Y p _ _ ⟨P, s, t, rfl, rfl⟩
  rw [s.mult_apply, TestSection.map_comp, TestSection.map_comp,
    pair_swap (D.isLine_inverseLine f a) (D.isLine_inverseLine f b), t.mult_apply, s.swap]

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. The two ways of multiplying three
inverse-image lines agree under the canonical tensor comparisons and transport along
associativity of the labels. -/
theorem inverse_assoc (a b c : Label ((monoidPullback f).obj A) V) :
    let L := D.inverseLine f a
    let M := D.inverseLine f b
    let N := D.inverseLine f c
    tripleLeft V.left L M N ≫
      tensorMap (D.inverseMultiplication f a b).hom (𝟙 N) ≫
      (D.inverseMultiplication f (a * b) c).hom =
    tripleRight V.left L M N ≫
      tensorMap (𝟙 L) (D.inverseMultiplication f b c).hom ≫
      (D.inverseMultiplication f a (b * c)).hom ≫
        eqToHom (congrArg (D.inverseLine f (V := V)) (mul_assoc a b c).symm) := by
  dsimp only
  rw [← tripleLeft_comp_tensorAssociator_hom, Category.assoc (tripleLeft _ _ _ _)]
  apply (cancel_epi (tripleLeft _ _ _ _)).mpr
  apply FrameEquations.hom_ext (D.isLine_inverseLine f _)
  intro Y p y
  obtain ⟨Z, i, hi, hy, P, ⟨s⟩, ⟨t⟩, ⟨u⟩⟩ := D.local_three f a b c p y
  refine ⟨Z, i, hi, hy, _, frame_pair (frame_pair s.target_frame t.target_frame)
    u.target_frame, ?_⟩
  simp only [TestSection.map_comp, pair_assoc (D.isLine_inverseLine f a)
    (D.isLine_inverseLine f b) (D.isLine_inverseLine f c),
    map_pair, TestSection.map_id, BasisAt.mult_apply, BasisAt.assoc]

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the chart on any target étale object, with the
native tensor diagrams and kernel law. -/
def inverseChart (V : T.Etale) :
    DeligneFaltingsCategories.DeligneFaltingsChart V.left
      (Label ((monoidPullback f).obj A) V) where
  module := D.inverseLine f
  line := D.isLine_inverseLine f
  sectionMap := D.inverseSection f
  unit := D.inverseUnit f V
  multiplication := D.inverseMultiplication f
  unit_section := D.inverse_unit_section f V
  multiplication_section := D.inverse_multiplication_section f
  left_unit := D.inverse_left_unit f
  right_unit := D.inverse_right_unit f
  symmetry := D.inverse_symmetry f
  associativity := D.inverse_assoc f
  trivial_kernel := D.inverse_trivial_kernel f

end MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure
