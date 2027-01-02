/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFBasisProducts

/-!
# Descending the multiplication on inverse-image lines

When the two input frames change by two scalars, the frame of their product changes
by the product of the scalars. This is exactly the matching condition on the tensor.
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

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Given two pairs of bases for the same two
labels, each pair over a common neighborhood of the test, one function on the test scales both
the tensor of target vectors and the product vector of the first pair to those of the second. -/
theorem prod_agree (s : D.BasisAt f a p P) (t : D.BasisAt f b p P)
    (s' : D.BasisAt f a p Q) (t' : D.BasisAt f b p Q) :
    ∃ r : Γ(Y, ⊤), pair s'.target t'.target = r • pair s.target t.target ∧
      (s'.prod t').target = r • (s.prod t).target := by
  apply FrameMatch.local_agree (frame_pair s.target_frame t.target_frame) (s.prod t).target_frame
  intro y
  obtain ⟨Z, i, hi, hy, R, j, l, h, k⟩ := s.align t s' t' y
  obtain ⟨x, v, hx, hv, he⟩ := prod_scale ((s.pull i rfl).restrict j)
    ((s'.pull i rfl).restrict l) ((t.pull i rfl).restrict j) ((t'.pull i rfl).restrict l) h k
  rw [target_prod_restrict, target_prod_restrict] at he
  rw [target_restrict, target_restrict] at hx hv
  refine ⟨Z, i, hi, hy, x * v, ?_, ?_⟩
  · rw [res_pair, res_pair, target_pull, target_pull, target_pull, target_pull,
      hx, hv, pair_smul_left, pair_smul_right, mul_smul]
  · rw [target_pull, target_pull]
    exact he

private theorem weight_prod (s : D.BasisAt f a p P) (t : D.BasisAt f b p P) :
    (s.prod t).basis.src.weight = s.basis.src.weight * t.basis.src.weight := by
  let r : Γ(P.1.left, ⊤) := s.basis.src.coord
  let v : Γ(P.1.left, ⊤) := t.basis.src.coord
  have he : (s.prod t).basis.src.coord = r * v := by
    apply (s.prod t).frame.bijective_self.1
    have h := congrArg value ((D.chart P.1).multiplication_section s.label t.label)
    rw [value_comp, value_tensor] at h
    change (s.prod t).basis.src.coord • (s.prod t).basis.src.vec =
      (r * v) • D.times s.vec t.vec
    rw [Framed.coord_spec, ← times_smul]
    have hs : r • s.vec = value ((D.chart P.1).sectionMap s.label) := s.basis.src.coord_spec
    have ht : v • t.vec = value ((D.chart P.1).sectionMap t.label) := t.basis.src.coord_spec
    rw [hs, ht]
    exact h.symm
  exact (congrArg P.base.appTop he).trans (map_mul _ _ _)

end BasisAt

variable (D f)

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Match a tensor pair of target vectors with the
target vector of the product basis when both come from the same two bases for `a` and `b` on one
common source neighborhood of the test. -/
def productMatch (a b : Label ((monoidPullback f).obj A) V) :
    FrameMatch (moduleTensor V.left (D.inverseLine f a) (D.inverseLine f b))
      (D.inverseLine f (a * b)) where
  holds p x y := ∃ P, ∃ (s : D.BasisAt f a p P) (t : D.BasisAt f b p P),
    x = pair s.target t.target ∧ y = (s.prod t).target
  cover p y := by
    obtain ⟨Z, i, hi, hy, H⟩ := D.local_two f a b p y
    obtain ⟨P, ⟨s⟩, ⟨t⟩⟩ := H _ rfl
    exact ⟨Z, i, hi, hy, _, _, P, s, t, rfl, rfl⟩
  frames := by
    rintro Y p _ _ ⟨P, s, t, rfl, rfl⟩
    exact ⟨frame_pair s.target_frame t.target_frame, (s.prod t).target_frame⟩
  stable := by
    rintro Y Z p _ _ ⟨P, s, t, rfl, rfl⟩ i
    refine ⟨_, s.pull i rfl, t.pull i rfl, ?_, (s.prod t).target_pull i rfl⟩
    rw [res_pair, BasisAt.target_pull, BasisAt.target_pull]
  agree := by
    rintro Y p _ _ _ _ ⟨P, s, t, rfl, rfl⟩ ⟨Q, s', t', rfl, rfl⟩
    exact s.prod_agree t s' t'

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the isomorphism from the tensor of the
inverse-image lines at `a` and `b` to the line at `a * b`, induced by matching pairs of basis
vectors with their product vectors. -/
def inverseMultiplication (a b : Label ((monoidPullback f).obj A) V) :
    moduleTensor V.left (D.inverseLine f a) (D.inverseLine f b) ≅ D.inverseLine f (a * b) :=
  (D.productMatch f a b).iso ((D.isLine_inverseLine f a).moduleTensor
    (D.isLine_inverseLine f b)) (D.isLine_inverseLine f _)

variable {D f}

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. For two bases on the same source neighborhood,
multiplication of the inverse-image lines sends the tensor pair of target vectors to the target
vector of their product. -/
theorem BasisAt.mult_apply (s : D.BasisAt f a p P) (t : D.BasisAt f b p P) :
    TestSection.map p (D.inverseMultiplication f a b).hom (pair s.target t.target) =
      (s.prod t).target :=
  (D.productMatch f a b).iso_apply _ _ ⟨_, s, t, rfl, rfl⟩

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. On a test with a basis on a specified source
neighborhood, the distinguished section evaluates to the target vector scaled by the weight of
the source frame. -/
theorem BasisAt.eval_section (s : D.BasisAt f a p P) :
    eval p le_rfl (value (D.inverseSection f a)) = s.basis.src.weight • s.target :=
  s.basis.eval_section

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Multiplication of inverse-image lines carries
the tensor of the two distinguished sections to the distinguished section at the product label. -/
theorem inverse_multiplication_section (D : Structure A) (f : T ⟶ X) [HasInverseImage f]
    (a b : Label ((monoidPullback f).obj A) V) :
    tensorSection (D.inverseSection f a) (D.inverseSection f b) ≫
      (D.inverseMultiplication f a b).hom = D.inverseSection f (a * b) := by
  apply value_injective
  rw [value_comp, value_tensor]
  apply TestSection.ext (D.isLine_inverseLine f _)
  intro Y p _ y
  obtain ⟨Z, i, hi, hy, H⟩ := D.local_two f a b p y
  obtain ⟨P, ⟨s⟩, ⟨t⟩⟩ := H _ rfl
  refine ⟨Z, i, hi, hy, ?_⟩
  rw [← map_eval, ← pair_eval, s.eval_section, t.eval_section, (s.prod t).eval_section,
    pair_smul_left, pair_smul_right, TestSection.map_smul, TestSection.map_smul,
    s.mult_apply, BasisAt.weight_prod, mul_smul]

end MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure
