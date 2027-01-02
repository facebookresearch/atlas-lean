/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.Refinements

/-!
# Multiplication of labelled chart sections

The local sections of a Deligne–Faltings chart over a commutative monoid, paired with their
labels on a fixed open, form a commutative semigroup. Transport along equality of labels does not
change a labelled section.
-/

@[expose] public noncomputable section
open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries AlgebraicLineBundleFamilies
open LineBundleTaskContracts NativeTensorComparisons DeligneFaltingsCategories Scheme.Modules
open scoped TensorProduct
open MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies (localTensor)
universe u
namespace FractionDescent
variable {X : Scheme.{u}} {P : CommMonCat.{u}} {U : X.Opens}

/-- The native symmetry exchanges the two factors of a pure tensor section. -/
lemma swap_elem {L M : X.Modules} (s : Γ(L, U)) (t : Γ(M, U)) :
    (tensorSwap X L M).hom.app U (localTensor _ _ _ s t) = localTensor _ _ _ t s :=
  unit_naturality_apply X (β_ L.val M.val).hom _ (s ⊗ₜ[Γ(X, U)] t)

/-- Interchanging two section factors transports their product along commutativity of labels. -/
lemma mulElem_comm (D : DeligneFaltingsChart X P) {a b : P} (x : Γ(D.module a, U))
    (y : Γ(D.module b, U)) : mulElem D x y = transport D (mul_comm b a) (mulElem D y x) := by
  have h := congrArg (fun m : moduleTensor X (D.module a) (D.module b) ⟶ D.module (a * b) ↦
    m.app U (localTensor _ _ _ x y)) (D.symmetry a b)
  change mulElem D x y = transport D (mul_comm b a) ((D.multiplication b a).hom.app U
    ((tensorSwap X _ _).hom.app U (localTensor _ _ _ x y))) at h
  rwa [swap_elem] at h

/-- A section together with its chart weight. -/
structure Labelled (D : DeligneFaltingsChart X P) (U : X.Opens) where
  /-- Chart label. -/
  label : P
  /-- The local section in that label’s line. -/
  sectionValue : Γ(D.module label, U)

variable {D : DeligneFaltingsChart X P}

/-- Attach the weight to a homogeneous section. -/
def tag {p : P} (x : Γ(D.module p, U)) : Labelled D U := ⟨p, x⟩

/-- Attaching the same label to two sections reflects equality. -/
lemma tag_injective {p : P} : Function.Injective (tag (D := D) (U := U) (p := p)) := by
  intro x y h
  cases h; rfl

/-- Transport of a homogeneous section does not change its tagged value. -/
@[simp] lemma tag_transport {a b : P} (h : a = b) (s : Γ(D.module a, U)) :
    tag (transport D h s) = tag s := by cases h; rfl

instance labelledCommSemigroup : CommSemigroup (Labelled D U) where
  mul x y := tag (mulElem D x.sectionValue y.sectionValue)
  mul_assoc x y z := by
    change tag (mulElem D (mulElem D _ _) _) = tag (mulElem D _ (mulElem D _ _))
    rw [mulElem_assoc, tag_transport]
  mul_comm x y := by
    change tag (mulElem D _ _) = tag (mulElem D _ _)
    rw [mulElem_comm, tag_transport]

/-- The labelled product is computed by the chart multiplication map. -/
@[simp] lemma tag_mul {a b : P} (x : Γ(D.module a, U)) (y : Γ(D.module b, U)) :
    tag (mulElem D x y) = tag x * tag y := rfl

/-- Transporting a section product to a specified label leaves its labelled product unchanged. -/
@[simp] lemma tag_push {a b c : P} (h : a * b = c) (x : Γ(D.module a, U)) (y : Γ(D.module b, U)) :
    tag (push h x y) = tag x * tag y := by cases h; rfl

end FractionDescent
end
