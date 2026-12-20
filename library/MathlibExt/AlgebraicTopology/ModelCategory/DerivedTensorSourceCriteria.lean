/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.AlgebraicTopology.ModelCategory.MonoidalUnitReplacementComparison

/-!
# Tensor criteria for a derived monoidal structure

`TensorCriteria` is a proposition recording cofibrancy of binary tensor products,
weak-map preservation between cofibrant objects in each variable, and existence of
a unit replacement satisfying both tensor-unit conditions. A functorial cofibrant
replacement is separate data for the derived tensor construction.

Braided closed model categories obtain these criteria from the pushout-product laws
and a unit witness. Closed symmetric monoidal model axioms supply an instance directly.
The ordinary tensor unit is not required to be cofibrant.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe u v

open CategoryTheory Limits MonoidalCategory MorphismProperty

namespace HomotopicalAlgebra.DerivedTensorSource

variable (C : Type u) [Category.{v} C] [ModelCategory C] [MonoidalCategory C]

/-- A cofibrant replacement source and trivial fibration to the unit with both weak tensor
conditions at cofibrant objects. Its parent witness stores `q ▷ X`; this structure
separately adds `X ◁ q` without requiring braiding. -/
structure WeakUnitWitness extends MonoidalUnitAxiomWitness C where
  /-- The additional unit condition without a braiding hypothesis: `X ◁ q` is weak for every
cofibrant `X`. -/
  tensorLeft_weak : ∀ X : C, IsCofibrant X → weakEquivalences C (X ◁ q)

/-- Tensor cofibrancy, weak-map preservation at cofibrant endpoints, and unit-witness existence. -/
class TensorCriteria : Prop where
  /-- The tensor of two cofibrant objects is cofibrant. -/
  tensor_cofibrant : ∀ X Y : C, IsCofibrant X → IsCofibrant Y → IsCofibrant (X ⊗ Y)
  /-- Left tensor by a cofibrant object preserves weak maps between cofibrant endpoints. -/
  left_weak : ∀ K : C, IsCofibrant K → ∀ {X Y : C} (f : X ⟶ Y),
    IsCofibrant X → IsCofibrant Y → weakEquivalences C f → weakEquivalences C (K ◁ f)
  /-- Right tensor by a cofibrant fixed factor preserves a weak input map between two cofibrant
endpoints. -/
  right_weak : ∀ {X Y : C} (f : X ⟶ Y) (K : C), IsCofibrant K →
    IsCofibrant X → IsCofibrant Y → weakEquivalences C f → weakEquivalences C (f ▷ K)
  /-- Existence of a unit replacement satisfying both tensor conditions. -/
  unitWitness : Nonempty (WeakUnitWitness C)

namespace TensorCriteria

variable {C} (s : TensorCriteria C)
include s

/-- The tensor of two cofibrant objects is cofibrant under the tensor criteria. -/
theorem isCofibrant_tensorObj (X Y : C) [IsCofibrant X] [IsCofibrant Y] :
    IsCofibrant (X ⊗ Y) := s.tensor_cofibrant X Y inferInstance inferInstance

/-- Given `s : TensorCriteria C`, a weak equivalence `f : X ⟶ Y` between cofibrant `X` and `Y`
and a cofibrant factor `K` give a weak equivalence `f ▷ K`, by `s.right_weak`. -/
theorem whiskerRight_weakEquivalence_of_cofibrant
    {X Y : C} (f : X ⟶ Y) (K : C)
    [IsCofibrant X] [IsCofibrant Y] [IsCofibrant K] [WeakEquivalence f] :
    WeakEquivalence (f ▷ K) :=
  (weakEquivalence_iff _).mpr
    (s.right_weak f K inferInstance inferInstance inferInstance WeakEquivalence.mem)

/-- Given `s : TensorCriteria C`, a weak equivalence `f : X ⟶ Y` between cofibrant `X` and `Y`
and a cofibrant factor `K` give a weak equivalence `K ◁ f`, by `s.left_weak`. -/
theorem whiskerLeft_weakEquivalence_of_cofibrant
    (K : C) {X Y : C} (f : X ⟶ Y)
    [IsCofibrant K] [IsCofibrant X] [IsCofibrant Y] [WeakEquivalence f] :
    WeakEquivalence (K ◁ f) :=
  (weakEquivalence_iff _).mpr
    (s.left_weak K inferInstance f inferInstance inferInstance WeakEquivalence.mem)

end TensorCriteria

namespace WeakUnitWitness

variable {C} (s : TensorCriteria C) (w : WeakUnitWitness C)
  {Q : C} (q : Q ⟶ 𝟙_ C) (hQ : IsCofibrant Q) (hq : trivialFibrations C q)

/-- Given `s : TensorCriteria C`, `w : WeakUnitWitness C`, cofibrant `Q`, and a trivial fibration
`q : Q ⟶ 𝟙_ C`, construct a witness with object `Q` and map `q`. The criteria
`s.right_weak` and `s.left_weak` transfer both unit conditions at cofibrant tensor factors. -/
def withReplacement : WeakUnitWitness C where
  Q := Q
  q := q
  Q_cofibrant := hQ
  q_trivialFibration := hq
  tensor_weak X hX := by
    have ha := s.right_weak (w.toMonoidalUnitAxiomWitness.comparison q hQ) X hX
      hQ w.Q_cofibrant (w.toMonoidalUnitAxiomWitness.comparison_weak q hQ hq.2)
    rw [← w.toMonoidalUnitAxiomWitness.comparison_fac q hQ, comp_whiskerRight]
    exact (weakEquivalences C).comp_mem _ _ ha (w.tensor_weak X hX)
  tensorLeft_weak X hX := by
    have ha := s.left_weak X hX (w.toMonoidalUnitAxiomWitness.comparison q hQ)
      hQ w.Q_cofibrant (w.toMonoidalUnitAxiomWitness.comparison_weak q hQ hq.2)
    rw [← w.toMonoidalUnitAxiomWitness.comparison_fac q hQ, whiskerLeft_comp]
    exact (weakEquivalences C).comp_mem _ _ ha (w.tensorLeft_weak X hX)

/-- The replacement witness has the specified cofibrant object. -/
theorem withReplacement_Q : (withReplacement s w q hQ hq).Q = Q := rfl

/-- The replacement witness has the specified unit map. -/
theorem withReplacement_q : (withReplacement s w q hQ hq).q = q := rfl

end WeakUnitWitness

namespace TensorCriteria

section Braided

variable {C} [BraidedCategory C] [MonoidalClosed C]

/-- Pushout-product laws in a braided closed model category and a one-sided unit witness
supply tensor cofibrancy, both Brown preservation criteria, and a two-sided unit witness.
Braiding supplies the other tensor-unit condition; ordinary-unit cofibrancy is not assumed. -/
theorem ofPushoutProduct (P : MonoidalPushoutProductAxiom C) (w : MonoidalUnitAxiomWitness C) :
    TensorCriteria C where
  tensor_cofibrant X Y hX hY := by
    let _ : IsCofibrant X := hX
    let _ : IsCofibrant Y := hY
    exact P.isCofibrant_tensorObj X Y
  left_weak K hK {X Y} f hX hY hf := P.whiskerLeft_mem_weakEquivalences K hK f hX hY hf
  right_weak {X Y} f K hK hX hY hf := P.whiskerRight_mem_weakEquivalences f K hK hX hY hf
  unitWitness := ⟨{
    toMonoidalUnitAxiomWitness := w
    tensorLeft_weak := w.tensorLeft_weak }⟩

end Braided

section Symmetric

variable {C} [SymmetricCategory C] [MonoidalClosed C]

/-- Closed symmetric monoidal model axioms supply the generic derived tensor criteria.
The existential unit witness is eliminated into this proposition without choosing global data. -/
instance ofClosedSymmetricMonoidalModel
    [IsClosedSymmetricMonoidalModelCategory C] : TensorCriteria C := by
  rcases IsClosedSymmetricMonoidalModelCategory.unit_axiom (C := C) with ⟨w⟩
  exact ofPushoutProduct
    ((inferInstance : IsClosedSymmetricMonoidalModelCategory C).toMonoidalPushoutProductAxiom) w

end Symmetric

end TensorCriteria

end HomotopicalAlgebra.DerivedTensorSource
