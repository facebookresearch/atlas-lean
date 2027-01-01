/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Analysis.CStarAlgebra.Module.RectangularPartial
public import MathlibExt.Analysis.CStarAlgebra.Module.Right
public import Mathlib.Topology.Separation.Hausdorff

/-!
# The actual adjoint of a dense rectangular right-module operator

The adjoint domain is the full set of vectors admitting a coefficient-valued
pairing witness. Density makes that witness unique, and the chosen value
defines the actual complex-linear partial adjoint and right-module action.
The graph is precisely the intersection of its closed pairing equations.
No density of the adjoint domain, closedness of the original operator,
regularity or orthogonal complement is assumed.

No `StarOrderedRing` structure on Bᵐᵒᵖ is assumed: continuity of the pairing
comes from the order-free polarization bound `norm_rightInner_le_four_mul`.
The setting with the compatible C-star-positive order on Bᵐᵒᵖ is a special case.
No unit is required.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open scoped RightActions

namespace CStarModule.DenselyDefinedRightPartialOperator

universe uB uE uF

variable {B : Type uB} {E : Type uE} {F : Type uF}
variable [NonUnitalCStarAlgebra B] [PartialOrder Bᵐᵒᵖ]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]

/-- The literal coefficient pairing equation defining an adjoint witness. -/
def IsAdjointWitness (T : DenselyDefinedRightPartialOperator B E F) (y : F) (z : E) :
    Prop :=
  ∀ x : T.toPartial.domain,
    rightInner (B := B) (T.toPartial x) y = rightInner (B := B) (x : E) z

/-- Every vector admitting an actual adjoint witness belongs to the full adjoint domain. -/
def adjointDomain (T : DenselyDefinedRightPartialOperator B E F) : Submodule ℂ F where
  carrier := {y | ∃ z : E, IsAdjointWitness T y z}
  zero_mem' := by
    refine ⟨0, ?_⟩
    intro x
    rw [rightInner_zero_right, rightInner_zero_right]
  add_mem' := by
    rintro y y' ⟨z, hz⟩ ⟨z', hz'⟩
    refine ⟨z + z', ?_⟩
    intro x
    rw [rightInner_add_right, rightInner_add_right, hz x, hz' x]
  smul_mem' := by
    rintro c y ⟨z, hz⟩
    refine ⟨c • z, ?_⟩
    intro x
    rw [rightInner_smul_right, rightInner_smul_right, hz x]

/-- The domain is exactly the original full witness set. -/
@[simp]
theorem mem_adjointDomain_iff (T : DenselyDefinedRightPartialOperator B E F) (y : F) :
    y ∈ adjointDomain T ↔ ∃ z : E, IsAdjointWitness T y z := Iff.rfl

/-- The full adjoint domain is stable under right multiplication by the coefficient algebra. -/
theorem adjointDomain_right_smul (T : DenselyDefinedRightPartialOperator B E F)
    {y : F} (hy : y ∈ adjointDomain T) (b : B) : y <• b ∈ adjointDomain T := by
  rcases hy with ⟨z, hz⟩
  refine ⟨z <• b, ?_⟩
  intro x
  rw [rightInner_right_smul, rightInner_right_smul, hz x]

/-- **Uniqueness of the coefficient-valued adjoint witness.**

For a densely defined partial operator T between complex normed right C-star modules
E,F over a nonunital B (no compatible C-star-positive order on Bᵐᵒᵖ is needed), any two
vectors z,z'∈E satisfying ⟨Tx,y⟩=⟨x,z⟩=⟨x,z'⟩ for every x∈dom(T) are equal.
-/
theorem adjointWitness_unique (T : DenselyDefinedRightPartialOperator B E F)
    {y : F} {z z' : E} (hz : IsAdjointWitness T y z) (hz' : IsAdjointWitness T y z') :
    z = z' := by
  -- continuity from the order-free polarization bound `norm_rightInner_le_four_mul`
  have hcont : ∀ w : E, Continuous fun x : E => rightInner (B := B) x w := fun w =>
    AddMonoidHomClass.continuous_of_bound
      (AddMonoidHom.mk' (fun x : E => rightInner (B := B) x w)
        (fun a b => rightInner_add_left (B := B) a b w))
      (4 * ‖w‖) (fun x => by
        change ‖rightInner (B := B) x w‖ ≤ 4 * ‖w‖ * ‖x‖
        exact (norm_rightInner_le_four_mul (B := B) x w).trans_eq (by ring))
  apply ext_rightInner (B := B)
  intro x
  have h := Continuous.ext_on T.dense_domain (hcont z) (hcont z')
    (by
      intro u hu
      exact (hz ⟨u, hu⟩).symm.trans (hz' ⟨u, hu⟩))
  exact congrFun h x

/-- **Unique adjoint witness on the full adjoint domain.**

For a densely defined partial operator T between complex normed right C-star modules
E,F over a nonunital B (no compatible C-star-positive order on Bᵐᵒᵖ is needed), every
vector y in the adjoint domain has exactly one z∈E with ⟨Tx,y⟩=⟨x,z⟩ for all x∈dom(T).
-/
theorem existsUnique_adjointWitness (T : DenselyDefinedRightPartialOperator B E F)
    (y : adjointDomain T) : ∃! z : E, IsAdjointWitness T (y : F) z := by
  rcases y.property with ⟨z, hz⟩
  refine ⟨z, hz, ?_⟩
  intro z' hz'
  exact adjointWitness_unique T hz' hz

/-- The actual adjoint value is the unique witness already proved to exist in its domain. -/
def adjointValue (T : DenselyDefinedRightPartialOperator B E F) (y : adjointDomain T) : E :=
  Classical.choose (existsUnique_adjointWitness T y)

/-- The constructed value satisfies the full original pairing equation. -/
theorem adjointValue_spec (T : DenselyDefinedRightPartialOperator B E F)
    (y : adjointDomain T) : IsAdjointWitness T (y : F) (adjointValue T y) :=
  (Classical.choose_spec (existsUnique_adjointWitness T y)).1

@[simp]
theorem adjointValue_zero (T : DenselyDefinedRightPartialOperator B E F) :
    adjointValue T 0 = 0 := by
  apply adjointWitness_unique T (adjointValue_spec T 0)
  intro x
  change rightInner (B := B) (T.toPartial x) (0 : F) =
    rightInner (B := B) (x : E) (0 : E)
  rw [rightInner_zero_right, rightInner_zero_right]

@[simp]
theorem adjointValue_add (T : DenselyDefinedRightPartialOperator B E F)
    (y y' : adjointDomain T) :
    adjointValue T (y + y') = adjointValue T y + adjointValue T y' := by
  apply adjointWitness_unique T (adjointValue_spec T (y + y'))
  intro x
  change rightInner (B := B) (T.toPartial x) ((y : F) + (y' : F)) =
    rightInner (B := B) (x : E) (adjointValue T y + adjointValue T y')
  rw [rightInner_add_right, rightInner_add_right,
    adjointValue_spec T y x, adjointValue_spec T y' x]

@[simp]
theorem adjointValue_smul (T : DenselyDefinedRightPartialOperator B E F)
    (c : ℂ) (y : adjointDomain T) :
    adjointValue T (c • y) = c • adjointValue T y := by
  apply adjointWitness_unique T (adjointValue_spec T (c • y))
  intro x
  change rightInner (B := B) (T.toPartial x) (c • (y : F)) =
    rightInner (B := B) (x : E) (c • adjointValue T y)
  rw [rightInner_smul_right, rightInner_smul_right, adjointValue_spec T y x]

/-- The selected adjoint witness preserves the original right coefficient multiplication. -/
theorem adjointValue_right_smul (T : DenselyDefinedRightPartialOperator B E F)
    (y : adjointDomain T) (b : B) :
    adjointValue T ⟨(y : F) <• b, adjointDomain_right_smul T y.property b⟩ =
      adjointValue T y <• b := by
  apply adjointWitness_unique T (adjointValue_spec T
    ⟨(y : F) <• b, adjointDomain_right_smul T y.property b⟩)
  intro x
  rw [rightInner_right_smul, rightInner_right_smul, adjointValue_spec T y x]

/-- The genuine rectangular complex-linear partial adjoint on its full witness domain. -/
def adjoint (T : DenselyDefinedRightPartialOperator B E F) : F →ₗ.[ℂ] E where
  domain := adjointDomain T
  toFun :=
    { toFun := adjointValue T
      map_add' := adjointValue_add T
      map_smul' := fun c y => by
        simpa only [RingHom.id_apply] using adjointValue_smul T c y }

@[simp]
theorem adjoint_domain (T : DenselyDefinedRightPartialOperator B E F) :
    (adjoint T).domain = adjointDomain T := rfl

@[simp]
theorem adjoint_apply (T : DenselyDefinedRightPartialOperator B E F)
    (y : adjointDomain T) : (adjoint T) y = adjointValue T y := rfl

/-- The partial adjoint satisfies the original coefficient-valued pairing on both domains. -/
theorem adjoint_pairing (T : DenselyDefinedRightPartialOperator B E F)
    (x : T.toPartial.domain) (y : adjointDomain T) :
    rightInner (B := B) (T.toPartial x) (y : F) =
      rightInner (B := B) (x : E) ((adjoint T) y) :=
  adjointValue_spec T y x

/-- The partial adjoint is right-linear on its actual source domain. -/
theorem adjoint_right_smul (T : DenselyDefinedRightPartialOperator B E F)
    (y : adjointDomain T) (b : B) :
    (adjoint T) ⟨(y : F) <• b, adjointDomain_right_smul T y.property b⟩ =
      (adjoint T) y <• b :=
  adjointValue_right_smul T y b

/-- The actual graph consists of all pairs satisfying the original full pairing equations. -/
theorem adjoint_graph_eq (T : DenselyDefinedRightPartialOperator B E F) :
    ((adjoint T).graph : Set (F × E)) =
      {p | IsAdjointWitness T p.1 p.2} := by
  ext p
  constructor
  · intro hp
    rcases (LinearPMap.mem_graph_iff (adjoint T)).1 hp with ⟨y, hy, hz⟩
    have h := adjointValue_spec T y
    change IsAdjointWitness T (y : F) ((adjoint T) y) at h
    rw [hy, hz] at h
    exact h
  · intro hp
    have hy : p.1 ∈ adjointDomain T := ⟨p.2, hp⟩
    apply (LinearPMap.mem_graph_iff (adjoint T)).2
    refine ⟨⟨p.1, hy⟩, rfl, ?_⟩
    exact adjointWitness_unique T (adjointValue_spec T ⟨p.1, hy⟩) hp

/-- **Closed graph of the maximal rectangular adjoint.**

For a densely defined partial operator T between complex normed right C-star modules
E,F over a nonunital B (no compatible C-star-positive order on Bᵐᵒᵖ is needed), the graph
of its adjoint is closed in F×E with the product norm topology.
-/
theorem isClosed_adjoint_graph (T : DenselyDefinedRightPartialOperator B E F) :
    IsClosed ((adjoint T).graph : Set (F × E)) := by
  have hs : {p : F × E | IsAdjointWitness T p.1 p.2} =
      ⋂ x : T.toPartial.domain,
        {p | rightInner (B := B) (T.toPartial x) p.1 = rightInner (B := B) (x : E) p.2} := by
    ext p
    simp only [IsAdjointWitness, Set.mem_ofPred_eq, Set.mem_iInter]
  -- continuity from the order-free polarization bound `norm_rightInner_le_four_mul`
  have hF : ∀ v : F, Continuous fun y : F => rightInner (B := B) v y := fun v =>
    AddMonoidHomClass.continuous_of_bound
      (AddMonoidHom.mk' (fun y : F => rightInner (B := B) v y)
        (fun a b => rightInner_add_right (B := B) v a b))
      (4 * ‖v‖) (fun y => norm_rightInner_le_four_mul (B := B) v y)
  have hE : ∀ v : E, Continuous fun y : E => rightInner (B := B) v y := fun v =>
    AddMonoidHomClass.continuous_of_bound
      (AddMonoidHom.mk' (fun y : E => rightInner (B := B) v y)
        (fun a b => rightInner_add_right (B := B) v a b))
      (4 * ‖v‖) (fun y => norm_rightInner_le_four_mul (B := B) v y)
  rw [adjoint_graph_eq, hs]
  apply isClosed_iInter
  intro x
  exact isClosed_eq
    ((hF (T.toPartial x)).comp continuous_fst)
    ((hE (x : E)).comp continuous_snd)

end CStarModule.DenselyDefinedRightPartialOperator
