/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialIndexedCofinalLimits
public import MathlibExtTest.CategoryTheory.Limits.Shapes.CofinalModTwoCoefficientControl
meta import Mathlib.Tactic.NormNum

/-!
# Actual indexed Mod-two coefficient with different product back-choices

The actual map from the even integer tower to the original zero-bonding
Mod-two tower has componentwise reduction. Identity and successor back-choices
produce distinct original product maps. Their finite homotopy and actual
cokernel transfer agree, and both kill the original nonzero integer class.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Limits.SequentialSubsequence

namespace IndexedCofinalModTwoChoice

local notation "A" => CofinalIntegerCokernel.tower
local notation "B" => CofinalModTwoCoefficientControl.zeroTower
local notation "r" => CofinalIntegerCokernel.evenIndex
local notation "hr" => CofinalIntegerCokernel.even_monotone

private theorem zero_step (n : ℕ) : B.map (homOfLE (Nat.le_succ n)).op = 0 :=
  Functor.ofOpSequence_map_homOfLE_succ (fun _ => 0) n

private theorem doubling_reduction_zero :
    CofinalIntegerCokernel.twice ≫ CofinalModTwoCoefficientControl.reduction = 0 := by
  have h := CofinalModTwoCoefficientControl.reduceTower.naturality
    (homOfLE (Nat.le_succ 0)).op
  change CofinalIntegerCokernel.twice ≫ CofinalModTwoCoefficientControl.reduction =
    CofinalModTwoCoefficientControl.reduction ≫ 0 at h
  simpa only [CategoryTheory.Limits.comp_zero] using h

/-- **Actual indexed reduction from the even integer tower.**

Here $C=\operatorname{ModuleCat}_{\mathbb Z}$, $A_n=\mathbb Z$ has successor multiplication by
two, $B_n=\mathbb Z/2$ has successor zero, and $r(n)=2n$.
For $A_n=\mathbb Z$ with successor multiplication by two, $r(n)=2n$, and
$B_n=\mathbb Z/2$ with successor zero, the actual map $f:r^*A\to B$ has
every component the original reduction. Its successor square uses the original bond four.

Source: derived here.
-/
def indexedReduction : hr.functor.op ⋙ A ⟶ B :=
  NatTrans.ofOpSequence (fun _ => CofinalModTwoCoefficientControl.reduction) fun n => by
    rw [CofinalIntegerCokernel.selected_tower_step, zero_step, CategoryTheory.Limits.comp_zero,
      Category.assoc, doubling_reduction_zero, CategoryTheory.Limits.comp_zero]

/-- **Original degree-one map with identity back-choice.**

Here $C=\operatorname{ModuleCat}_{\mathbb Z}$, $A_n=\mathbb Z$ has successor multiplication by
two, $B_n=\mathbb Z/2$ has successor zero, and $r(n)=2n$.
For the actual $f:r^*A\to B$ above, choose target schedule $s=\mathrm{id}$
and upper schedule $t=\mathrm{id}$. The original degree-one transfer is `choiceZero`.

Source: derived here.
-/
def choiceZero : sequentialProduct A ⟶ sequentialProduct B :=
  indexedCofinalDefectMap r id id hr monotone_id monotone_id
    (fun _ => le_rfl) indexedReduction

/-- **Original degree-one map with successor back-choice.**

Here $C=\operatorname{ModuleCat}_{\mathbb Z}$, $A_n=\mathbb Z$ has successor multiplication by
two, $B_n=\mathbb Z/2$ has successor zero, and $r(n)=2n$.
For the same actual indexed $f$, choose $t(n)=n+1$. Its original transferred
degree-one product map is `choiceOne`.

Source: derived here.
-/
def choiceOne : sequentialProduct A ⟶ sequentialProduct B :=
  indexedCofinalDefectMap r id (fun n => n + 1) hr monotone_id
    (fun _ _ h => Nat.add_le_add_right h 1) (fun n => Nat.le_succ n) indexedReduction

private theorem successor_back_zero :
    cofinalDefectBack id (fun n => n + 1) monotone_id
      (fun _ _ h => Nat.add_le_add_right h 1) (fun n => Nat.le_succ n) B = 0 := by
  apply Pi.hom_ext
  intro n
  rw [cofinalDefectBack_succ_π, zero_step]
  simp only [CategoryTheory.Limits.comp_zero, zero_comp]

/-- **The actual successor-choice product map is zero.**

Here $C=\operatorname{ModuleCat}_{\mathbb Z}$, $A_n=\mathbb Z$ has successor multiplication by
two, $B_n=\mathbb Z/2$ has successor zero, and $r(n)=2n$.
Every original successor of $B$ is zero, so `choiceOne` is the zero morphism
between the actual products of $A$ and $B$.

Source: derived here.
-/
theorem choiceOne_zero : choiceOne = 0 := by
  simp only [choiceOne, indexedCofinalDefectMap, successor_back_zero, CategoryTheory.Limits.comp_zero]

/-- **The identity-choice map has a genuine nonzero product readout.**

Here $C=\operatorname{ModuleCat}_{\mathbb Z}$, $A_n=\mathbb Z$ has successor multiplication by
two, $B_n=\mathbb Z/2$ has successor zero, and $r(n)=2n$.
For the original integer alternating product element $y$, every coordinate of
`choiceZero(y)` is $\overline1\in\mathbb Z/2$, since $Q_r(y)$ has integer coordinates one.

Source: derived here.
-/
theorem choiceZero_coordinate (n : ℕ) :
    (Pi.π (fun n : ℕ => B.obj (op n)) n).hom
      (choiceZero.hom CofinalIntegerCokernel.pulseVector) = (1 : ZMod 2) := by
  rw [choiceZero, indexedCofinalDefectMap, cofinalDefectBack_id, Category.comp_id]
  have h := congrArg
    (fun g : sequentialProduct (hr.functor.op ⋙ A) ⟶ B.obj (op n) =>
      g.hom ((defectRestriction r hr A).hom CofinalIntegerCokernel.pulseVector))
    (sequentialProductMap_π indexedReduction n)
  change (Pi.π (fun n : ℕ => B.obj (op n)) n).hom
      ((sequentialProductMap indexedReduction).hom
        ((defectRestriction r hr A).hom CofinalIntegerCokernel.pulseVector)) =
    CofinalModTwoCoefficientControl.reduction.hom
      ((Pi.π (fun n : ℕ => (hr.functor.op ⋙ A).obj (op n)) n).hom
        ((defectRestriction r hr A).hom CofinalIntegerCokernel.pulseVector)) at h
  rw [CofinalIntegerCokernel.even_defect_coordinate] at h
  exact h.trans (by norm_num [CofinalModTwoCoefficientControl.reduction])

/-- **The original identity-choice product map is nonzero.**

Here $C=\operatorname{ModuleCat}_{\mathbb Z}$, $A_n=\mathbb Z$ has successor multiplication by
two, $B_n=\mathbb Z/2$ has successor zero, and $r(n)=2n$.
The actual coordinate readout of `choiceZero` at $y$ is one, so the original morphism is nonzero.

Source: derived here.
-/
theorem choiceZero_nonzero : choiceZero ≠ 0 := by
  intro h
  have hn := choiceZero_coordinate 0
  rw [h] at hn
  norm_num at hn

/-- **The two original product maps are different.**

Here $C=\operatorname{ModuleCat}_{\mathbb Z}$, $A_n=\mathbb Z$ has successor multiplication by
two, $B_n=\mathbb Z/2$ has successor zero, and $r(n)=2n$.
The actual identity-choice map is nonzero and the successor-choice map is zero.
Thus back-choice independence occurs after quotienting, not as strict product equality.

Source: derived here.
-/
theorem actual_product_choices_differ : choiceZero ≠ choiceOne := by
  intro h
  exact choiceZero_nonzero (h.trans choiceOne_zero)

/-- **The actual two cokernel transfers agree.**

Here $C=\operatorname{ModuleCat}_{\mathbb Z}$, $A_n=\mathbb Z$ has successor multiplication by
two, $B_n=\mathbb Z/2$ has successor zero, and $r(n)=2n$.
For the same indexed $f$, identity and successor upper schedules induce the same
map on the original sequential-difference cokernels.

Source: derived here.
-/
theorem actual_cokernel_choices_agree :
    indexedCofinalLimOneMap r id id hr monotone_id monotone_id
        (fun _ => le_rfl) indexedReduction =
      indexedCofinalLimOneMap r id (fun n => n + 1) hr monotone_id
        (fun _ _ h => Nat.add_le_add_right h 1) (fun n => Nat.le_succ n) indexedReduction :=
  indexedCofinalLimOneMap_choice r id id (fun n => n + 1) hr monotone_id monotone_id
    (fun _ _ h => Nat.add_le_add_right h 1) (fun _ => le_rfl)
    (fun n => Nat.le_succ n) indexedReduction

/-- **The actual identity-choice cokernel map kills the original nonzero class.**

Here $C=\operatorname{ModuleCat}_{\mathbb Z}$, $A_n=\mathbb Z$ has successor multiplication by
two, $B_n=\mathbb Z/2$ has successor zero, and $r(n)=2n$.
Its product image is nonzero, but the target original cokernel projection is zero;
therefore the actual transferred map sends the original integer class $[y]$ to zero.

Source: derived here.
-/
theorem indexed_class_zero :
    (indexedCofinalLimOneMap r id id hr monotone_id monotone_id
      (fun _ => le_rfl) indexedReduction).hom CofinalIntegerCokernel.pulseClass = 0 := by
  have h := congrArg
    (fun g : sequentialProduct A ⟶ sequentialLimOne B => g.hom CofinalIntegerCokernel.pulseVector)
    (indexedCofinalLimOneMap_projection r id id hr monotone_id monotone_id
      (fun _ => le_rfl) indexedReduction)
  change (indexedCofinalLimOneMap r id id hr monotone_id monotone_id
      (fun _ => le_rfl) indexedReduction).hom CofinalIntegerCokernel.pulseClass =
    (sequentialLimOneπ B).hom (choiceZero.hom CofinalIntegerCokernel.pulseVector) at h
  rw [CofinalModTwoCoefficientControl.zeroTower_projection] at h
  exact h

/-- **The indexed comparison retains an actual nonzero original kernel class.**

Here $C=\operatorname{ModuleCat}_{\mathbb Z}$, $A_n=\mathbb Z$ has successor multiplication by
two, $B_n=\mathbb Z/2$ has successor zero, and $r(n)=2n$.
The earlier integer class remains nonzero, and the actual indexed coefficient
transfer sends it to zero.

Source: derived here.
-/
theorem actual_indexed_class_loss :
    CofinalIntegerCokernel.pulseClass ≠ 0 ∧
      (indexedCofinalLimOneMap r id id hr monotone_id monotone_id
        (fun _ => le_rfl) indexedReduction).hom CofinalIntegerCokernel.pulseClass = 0 :=
  ⟨CofinalIntegerCokernel.pulseClass_nonzero, indexed_class_zero⟩

/-- **The source retains a genuine nonflat tensor control.**
The original integer doubling input is injective, while its actual tensor map
with Mod-two coefficients is not injective. This control is independent of product exactness.

Source: derived here.
-/
theorem actual_nonflat_control :
    Function.Injective CofinalIntegerCokernel.twice.hom ∧
      ¬ Function.Injective CofinalModTwoCoefficientControl.tensorTwice :=
  CofinalModTwoCoefficientControl.actual_injective_tensor_failure

end IndexedCofinalModTwoChoice
