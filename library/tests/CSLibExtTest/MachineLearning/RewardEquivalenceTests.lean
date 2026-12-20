/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.RewardEquivalence
public import Mathlib.Order.Setoid.Partition
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equivalent reward functions tests

Checks of `rewardSetoid` and its characterizations: shifting a reward by a function of the
prompt gives an equivalent reward, as for `x ^ 2 + y` and `y` on `ℝ × ℝ`; the setoid gives
reflexivity, symmetry and transitivity through Mathlib's `Setoid` API; `x * y` and `0` on
`ℝ × ℝ` are not equivalent, so the relation is not trivial and has at least two classes; with
no responses, all rewards are equivalent; the equivalence classes partition the rewards
(Mathlib's `Setoid.isPartition_classes`); and equivalent rewards are those with the same image in
the quotient vector space by the rewards that depend on the prompt alone.
-/

namespace Cslib.MachineLearning

-- Shifting a reward by a function of the prompt gives an equivalent reward.
example {X Y : Type*} (r : X × Y → ℝ) (f : X → ℝ) :
    rewardSetoid X Y (fun p ↦ r p + f p.1) r :=
  rewardSetoid_iff_exists_eq_add.2 ⟨f, fun _ _ ↦ rfl⟩

-- A concrete pair: `x ^ 2 + y` and `y` on `ℝ × ℝ` differ by `x ^ 2`.
example : rewardSetoid ℝ ℝ (fun p ↦ p.1 ^ 2 + p.2) (fun p ↦ p.2) :=
  rewardSetoid_apply.2 ⟨fun x ↦ x ^ 2, fun x y ↦ by ring⟩

-- Reflexivity, symmetry and transitivity, through Mathlib's `Setoid` API.
example {X Y : Type*} (r r' r'' : X × Y → ℝ) (h : rewardSetoid X Y r r')
    (h' : rewardSetoid X Y r' r'') :
    rewardSetoid X Y r r ∧ rewardSetoid X Y r' r ∧ rewardSetoid X Y r r'' :=
  ⟨Setoid.refl' _ r, Setoid.symm' _ h, Setoid.trans' _ h h'⟩

-- `x * y` and `0` on `ℝ × ℝ` are not equivalent: at `x = 1` their difference is `y`, which
-- depends on the response.
private theorem not_rewardSetoid_mul_zero : ¬ rewardSetoid ℝ ℝ (fun p ↦ p.1 * p.2) 0 := by
  rw [rewardSetoid_iff_forall_sub_eq]
  intro h
  have h₁ := h 1 0 1
  norm_num at h₁

-- So the relation is not trivial: these two rewards lie in different equivalence classes.
example : Quotient.mk (rewardSetoid ℝ ℝ) (fun p ↦ p.1 * p.2) ≠ Quotient.mk _ 0 := by
  rw [Ne, Quotient.eq]
  exact not_rewardSetoid_mul_zero

-- With no responses, all rewards are equivalent.
example {X : Type*} (r r' : X × Empty → ℝ) : rewardSetoid X Empty r r' :=
  rewardSetoid_apply.2 ⟨0, fun _ y ↦ y.elim⟩

-- The equivalence classes partition the rewards: none is empty, and every reward lies in exactly
-- one of them.
example {X Y : Type*} : Setoid.IsPartition (rewardSetoid X Y).classes :=
  Setoid.isPartition_classes _

-- Equivalent rewards are those with the same image in the quotient vector space by the rewards
-- that depend on the prompt alone.
example {X Y : Type*} (r r' : X × Y → ℝ) :
    rewardSetoid X Y r r' ↔
      (Submodule.Quotient.mk r :
          (X × Y → ℝ) ⧸ LinearMap.range (LinearMap.funLeft ℝ ℝ (Prod.fst : X × Y → X))) =
        Submodule.Quotient.mk r' := by
  rw [rewardSetoid_eq_quotientRel, Submodule.quotientRel_def, Submodule.Quotient.eq]

end Cslib.MachineLearning
