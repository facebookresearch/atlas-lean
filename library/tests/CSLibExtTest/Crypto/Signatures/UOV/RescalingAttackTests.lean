/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Signatures.UOV.RescalingAttack
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-! # Tests for rescaling attacks on preimage games for homogeneous maps

Over the field `ZMod 5`, the toy scheme with one key pair, verification by the product map
`(x, z) ↦ x * z` from `ZMod 5 × ZMod 5` to `ZMod 5`, and signing of a target `t` by `(t, 1)`
satisfies the hypotheses of `rescaling_attack`. Against the challenge target `3`, the rescaling
adversary for `a = 2` wins with probability `1`, while the adversary that requests the challenge
target itself never wins. Against the challenge target `0`, the rescaling adversary for `a = 2`
requests the challenge target itself and never wins, and for `a = 1` or `a = -1` it requests the
challenge target itself whatever the challenge. UOV public maps over `ZMod 5`, with one vinegar
and one oil variable, are homogeneous of degree `2`.
-/

namespace Cslib.Crypto.Preimage

open Framework

private instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The toy scheme over `ZMod 5`: one key pair, verification by `(x, z) ↦ x * z`, and signing of a
target `t` by `(t, 1)`. -/
private noncomputable def toy : SigScheme (ZMod 5) Unit Unit (ZMod 5 × ZMod 5) where
  gen := PMF.pure ((), ())
  sign _ t := PMF.pure (t, 1)
  verify _ y x := decide (x.1 * x.2 = y)

private theorem toy_verify (pk : Unit) (y : ZMod 5) (x : ZMod 5 × ZMod 5) :
    toy.verify pk y x = true ↔ x.1 * x.2 = y := by
  simp [toy]

private theorem toy_correct : toy.Correct := by
  intro kp _ t x hx
  simp only [toy, PMF.mem_support_pure_iff] at hx
  subst hx
  simp [toy]

private theorem toy_homogeneous : ∀ kp ∈ toy.gen.support, ∀ (c : ZMod 5) (x : ZMod 5 × ZMod 5),
    (c • x).1 * (c • x).2 = c ^ 2 • (x.1 * x.2) := by
  intro _ _ c x
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem four_le_card : 4 ≤ Fintype.card (ZMod 5) := by
  simp [ZMod.card]

-- The main theorem for the toy scheme.
private theorem toy_rescaling_attack :
    (∃ a : (ZMod 5)ˣ, (a : ZMod 5) ≠ 1 ∧ (a : ZMod 5) ≠ -1) ∧
      (∀ a : (ZMod 5)ˣ, (a : ZMod 5) ≠ 1 → (a : ZMod 5) ≠ -1 → ∀ (R : Type) (coins : PMF R)
        (targets : PMF (ZMod 5)), (∀ y ∈ targets.support, y ≠ 0) →
          winProb (chosenTargetGame toy targets coins
            (rescalingAdversary (PK := Unit) (R := R) a)) = 1) ∧
      ∀ (v o : ℕ), ∀ kp ∈ (Signatures.UOV.keyGen (F := ZMod 5) (v := v) (o := o)).support,
        ∀ (c : ZMod 5) (x : Fin v ⊕ Fin o → ZMod 5), kp.1 (c • x) = c ^ 2 • kp.1 x :=
  rescaling_attack four_le_card toy _ toy_verify toy_correct toy_homogeneous

/-- The unit `2` of `ZMod 5`. -/
private def two : (ZMod 5)ˣ := Units.mk0 2 (by decide)

-- Against the challenge target `3`, the rescaling adversary for `a = 2` wins with probability `1`.
example : winProb (chosenTargetGame toy (PMF.pure 3) (PMF.pure ())
    (rescalingAdversary (PK := Unit) (R := Unit) two)) = 1 :=
  toy_rescaling_attack.2.1 two (by decide) (by decide) Unit (PMF.pure ()) (PMF.pure 3)
    (by simp; decide)

-- The adversary that requests the challenge target itself and outputs the answer never wins.
example : winProb (chosenTargetGame toy (PMF.pure 3) (PMF.pure ())
    (fun _ y _ => ⟨OracleComp.query y fun x => OracleComp.done x,
      FreeM.isQueryBounded_liftBind fun _ => FreeM.isQueryBounded_pure 0 _⟩)) = 0 := by
  rw [chosenTargetGame_eq]
  simp only [toy, PMF.pure_bind, OracleComp.evalLog_liftBind, OracleComp.evalLog_pure,
    PMF.pure_map]
  simp

-- Against the challenge target `0`, the rescaling adversary for `a = 2` requests `0` itself, so
-- it never wins: the attack needs a nonzero challenge.
example : winProb (chosenTargetGame toy (PMF.pure 0) (PMF.pure ())
    (rescalingAdversary (PK := Unit) (R := Unit) two)) = 0 := by
  rw [chosenTargetGame_eq]
  simp only [toy, PMF.pure_bind, rescalingAdversary_apply, OracleComp.evalLog_liftBind,
    OracleComp.evalLog_pure, PMF.pure_map, smul_zero]
  simp

-- For `a = 1`, the rescaling adversary requests the challenge target itself.
example (y : ZMod 5) :
    (rescalingAdversary (E := ZMod 5 × ZMod 5) (PK := Unit) (R := Unit) (1 : (ZMod 5)ˣ) () y
      ()).1 = OracleComp.query y fun x => OracleComp.done x := by
  simp [rescalingAdversary_apply]

-- For `a = -1`, it also requests the challenge target itself, and outputs `-x'`.
example (y : ZMod 5) :
    (rescalingAdversary (E := ZMod 5 × ZMod 5) (PK := Unit) (R := Unit) (-1 : (ZMod 5)ˣ) () y
      ()).1 = OracleComp.query y fun x => OracleComp.done (-x) := by
  simp [rescalingAdversary_apply]

-- UOV public maps over `ZMod 5`, with one vinegar and one oil variable, are homogeneous of
-- degree `2`.
example : ∀ kp ∈ (Signatures.UOV.keyGen (F := ZMod 5) (v := 1) (o := 1)).support,
    ∀ (c : ZMod 5) (x : Fin 1 ⊕ Fin 1 → ZMod 5), kp.1 (c • x) = c ^ 2 • kp.1 x :=
  toy_rescaling_attack.2.2 1 1

end Cslib.Crypto.Preimage
