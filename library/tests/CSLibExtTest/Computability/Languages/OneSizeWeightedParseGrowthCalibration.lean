/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.OneSizeWeightedParseGrowthCalibration
public meta import CSLibExt.Computability.Languages.OneSizeWeightedParseGrowthCalibration

import Mathlib.Tactic
open ParseGrowth

private def alt (x y z : Bool) := y = !x ∧ z = !x
private def pay (x _ _ : Bool) : ℝ := if x then 1 else 0
private def twig (x : Bool) : Tree alt x := .fork ⟨rfl,rfl⟩ (.leaf (!x)) (.leaf (!x))
private def balanced : Tree alt false := .fork ⟨rfl,rfl⟩ (twig true) (twig true)
private def chain : Tree alt false :=
  .fork ⟨rfl,rfl⟩ (.fork ⟨rfl,rfl⟩ (twig false) (.leaf false)) (.leaf true)

example : ¬invisible alt (fun _ => 0) pay 3 := by
  intro ok; have h:=ok false balanced chain rfl rfl
  norm_num [balanced,chain,twig,score,pay] at h

private theorem counts {i : Bool} (p : Tree alt i) :
    (forks p = 0 → score (fun _ => 0) pay p = 0) ∧
    (forks p = 1 → score (fun _ => 0) pay p = (if i then 1 else 0)) ∧
    (forks p = 2 → score (fun _ => 0) pay p = 1) := by
  induction p with
  | leaf => simp [forks,score]
  | @fork i j k h l r il ir =>
    obtain ⟨hj,hk⟩:=h; subst j; subst k
    simp only [forks,score]; refine ⟨by omega,?_,?_⟩
    · intro e; rw [il.1 (by omega),ir.1 (by omega)]; simp [pay]
    · intro e; rcases (show forks l=0 ∧ forks r=1 ∨ forks l=1 ∧ forks r=0 by omega) with ⟨a,b⟩|⟨a,b⟩
      · rw [il.1 a,ir.2.1 b]; cases i <;> norm_num [pay]
      · rw [il.2.1 a,ir.1 b]; cases i <;> norm_num [pay]

example : invisible alt (fun _ => 0) pay 2 := by
  intro i p q hp hq; exact ((counts p).2.2 hp).trans ((counts q).2.2 hq).symm
