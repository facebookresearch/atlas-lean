/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageModels.ScheduledSampling
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Tests for scheduled sampling on two-token sequences

* The copy task over $10$ symbols with $q_1(a) = 1/10$ and rate $1/4$: the normalized weights give
  $31/40$ to the first token and $1/40$ to each other symbol.
* The copy task over two symbols, with $q_1$ concentrated on the second symbol and rate $1/2$: the
  normalized weights repeat the second symbol with probability $2/3$ and the first with probability
  $1$, no second-token law with positive entries has a smaller loss, and every such law with no
  larger loss equals them at both contexts; since one of the weights is $0$, no such law reaches the
  bound here.
* The copy task over two symbols with the data's first-token law and rate $1$: the first-token law
  times the normalized weights gives $1/4$ to each pair, the product of the marginals.

The first example assumes two distinct symbols $a \ne b$; the others assume no hypothesis. Every
other hypothesis is proved.
-/

namespace Cslib.MachineLearning.ScheduledSampling

open Finset Real

/-! ### The copy task over ten symbols -/

example (a b : Fin 10) (hab : a ≠ b) :
    target (fun x y : Fin 10 => if x = y then 1 / (10 : ℝ) else 0) (fun _ => 1 / (10 : ℝ))
        (1 / 4) a a = 31 / 40 ∧
    target (fun x y : Fin 10 => if x = y then 1 / (10 : ℝ) else 0) (fun _ => 1 / (10 : ℝ))
        (1 / 4) a b = 1 / 40 := by
  have h := copy_task (K := 10) (by norm_num) (1 / 4)
  push_cast at h
  exact ⟨by norm_num [h a a], by norm_num [h a b, hab]⟩

/-! ### A first token that is the second symbol in every draw -/

-- The copy task over two symbols.
private noncomputable def copy2 (x y : Bool) : ℝ := if x = y then 1 / 2 else 0

-- First-token weights that draw the second symbol `true` in every draw.
private noncomputable def alwaysTrue (x : Bool) : ℝ := if x then 1 else 0

example : target copy2 alwaysTrue (1 / 2) true true = 2 / 3 ∧
    target copy2 alwaysTrue (1 / 2) false false = 1 ∧
    (∀ q₂ : Bool → Bool → ℝ, (∀ a b, 0 < q₂ a b) → (∀ a, ∑ b, q₂ a b = 1) →
      loss copy2 alwaysTrue (1 / 2) (target copy2 alwaysTrue (1 / 2)) ≤
        loss copy2 alwaysTrue (1 / 2) q₂) ∧
    (∀ q₂ : Bool → Bool → ℝ, (∀ a b, 0 < q₂ a b) → (∀ a, ∑ b, q₂ a b = 1) →
      loss copy2 alwaysTrue (1 / 2) q₂ ≤
        loss copy2 alwaysTrue (1 / 2) (target copy2 alwaysTrue (1 / 2)) →
      ∀ a, q₂ a = target copy2 alwaysTrue (1 / 2) a) := by
  have hp : ∀ a b, 0 ≤ copy2 a b := fun a b => by
    unfold copy2
    split_ifs <;> norm_num
  have hp1 : ∑ a, ∑ b, copy2 a b = 1 := by
    simp [copy2]
  have hq : ∀ a, 0 ≤ alwaysTrue a := fun a => by
    unfold alwaysTrue
    split_ifs <;> norm_num
  obtain ⟨-, -, h3, h4⟩ := loss_target_le copy2 hp hp1 alwaysTrue hq (ε := 1 / 2) (by norm_num)
    (by norm_num)
  refine ⟨?_, ?_, h3, fun q₂ hq₂ hq₂1 hle a => h4 q₂ hq₂ hq₂1 hle a ?_⟩
  · simp [target, copy2, alwaysTrue]
    norm_num
  · simp [target, copy2, alwaysTrue]
    norm_num
  · cases a <;> simp [copy2, alwaysTrue] <;> norm_num

/-! ### The data's first-token law at rate one -/

example (a b : Bool) : (∑ c, copy2 a c) * target copy2 (fun x => ∑ c, copy2 x c) 1 a b = 1 / 4 := by
  have hp : ∀ a b, 0 ≤ copy2 a b := fun a b => by
    unfold copy2
    split_ifs <;> norm_num
  rw [(target_joint_law copy2 hp).2 a b]
  cases a <;> cases b <;> simp [copy2] <;> norm_num

end Cslib.MachineLearning.ScheduledSampling
