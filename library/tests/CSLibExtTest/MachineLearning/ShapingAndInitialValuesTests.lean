/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.ShapingAndInitialValues
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for shaping and initial values

* A chain of three states `0, 1, 2`, with `2` terminal, two actions, the potential `(1, 2, 0)`,
  the discount `1`, the step `1/2` and Q-learning (the value of a row is its maximum). After the
  transitions `(0, 0, 0, 1)`, `(1, 1, 1, 2)` and `(0, 0, 0, 1)`, the learner with shaped rewards
  from `0` has `3/4` at `(0, 0)`, and the learner with the original rewards from the potential has
  `7/4 = 3/4 + 1`.
* An ε-greedy rule with explicit random numbers on the same chain, with restarts at `0`: the two
  learners visit the same states and choose the same actions at every time.
* A terminal state of potential `1`: after one transition into it, the learner with shaped rewards
  has `1` at the visited pair, against `0` for the learner started at the potential; the
  equivalence fails.

Every hypothesis of the statements is proved.
-/

open Cslib.MachineLearning.ShapingAndInitialValues

namespace CSLibExtTest.MachineLearning.ShapingAndInitialValues

/-- The terminal state of the chain. -/
def chainTerm (s : Fin 3) : Prop := s = 2

instance : DecidablePred chainTerm := fun s => inferInstanceAs (Decidable (s = 2))

/-- The potential of the chain, zero at the terminal state. -/
noncomputable def chainPot : Fin 3 → ℝ := ![1, 2, 0]

/-- The value of a row in Q-learning: its maximum. -/
noncomputable def rowMax : ℕ → (Fin 2 → ℝ) → ℝ := fun _ q => max (q 0) (q 1)

/-- The maximum of a row commutes with constants. -/
theorem rowMax_add (t : ℕ) (q : Fin 2 → ℝ) (c : ℝ) :
    rowMax t (fun a => q a + c) = rowMax t q + c :=
  max_add_add_right _ _ _

/-- The potential vanishes at the terminal state. -/
theorem chainPot_term (s : Fin 3) (hs : chainTerm s) : chainPot s = 0 := by
  rw [show s = 2 from hs]
  rfl

/-- The three transitions of the chain. -/
def chainSteps : ℕ → Transition (Fin 3) (Fin 2)
  | 1 => ⟨1, 1, 1, 2⟩
  | _ => ⟨0, 0, 0, 1⟩

/-- **Both learners on the chain.** The learner with shaped rewards from `0` has `3/4` at
`(0, 0)` after three transitions, and the learner with the original rewards started at the
potential has `7/4`. -/
theorem chain_values :
    learn 1 chainTerm rowMax (fun _ _ _ => 1 / 2) (fun k => shape 1 chainPot (chainSteps k))
        (fun _ _ => 0) 3 0 0 = 3 / 4 ∧
      learn 1 chainTerm rowMax (fun _ _ _ => 1 / 2) chainSteps
        (fun s _ => 0 + chainPot s) 3 0 0 = 7 / 4 := by
  refine ⟨?_, ?_⟩ <;>
  · simp [learn, update, shape, chainSteps, chainPot, rowMax, chainTerm]
    norm_num

/-- **The chain values from the equivalence.** The table of the learner started at the potential
is the table of the learner with shaped rewards plus the potential. -/
theorem chain_values_shift :
    learn 1 chainTerm rowMax (fun _ _ _ => 1 / 2) (fun k => shape 1 chainPot (chainSteps k))
        (fun _ _ => 0) 3 0 0 + chainPot 0 =
      learn 1 chainTerm rowMax (fun _ _ _ => 1 / 2) chainSteps (fun s _ => 0 + chainPot s) 3 0 0 :=
  learn_shape 1 chainTerm rowMax_add _ chainSteps (fun _ _ => 0) chainPot_term 3 0 0

/-- The random numbers of the ε-greedy rule: below `1/10` only at time `1`. -/
noncomputable def coins (t : ℕ) : ℝ := if t = 1 then 0 else 1

/-- **An ε-greedy rule.** With probability `1/10`, read off the random number, take action `1`;
otherwise take a greedy action, the first one in case of a tie. -/
noncomputable def epsGreedy (t : ℕ) (q : Fin 2 → ℝ) : Fin 2 :=
  if coins t < 1 / 10 then 1 else if q 0 < q 1 then 1 else 0

/-- The ε-greedy rule depends only on the differences of the row. -/
theorem epsGreedy_add (t : ℕ) (q : Fin 2 → ℝ) (c : ℝ) :
    epsGreedy t (fun a => q a + c) = epsGreedy t q := by
  simp only [epsGreedy, add_lt_add_iff_right]

/-- The chain: action `1` moves right and pays `1` on reaching the terminal state; action `0`
stays. -/
noncomputable def chainEnv (_ : ℕ) (s : Fin 3) (a : Fin 2) : ℝ × Fin 3 :=
  if a = 1 then (if s = 1 then 1 else 0, if s = 0 then 1 else 2) else (0, s)

/-- Restart at `0` after the terminal state. -/
def restart (_ : ℕ) (s : Fin 3) : Fin 3 := if s = 2 then 0 else s

/-- **The two learners take the same path.** With the ε-greedy rule and the same random numbers,
the learner with shaped rewards from `0` and the learner with the original rewards started at the
potential are in the same state and choose the same action at every time. -/
theorem same_path (t : ℕ) :
    (run 1 chainTerm rowMax (fun _ _ _ => 1 / 2) epsGreedy (shapeEnv 1 chainPot chainEnv) restart 0
        (fun _ _ => 0) t).1 =
      (run 1 chainTerm rowMax (fun _ _ _ => 1 / 2) epsGreedy chainEnv restart 0
        (fun s _ => 0 + chainPot s) t).1 ∧
    epsGreedy t ((run 1 chainTerm rowMax (fun _ _ _ => 1 / 2) epsGreedy
        (shapeEnv 1 chainPot chainEnv) restart 0 (fun _ _ => 0) t).2
        (run 1 chainTerm rowMax (fun _ _ _ => 1 / 2) epsGreedy (shapeEnv 1 chainPot chainEnv)
          restart 0 (fun _ _ => 0) t).1) =
      epsGreedy t ((run 1 chainTerm rowMax (fun _ _ _ => 1 / 2) epsGreedy chainEnv restart 0
          (fun s _ => 0 + chainPot s) t).2
        (run 1 chainTerm rowMax (fun _ _ _ => 1 / 2) epsGreedy chainEnv restart 0
          (fun s _ => 0 + chainPot s) t).1) :=
  have h := run_shape 1 chainTerm rowMax_add (fun _ _ _ => 1 / 2) epsGreedy_add chainEnv restart 0
    (fun _ _ => 0) chainPot_term t
  ⟨h.1, h.2.1⟩

/-- **The second state of the run.** The first action is greedy, the first one in a tie, and
stays at `0`; at time `1` the random number makes both learners move right, to state `1`. -/
theorem same_path_two :
    (run 1 chainTerm rowMax (fun _ _ _ => 1 / 2) epsGreedy (shapeEnv 1 chainPot chainEnv) restart 0
        (fun _ _ => 0) 2).1 = 1 ∧
      (run 1 chainTerm rowMax (fun _ _ _ => 1 / 2) epsGreedy chainEnv restart 0
        (fun s _ => 0 + chainPot s) 2).1 = 1 := by
  refine ⟨?_, ?_⟩ <;>
  · simp [run, epsGreedy, coins, chainEnv, restart, shapeEnv]
    norm_num

/-- A terminal state `1` reached from `0`. -/
def twoTerm (s : Fin 2) : Prop := s = 1

instance : DecidablePred twoTerm := fun s => inferInstanceAs (Decidable (s = 1))

/-- **A terminal state of nonzero potential breaks the equivalence.** With the potential `0` at
the start and `1` at the terminal state, the discount `1`, the step `1` and one transition into
the terminal state with reward `0`, the learner with shaped rewards from `0` has `1` at the
visited pair, while the learner with the original rewards started at the potential has `0`, not
`1 + 0`. -/
theorem terminal_breaks :
    update 1 twoTerm (fun q => q ()) 1 (shape 1 ![0, 1] ⟨0, (), 0, 1⟩) (fun _ _ => 0) 0 () = 1 ∧
      update 1 twoTerm (fun q => q ()) 1 ⟨0, (), 0, 1⟩ (fun s _ => 0 + (![0, 1] : Fin 2 → ℝ) s)
        0 () = 0 ∧
      update 1 twoTerm (fun q => q ()) 1 (shape 1 ![0, 1] ⟨0, (), 0, 1⟩) (fun _ _ => 0) 0 () +
          (![0, 1] : Fin 2 → ℝ) 0 =
        update 1 twoTerm (fun q => q ()) 1 ⟨0, (), 0, 1⟩
          (fun s _ => 0 + (![0, 1] : Fin 2 → ℝ) s) 0 () + 1 * 1 * 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [update, shape, twoTerm]
  · simp [update, twoTerm]
  · have h := update_shape_terminal 1 twoTerm (fun q => q ()) 1 ⟨0, (), 0, 1⟩
      (show twoTerm 1 from rfl) (fun _ _ => 0) ![0, 1]
    simpa using h

end CSLibExtTest.MachineLearning.ShapingAndInitialValues
