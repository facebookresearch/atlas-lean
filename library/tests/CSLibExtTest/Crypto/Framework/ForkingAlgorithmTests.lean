/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.ForkingAlgorithm

/-!
# Tests for the forking algorithm of an oracle program answered from a tape

* **One query** (`oneQuery`, one position, answers in `Bool`): the run is valid and names position
  `0`; the fork succeeds exactly when the two answers at position `0` differ; the accepting
  probability is `1`.
* **A repeated query is a fork point** (`repeatQuery`): the second query asks the same point as the
  first and still gets the tape's next answer, so forking at position `1` succeeds when
  `t 1 ≠ t' 1`, unlike the lazy-oracle algorithm `fork`, which never succeeds there.
* **No query at the named position** (`noQuery`): the run is never valid, the algorithm always
  fails, and the accepting probability is `0`.
* **More queries than the tape holds** (`tooMany`): the run is never valid.
* **No position** (`q = 0`): the algorithm always fails and the accepting probability is `0`.
-/

@[expose] public section

namespace Cslib.Crypto.FrameworkTests.ForkingAlgorithm

open Cslib.Crypto.Framework OracleComp Cslib.Probability.PMF

/-- Ask the only point `()` and name position `0`, with the answer as side output. -/
def oneQuery (_ : Unit) : OracleComp Unit Bool (Option (Fin 1 × Bool)) :=
  .liftBind () fun b => .pure (some (0, b))

/-- Ask the only point `()` twice and name position `1`, with the second answer as side output. -/
def repeatQuery (_ : Unit) : OracleComp Unit Bool (Option (Fin 2 × Bool)) :=
  .liftBind () fun _ => .liftBind () fun b => .pure (some (1, b))

/-- Ask nothing and name position `0`. -/
def noQuery (_ : Unit) : OracleComp Unit Bool (Option (Fin 1 × Unit)) :=
  .pure (some (0, ()))

/-- Ask the only point `()` twice and name position `0`, with a tape of one answer. -/
def tooMany (_ : Unit) : OracleComp Unit Bool (Option (Fin 1 × Unit)) :=
  .liftBind () fun _ => .liftBind () fun _ => .pure (some (0, ()))

/-- With one query, the run is valid, names position `0` and returns the tape's answer. -/
theorem validRun_oneQuery (t : Fin 1 → Bool) : validRun oneQuery () t = some (0, t 0) := rfl

/-- With one query, the fork succeeds exactly when the two answers at position `0` differ. -/
theorem forkingExperiment_oneQuery (t t' : Fin 1 → Bool) :
    forkingExperiment oneQuery () t t' =
      if t 0 ≠ t' 0 then some (0, t 0, t' 0) else none := by
  have h : forkTape 0 t t' 0 = t' 0 := by simp [forkTape]
  simp only [forkingExperiment, validRun_oneQuery, h, true_and]

/-- With one query, a single run is always valid. -/
theorem acceptingProb_oneQuery : acceptingProb (PMF.pure ()) oneQuery = 1 := by
  simp only [acceptingProb, validRun_oneQuery, Option.isSome_some, PMF.pure_bind]
  rw [show (fun _ : Fin 1 → Bool => true) = Function.const _ true from rfl, PMF.map_const,
    winProb_pure]
  rfl

/-- A repeated query still gets the tape's next answer, so the run names position `1` with the
answer `t 1`. -/
theorem validRun_repeatQuery (t : Fin 2 → Bool) : validRun repeatQuery () t = some (1, t 1) :=
  rfl

/-- Forking at the repeated query succeeds exactly when the two answers at position `1` differ. -/
theorem forkingExperiment_repeatQuery (t t' : Fin 2 → Bool) :
    forkingExperiment repeatQuery () t t' =
      if t 1 ≠ t' 1 then some (1, t 1, t' 1) else none := by
  have h : forkTape 1 t t' 1 = t' 1 := by simp [forkTape]
  simp only [forkingExperiment, validRun_repeatQuery, h, true_and]

/-- A run naming a position at which no query was asked is never valid. -/
theorem validRun_noQuery (t : Fin 1 → Bool) : validRun noQuery () t = none := rfl

/-- So the forking algorithm always fails on `noQuery`. -/
theorem forkingAlgorithm_noQuery : forkingAlgorithm (PMF.pure ()) noQuery = PMF.pure none := by
  have h : ∀ t, forkingExperiment noQuery () t = Function.const _ none := fun t => by
    funext t'
    simp only [forkingExperiment, validRun_noQuery, Function.const_apply]
  simp only [forkingAlgorithm, h, PMF.map_const, PMF.bind_const]

/-- And its accepting probability is `0`. -/
theorem acceptingProb_noQuery : acceptingProb (PMF.pure ()) noQuery = 0 := by
  simp only [acceptingProb, validRun_noQuery, Option.isSome_none, PMF.pure_bind]
  rw [show (fun _ : Fin 1 → Bool => false) = Function.const _ false from rfl, PMF.map_const,
    winProb_pure]
  rfl

/-- A run asking more queries than the tape holds is never valid. -/
theorem validRun_tooMany (t : Fin 1 → Bool) : validRun tooMany () t = none := rfl

/-- With no position (`q = 0`), the forking algorithm always fails. -/
theorem forkingAlgorithm_fin_zero {S X H β : Type*} [Fintype H] [Nonempty H] [DecidableEq H]
    (C : PMF S) (P : S → OracleComp X H (Option (Fin 0 × β))) :
    forkingAlgorithm C P = PMF.pure none := by
  have h : ∀ s t, forkingExperiment P s t = Function.const _ none := fun s t => by
    funext t'
    unfold forkingExperiment
    split
    · rfl
    · rename_i J _ _
      exact J.elim0
  simp only [forkingAlgorithm, h, PMF.map_const, PMF.bind_const]

/-- With no position (`q = 0`), no run is valid, so the accepting probability is `0`. -/
theorem acceptingProb_fin_zero {S X H β : Type*} [Fintype H] [Nonempty H] (C : PMF S)
    (P : S → OracleComp X H (Option (Fin 0 × β))) : acceptingProb C P = 0 := by
  have h : ∀ s, (fun t : Fin 0 → H => (validRun P s t).isSome) = Function.const _ false :=
    fun s => by
      funext t
      cases hv : validRun P s t with
      | none => rfl
      | some v => exact v.1.elim0
  simp only [acceptingProb, h, PMF.map_const, PMF.bind_const, winProb_pure]
  rfl

end Cslib.Crypto.FrameworkTests.ForkingAlgorithm
