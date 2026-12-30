/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Protocols.OracleKeyAgreement
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum

/-!
# Tests for key agreement with a shared oracle

1. Strategies on an arbitrary oracle: the order of the messages, a shared query on which both
   parties agree, the separate records, the budget cutting queries, answers and words, and an
   eavesdropper that queries the same oracle.
2. A machine that writes nothing: the outputs always agree, for every oracle and every random
   oracle.
3. A machine that outputs the first bit of its own tape: the tapes are independent, so the parties
   agree with probability exactly one half. An eavesdropper that repeats Bob's message guesses his
   output with probability one, and one that ignores the messages with probability one half.
-/

open MeasureTheory ProbabilityTheory Turing Cslib.Turing Cslib.Turing.RandomTapeTM
open Cslib.Crypto.Framework Cslib.Crypto.OracleKeyAgreement
open scoped ENNReal NNReal

namespace CSLibExtTest.Crypto.OracleKeyAgreement

/-! ### 1. Strategies -/

variable (H : List Bool → List Bool)

-- Alice sends the first and the third message, and Bob the second, whose content is the number of
-- messages he has seen.
private def constant (w : List Bool) : Strategy := fun _ _ => (1, false :: w)
private def count : Strategy := fun m _ => (1, false :: List.replicate m.length true)

example : ((execute (constant [false]) count 5 5 3).run H).transcript =
    [[false], [true], [false]] := rfl

example : ((execute (constant [false]) count 5 5 3).run H).bobOutput = [true, true, true] := rfl

-- With no rounds nothing is sent, and both parties still output a word.
example : (execute (constant [true]) count 5 5 0).run H =
    ⟨⟨[], ⟨[], 1⟩, ⟨[], 1⟩⟩, [true], []⟩ := rfl

-- Ask the oracle one query and keep the answer for the output; the messages are empty.
private def ask (x : List Bool) : Strategy := fun m l => match l with
  | [] => (1, true :: x)
  | (_, y) :: _ => (1, if m.length < 2 then [] else false :: y)

-- Both parties ask the same query and output the same answer, which is not in the transcript.
example : (execute (ask [true]) (ask [true]) 3 3 2).run H =
    ⟨⟨[[], []], ⟨[([true], (H [true]).take 3)], 3⟩, ⟨[([true], (H [true]).take 3)], 3⟩⟩,
      (H [true]).take 3, (H [true]).take 3⟩ := by
  change (⟨⟨_, _, _⟩, ((H [true]).take 3).take 3, ((H [true]).take 3).take 3⟩ : Execution) = _
  rw [List.take_take, min_self]
  rfl

-- The queries of the execution are those of both parties, and each record holds only one's own.
example : (execute (ask [true]) (ask [false]) 3 3 2).queries H = [[true], [false]] := rfl

example : ((execute (ask [true]) (ask [false]) 3 3 2).run H).bob.log =
    [([false], (H [false]).take 3)] := rfl

-- A strategy that never stops asking is cut off after its budget, here two queries in each turn.
-- Only the first two bits of its query are asked, and it reads only two bits of each answer.
private def insist : Strategy := fun _ _ => (1, [true, true, false, true])

example : (execute insist (constant [false, false, false]) 2 2 1).run H =
    ⟨⟨[[]], ⟨List.replicate 4 ([true, false], (H [true, false]).take 2), 6⟩, ⟨[], 1⟩⟩,
      [], [false, false]⟩ := rfl

-- An eavesdropper sees the messages and can ask the same oracle.
example (κ : ℕ) (m : List (List Bool)) :
    Eavesdropper.guess (fun _ m => queryThen (P := OracleSig _ _) m.flatten fun y => pure y) H κ m =
      PMF.pure (H m.flatten) := by
  simp [Eavesdropper.guess]

/-! ### 2. A machine that writes nothing -/

-- The machine and its first-halt computation follow `single` and `single_outcome` of
-- `CSLibExtTest.Computability.Machines.Turing.MultiTape.RandomTapeTests`.
private def silent : RandomTapeTM 0 1 where
  start := 0
  transition _ _ _ := ⟨0, fun _ => (none, 0), none, none⟩
  readOnly _ _ _ := rfl

private theorem silent_time : silent.RunsInTime fun _ => 1 := by
  intro x r
  rw [run_eq_iterate]; rfl

private theorem outcome_eq {k s : ℕ} {M : RandomTapeTM k s} {x : List Bool} {r : ℤ → Bool} {t : ℕ}
    (h : (M.run x r t).Halted) (h' : ∀ u < t, ¬(M.run x r u).Halted) :
    M.outcome x r = some (t, (M.run x r t).output) := by
  have he : ∃ u, (M.run x r u).Halted := ⟨t, h⟩
  have ht : Nat.find he = t := (Nat.find_eq_iff he).mpr ⟨h, h'⟩
  rw [outcome, dite_eq_left he, ht]

private noncomputable def quiet : Party :=
  ⟨0, 1, silent, ⟨1, by simpa [RunsInTime] using silent_time⟩, 0⟩

private theorem quiet_strategy (κ : ℕ) (r : ℤ → Bool) :
    quiet.strategy κ r = fun _ _ => (1, []) := by
  funext m l
  rw [Party.strategy, quiet, outcome_eq (silent_time _ r) fun u hu => ?_]
  · rw [run_eq_iterate]; rfl
  · rw [Nat.lt_one_iff.mp hu, run_eq_iterate]; exact Option.some_ne_none _

private theorem quiet_run (κ : ℕ) (n : Polynomial ℕ) (r : (ℤ → Bool) × (ℤ → Bool)) :
    ((Protocol.mk quiet quiet n).run H κ r).aliceOutput = [] ∧
      ((Protocol.mk quiet quiet n).run H κ r).bobOutput = [] := by
  have h (b q : ℕ) (s : Record) : ((turn (fun _ => (1, [])) b q s).run H).1 = [] := by
    cases q <;> exact List.take_nil
  simp only [Protocol.run, execute, OracleComp.run_bind, quiet_strategy]
  exact ⟨h .., h ..⟩

example (κ : ℕ) (n : Polynomial ℕ) : (Protocol.mk quiet quiet n).HasCompleteness H κ 1 := by
  simp [Protocol.HasCompleteness, Protocol.agreementProb, quiet_run]

example {Ω : Type*} [MeasurableSpace Ω] (O : RandomOracle Ω) (κ : ℕ) (n : Polynomial ℕ) :
    (Protocol.mk quiet quiet n).HasRandomCompleteness O κ 1 := by
  have := O.isProbabilityMeasure_law
  simp [Protocol.HasRandomCompleteness, Protocol.randomAgreementProb_eq_integral,
    Protocol.agreementProb, quiet_run]

/-! ### 3. A machine that writes the first bit of its tape -/

-- The two transitions write the bit 0, which ends the turn, and the bit of the tape at cell zero.
private def coin : RandomTapeTM 0 2 where
  start := 0
  transition q _ w := ⟨0, fun _ => (none, 0), if q = 0 then some false else w 0,
    if q = 0 then some 1 else none⟩
  readOnly _ _ _ := rfl

private theorem coin_run (x : List Bool) (r : ℤ → Bool) :
    (coin.run x r 2).Halted ∧ (coin.run x r 2).output = [false, r 0] ∧
      ∀ u < 2, ¬(coin.run x r u).Halted := by
  refine ⟨?_, ?_, fun u hu => ?_⟩
  · rw [run_eq_iterate]; rfl
  · rw [run_eq_iterate]
    simp [Function.iterate_succ_apply, Cslib.Turing.MultiTapeTM.stepWith, coin, Cfg.workTapeSymbols,
      loadTape, Action.apply]
  · rw [run_eq_iterate]
    interval_cases u <;> exact Option.some_ne_none _

private noncomputable def flip : Party :=
  ⟨0, 2, coin, ⟨2, fun x r => by simpa using (coin_run x r).1⟩, 1⟩

private theorem flip_strategy (κ : ℕ) (r : ℤ → Bool) :
    flip.strategy κ r = fun _ _ => (2, [false, r 0]) := by
  funext m l
  obtain ⟨h₁, h₂, h₃⟩ := coin_run _ r
  rw [Party.strategy, flip, outcome_eq h₁ h₃, h₂]; rfl

private theorem flip_run (κ : ℕ) (r : (ℤ → Bool) × (ℤ → Bool)) :
    (Protocol.mk flip flip 2).run H κ r =
      ⟨⟨[[r.1 0], [r.2 0]], ⟨[], 4⟩, ⟨[], 4⟩⟩, [r.1 0], [r.2 0]⟩ := by
  simp only [Protocol.run, flip_strategy, show flip.budget = 1 from rfl, Polynomial.eval_one,
    Polynomial.eval_ofNat]
  rfl

-- The mass of one cell is computed as in `single_fair` of the same test module.
private theorem tapeLaw_cell (b : Bool) : tapeLaw {r | b = r 0} = (2 : ℝ≥0∞)⁻¹ := by
  have he : {r : ℤ → Bool | b = r 0} = (fun r : ℤ → Bool => r 0) ⁻¹' {b} := by
    ext; simp [eq_comm]
  rw [he, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton b), tapeLaw,
    Measure.infinitePi_map_eval]
  cases b <;> simp <;> norm_num [unitInterval.toNNReal, unitInterval.symm] <;>
    change ((1 / 2 : ℝ≥0) : ℝ≥0∞) = _ <;> norm_num

private theorem flip_agree (κ : ℕ) : (Protocol.mk flip flip 2).agreementProb H κ = 1 / 2 := by
  have hm : MeasurableSet {r : (ℤ → Bool) × (ℤ → Bool) | r.1 0 = r.2 0} :=
    measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_fst)
      ((measurable_pi_apply 0).comp measurable_snd)
  simp only [Protocol.agreementProb, flip_run, List.cons.injEq, and_true]
  rw [measureReal_def, Measure.prod_apply hm]
  simp [Set.preimage, tapeLaw_cell]

example (κ : ℕ) : (Protocol.mk flip flip 2).HasCompleteness H κ (1 / 2) := (flip_agree H κ).ge

example (κ : ℕ) : ¬(Protocol.mk flip flip 2).HasCompleteness H κ 1 := by
  rw [Protocol.HasCompleteness, flip_agree]; norm_num

-- Bob sends the bit that he outputs, so an eavesdropper repeating the last message is always right.
example (κ : ℕ) :
    (Protocol.mk flip flip 2).guessProb (fun _ m => pure (m.getLastD [])) H κ = 1 := by
  simp [Protocol.guessProb, Eavesdropper.guess, flip_run]

-- Without looking at the messages it is right half of the time.
example (κ : ℕ) : (Protocol.mk flip flip 2).guessProb (fun _ _ => pure [true]) H κ = 1 / 2 := by
  let one : (ℤ → Bool) × (ℤ → Bool) → ℝ≥0∞ := 1
  have h (r) : PMF.pure [true] [r.2 0] =
      (Set.univ ×ˢ {r : ℤ → Bool | true = r 0}).indicator one r := by
    cases h : r.2 0 <;> simp [PMF.pure_apply, h, one]
  have hm : MeasurableSet {r : ℤ → Bool | true = r 0} :=
    measurableSet_eq_fun measurable_const (measurable_pi_apply 0)
  simp only [Protocol.guessProb, Eavesdropper.guess, flip_run, FreeM.evalPMF_pure, h]
  rw [lintegral_indicator_one (MeasurableSet.univ.prod hm), Measure.prod_prod, tapeLaw_cell]
  simp

end CSLibExtTest.Crypto.OracleKeyAgreement
