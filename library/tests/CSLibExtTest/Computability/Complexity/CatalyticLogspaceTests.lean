/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.CatalyticLogspace
public import CSLibExt.Computability.Machines.Turing.MultiTape.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Tests for catalytic logspace and its polynomial-time and zero-error variants

* `flipTwiceTM` negates the bit under the catalytic head, negates it back, and outputs whether the
  first input bit is `true`; it runs catalytically from every catalytic content, so the decision
  problem `startsWithTrue` is in `CLP` and, by `clp_subset_cl`, in `CL`. It has no catalytic run
  with the wrong output, and it is not halted within one step.
* `walkTM` moves the head of its work tape right twice and outputs the same answer. It visits three
  work-tape cells, so it runs catalytically in work space `3` but not `2`, and it puts
  `startsWithTrue` in `CL` and `CLP` with the work-space bound `3 ⌊log₂ (n + 1)⌋ + 3`. `randWalkTM`
  does the same on its work tape (tape `2`) while its random head stays put: it has a zero-error run
  in work space `3` but not `2`, and it puts `startsWithTrue` in `CZPLP` with the same bound. No
  machine with a catalytic tape and one work tape runs catalytically in work space `0`: CSLib counts
  the cell the work head starts on. No machine with a catalytic tape, a random tape and one work
  tape has a zero-error run in work space `0`. `flipTwiceTM` has no work tape and runs catalytically
  in work space `0`; `coinTM` has no work tape either and has zero-error runs in work space `0`.
* `flipOnceTM` negates the catalytic bit and halts: from a nonempty catalytic content it does not
  run catalytically, on any input and whatever the bounds and the output. `blankTM` blanks the
  catalytic cell under its head and writes the bit back: from a one-bit catalytic content its
  catalytic tape is restored after two steps, but it does not run catalytically, on any input and
  whatever the bounds and the output. `wanderTM` moves its catalytic head right twice: from a
  one-bit catalytic content its catalytic tape is restored, but its head ends beyond the end cell,
  and it does not run catalytically, on any input and whatever the bounds and the output.
* `coinTM` answers when its first random bit is `true` and outputs nothing (`⊥`) otherwise: with one
  random bit it outputs `⊥` with probability exactly `1/2`, so `startsWithTrue` is in `CZPLP` and,
  by `czplp_subset_czpl`, in `CZPL`. With the random bit `true`, `coinTM` has no zero-error run with
  the wrong answer. `botTM` always outputs `⊥` and decides nothing with zero error. `scribbleTM`
  negates a random bit and negates it back: from a nonempty random string its random tape is
  restored after two steps, but its run is not a zero-error run. `rereadTM` moves its random head
  right and back left: it is halted after two steps with its tapes as they started, but its run is
  not a zero-error run.
* `edgeTM` moves its catalytic head onto cell `-1` and runs catalytically from every catalytic
  content. `skipTM` moves its random head right, and from every catalytic content and random string
  its run is a zero-error run. `scanTM` moves its catalytic head right across the whole catalytic
  tape, up to the end cell: it runs catalytically from every catalytic content, it puts
  `startsWithTrue` in `CLP` with catalytic space `n` and step bound `n + 1`, and with catalytic
  space `n` no constant step bound holds for it.
* `leftTM` moves its catalytic head onto cell `-2`: none of its runs is a zero-error run.
  `flipRandTM` negates a catalytic bit: from a nonempty catalytic content none of its runs is a
  zero-error run. `blankRandTM` blanks a catalytic cell and writes the bit back: from a one-bit
  catalytic content none of its runs is a zero-error run. `scrawlTM` writes a bit on cell `-1`,
  before the catalytic tape, and blanks it again: none of its runs is a catalytic run.
  `flipTwiceRandTM` negates a catalytic bit and negates it back, and its runs are zero-error runs.
* The run of `flipTwiceTM` is also a catalytic run with any number of steps from two on, and every
  step bound of at least two holds for `flipTwiceTM`. With one random bit, the run of `coinTM` is
  also a zero-error run with any positive number of steps. `twoWalkTM` visits two cells on each of
  its two work tapes: it runs catalytically in work space `4` but not `3`. `twoRandWalkTM` does the
  same beside a random tape: its runs are zero-error runs in work space `4` but not `3`.
* On the empty input `flipTwiceTM` outputs `[false]`, so it does not compute the constant map `x ↦
  [true]`. With the random bit `true`, `coinTM` answers `false` on the empty input, so it does not
  decide the decision problem that holds on every input. `zeroTM` writes `false` into the catalytic
  cell under its head: it does not restore the catalytic content `[true]`, so with catalytic space
  `1` it computes no map catalytically. `zeroRandTM` does the same beside a random tape: with
  catalytic space `1` and one random bit it does not decide `startsWithTrue`. With catalytic space
  `n`, `flipOnceTM` computes no map catalytically. `lazyTM` is halted after one step from the
  catalytic content `[false]`, but with catalytic space `1` it is not halted within one step from
  every catalytic content. `guessTM` outputs its first random bit, so with one random bit it does
  not decide `startsWithTrue`.
* Under the work-space bound `3` on the empty input and `2` on longer ones, `walkTM` does not
  compute the answers of `startsWithTrue`, and `randWalkTM` does not decide `startsWithTrue` under
  the step bound `2`. With catalytic space `n`, `flipAnswerRandTM` negates the catalytic bit of a
  one-bit input and does not decide `startsWithTrue` under the step bound `1`. `scanRandTM` crosses
  the catalytic tape: with catalytic space `n` it decides `startsWithTrue` with zero error under the
  step bound `n + 1`, and under no constant step bound. `edgeAnswerTM` answers only on the empty
  input or a blank catalytic cell, so with one catalytic bit it decides nothing. On a nonempty
  input, `peekRandTM` reads the second of its random bits and errs when it is `true`, so under the
  step bound `n + 1` it does not decide `startsWithTrue`.
* `flipTwiceTM` does not compute `x ↦ []`, and it has no catalytic run whose output is the answer
  followed by another bit. `twiceRandTM` outputs the answer twice, and none of its runs is a
  zero-error run.
* `trueBotRandTM` outputs `⊥` only when the input and the catalytic content both start with `true`,
  so with one catalytic bit it decides nothing. Fourteen further machines, `loopTM` to
  `rereadRunRandTM`, each test one clause of a run, and `loopTM` also a step bound: each machine's
  docstring says what the machine does, and each example's docstring gives the start it uses and
  what fails from there.
-/

@[expose] public section

set_option autoImplicit false

open Cslib.Complexity.Catalytic Cslib.Turing.MultiTapeTM _root_.Turing
open MetaMathlibExt.ComplexityTheory

namespace CSLibExtTest.Computability.Complexity.CatalyticLogspace

/-! ### Start configurations -/

/-- A configuration whose input head is on position `1` reads the first input symbol. -/
theorem inputSymbol_of_inputPos_eq_one {k : ℕ} {State : Type} {x : List Bool}
    {cfg : Cfg k Bool State x} (h : cfg.inputPos = 1) : cfg.inputSymbol = x.head? := by
  cases x with
  | nil => exact inputSymbol_eq_none_of_boundary (Or.inr (by rw [h]; rfl))
  | cons b x => exact inputSymbolInner 0 (by rw [h]; rfl) (by simp)

/-- The catalytic start configuration keeps a catalytic tape of length `τ.length`. -/
example (x τ : List Bool) :
    CatalyticTapeConfined τ.length (catalyticStart (k := 2) () x τ) :=
  ⟨⟨τ, rfl, rfl⟩, by simp, by simp⟩

/-- The work tapes of the catalytic start configuration are blank. -/
example (x τ : List Bool) (i : Fin 2) (z : ℤ) :
    (catalyticStart (k := 2) () x τ).workTapes i.succ z = none := by
  simp

/-- The random tape of the randomized start configuration holds the random bits. -/
example (x τ ρ : List Bool) :
    (randomizedStart (k := 1) () x τ ρ).workTapes 1 = tapeOfList ρ :=
  rfl

/-- A blank cell where the catalytic tape should hold a bit breaks `CatalyticTapeConfined`. -/
example (x : List Bool) :
    ¬ CatalyticTapeConfined 1 (wordsCfg (k := 1) (State := Unit) x none (fun _ ↦ []) []) := by
  rintro ⟨⟨w, hw, htape⟩, -⟩
  obtain ⟨b, rfl⟩ : ∃ b, w = [b] := by
    match w, hw with
    | [b], _ => exact ⟨b, rfl⟩
  have h := congrFun htape 0
  simp [tapeOfList_zero] at h

/-- A tape holding a word determines the word. -/
theorem tapeOfList_injective : Function.Injective (tapeOfList : List Bool → ℤ → Option Bool) :=
  fun w v h ↦ List.ext_getElem? fun n ↦ by simpa only [tapeOfList_ofNat] using congrFun h (n : ℤ)

/-- A catalytic run with catalytic space `c` starts from a catalytic content of length `c`. -/
theorem length_eq_of_runsCatalytically {k : ℕ} {State : Type}
    {tm : MultiTapeTM (k + 1) Bool State} {s c T : ℕ} {x τ o : List Bool}
    (h : RunsCatalytically tm s c x τ T o) : τ.length = c := by
  obtain ⟨⟨w, hw, htape⟩, -⟩ := h.catalytic_tape 0
  have hτ : tapeOfList τ = tapeOfList w := htape
  rw [tapeOfList_injective hτ, hw]

/-! ### Negating a catalytic bit and negating it back -/

/-- The bitstring with its first bit negated. -/
def flipHead : List Bool → List Bool
  | [] => []
  | b :: l => (!b) :: l

@[simp] theorem length_flipHead (l : List Bool) : (flipHead l).length = l.length := by
  cases l <;> rfl

@[simp] theorem flipHead_flipHead (l : List Bool) : flipHead (flipHead l) = l := by
  cases l <;> simp [flipHead]

/-- The write that negates the bit under a head, and leaves a blank cell alone. -/
def flipCell (w : Option Bool) : Option (Option Bool) := w.map fun b ↦ some !b

/-- Writing the bit `c` in cell `0` of a tape holding `b :: l` makes it hold `c :: l`. -/
theorem update_tapeOfList_cons (b c : Bool) (l : List Bool) :
    Function.update (tapeOfList (b :: l)) 0 (some c) = tapeOfList (c :: l) := by
  funext z
  rcases z with (_ | n) | n
  · rfl
  · rw [Function.update_of_ne (by simp; omega)]
    rfl
  · rw [Function.update_of_ne (by omega)]
    rfl

/-- In state `false`, negate the catalytic bit under the head and go to state `true`; in state
`true`, negate it again, output whether the first input bit is `true`, and halt. No head moves. -/
noncomputable def flipTwiceTM : MultiTapeTM 1 Bool Bool :=
  MultiTapeTM.ofTr false fun q a w ↦
    ⟨0, fun _ ↦ (flipCell (w 0), 0), if q then some (a == some true) else none,
      if q then none else some true⟩

/-- One step of `flipTwiceTM` negates the first catalytic bit, and in state `true` it also outputs
the answer and halts. -/
theorem flipTwiceTM_step (x τ : List Bool) (q : Bool) (out : List Bool) :
    flipTwiceTM.step (wordsCfg x (some q) (Fin.cons τ fun _ ↦ []) out) =
      wordsCfg x (if q then none else some true) (Fin.cons (flipHead τ) fun _ ↦ [])
        (out ++ if q then [x.head? == some true] else []) := by
  rw [flipTwiceTM, step_ofTr]
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_
  · simp [stepWith]
  · simp [stepWith]
  · funext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    cases τ with
    | nil => rfl
    | cons b l => exact update_tapeOfList_cons b (!b) l
  · funext i
    simp [stepWith]
  · cases q <;> simp [stepWith, inputSymbol_of_inputPos_eq_one]

/-- After one step, `flipTwiceTM` holds `τ` with its first bit negated. -/
theorem flipTwiceTM_runFrom_one (x τ : List Bool) :
    flipTwiceTM.runFrom (catalyticStart flipTwiceTM.q₀ x τ) 1 =
      wordsCfg x (some true) (Fin.cons (flipHead τ) fun _ ↦ []) [] := by
  rw [MultiTapeTM.runFrom_succ, runFrom_zero]
  change flipTwiceTM.step (wordsCfg x (some false) _ []) = _
  rw [flipTwiceTM_step]
  simp

/-- After two steps, `flipTwiceTM` is halted with `τ` restored and the answer as output. -/
theorem flipTwiceTM_runFrom_two (x τ : List Bool) :
    flipTwiceTM.runFrom (catalyticStart flipTwiceTM.q₀ x τ) 2 =
      wordsCfg x none (Fin.cons τ fun _ ↦ []) [x.head? == some true] := by
  rw [MultiTapeTM.runFrom_succ, flipTwiceTM_runFrom_one, flipTwiceTM_step]
  simp

/-- From every catalytic content `τ`, `flipTwiceTM` runs catalytically, in any work space (`0`
included: the catalytic tape is not charged) and catalytic space `τ.length`, and is halted with
output `[x.head? == some true]` after two steps. -/
theorem flipTwiceTM_runsCatalytically (s : ℕ) (x τ : List Bool) :
    RunsCatalytically flipTwiceTM s τ.length x τ 2 [x.head? == some true] where
  halted := by rw [flipTwiceTM_runFrom_two]; rfl
  output_eq := by rw [flipTwiceTM_runFrom_two]; rfl
  restores := by rw [flipTwiceTM_runFrom_two]; rfl
  work_space _ _ := by simp
  catalytic_tape j := by
    rcases j with _ | _ | j
    · exact ⟨⟨τ, rfl, rfl⟩, by simp, by simp⟩
    · rw [flipTwiceTM_runFrom_one]
      exact ⟨⟨flipHead τ, by simp, rfl⟩, by simp, by simp⟩
    · rw [MultiTapeTM.runFrom_eq_of_halt _ _ (by omega : 2 ≤ j + 1 + 1)
        (by rw [flipTwiceTM_runFrom_two]; rfl), flipTwiceTM_runFrom_two]
      exact ⟨⟨τ, rfl, rfl⟩, by simp, by simp⟩

/-- Words whose first bit is `true`, as a decision problem. -/
def startsWithTrue : DecisionProblem := fun x ↦ x.head? == some true

/-- `flipTwiceTM` computes the answers of `startsWithTrue` catalytically, in every work space and
catalytic space. -/
theorem flipTwiceTM_catalyticallyComputes (s c : ℕ → ℕ) :
    CatalyticallyComputes flipTwiceTM s c fun x ↦ [startsWithTrue x] := by
  intro x τ
  have h := flipTwiceTM_runsCatalytically (s x.length) x (List.ofFn τ)
  rw [List.length_ofFn] at h
  exact ⟨2, h⟩

/-- `flipTwiceTM` is halted after two steps from every catalytic content. -/
theorem flipTwiceTM_catalyticTimeBoundedBy (c : ℕ → ℕ) :
    CatalyticTimeBoundedBy flipTwiceTM c fun _ ↦ 2 := by
  intro x τ
  rw [flipTwiceTM_runFrom_two]
  rfl

/-- With catalytic space `n`, the length of the input, `flipTwiceTM` puts the answers of
`startsWithTrue` in `FCLP`. -/
theorem startsWithTrue_mem_FCLP : (fun x ↦ [startsWithTrue x]) ∈ FCLP := by
  refine ⟨1, Polynomial.C 2, 0, Bool, inferInstance, flipTwiceTM,
    flipTwiceTM_catalyticallyComputes _ _, ?_⟩
  have h : (fun n : ℕ ↦ (Polynomial.C 2 : Polynomial ℕ).eval n) = fun _ ↦ 2 :=
    funext fun _ ↦ Polynomial.eval_C
  rw [h]
  exact flipTwiceTM_catalyticTimeBoundedBy _

/-- `startsWithTrue` is in polynomial-time catalytic logspace. -/
theorem startsWithTrue_mem_CLP : startsWithTrue ∈ CLP := startsWithTrue_mem_FCLP

/-- `flipTwiceTM` outputs the answer, so its run is not a catalytic run with the wrong output: on
every input and catalytic content, whatever the work space, the catalytic space and the number of
steps. -/
example (s c T : ℕ) (x τ : List Bool) :
    ¬ RunsCatalytically flipTwiceTM s c x τ T [!(x.head? == some true)] := by
  intro h
  rcases T with _ | _ | T
  · exact absurd h.halted (by simp [catalyticStart])
  · exact absurd h.halted (by rw [flipTwiceTM_runFrom_one]; simp)
  · have h' := h.output_eq
    rw [MultiTapeTM.runFrom_eq_of_halt _ _ (by omega : 2 ≤ T + 1 + 1)
      (by rw [flipTwiceTM_runFrom_two]; rfl), flipTwiceTM_runFrom_two] at h'
    simp at h'

example : startsWithTrue ∈ CL := clp_subset_cl startsWithTrue_mem_CLP

/-! ### A work tape -/

/-- In state `false`, move the head of the work tape (tape `1`) right and go to state `true`; in
state `true`, move it right again, output whether the first input bit is `true`, and halt. The
catalytic tape (tape `0`) is never written and its head never moves. -/
noncomputable def walkTM : MultiTapeTM 2 Bool Bool :=
  MultiTapeTM.ofTr false fun q a _ ↦
    ⟨0, fun i ↦ (none, (![0, 1] : Fin 2 → SignType) i), if q then some (a == some true) else none,
      if q then none else some true⟩

/-- After one step, `walkTM` has moved its work head to cell `1`. -/
theorem walkTM_runFrom_one (x τ : List Bool) :
    walkTM.runFrom (catalyticStart walkTM.q₀ x τ) 1 =
      { wordsCfg x (some true) (Fin.cons τ fun _ ↦ []) [] with workTapePos := ![0, 1] } := by
  rw [MultiTapeTM.runFrom_succ, runFrom_zero, walkTM, step_ofTr]
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_
  · simp [stepWith]
  · simp [stepWith]
  · rfl
  · funext i
    fin_cases i <;> simp [stepWith]
  · simp [stepWith]

/-- After two steps, `walkTM` has moved its work head to cell `2` and is halted with the answer as
output, its catalytic tape untouched. -/
theorem walkTM_runFrom_two (x τ : List Bool) :
    walkTM.runFrom (catalyticStart walkTM.q₀ x τ) 2 =
      { wordsCfg x none (Fin.cons τ fun _ ↦ []) [x.head? == some true] with
        workTapePos := ![0, 2] } := by
  rw [MultiTapeTM.runFrom_succ, walkTM_runFrom_one, walkTM, step_ofTr]
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_
  · simp [stepWith]
  · simp [stepWith]
  · rfl
  · funext i
    fin_cases i <;> simp [stepWith]
  · simp [stepWith, inputSymbol_of_inputPos_eq_one]

/-- The configuration of `walkTM` after any number of steps: the start configuration, the one
after one step, or the halted one after two steps. -/
theorem walkTM_runFrom (x τ : List Bool) (j : ℕ) :
    walkTM.runFrom (catalyticStart walkTM.q₀ x τ) j = catalyticStart walkTM.q₀ x τ ∨
      walkTM.runFrom (catalyticStart walkTM.q₀ x τ) j =
        { wordsCfg x (some true) (Fin.cons τ fun _ ↦ []) [] with workTapePos := ![0, 1] } ∨
      walkTM.runFrom (catalyticStart walkTM.q₀ x τ) j =
        { wordsCfg x none (Fin.cons τ fun _ ↦ []) [x.head? == some true] with
          workTapePos := ![0, 2] } := by
  rcases j with _ | _ | j
  · exact .inl rfl
  · exact .inr (.inl (walkTM_runFrom_one x τ))
  · rw [MultiTapeTM.runFrom_eq_of_halt _ _ (by omega : 2 ≤ j + 1 + 1)
      (by rw [walkTM_runFrom_two]; rfl), walkTM_runFrom_two]
    exact .inr (.inr rfl)

/-- From every catalytic content `τ`, `walkTM` runs catalytically in every work space `s ≥ 3`,
with catalytic space `τ.length`, and is halted with output `[x.head? == some true]` after two
steps: its work head visits the cells `0`, `1` and `2`. -/
theorem walkTM_runsCatalytically {s : ℕ} (hs : 3 ≤ s) (x τ : List Bool) :
    RunsCatalytically walkTM s τ.length x τ 2 [x.head? == some true] where
  halted := by rw [walkTM_runFrom_two]; rfl
  output_eq := by rw [walkTM_runFrom_two]; rfl
  restores := by rw [walkTM_runFrom_two]; rfl
  work_space p hp := by
    rw [Fin.sum_univ_one, Fin.succ_zero_eq_one]
    refine (p.spaceUsedByTape_le_card (S := {0, 1, 2}) ?_).trans (Finset.card_le_three.trans hs)
    rintro c ⟨n, rfl⟩
    rw [MultiTapeTM.runPath_apply_eq_runFrom, hp]
    rcases walkTM_runFrom x τ n with h | h | h <;> rw [h] <;> simp
  catalytic_tape j := by
    rcases walkTM_runFrom x τ j with h | h | h <;> rw [h] <;>
      exact ⟨⟨τ, rfl, rfl⟩, by simp, by simp⟩

/-- `walkTM` visits three cells of its work tape, so it does not run catalytically in work
space `2`, on every input and whatever the catalytic space, the catalytic content, the number of
steps and the output. -/
theorem walkTM_not_runsCatalytically_two (c T : ℕ) (x τ o : List Bool) :
    ¬ RunsCatalytically walkTM 2 c x τ T o := by
  intro h
  have hp := h.work_space
    (MultiTapeNTM.RunPath.ofDeterministic walkTM (catalyticStart walkTM.q₀ x τ) 2) rfl
  rw [Fin.sum_univ_one, Fin.succ_zero_eq_one] at hp
  have hsub : ({0, 1, 2} : Finset ℤ) ⊆ MultiTapeNTM.RunPath.visitedByTapeHead
      (MultiTapeNTM.RunPath.ofDeterministic walkTM (catalyticStart walkTM.q₀ x τ) 2) 1 := by
    intro z hz
    rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨_, ⟨0, rfl⟩, rfl⟩
    · refine ⟨_, ⟨1, rfl⟩, ?_⟩
      change (walkTM.runFrom (catalyticStart walkTM.q₀ x τ) 1).workTapePos 1 = 1
      rw [walkTM_runFrom_one]
      rfl
    · refine ⟨_, ⟨2, rfl⟩, ?_⟩
      change (walkTM.runFrom (catalyticStart walkTM.q₀ x τ) 2).workTapePos 1 = 2
      rw [walkTM_runFrom_two]
      rfl
  have h3 : ({0, 1, 2} : Finset ℤ).card = 3 := rfl
  have := Finset.card_le_card hsub
  unfold MultiTapeNTM.RunPath.spaceUsedByTape at hp
  omega

/-- With the work-space bound `3 ⌊log₂ (n + 1)⌋ + 3`, at least `3`, and catalytic space `n^3`,
`walkTM` puts `startsWithTrue` in `CLP`, halted after two steps. -/
example : startsWithTrue ∈ CLP := by
  refine ⟨3, Polynomial.C 2, 1, Bool, inferInstance, walkTM, fun x τ ↦ ⟨2, ?_⟩, fun x τ ↦ ?_⟩
  · have h := walkTM_runsCatalytically (s := 3 * Nat.log 2 (x.length + 1) + 3) (by omega) x
      (List.ofFn τ)
    rw [List.length_ofFn] at h
    exact h
  · simp only [Polynomial.eval_C]
    rw [walkTM_runFrom_two]
    rfl

/-- With the same bounds, `walkTM` puts `startsWithTrue` in `CL`. -/
example : startsWithTrue ∈ CL := by
  refine Set.mem_iUnion.mpr ⟨3, 1, Bool, inferInstance, walkTM, fun x τ ↦ ⟨2, ?_⟩⟩
  have h := walkTM_runsCatalytically (s := 3 * Nat.log 2 (x.length + 1) + 3) (by omega) x
    (List.ofFn τ)
  rw [List.length_ofFn] at h
  exact h

/-- No machine with a catalytic tape and one work tape runs catalytically in work space `0`: CSLib
counts the cell the work head starts on. -/
example {State : Type} (tm : MultiTapeTM 2 Bool State) (c T : ℕ) (x τ o : List Bool) :
    ¬ RunsCatalytically tm 0 c x τ T o := by
  intro h
  have h0 := h.work_space (RelSeries.singleton _ (catalyticStart tm.q₀ x τ)) rfl
  simp [MultiTapeNTM.RunPath.spaceUsedByTape, MultiTapeNTM.RunPath.visitedByTapeHead] at h0
  exact Finset.univ_nonempty.ne_empty h0

/-- No machine with a catalytic tape, a random tape and one work tape (tape `2`) has a zero-error
run in work space `0`. -/
example {State : Type} (tm : MultiTapeTM 3 Bool State) (c T : ℕ) (x τ ρ : List Bool) (b : Bool) :
    ¬ RunsZeroError tm 0 c x τ ρ T b := by
  intro h
  have h0 := h.work_space (RelSeries.singleton _ (randomizedStart tm.q₀ x τ ρ)) rfl
  simp [MultiTapeNTM.RunPath.spaceUsedByTape, MultiTapeNTM.RunPath.visitedByTapeHead] at h0
  exact Finset.univ_nonempty.ne_empty h0

/-! ### Machines that break a catalytic constraint -/

/-- Negate the catalytic bit under the head and halt. -/
noncomputable def flipOnceTM : MultiTapeTM 1 Bool Unit :=
  MultiTapeTM.ofTr () fun _ _ w ↦ ⟨0, fun _ ↦ (flipCell (w 0), 0), none, none⟩

/-- `flipOnceTM` does not restore a nonempty catalytic content: on every input, whatever the work
space, the catalytic space, the number of steps and the output, its run from `b :: l` is not a
catalytic run. -/
example (s c T : ℕ) (x : List Bool) (b : Bool) (l o : List Bool) :
    ¬ RunsCatalytically flipOnceTM s c x (b :: l) T o := by
  intro hT
  have hstep : flipOnceTM.step (catalyticStart flipOnceTM.q₀ x (b :: l)) =
      wordsCfg x none (Fin.cons ((!b) :: l) fun _ ↦ []) [] := by
    rw [flipOnceTM, step_ofTr]
    refine Cfg.ext rfl ?_ ?_ ?_ rfl
    · simp [stepWith]
    · funext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact update_tapeOfList_cons b (!b) l
    · funext i
      simp [stepWith]
  have hrestore := hT.restores
  rcases T with _ | T
  · exact absurd hT.halted (by simp [catalyticStart])
  · rw [runFrom_succ', hstep, runFrom_of_halted rfl] at hrestore
    have h0 := congrFun hrestore 0
    simp [tapeOfList_zero] at h0

/-- Blank the catalytic cell under the head, remembering its content in the state; then write the
content back and halt. -/
noncomputable def blankTM : MultiTapeTM 1 Bool (Option (Option Bool)) :=
  MultiTapeTM.ofTr none fun q _ w ↦
    match q with
    | none => ⟨0, fun _ ↦ (some none, 0), none, some (some (w 0))⟩
    | some b => ⟨0, fun _ ↦ (some b, 0), none, none⟩

/-- `blankTM` restores its catalytic tape after two steps, but after one step its catalytic cell
is blank. So from a one-bit catalytic content, on every input and whatever the work space, the
catalytic space, the number of steps and the output, its run is not a catalytic run. -/
example (x : List Bool) (b : Bool) :
    (blankTM.runFrom (catalyticStart blankTM.q₀ x [b]) 2).workTapes 0 = tapeOfList [b] ∧
      ∀ s c T o, ¬ RunsCatalytically blankTM s c x [b] T o := by
  have h1 : blankTM.runFrom (catalyticStart blankTM.q₀ x [b]) 1 =
      wordsCfg x (some (some (some b))) (fun _ ↦ []) [] := by
    rw [MultiTapeTM.runFrom_succ, runFrom_zero, blankTM, step_ofTr]
    refine Cfg.ext rfl rfl ?_ ?_ rfl
    · funext i z
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rcases z with (_ | n) | n <;> rfl
    · funext i
      simp [stepWith]
  refine ⟨?_, fun s c T o h ↦ ?_⟩
  · rw [MultiTapeTM.runFrom_succ, h1, blankTM, step_ofTr]
    funext z
    rcases z with (_ | n) | n <;> rfl
  · obtain rfl : 1 = c := length_eq_of_runsCatalytically h
    have hconf := h.catalytic_tape 1
    rw [h1] at hconf
    obtain ⟨⟨w, hw, htape⟩, -⟩ := hconf
    obtain ⟨d, rfl⟩ : ∃ d, w = [d] := by
      match w, hw with
      | [d], _ => exact ⟨d, rfl⟩
    have h0 := congrFun htape 0
    simp [tapeOfList_zero] at h0

/-- Move the catalytic head right twice, then halt. -/
noncomputable def wanderTM : MultiTapeTM 1 Bool Bool :=
  MultiTapeTM.ofTr false fun q _ _ ↦ ⟨0, fun _ ↦ (none, 1), none, if q then none else some true⟩

/-- `wanderTM` never writes, so its catalytic tape is restored, but after two steps its catalytic
head is on cell `2`, beyond the end cell `1` of a catalytic tape of length `1`. So from a one-bit
catalytic content, on every input and whatever the work space, the catalytic space, the number of
steps and the output, its run is not a catalytic run. -/
example (x : List Bool) (b : Bool) :
    (wanderTM.runFrom (catalyticStart wanderTM.q₀ x [b]) 2).workTapes 0 = tapeOfList [b] ∧
      ∀ s c T o, ¬ RunsCatalytically wanderTM s c x [b] T o := by
  have h2 : wanderTM.runFrom (catalyticStart wanderTM.q₀ x [b]) 2 =
      ⟨none, 1, fun _ ↦ tapeOfList [b], fun _ ↦ 2, []⟩ := by
    rw [MultiTapeTM.runFrom_succ, MultiTapeTM.runFrom_succ, runFrom_zero, wanderTM, step_ofTr,
      step_ofTr]
    refine Cfg.ext ?_ ?_ ?_ ?_ ?_
    · simp [stepWith]
    · simp [stepWith]
    · funext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rfl
    · funext i
      simp [stepWith]
    · simp [stepWith]
  refine ⟨by rw [h2], fun s c T o h ↦ ?_⟩
  obtain rfl : 1 = c := length_eq_of_runsCatalytically h
  have hconf := h.catalytic_tape 2
  rw [h2] at hconf
  obtain ⟨-, -, hle⟩ := hconf
  simp at hle

/-! ### Zero-error randomized catalytic machines -/

/-- If the first random bit is `true`, output whether the first input bit is `true`; otherwise
output nothing (`⊥`). Halt after one step, without writing or moving a head. -/
noncomputable def coinTM : MultiTapeTM 2 Bool Unit :=
  MultiTapeTM.ofTr () fun _ a w ↦
    ⟨0, fun _ ↦ (none, 0), if w 1 = some true then some (a == some true) else none, none⟩

/-- After one step `coinTM` is halted with its tapes unchanged, and outputs the answer exactly when
its first random bit is `true`. -/
theorem coinTM_runFrom_one (x τ ρ : List Bool) :
    coinTM.runFrom (randomizedStart coinTM.q₀ x τ ρ) 1 =
      wordsCfg x none (Fin.cons τ (Fin.cons ρ fun _ ↦ []))
        (if ρ.head? = some true then [x.head? == some true] else []) := by
  rw [MultiTapeTM.runFrom_succ, runFrom_zero, coinTM, step_ofTr]
  refine Cfg.ext rfl rfl ?_ ?_ ?_
  · funext i
    rfl
  · funext i
    simp [stepWith]
  · by_cases h : ρ.head? = some true <;>
      simp [stepWith, Cfg.workTapeSymbols, tapeOfList_zero, inputSymbol_of_inputPos_eq_one, h]

/-- The configuration of `coinTM` after any number of steps: the start configuration, or the
halted one. -/
theorem coinTM_runFrom (x τ ρ : List Bool) (j : ℕ) :
    coinTM.runFrom (randomizedStart coinTM.q₀ x τ ρ) j = randomizedStart coinTM.q₀ x τ ρ ∨
      coinTM.runFrom (randomizedStart coinTM.q₀ x τ ρ) j =
        wordsCfg x none (Fin.cons τ (Fin.cons ρ fun _ ↦ []))
          (if ρ.head? = some true then [x.head? == some true] else []) := by
  rcases j with _ | j
  · exact .inl rfl
  · rw [MultiTapeTM.runFrom_eq_of_halt _ _ (by omega : 1 ≤ j + 1)
      (by rw [coinTM_runFrom_one]; rfl), coinTM_runFrom_one]
    exact .inr rfl

/-- With one random bit `ρ`, every run of `coinTM` is a zero-error run with answer
`startsWithTrue x`, in any work space (`0` included: the catalytic and random tapes are not
charged). -/
theorem coinTM_runsZeroError (s : ℕ) (x τ : List Bool) (ρ : Bool) :
    RunsZeroError coinTM s τ.length x τ [ρ] 1 (startsWithTrue x) where
  halted := by rw [coinTM_runFrom_one]; rfl
  answers := by
    rw [coinTM_runFrom_one]
    cases ρ <;> simp [startsWithTrue]
  restores := by rw [coinTM_runFrom_one]; rfl
  work_space _ _ := by simp
  catalytic_tape j := by
    rcases coinTM_runFrom x τ [ρ] j with h | h <;> rw [h] <;>
      exact ⟨⟨τ, rfl, rfl⟩, by simp, by simp⟩
  random_read_only j := by
    rcases coinTM_runFrom x τ [ρ] j with h | h <;> rw [h] <;> rfl
  random_one_way j := by
    rcases coinTM_runFrom x τ [ρ] j with h | h <;>
      rcases coinTM_runFrom x τ [ρ] (j + 1) with h' | h' <;> rw [h, h'] <;> simp

/-- `coinTM` outputs `⊥` on exactly one of the two random strings of length `1`. -/
theorem ncard_coinTM_bot (x τ : List Bool) :
    Set.ncard {ρ : Fin 1 → Bool |
      (coinTM.runFrom (randomizedStart coinTM.q₀ x τ (List.ofFn ρ)) 1).output = []} = 1 := by
  rw [Set.ncard_eq_one]
  refine ⟨fun _ ↦ false, Set.ext fun ρ ↦ ?_⟩
  rw [Set.mem_ofPred_eq, coinTM_runFrom_one, Set.mem_singleton_iff]
  constructor
  · intro h
    funext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    cases hρ : ρ 0 <;> simp_all
  · rintro rfl
    simp

/-- `coinTM` decides `startsWithTrue` with zero error, in every work space and catalytic space,
with one random bit, outputting `⊥` with probability at most `1/2` (exactly `1/2`, by
`ncard_coinTM_bot`). -/
theorem coinTM_zeroErrorDecides (s c : ℕ → ℕ) :
    ZeroErrorDecides coinTM s c (fun _ ↦ 1) startsWithTrue := by
  intro x τ
  refine ⟨fun ρ ↦ ?_, ?_⟩
  · have h := coinTM_runsZeroError (s x.length) x (List.ofFn τ) (ρ 0)
    rw [List.length_ofFn] at h
    have hρ : List.ofFn ρ = [ρ 0] := by simp
    rw [hρ]
    exact h
  · change 2 * Set.ncard {ρ : Fin 1 → Bool | _} ≤ 2 ^ 1
    rw [ncard_coinTM_bot]
    decide

/-- With the random bit `true`, `coinTM` outputs the answer, so its run is not a zero-error run
with the wrong answer: on every input and catalytic content, whatever the work space, the
catalytic space and the number of steps. -/
example (s c T : ℕ) (x τ : List Bool) :
    ¬ RunsZeroError coinTM s c x τ [true] T (!startsWithTrue x) := by
  intro h
  rcases T with _ | T
  · exact absurd h.halted (by simp [randomizedStart])
  · have h' := h.answers
    rw [MultiTapeTM.runFrom_eq_of_halt _ _ (by omega : 1 ≤ T + 1)
      (by rw [coinTM_runFrom_one]; rfl), coinTM_runFrom_one] at h'
    simp [startsWithTrue] at h'

/-- `startsWithTrue` is in zero-error polynomial-time catalytic logspace, with one random bit. -/
theorem startsWithTrue_mem_CZPLP : startsWithTrue ∈ CZPLP := by
  refine ⟨0, Polynomial.C 1, 0, Unit, inferInstance, coinTM, ?_⟩
  have h : (fun n : ℕ ↦ (Polynomial.C 1 : Polynomial ℕ).eval n) = fun _ ↦ 1 :=
    funext fun _ ↦ Polynomial.eval_C
  rw [h]
  exact coinTM_zeroErrorDecides _ _

example : startsWithTrue ∈ CZPL := czplp_subset_czpl startsWithTrue_mem_CZPLP

/-- Output nothing (`⊥`) and halt. -/
noncomputable def botTM : MultiTapeTM 2 Bool Unit :=
  MultiTapeTM.ofTr () fun _ _ _ ↦ ⟨0, fun _ ↦ (none, 0), none, none⟩

/-- `botTM` outputs `⊥` on every random string, so it decides no decision problem with zero error:
the probability clause fails. -/
example (s c t : ℕ → ℕ) (L : DecisionProblem) : ¬ ZeroErrorDecides botTM s c t L := by
  intro h
  obtain ⟨-, hprob⟩ := h [] fun _ ↦ false
  have hbot : ∀ (τ ρ : List Bool) (j : ℕ),
      (botTM.runFrom (randomizedStart botTM.q₀ [] τ ρ) j).output = [] := by
    intro τ ρ j
    rcases j with _ | j
    · rfl
    · rw [runFrom_succ', runFrom_of_halted (by rw [botTM, step_ofTr]; rfl), botTM, step_ofTr]
      rfl
  simp only [hbot, Set.ofPred_true, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin] at hprob
  have hpos : 0 < 2 ^ t ([] : List Bool).length := Nat.two_pow_pos _
  omega

/-- In state `false`, negate the bit under the random head (tape `1`) and go to state `true`; in
state `true`, negate it back and halt with no output (`⊥`). The catalytic tape is never
written. -/
noncomputable def scribbleTM : MultiTapeTM 2 Bool Bool :=
  MultiTapeTM.ofTr false fun q _ w ↦
    ⟨0, fun i ↦ (if i = 0 then none else flipCell (w 1), 0), none,
      if q then none else some true⟩

/-- One step of `scribbleTM` negates the first random bit; in state `true` it also halts. -/
theorem scribbleTM_step (x τ : List Bool) (r : Bool) (l : List Bool) (q : Bool) :
    scribbleTM.step (wordsCfg x (some q) (Fin.cons τ (Fin.cons (r :: l) fun _ ↦ [])) []) =
      wordsCfg x (if q then none else some true)
        (Fin.cons τ (Fin.cons ((!r) :: l) fun _ ↦ [])) [] := by
  rw [scribbleTM, step_ofTr]
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_
  · simp [stepWith]
  · simp [stepWith]
  · funext i
    fin_cases i
    · rfl
    · exact update_tapeOfList_cons r (!r) l
  · funext i
    simp [stepWith]
  · simp [stepWith]

/-- `scribbleTM` restores its random tape after two steps, but after one step the random tape holds
another string: from a nonempty random string, on every input and catalytic content and whatever
the work space, the catalytic space, the number of steps and the answer, its run is not a
zero-error run. -/
example (s c T : ℕ) (x τ : List Bool) (r : Bool) (l : List Bool) (b : Bool) :
    (scribbleTM.runFrom (randomizedStart scribbleTM.q₀ x τ (r :: l)) 2).workTapes 1 =
        tapeOfList (r :: l) ∧
      ¬ RunsZeroError scribbleTM s c x τ (r :: l) T b := by
  have h1 : scribbleTM.runFrom (randomizedStart scribbleTM.q₀ x τ (r :: l)) 1 =
      wordsCfg x (some true) (Fin.cons τ (Fin.cons ((!r) :: l) fun _ ↦ [])) [] := by
    rw [MultiTapeTM.runFrom_succ, runFrom_zero]
    exact scribbleTM_step x τ r l false
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [MultiTapeTM.runFrom_succ, h1, scribbleTM_step, Bool.not_not]
    rfl
  · have h0 := congrFun (h.random_read_only 1) 0
    rw [h1] at h0
    simp [tapeOfList_zero] at h0

/-- In state `false`, move the random head (tape `1`) right and go to state `true`; in state
`true`, move it back left and halt with no output (`⊥`). Nothing is written. -/
noncomputable def rereadTM : MultiTapeTM 2 Bool Bool :=
  MultiTapeTM.ofTr false fun q _ _ ↦
    ⟨0, fun i ↦ (none, if i = 0 then 0 else if q then -1 else 1), none,
      if q then none else some true⟩

/-- After one step, `rereadTM` has moved its random head to cell `1`. -/
theorem rereadTM_runFrom_one (x τ ρ : List Bool) :
    rereadTM.runFrom (randomizedStart rereadTM.q₀ x τ ρ) 1 =
      { wordsCfg x (some true) (Fin.cons τ (Fin.cons ρ fun _ ↦ [])) [] with
        workTapePos := ![0, 1] } := by
  rw [MultiTapeTM.runFrom_succ, runFrom_zero, rereadTM, step_ofTr]
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_
  · simp [stepWith]
  · simp [stepWith]
  · rfl
  · funext i
    fin_cases i <;> simp [stepWith]
  · simp [stepWith]

/-- `rereadTM` halts after two steps with its catalytic and random tapes and heads as they started,
but its random head moves left at the second step: on every input, catalytic content and random
string, and whatever the work space, the catalytic space, the number of steps and the answer, its
run is not a zero-error run. -/
example (s c T : ℕ) (x τ ρ : List Bool) (b : Bool) :
    rereadTM.runFrom (randomizedStart rereadTM.q₀ x τ ρ) 2 =
        wordsCfg x none (Fin.cons τ (Fin.cons ρ fun _ ↦ [])) [] ∧
      ¬ RunsZeroError rereadTM s c x τ ρ T b := by
  have h2 : rereadTM.runFrom (randomizedStart rereadTM.q₀ x τ ρ) 2 =
      wordsCfg x none (Fin.cons τ (Fin.cons ρ fun _ ↦ [])) [] := by
    rw [MultiTapeTM.runFrom_succ, rereadTM_runFrom_one, rereadTM, step_ofTr]
    refine Cfg.ext ?_ ?_ ?_ ?_ ?_
    · simp [stepWith]
    · simp [stepWith]
    · rfl
    · funext i
      fin_cases i <;> simp [stepWith]
    · simp [stepWith]
  refine ⟨h2, fun h ↦ ?_⟩
  have h12 := h.random_one_way 1
  rw [rereadTM_runFrom_one, h2] at h12
  simp at h12

/-! ### A work tape beside the random tape -/

/-- In state `false`, move the head of the work tape (tape `2`) right and go to state `true`; in
state `true`, move it right again, output whether the first input bit is `true`, and halt. The
catalytic and random tapes are never written and their heads never move. -/
noncomputable def randWalkTM : MultiTapeTM 3 Bool Bool :=
  MultiTapeTM.ofTr false fun q a _ ↦
    ⟨0, fun i ↦ (none, (![0, 0, 1] : Fin 3 → SignType) i),
      if q then some (a == some true) else none, if q then none else some true⟩

/-- After one step, `randWalkTM` has moved its work head to cell `1`. -/
theorem randWalkTM_runFrom_one (x τ ρ : List Bool) :
    randWalkTM.runFrom (randomizedStart randWalkTM.q₀ x τ ρ) 1 =
      { wordsCfg x (some true) (Fin.cons τ (Fin.cons ρ fun _ ↦ [])) [] with
        workTapePos := ![0, 0, 1] } := by
  rw [MultiTapeTM.runFrom_succ, runFrom_zero, randWalkTM, step_ofTr]
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_
  · simp [stepWith]
  · simp [stepWith]
  · rfl
  · funext i
    fin_cases i <;> simp [stepWith]
  · simp [stepWith]

/-- After two steps, `randWalkTM` has moved its work head to cell `2` and is halted with the
answer as output, its catalytic and random tapes untouched. -/
theorem randWalkTM_runFrom_two (x τ ρ : List Bool) :
    randWalkTM.runFrom (randomizedStart randWalkTM.q₀ x τ ρ) 2 =
      { wordsCfg x none (Fin.cons τ (Fin.cons ρ fun _ ↦ [])) [x.head? == some true] with
        workTapePos := ![0, 0, 2] } := by
  rw [MultiTapeTM.runFrom_succ, randWalkTM_runFrom_one, randWalkTM, step_ofTr]
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_
  · simp [stepWith]
  · simp [stepWith]
  · rfl
  · funext i
    fin_cases i <;> simp [stepWith]
  · simp [stepWith, inputSymbol_of_inputPos_eq_one]

/-- The configuration of `randWalkTM` after any number of steps: the start configuration, the one
after one step, or the halted one after two steps. -/
theorem randWalkTM_runFrom (x τ ρ : List Bool) (j : ℕ) :
    randWalkTM.runFrom (randomizedStart randWalkTM.q₀ x τ ρ) j =
        randomizedStart randWalkTM.q₀ x τ ρ ∨
      randWalkTM.runFrom (randomizedStart randWalkTM.q₀ x τ ρ) j =
        { wordsCfg x (some true) (Fin.cons τ (Fin.cons ρ fun _ ↦ [])) [] with
          workTapePos := ![0, 0, 1] } ∨
      randWalkTM.runFrom (randomizedStart randWalkTM.q₀ x τ ρ) j =
        { wordsCfg x none (Fin.cons τ (Fin.cons ρ fun _ ↦ [])) [x.head? == some true] with
          workTapePos := ![0, 0, 2] } := by
  rcases j with _ | _ | j
  · exact .inl rfl
  · exact .inr (.inl (randWalkTM_runFrom_one x τ ρ))
  · rw [MultiTapeTM.runFrom_eq_of_halt _ _ (by omega : 2 ≤ j + 1 + 1)
      (by rw [randWalkTM_runFrom_two]; rfl), randWalkTM_runFrom_two]
    exact .inr (.inr rfl)

/-- From every catalytic content `τ` and every random string `ρ`, the run of `randWalkTM` is a
zero-error run with answer `startsWithTrue x`, in every work space `s ≥ 3`, with catalytic space
`τ.length` and two steps: its work head visits the cells `0`, `1` and `2`, and its random head
stays on cell `0`. -/
theorem randWalkTM_runsZeroError {s : ℕ} (hs : 3 ≤ s) (x τ ρ : List Bool) :
    RunsZeroError randWalkTM s τ.length x τ ρ 2 (startsWithTrue x) where
  halted := by rw [randWalkTM_runFrom_two]; rfl
  answers := by rw [randWalkTM_runFrom_two]; exact .inl rfl
  restores := by rw [randWalkTM_runFrom_two]; rfl
  work_space p hp := by
    rw [Fin.sum_univ_one]
    refine (p.spaceUsedByTape_le_card (S := {0, 1, 2}) ?_).trans (Finset.card_le_three.trans hs)
    rintro c ⟨n, rfl⟩
    rw [MultiTapeTM.runPath_apply_eq_runFrom, hp]
    rcases randWalkTM_runFrom x τ ρ n with h | h | h <;> rw [h] <;> simp
  catalytic_tape j := by
    rcases randWalkTM_runFrom x τ ρ j with h | h | h <;> rw [h] <;>
      exact ⟨⟨τ, rfl, rfl⟩, by simp, by simp⟩
  random_read_only j := by
    rcases randWalkTM_runFrom x τ ρ j with h | h | h <;> rw [h] <;> rfl
  random_one_way j := by
    rcases randWalkTM_runFrom x τ ρ j with h | h | h <;>
      rcases randWalkTM_runFrom x τ ρ (j + 1) with h' | h' | h' <;> rw [h, h'] <;> simp

/-- `randWalkTM` visits three cells of its work tape (tape `2`), so on every input, catalytic
content and random string, whatever the catalytic space, the number of steps and the answer, it
has no zero-error run in work space `2`: the work tape is charged, not the random tape, whose head
stays on one cell. -/
theorem randWalkTM_not_runsZeroError_two (c T : ℕ) (x τ ρ : List Bool) (b : Bool) :
    ¬ RunsZeroError randWalkTM 2 c x τ ρ T b := by
  intro h
  have hp := h.work_space
    (MultiTapeNTM.RunPath.ofDeterministic randWalkTM (randomizedStart randWalkTM.q₀ x τ ρ) 2) rfl
  rw [Fin.sum_univ_one] at hp
  have hsub : ({0, 1, 2} : Finset ℤ) ⊆ MultiTapeNTM.RunPath.visitedByTapeHead
      (MultiTapeNTM.RunPath.ofDeterministic randWalkTM (randomizedStart randWalkTM.q₀ x τ ρ) 2)
      (0 : Fin 1).succ.succ := by
    intro z hz
    rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨_, ⟨0, rfl⟩, rfl⟩
    · refine ⟨_, ⟨1, rfl⟩, ?_⟩
      change (randWalkTM.runFrom (randomizedStart randWalkTM.q₀ x τ ρ) 1).workTapePos 2 = 1
      rw [randWalkTM_runFrom_one]
      rfl
    · refine ⟨_, ⟨2, rfl⟩, ?_⟩
      change (randWalkTM.runFrom (randomizedStart randWalkTM.q₀ x τ ρ) 2).workTapePos 2 = 2
      rw [randWalkTM_runFrom_two]
      rfl
  have h3 : ({0, 1, 2} : Finset ℤ).card = 3 := rfl
  have := Finset.card_le_card hsub
  unfold MultiTapeNTM.RunPath.spaceUsedByTape at hp
  omega

/-- With the work-space bound `3 ⌊log₂ (n + 1)⌋ + 3`, at least `3`, catalytic space `n^3` and two
random bits, `randWalkTM` puts `startsWithTrue` in `CZPLP`: it never outputs `⊥`. -/
example : startsWithTrue ∈ CZPLP := by
  refine ⟨3, Polynomial.C 2, 1, Bool, inferInstance, randWalkTM, ?_⟩
  have h : (fun n : ℕ ↦ (Polynomial.C 2 : Polynomial ℕ).eval n) = fun _ ↦ 2 :=
    funext fun _ ↦ Polynomial.eval_C
  rw [h]
  intro x τ
  refine ⟨fun ρ ↦ ?_, ?_⟩
  · have hrun := randWalkTM_runsZeroError (s := 3 * Nat.log 2 (x.length + 1) + 3) (by omega) x
      (List.ofFn τ) (List.ofFn ρ)
    rw [List.length_ofFn] at hrun
    exact hrun
  · change 2 * Set.ncard {ρ : Fin 2 → Bool | _} ≤ 2 ^ 2
    simp [randWalkTM_runFrom_two]

/-! ### Moving the catalytic and random heads -/

/-- Move the catalytic head left, onto cell `-1` before the catalytic tape, output whether the
first input bit is `true`, and halt. Nothing is written. -/
noncomputable def edgeTM : MultiTapeTM 1 Bool Unit :=
  MultiTapeTM.ofTr () fun _ a _ ↦ ⟨0, fun _ ↦ (none, -1), some (a == some true), none⟩

/-- After one step, `edgeTM` is halted with the answer as output, its catalytic head on cell `-1`
and its catalytic tape untouched. -/
theorem edgeTM_runFrom_one (x τ : List Bool) :
    edgeTM.runFrom (catalyticStart edgeTM.q₀ x τ) 1 =
      { wordsCfg x none (Fin.cons τ fun _ ↦ []) [x.head? == some true] with
        workTapePos := fun _ ↦ -1 } := by
  rw [MultiTapeTM.runFrom_succ, runFrom_zero, edgeTM, step_ofTr]
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_
  · simp [stepWith]
  · simp [stepWith]
  · rfl
  · funext i
    simp [stepWith]
  · simp [stepWith, inputSymbol_of_inputPos_eq_one]

/-- From every catalytic content `τ`, `edgeTM` runs catalytically, in any work space, with
catalytic space `τ.length`, and is halted with output `[x.head? == some true]` after one step: the
catalytic head may move, onto cell `-1`. -/
theorem edgeTM_runsCatalytically (s : ℕ) (x τ : List Bool) :
    RunsCatalytically edgeTM s τ.length x τ 1 [x.head? == some true] where
  halted := by rw [edgeTM_runFrom_one]; rfl
  output_eq := by rw [edgeTM_runFrom_one]; rfl
  restores := by rw [edgeTM_runFrom_one]; rfl
  work_space _ _ := by simp
  catalytic_tape j := by
    rcases j with _ | j
    · exact ⟨⟨τ, rfl, rfl⟩, by simp, by simp⟩
    · rw [MultiTapeTM.runFrom_eq_of_halt _ _ (by omega : 1 ≤ j + 1)
        (by rw [edgeTM_runFrom_one]; rfl), edgeTM_runFrom_one]
      exact ⟨⟨τ, rfl, rfl⟩, le_rfl, by simp⟩

/-- Move the random head (tape `1`) right, output whether the first input bit is `true`, and halt.
Nothing is written. -/
noncomputable def skipTM : MultiTapeTM 2 Bool Unit :=
  MultiTapeTM.ofTr () fun _ a _ ↦
    ⟨0, fun i ↦ (none, (![0, 1] : Fin 2 → SignType) i), some (a == some true), none⟩

/-- After any positive number of steps, `skipTM` is halted with the answer as output, its random
head on cell `1` and its catalytic and random tapes untouched. -/
theorem skipTM_runFrom_succ (x τ ρ : List Bool) (j : ℕ) :
    skipTM.runFrom (randomizedStart skipTM.q₀ x τ ρ) (j + 1) =
      { wordsCfg x none (Fin.cons τ (Fin.cons ρ fun _ ↦ [])) [x.head? == some true] with
        workTapePos := ![0, 1] } := by
  have h1 : skipTM.runFrom (randomizedStart skipTM.q₀ x τ ρ) 1 =
      { wordsCfg x none (Fin.cons τ (Fin.cons ρ fun _ ↦ [])) [x.head? == some true] with
        workTapePos := ![0, 1] } := by
    rw [MultiTapeTM.runFrom_succ, runFrom_zero, skipTM, step_ofTr]
    refine Cfg.ext ?_ ?_ ?_ ?_ ?_
    · simp [stepWith]
    · simp [stepWith]
    · rfl
    · funext i
      fin_cases i <;> simp [stepWith]
    · simp [stepWith, inputSymbol_of_inputPos_eq_one]
  rw [MultiTapeTM.runFrom_eq_of_halt _ _ (by omega : 1 ≤ j + 1) (by rw [h1]; rfl), h1]

/-- From every catalytic content `τ` and random string `ρ`, the run of `skipTM` is a zero-error
run with answer `startsWithTrue x`, in any work space, with catalytic space `τ.length` and one
step: the random head may move right. -/
theorem skipTM_runsZeroError (s : ℕ) (x τ ρ : List Bool) :
    RunsZeroError skipTM s τ.length x τ ρ 1 (startsWithTrue x) where
  halted := by rw [skipTM_runFrom_succ]; rfl
  answers := by rw [skipTM_runFrom_succ]; exact .inl rfl
  restores := by rw [skipTM_runFrom_succ]; rfl
  work_space _ _ := by simp
  catalytic_tape j := by
    rcases j with _ | j
    · exact ⟨⟨τ, rfl, rfl⟩, by simp, by simp⟩
    · rw [skipTM_runFrom_succ]
      exact ⟨⟨τ, rfl, rfl⟩, by simp, by simp⟩
  random_read_only j := by
    rcases j with _ | j
    · rfl
    · rw [skipTM_runFrom_succ]
      rfl
  random_one_way j := by
    rcases j with _ | j
    · rw [skipTM_runFrom_succ]
      simp
    · rw [skipTM_runFrom_succ, skipTM_runFrom_succ]

/-- `flipTwiceTM` is still running after one step, so whatever the catalytic space it is not
halted within one step from every catalytic content: the step bound is enforced. -/
example (c : ℕ → ℕ) : ¬ CatalyticTimeBoundedBy flipTwiceTM c fun _ ↦ 1 := by
  intro h
  have h1 := h [] fun _ ↦ false
  rw [flipTwiceTM_runFrom_one] at h1
  exact absurd h1 (by simp)

/-! ### Crossing the catalytic tape -/

/-- Move the catalytic head right while it reads a bit; on the first blank, output whether the
first input bit is `true` and halt. Nothing is written. -/
noncomputable def scanTM : MultiTapeTM 1 Bool Unit :=
  MultiTapeTM.ofTr () fun _ a w ↦
    if w 0 = none then ⟨0, fun _ ↦ (none, 0), some (a == some true), none⟩
    else ⟨0, fun _ ↦ (none, 1), none, some ()⟩

/-- After `j ≤ τ.length` steps, `scanTM` is running, with its catalytic head on cell `j` and its
tapes as they started. -/
theorem scanTM_runFrom_of_le (x τ : List Bool) {j : ℕ} (hj : j ≤ τ.length) :
    scanTM.runFrom (catalyticStart scanTM.q₀ x τ) j =
      { wordsCfg x (some ()) (Fin.cons τ fun _ ↦ []) [] with workTapePos := fun _ ↦ j } := by
  induction j with
  | zero =>
    rw [runFrom_zero]
    refine Cfg.ext rfl rfl rfl ?_ rfl
    funext i
    simp
  | succ j ih =>
    have hj' : j < τ.length := hj
    rw [MultiTapeTM.runFrom_succ, ih (by omega), scanTM, step_ofTr]
    refine Cfg.ext ?_ ?_ ?_ ?_ ?_
    · simp [stepWith, Cfg.workTapeSymbols, tapeOfList_ofNat, hj']
    · simp [stepWith, Cfg.workTapeSymbols, tapeOfList_ofNat, hj']
    · funext i
      simp [stepWith, Cfg.workTapeSymbols, tapeOfList_ofNat, hj']
    · funext i
      simp [stepWith, Cfg.workTapeSymbols, tapeOfList_ofNat, hj']
    · simp [stepWith, Cfg.workTapeSymbols, tapeOfList_ofNat, hj']

/-- After `τ.length + 1` steps, `scanTM` is halted with the answer as output, its catalytic head on
the end cell `τ.length` and its tapes as they started. -/
theorem scanTM_runFrom_length_succ (x τ : List Bool) :
    scanTM.runFrom (catalyticStart scanTM.q₀ x τ) (τ.length + 1) =
      { wordsCfg x none (Fin.cons τ fun _ ↦ []) [x.head? == some true] with
        workTapePos := fun _ ↦ τ.length } := by
  rw [MultiTapeTM.runFrom_succ, scanTM_runFrom_of_le x τ le_rfl, scanTM, step_ofTr]
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_
  · simp [stepWith, Cfg.workTapeSymbols, tapeOfList_ofNat]
  · simp [stepWith, Cfg.workTapeSymbols, tapeOfList_ofNat]
  · funext i
    simp [stepWith, Cfg.workTapeSymbols, tapeOfList_ofNat]
    rfl
  · funext i
    simp [stepWith, Cfg.workTapeSymbols, tapeOfList_ofNat]
  · simp [stepWith, Cfg.workTapeSymbols, tapeOfList_ofNat, inputSymbol_of_inputPos_eq_one]

/-- From every catalytic content `τ`, `scanTM` runs catalytically, in any work space, with
catalytic space `τ.length` and `τ.length + 1` steps, and is halted with output
`[x.head? == some true]`: its catalytic head visits every cell `0, …, τ.length` of the catalytic
tape, the end cell included. -/
theorem scanTM_runsCatalytically (s : ℕ) (x τ : List Bool) :
    RunsCatalytically scanTM s τ.length x τ (τ.length + 1) [x.head? == some true] where
  halted := by rw [scanTM_runFrom_length_succ]; rfl
  output_eq := by rw [scanTM_runFrom_length_succ]; rfl
  restores := by rw [scanTM_runFrom_length_succ]; rfl
  work_space _ _ := by simp
  catalytic_tape j := by
    rcases le_or_gt j τ.length with hj | hj
    · rw [scanTM_runFrom_of_le x τ hj]
      exact ⟨⟨τ, rfl, rfl⟩, by dsimp only; omega, by dsimp only; omega⟩
    · rw [MultiTapeTM.runFrom_eq_of_halt _ _ hj (by rw [scanTM_runFrom_length_succ]; rfl),
        scanTM_runFrom_length_succ]
      exact ⟨⟨τ, rfl, rfl⟩, by dsimp only; omega, le_rfl⟩

/-- With catalytic space `n`, the length of the input, `scanTM` is halted after `n + 1` steps from
every catalytic content. -/
theorem scanTM_catalyticTimeBoundedBy :
    CatalyticTimeBoundedBy scanTM (fun n ↦ n) fun n ↦ n + 1 := by
  intro x τ
  have h := (scanTM_runsCatalytically 0 x (List.ofFn τ)).halted
  rwa [List.length_ofFn] at h

/-- With catalytic space `n` and step bound `n + 1`, `scanTM` puts `startsWithTrue` in `CLP`: its
catalytic head crosses the whole catalytic tape. -/
example : startsWithTrue ∈ CLP := by
  refine ⟨1, Polynomial.X + 1, 0, Unit, inferInstance, scanTM, fun x τ ↦ ⟨x.length ^ 1 + 1, ?_⟩,
    fun x τ ↦ ?_⟩
  · have h := scanTM_runsCatalytically (1 * Nat.log 2 (x.length + 1) + 1) x (List.ofFn τ)
    rw [List.length_ofFn] at h
    exact h
  · have h := (scanTM_runsCatalytically 0 x (List.ofFn τ)).halted
    rw [List.length_ofFn] at h
    simpa using h

/-- From a catalytic content of length `n`, `scanTM` is still running after `n` steps, so with
catalytic space `n`, the length of the input, no constant step bound holds for it. -/
example (t : ℕ) : ¬ CatalyticTimeBoundedBy scanTM (fun n ↦ n) fun _ ↦ t := by
  intro h
  have ht := h (List.replicate t false) fun _ ↦ false
  rw [scanTM_runFrom_of_le _ _ (by simp)] at ht
  exact absurd ht (by simp)

/-! ### Randomized machines that break a catalytic constraint -/

/-- Move the catalytic head left twice, onto cell `-2`, then halt with no output (`⊥`). Nothing is
written and the random head stays put. -/
noncomputable def leftTM : MultiTapeTM 2 Bool Bool :=
  MultiTapeTM.ofTr false fun q _ _ ↦
    ⟨0, fun i ↦ (none, if i = 0 then -1 else 0), none, if q then none else some true⟩

/-- After two steps, `leftTM` has its catalytic head on cell `-2`. -/
theorem leftTM_workTapePos_two (x τ ρ : List Bool) :
    (leftTM.runFrom (randomizedStart leftTM.q₀ x τ ρ) 2).workTapePos 0 = -2 := by
  rw [MultiTapeTM.runFrom_succ, MultiTapeTM.runFrom_succ, runFrom_zero, leftTM, step_ofTr,
    step_ofTr]
  simp [stepWith]

/-- `leftTM` writes nothing, but after two steps its catalytic head is on cell `-2`, before cell
`-1`: on every input, catalytic content and random string, whatever the work space, the catalytic
space, the number of steps and the answer, its run is not a zero-error run. -/
example (s c T : ℕ) (x τ ρ : List Bool) (b : Bool) : ¬ RunsZeroError leftTM s c x τ ρ T b := by
  intro h
  obtain ⟨-, hlo, -⟩ := h.catalytic_tape 2
  rw [leftTM_workTapePos_two] at hlo
  omega

/-- Negate the catalytic bit under the head and halt with no output (`⊥`). The random tape is
never written and no head moves. -/
noncomputable def flipRandTM : MultiTapeTM 2 Bool Unit :=
  MultiTapeTM.ofTr () fun _ _ w ↦
    ⟨0, fun i ↦ (if i = 0 then flipCell (w 0) else none, 0), none, none⟩

/-- One step of `flipRandTM` from a nonempty catalytic content negates its first bit and halts. -/
theorem flipRandTM_step (x : List Bool) (b : Bool) (l ρ : List Bool) :
    flipRandTM.step (randomizedStart flipRandTM.q₀ x (b :: l) ρ) =
      wordsCfg x none (Fin.cons ((!b) :: l) (Fin.cons ρ fun _ ↦ [])) [] := by
  rw [flipRandTM, step_ofTr]
  refine Cfg.ext rfl ?_ ?_ ?_ rfl
  · simp [stepWith]
  · funext i
    fin_cases i
    · exact update_tapeOfList_cons b (!b) l
    · rfl
  · funext i
    simp [stepWith]

/-- `flipRandTM` does not restore a nonempty catalytic content: on every input and random string,
whatever the work space, the catalytic space, the number of steps and the answer, its run from
`b :: l` is not a zero-error run. -/
example (s c T : ℕ) (x : List Bool) (b : Bool) (l ρ : List Bool) (a : Bool) :
    ¬ RunsZeroError flipRandTM s c x (b :: l) ρ T a := by
  intro h
  have hrestore := h.restores
  rcases T with _ | T
  · exact absurd h.halted (by simp [randomizedStart])
  · rw [runFrom_succ', flipRandTM_step, runFrom_of_halted rfl] at hrestore
    have h0 := congrFun hrestore 0
    simp [tapeOfList_zero] at h0

/-- Blank the catalytic cell under the head, remembering its content in the state; then write the
content back and halt with no output (`⊥`). The random tape is never written and no head moves. -/
noncomputable def blankRandTM : MultiTapeTM 2 Bool (Option (Option Bool)) :=
  MultiTapeTM.ofTr none fun q _ w ↦
    match q with
    | none => ⟨0, fun i ↦ (if i = 0 then some none else none, 0), none, some (some (w 0))⟩
    | some b => ⟨0, fun i ↦ (if i = 0 then some b else none, 0), none, none⟩

/-- `blankRandTM` restores its catalytic tape after two steps, but after one step its catalytic
cell is blank. So from a one-bit catalytic content, on every input and random string and whatever
the work space, the catalytic space, the number of steps and the answer, its run is not a
zero-error run. -/
example (x : List Bool) (b : Bool) (ρ : List Bool) :
    (blankRandTM.runFrom (randomizedStart blankRandTM.q₀ x [b] ρ) 2).workTapes 0 =
        tapeOfList [b] ∧
      ∀ s c T a, ¬ RunsZeroError blankRandTM s c x [b] ρ T a := by
  have h1 : blankRandTM.runFrom (randomizedStart blankRandTM.q₀ x [b] ρ) 1 =
      wordsCfg x (some (some (some b))) (Fin.cons [] (Fin.cons ρ fun _ ↦ [])) [] := by
    rw [MultiTapeTM.runFrom_succ, runFrom_zero, blankRandTM, step_ofTr]
    refine Cfg.ext rfl rfl ?_ ?_ rfl
    · funext i z
      fin_cases i
      · rcases z with (_ | n) | n <;> rfl
      · rfl
    · funext i
      simp [stepWith]
  refine ⟨?_, fun s c T a h ↦ ?_⟩
  · rw [MultiTapeTM.runFrom_succ, h1, blankRandTM, step_ofTr]
    funext z
    rcases z with (_ | n) | n <;> rfl
  · obtain ⟨⟨w, hw, htape⟩, -⟩ := h.catalytic_tape 0
    obtain ⟨⟨v, hv, htape'⟩, -⟩ := h.catalytic_tape 1
    rw [h1] at htape'
    have hb : tapeOfList [b] = tapeOfList w := htape
    have hnil : tapeOfList [] = tapeOfList v := htape'
    rw [← tapeOfList_injective hb] at hw
    rw [← tapeOfList_injective hnil] at hv
    simp at hw hv
    omega

/-! ### Writing outside the catalytic tape -/

/-- Move the catalytic head left, onto cell `-1`, and go to state `some false`; there, write
`true` into cell `-1` and go to state `some true`; there, blank cell `-1` again and halt. -/
noncomputable def scrawlTM : MultiTapeTM 1 Bool (Option Bool) :=
  MultiTapeTM.ofTr none fun q _ _ ↦
    match q with
    | none => ⟨0, fun _ ↦ (none, -1), none, some (some false)⟩
    | some false => ⟨0, fun _ ↦ (some (some true), 0), none, some (some true)⟩
    | some true => ⟨0, fun _ ↦ (some none, 0), none, none⟩

/-- `scrawlTM` blanks cell `-1` again before it halts, so its catalytic tape is restored, but after
two steps cell `-1`, before the catalytic tape, holds a bit. So on every input and catalytic
content, whatever the work space, the catalytic space, the number of steps and the output, its run
is not a catalytic run. -/
example (x τ : List Bool) :
    (scrawlTM.runFrom (catalyticStart scrawlTM.q₀ x τ) 3).workTapes 0 = tapeOfList τ ∧
      ∀ s c T o, ¬ RunsCatalytically scrawlTM s c x τ T o := by
  have h1 : scrawlTM.runFrom (catalyticStart scrawlTM.q₀ x τ) 1 =
      ⟨some (some false), 1, fun _ ↦ tapeOfList τ, fun _ ↦ -1, []⟩ := by
    rw [MultiTapeTM.runFrom_succ, runFrom_zero, scrawlTM, step_ofTr]
    refine Cfg.ext ?_ ?_ ?_ ?_ ?_
    · simp [stepWith]
    · simp [stepWith]
    · funext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rfl
    · funext i
      simp [stepWith]
    · simp [stepWith]
  have h2 : scrawlTM.runFrom (catalyticStart scrawlTM.q₀ x τ) 2 =
      ⟨some (some true), 1, fun _ ↦ Function.update (tapeOfList τ) (-1) (some true),
        fun _ ↦ -1, []⟩ := by
    rw [MultiTapeTM.runFrom_succ, h1, scrawlTM, step_ofTr]
    refine Cfg.ext ?_ ?_ ?_ ?_ ?_
    · simp [stepWith]
    · simp [stepWith]
    · funext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rfl
    · funext i
      simp [stepWith]
    · simp [stepWith]
  refine ⟨?_, fun s c T o h ↦ ?_⟩
  · rw [MultiTapeTM.runFrom_succ, h2, scrawlTM, step_ofTr]
    funext z
    by_cases hz : z = -1
    · subst hz
      rfl
    · simp [stepWith, hz]
  · obtain ⟨⟨w, -, htape⟩, -⟩ := h.catalytic_tape 2
    rw [h2] at htape
    have hm := congrFun htape (-1)
    have hw : tapeOfList w (-1) = none := rfl
    rw [hw] at hm
    simp at hm

/-! ### Changing the catalytic tape in a zero-error run -/

/-- In state `false`, negate the catalytic bit under the head and go to state `true`; in state
`true`, negate it again, output whether the first input bit is `true`, and halt. The random tape
is never written and no head moves. -/
noncomputable def flipTwiceRandTM : MultiTapeTM 2 Bool Bool :=
  MultiTapeTM.ofTr false fun q a w ↦
    ⟨0, fun i ↦ (if i = 0 then flipCell (w 0) else none, 0),
      if q then some (a == some true) else none, if q then none else some true⟩

/-- One step of `flipTwiceRandTM` negates the first catalytic bit, and in state `true` it also
outputs the answer and halts. -/
theorem flipTwiceRandTM_step (x τ ρ : List Bool) (q : Bool) (out : List Bool) :
    flipTwiceRandTM.step (wordsCfg x (some q) (Fin.cons τ (Fin.cons ρ fun _ ↦ [])) out) =
      wordsCfg x (if q then none else some true) (Fin.cons (flipHead τ) (Fin.cons ρ fun _ ↦ []))
        (out ++ if q then [x.head? == some true] else []) := by
  rw [flipTwiceRandTM, step_ofTr]
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_
  · simp [stepWith]
  · simp [stepWith]
  · funext i
    fin_cases i
    · cases τ with
      | nil => rfl
      | cons b l => exact update_tapeOfList_cons b (!b) l
    · rfl
  · funext i
    simp [stepWith]
  · cases q <;> simp [stepWith, inputSymbol_of_inputPos_eq_one]

/-- After one step, `flipTwiceRandTM` holds `τ` with its first bit negated. -/
theorem flipTwiceRandTM_runFrom_one (x τ ρ : List Bool) :
    flipTwiceRandTM.runFrom (randomizedStart flipTwiceRandTM.q₀ x τ ρ) 1 =
      wordsCfg x (some true) (Fin.cons (flipHead τ) (Fin.cons ρ fun _ ↦ [])) [] := by
  rw [MultiTapeTM.runFrom_succ, runFrom_zero]
  change flipTwiceRandTM.step (wordsCfg x (some false) _ []) = _
  rw [flipTwiceRandTM_step]
  simp

/-- After two steps, `flipTwiceRandTM` is halted with `τ` restored and the answer as output. -/
theorem flipTwiceRandTM_runFrom_two (x τ ρ : List Bool) :
    flipTwiceRandTM.runFrom (randomizedStart flipTwiceRandTM.q₀ x τ ρ) 2 =
      wordsCfg x none (Fin.cons τ (Fin.cons ρ fun _ ↦ [])) [x.head? == some true] := by
  rw [MultiTapeTM.runFrom_succ, flipTwiceRandTM_runFrom_one, flipTwiceRandTM_step]
  simp

/-- From every catalytic content `τ` and random string `ρ`, the run of `flipTwiceRandTM` is a
zero-error run with answer `startsWithTrue x`, in any work space, with catalytic space `τ.length`
and two steps: a zero-error run may change its catalytic tape, as long as it restores it. -/
theorem flipTwiceRandTM_runsZeroError (s : ℕ) (x τ ρ : List Bool) :
    RunsZeroError flipTwiceRandTM s τ.length x τ ρ 2 (startsWithTrue x) where
  halted := by rw [flipTwiceRandTM_runFrom_two]; rfl
  answers := by rw [flipTwiceRandTM_runFrom_two]; exact .inl rfl
  restores := by rw [flipTwiceRandTM_runFrom_two]; rfl
  work_space _ _ := by simp
  catalytic_tape j := by
    rcases j with _ | _ | j
    · exact ⟨⟨τ, rfl, rfl⟩, by simp, by simp⟩
    · rw [flipTwiceRandTM_runFrom_one]
      exact ⟨⟨flipHead τ, by simp, rfl⟩, by simp, by simp⟩
    · rw [MultiTapeTM.runFrom_eq_of_halt _ _ (by omega : 2 ≤ j + 1 + 1)
        (by rw [flipTwiceRandTM_runFrom_two]; rfl), flipTwiceRandTM_runFrom_two]
      exact ⟨⟨τ, rfl, rfl⟩, by simp, by simp⟩
  random_read_only j := by
    rcases j with _ | _ | j
    · rfl
    · rw [flipTwiceRandTM_runFrom_one]
      rfl
    · rw [MultiTapeTM.runFrom_eq_of_halt _ _ (by omega : 2 ≤ j + 1 + 1)
        (by rw [flipTwiceRandTM_runFrom_two]; rfl), flipTwiceRandTM_runFrom_two]
      rfl
  random_one_way j := by
    have hpos : ∀ n : ℕ,
        (flipTwiceRandTM.runFrom (randomizedStart flipTwiceRandTM.q₀ x τ ρ) n).workTapePos 1 =
          0 := by
      intro n
      rcases n with _ | _ | n
      · rfl
      · rw [flipTwiceRandTM_runFrom_one]
        rfl
      · rw [MultiTapeTM.runFrom_eq_of_halt _ _ (by omega : 2 ≤ n + 1 + 1)
          (by rw [flipTwiceRandTM_runFrom_two]; rfl), flipTwiceRandTM_runFrom_two]
        rfl
    rw [hpos, hpos]

/-! ### Halted after more steps than needed -/

/-- `flipTwiceTM` stays halted once it has halted, so its run is also a catalytic run with any
number of steps from two on. -/
example (s T : ℕ) (x τ : List Bool) :
    RunsCatalytically flipTwiceTM s τ.length x τ (T + 2) [x.head? == some true] := by
  have h := flipTwiceTM_runsCatalytically s x τ
  have hT : flipTwiceTM.runFrom (catalyticStart flipTwiceTM.q₀ x τ) (T + 2) =
      flipTwiceTM.runFrom (catalyticStart flipTwiceTM.q₀ x τ) 2 :=
    MultiTapeTM.runFrom_eq_of_halt _ _ (by omega) h.halted
  exact ⟨hT ▸ h.halted, hT ▸ h.output_eq, hT ▸ h.restores, h.work_space, h.catalytic_tape⟩

/-- `flipTwiceTM` is halted after every number of steps from two on, so every step bound of at
least two holds for it. -/
example (c t : ℕ → ℕ) (ht : ∀ n, 2 ≤ t n) : CatalyticTimeBoundedBy flipTwiceTM c t := by
  intro x τ
  rw [MultiTapeTM.runFrom_eq_of_halt _ _ (ht x.length) (by rw [flipTwiceTM_runFrom_two]; rfl),
    flipTwiceTM_runFrom_two]
  rfl

/-- `coinTM` stays halted once it has halted, so with one random bit its run is also a zero-error
run with any positive number of steps. -/
example (s T : ℕ) (x τ : List Bool) (ρ : Bool) :
    RunsZeroError coinTM s τ.length x τ [ρ] (T + 1) (startsWithTrue x) := by
  have h := coinTM_runsZeroError s x τ ρ
  have hT : coinTM.runFrom (randomizedStart coinTM.q₀ x τ [ρ]) (T + 1) =
      coinTM.runFrom (randomizedStart coinTM.q₀ x τ [ρ]) 1 :=
    MultiTapeTM.runFrom_eq_of_halt _ _ (by omega) h.halted
  exact ⟨hT ▸ h.halted, hT ▸ h.answers, hT ▸ h.restores, h.work_space, h.catalytic_tape,
    h.random_read_only, h.random_one_way⟩

/-! ### Work space summed over the work tapes -/

/-- Move the heads of both work tapes (tapes `1` and `2`) right, output whether the first input bit
is `true`, and halt. Nothing is written and the catalytic head never moves. -/
noncomputable def twoWalkTM : MultiTapeTM 3 Bool Unit :=
  MultiTapeTM.ofTr () fun _ a _ ↦
    ⟨0, fun i ↦ (none, (![0, 1, 1] : Fin 3 → SignType) i), some (a == some true), none⟩

/-- After one step, `twoWalkTM` is halted with the answer as output and both work heads on
cell `1`. -/
theorem twoWalkTM_runFrom_one (x τ : List Bool) :
    twoWalkTM.runFrom (catalyticStart twoWalkTM.q₀ x τ) 1 =
      { wordsCfg x none (Fin.cons τ fun _ ↦ []) [x.head? == some true] with
        workTapePos := ![0, 1, 1] } := by
  rw [MultiTapeTM.runFrom_succ, runFrom_zero, twoWalkTM, step_ofTr]
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_
  · simp [stepWith]
  · simp [stepWith]
  · rfl
  · funext i
    fin_cases i <;> simp [stepWith]
  · simp [stepWith, inputSymbol_of_inputPos_eq_one]

/-- The configuration of `twoWalkTM` after any number of steps: the start configuration, or the
halted one. -/
theorem twoWalkTM_runFrom (x τ : List Bool) (j : ℕ) :
    twoWalkTM.runFrom (catalyticStart twoWalkTM.q₀ x τ) j = catalyticStart twoWalkTM.q₀ x τ ∨
      twoWalkTM.runFrom (catalyticStart twoWalkTM.q₀ x τ) j =
        { wordsCfg x none (Fin.cons τ fun _ ↦ []) [x.head? == some true] with
          workTapePos := ![0, 1, 1] } := by
  rcases j with _ | j
  · exact .inl rfl
  · rw [MultiTapeTM.runFrom_eq_of_halt _ _ (by omega : 1 ≤ j + 1)
      (by rw [twoWalkTM_runFrom_one]; rfl), twoWalkTM_runFrom_one]
    exact .inr rfl

/-- From every catalytic content `τ`, `twoWalkTM` runs catalytically in work space `4`, with
catalytic space `τ.length` and one step: each of its two work heads visits the cells `0` and
`1`. -/
theorem twoWalkTM_runsCatalytically (x τ : List Bool) :
    RunsCatalytically twoWalkTM 4 τ.length x τ 1 [x.head? == some true] where
  halted := by rw [twoWalkTM_runFrom_one]; rfl
  output_eq := by rw [twoWalkTM_runFrom_one]; rfl
  restores := by rw [twoWalkTM_runFrom_one]; rfl
  work_space p hp := by
    rw [Fin.sum_univ_two]
    have hle : ∀ i : Fin 2, p.spaceUsedByTape i.succ ≤ 2 := by
      intro i
      refine (p.spaceUsedByTape_le_card (S := {0, 1}) ?_).trans Finset.card_le_two
      rintro c ⟨n, rfl⟩
      rw [MultiTapeTM.runPath_apply_eq_runFrom, hp]
      rcases twoWalkTM_runFrom x τ n with h | h <;> rw [h] <;> fin_cases i <;> simp
    have h0 := hle 0
    have h1 := hle 1
    omega
  catalytic_tape j := by
    rcases twoWalkTM_runFrom x τ j with h | h <;> rw [h] <;>
      exact ⟨⟨τ, rfl, rfl⟩, by simp, by simp⟩

/-- `twoWalkTM` visits two cells on each of its two work tapes, four cells in all, so it does not
run catalytically in work space `3`, on every input and whatever the catalytic space, the
catalytic content, the number of steps and the output: the work space is summed over the work
tapes. -/
example (c T : ℕ) (x τ o : List Bool) : ¬ RunsCatalytically twoWalkTM 3 c x τ T o := by
  intro h
  have hp := h.work_space
    (MultiTapeNTM.RunPath.ofDeterministic twoWalkTM (catalyticStart twoWalkTM.q₀ x τ) 1) rfl
  rw [Fin.sum_univ_two] at hp
  have hsub : ∀ i : Fin 2, ({0, 1} : Finset ℤ) ⊆ MultiTapeNTM.RunPath.visitedByTapeHead
      (MultiTapeNTM.RunPath.ofDeterministic twoWalkTM (catalyticStart twoWalkTM.q₀ x τ) 1)
      i.succ := by
    intro i z hz
    rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨_, ⟨0, rfl⟩, rfl⟩
    · refine ⟨_, ⟨1, rfl⟩, ?_⟩
      change (twoWalkTM.runFrom (catalyticStart twoWalkTM.q₀ x τ) 1).workTapePos i.succ = 1
      rw [twoWalkTM_runFrom_one]
      fin_cases i <;> rfl
  have h2 : ({0, 1} : Finset ℤ).card = 2 := rfl
  have h0 := Finset.card_le_card (hsub 0)
  have h1 := Finset.card_le_card (hsub 1)
  unfold MultiTapeNTM.RunPath.spaceUsedByTape at hp
  omega

/-- Move the heads of both work tapes (tapes `2` and `3`) right, output whether the first input bit
is `true`, and halt. Nothing is written and the catalytic and random heads never move. -/
noncomputable def twoRandWalkTM : MultiTapeTM 4 Bool Unit :=
  MultiTapeTM.ofTr () fun _ a _ ↦
    ⟨0, fun i ↦ (none, (![0, 0, 1, 1] : Fin 4 → SignType) i), some (a == some true), none⟩

/-- After one step, `twoRandWalkTM` is halted with the answer as output and both work heads on
cell `1`. -/
theorem twoRandWalkTM_runFrom_one (x τ ρ : List Bool) :
    twoRandWalkTM.runFrom (randomizedStart twoRandWalkTM.q₀ x τ ρ) 1 =
      { wordsCfg x none (Fin.cons τ (Fin.cons ρ fun _ ↦ [])) [x.head? == some true] with
        workTapePos := ![0, 0, 1, 1] } := by
  rw [MultiTapeTM.runFrom_succ, runFrom_zero, twoRandWalkTM, step_ofTr]
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_
  · simp [stepWith]
  · simp [stepWith]
  · rfl
  · funext i
    fin_cases i <;> simp [stepWith]
  · simp [stepWith, inputSymbol_of_inputPos_eq_one]

/-- The configuration of `twoRandWalkTM` after any number of steps: the start configuration, or the
halted one. -/
theorem twoRandWalkTM_runFrom (x τ ρ : List Bool) (j : ℕ) :
    twoRandWalkTM.runFrom (randomizedStart twoRandWalkTM.q₀ x τ ρ) j =
        randomizedStart twoRandWalkTM.q₀ x τ ρ ∨
      twoRandWalkTM.runFrom (randomizedStart twoRandWalkTM.q₀ x τ ρ) j =
        { wordsCfg x none (Fin.cons τ (Fin.cons ρ fun _ ↦ [])) [x.head? == some true] with
          workTapePos := ![0, 0, 1, 1] } := by
  rcases j with _ | j
  · exact .inl rfl
  · rw [MultiTapeTM.runFrom_eq_of_halt _ _ (by omega : 1 ≤ j + 1)
      (by rw [twoRandWalkTM_runFrom_one]; rfl), twoRandWalkTM_runFrom_one]
    exact .inr rfl

/-- From every catalytic content `τ` and random string `ρ`, the run of `twoRandWalkTM` is a
zero-error run with answer `startsWithTrue x` in work space `4`, with catalytic space `τ.length`
and one step: each of its two work heads visits the cells `0` and `1`. -/
theorem twoRandWalkTM_runsZeroError (x τ ρ : List Bool) :
    RunsZeroError twoRandWalkTM 4 τ.length x τ ρ 1 (startsWithTrue x) where
  halted := by rw [twoRandWalkTM_runFrom_one]; rfl
  answers := by rw [twoRandWalkTM_runFrom_one]; exact .inl rfl
  restores := by rw [twoRandWalkTM_runFrom_one]; rfl
  work_space p hp := by
    rw [Fin.sum_univ_two]
    have hle : ∀ i : Fin 2, p.spaceUsedByTape i.succ.succ ≤ 2 := by
      intro i
      refine (p.spaceUsedByTape_le_card (S := {0, 1}) ?_).trans Finset.card_le_two
      rintro c ⟨n, rfl⟩
      rw [MultiTapeTM.runPath_apply_eq_runFrom, hp]
      rcases twoRandWalkTM_runFrom x τ ρ n with h | h <;> rw [h] <;> fin_cases i <;> simp
    have h0 := hle 0
    have h1 := hle 1
    omega
  catalytic_tape j := by
    rcases twoRandWalkTM_runFrom x τ ρ j with h | h <;> rw [h] <;>
      exact ⟨⟨τ, rfl, rfl⟩, by simp, by simp⟩
  random_read_only j := by
    rcases twoRandWalkTM_runFrom x τ ρ j with h | h <;> rw [h] <;> rfl
  random_one_way j := by
    rcases twoRandWalkTM_runFrom x τ ρ j with h | h <;>
      rcases twoRandWalkTM_runFrom x τ ρ (j + 1) with h' | h' <;> rw [h, h'] <;> simp

/-- `twoRandWalkTM` visits two cells on each of its two work tapes, four cells in all, so on every
input, catalytic content and random string, whatever the catalytic space, the number of steps and
the answer, it has no zero-error run in work space `3`: the work space is summed over the work
tapes. -/
example (c T : ℕ) (x τ ρ : List Bool) (b : Bool) :
    ¬ RunsZeroError twoRandWalkTM 3 c x τ ρ T b := by
  intro h
  have hp := h.work_space (MultiTapeNTM.RunPath.ofDeterministic twoRandWalkTM
    (randomizedStart twoRandWalkTM.q₀ x τ ρ) 1) rfl
  rw [Fin.sum_univ_two] at hp
  have hsub : ∀ i : Fin 2, ({0, 1} : Finset ℤ) ⊆ MultiTapeNTM.RunPath.visitedByTapeHead
      (MultiTapeNTM.RunPath.ofDeterministic twoRandWalkTM
        (randomizedStart twoRandWalkTM.q₀ x τ ρ) 1) i.succ.succ := by
    intro i z hz
    rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨_, ⟨0, rfl⟩, rfl⟩
    · refine ⟨_, ⟨1, rfl⟩, ?_⟩
      change (twoRandWalkTM.runFrom (randomizedStart twoRandWalkTM.q₀ x τ ρ) 1).workTapePos
        i.succ.succ = 1
      rw [twoRandWalkTM_runFrom_one]
      fin_cases i <;> rfl
  have h2 : ({0, 1} : Finset ℤ).card = 2 := rfl
  have h0 := Finset.card_le_card (hsub 0)
  have h1 := Finset.card_le_card (hsub 1)
  unfold MultiTapeNTM.RunPath.spaceUsedByTape at hp
  omega

/-! ### Every input, catalytic content and random string -/

/-- On the empty input `flipTwiceTM` outputs `[false]`, so it does not compute the constant map
`x ↦ [true]` catalytically, whatever the work space and the catalytic space. -/
example (s c : ℕ → ℕ) : ¬ CatalyticallyComputes flipTwiceTM s c fun _ ↦ [true] := by
  intro h
  obtain ⟨T, hT⟩ := h [] fun _ ↦ false
  rcases T with _ | _ | T
  · exact absurd hT.halted (by simp [catalyticStart])
  · exact absurd hT.halted (by rw [flipTwiceTM_runFrom_one]; simp)
  · have h' := hT.output_eq
    rw [MultiTapeTM.runFrom_eq_of_halt _ _ (by omega : 2 ≤ T + 1 + 1)
      (by rw [flipTwiceTM_runFrom_two]; rfl), flipTwiceTM_runFrom_two] at h'
    simp at h'

/-- Write `false` into the catalytic cell under the head, output whether the first input bit is
`true`, and halt. -/
noncomputable def zeroTM : MultiTapeTM 1 Bool Unit :=
  MultiTapeTM.ofTr () fun _ a _ ↦ ⟨0, fun _ ↦ (some (some false), 0), some (a == some true), none⟩

/-- After one step, `zeroTM` is halted with the answer as output and its first catalytic bit
`false`. -/
theorem zeroTM_runFrom_one (x : List Bool) (b : Bool) (l : List Bool) :
    zeroTM.runFrom (catalyticStart zeroTM.q₀ x (b :: l)) 1 =
      wordsCfg x none (Fin.cons (false :: l) fun _ ↦ []) [x.head? == some true] := by
  rw [MultiTapeTM.runFrom_succ, runFrom_zero, zeroTM, step_ofTr]
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_
  · simp [stepWith]
  · simp [stepWith]
  · funext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact update_tapeOfList_cons b false l
  · funext i
    simp [stepWith]
  · simp [stepWith, inputSymbol_of_inputPos_eq_one]

/-- `zeroTM` does not restore the catalytic content `[true]`, so with catalytic space `1` it
computes no map catalytically, whatever the work space. -/
example (s : ℕ → ℕ) (f : List Bool → List Bool) :
    ¬ CatalyticallyComputes zeroTM s (fun _ ↦ 1) f := by
  intro h
  obtain ⟨T, hT⟩ := h [] fun _ ↦ true
  change RunsCatalytically zeroTM (s 0) 1 [] [true] T (f []) at hT
  have hrestore := hT.restores
  rcases T with _ | T
  · exact absurd hT.halted (by simp [catalyticStart])
  · rw [MultiTapeTM.runFrom_eq_of_halt _ _ (by omega : 1 ≤ T + 1)
      (by rw [zeroTM_runFrom_one]; rfl), zeroTM_runFrom_one] at hrestore
    have h0 := congrFun hrestore 0
    simp [tapeOfList_zero] at h0

/-- With catalytic space `n`, the length of the input, `flipOnceTM` computes no map catalytically,
whatever the work space: from a one-bit input, its catalytic content has one bit, which it
negates. -/
example (s : ℕ → ℕ) (f : List Bool → List Bool) :
    ¬ CatalyticallyComputes flipOnceTM s (fun n ↦ n) f := by
  intro h
  obtain ⟨T, hT⟩ := h [false] fun _ ↦ false
  have hstep : flipOnceTM.step (catalyticStart flipOnceTM.q₀ [false] [false]) =
      wordsCfg [false] none (Fin.cons [true] fun _ ↦ []) [] := by
    rw [flipOnceTM, step_ofTr]
    refine Cfg.ext rfl ?_ ?_ ?_ rfl
    · simp [stepWith]
    · funext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact update_tapeOfList_cons false true []
    · funext i
      simp [stepWith]
  have hrestore := hT.restores
  change (flipOnceTM.runFrom (catalyticStart flipOnceTM.q₀ [false] [false]) T).workTapes 0 =
    tapeOfList [false] at hrestore
  rcases T with _ | T
  · exact absurd hT.halted (by simp [catalyticStart])
  · rw [runFrom_succ', hstep, runFrom_of_halted rfl] at hrestore
    have h0 := congrFun hrestore 0
    simp [tapeOfList_zero] at h0

/-- In state `false`, if the catalytic bit under the head is `true`, go to state `true`;
otherwise, and in state `true`, output whether the first input bit is `true` and halt. Nothing is
written and no head moves. -/
noncomputable def lazyTM : MultiTapeTM 1 Bool Bool :=
  MultiTapeTM.ofTr false fun q a w ↦
    if !q && w 0 == some true then ⟨0, fun _ ↦ (none, 0), none, some true⟩
    else ⟨0, fun _ ↦ (none, 0), some (a == some true), none⟩

/-- From the catalytic content `[false]`, `lazyTM` is halted after one step, but from `[true]` it
is not. So with catalytic space `1` it is not halted within one step from every catalytic
content. -/
example (x : List Bool) :
    (lazyTM.runFrom (catalyticStart lazyTM.q₀ x [false]) 1).Halted ∧
      ¬ CatalyticTimeBoundedBy lazyTM (fun _ ↦ 1) fun _ ↦ 1 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [MultiTapeTM.runFrom_succ, runFrom_zero, lazyTM, step_ofTr]
    simp [stepWith, Cfg.workTapeSymbols, tapeOfList_zero, Cfg.Halted]
  · have h1 := h [] fun _ ↦ true
    change (lazyTM.runFrom (catalyticStart lazyTM.q₀ [] [true]) 1).Halted at h1
    rw [MultiTapeTM.runFrom_succ, runFrom_zero, lazyTM, step_ofTr] at h1
    simp [stepWith, Cfg.workTapeSymbols, tapeOfList_zero, Cfg.Halted] at h1

/-- With the random bit `true`, `coinTM` answers `false` on the empty input, so it does not decide
the decision problem that holds on every input with zero error, whatever the work space and the
catalytic space. -/
example (s c : ℕ → ℕ) : ¬ ZeroErrorDecides coinTM s c (fun _ ↦ 1) fun _ ↦ true := by
  intro h
  obtain ⟨hrun, -⟩ := h [] fun _ ↦ false
  have h1 := (hrun fun _ ↦ true).answers
  change (coinTM.runFrom (randomizedStart coinTM.q₀ [] _ [true]) 1).output = _ ∨
    (coinTM.runFrom (randomizedStart coinTM.q₀ [] _ [true]) 1).output = [] at h1
  rw [coinTM_runFrom_one] at h1
  simp at h1

/-- Write `false` into the catalytic cell under the head, output whether the first input bit is
`true`, and halt. The random tape is never written and no head moves. -/
noncomputable def zeroRandTM : MultiTapeTM 2 Bool Unit :=
  MultiTapeTM.ofTr () fun _ a _ ↦
    ⟨0, fun i ↦ (if i = 0 then some (some false) else none, 0), some (a == some true), none⟩

/-- After one step from a nonempty catalytic content, `zeroRandTM` is halted with the answer as
output and its first catalytic bit `false`. -/
theorem zeroRandTM_runFrom_one (x : List Bool) (b : Bool) (l ρ : List Bool) :
    zeroRandTM.runFrom (randomizedStart zeroRandTM.q₀ x (b :: l) ρ) 1 =
      wordsCfg x none (Fin.cons (false :: l) (Fin.cons ρ fun _ ↦ [])) [x.head? == some true] := by
  rw [MultiTapeTM.runFrom_succ, runFrom_zero, zeroRandTM, step_ofTr]
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_
  · simp [stepWith]
  · simp [stepWith]
  · funext i
    fin_cases i
    · exact update_tapeOfList_cons b false l
    · rfl
  · funext i
    simp [stepWith]
  · simp [stepWith, inputSymbol_of_inputPos_eq_one]

/-- `zeroRandTM` restores the catalytic content `[false]` but not `[true]`, so with catalytic space
`1` and one random bit it does not decide `startsWithTrue` with zero error, whatever the work
space. -/
example (x ρ : List Bool) (s : ℕ → ℕ) :
    (zeroRandTM.runFrom (randomizedStart zeroRandTM.q₀ x [false] ρ) 1).workTapes 0 =
        tapeOfList [false] ∧
      ¬ ZeroErrorDecides zeroRandTM s (fun _ ↦ 1) (fun _ ↦ 1) startsWithTrue := by
  refine ⟨by rw [zeroRandTM_runFrom_one]; rfl, fun h ↦ ?_⟩
  obtain ⟨hrun, -⟩ := h [] fun _ ↦ true
  have hrestore := (hrun fun _ ↦ false).restores
  change (zeroRandTM.runFrom (randomizedStart zeroRandTM.q₀ [] [true] [false]) 1).workTapes 0 =
    tapeOfList [true] at hrestore
  rw [zeroRandTM_runFrom_one] at hrestore
  have h0 := congrFun hrestore 0
  simp [tapeOfList_zero] at h0

/-- Output the first random bit and halt, without writing or moving a head. -/
noncomputable def guessTM : MultiTapeTM 2 Bool Unit :=
  MultiTapeTM.ofTr () fun _ _ w ↦ ⟨0, fun _ ↦ (none, 0), some (w 1 == some true), none⟩

/-- After one step `guessTM` is halted with its tapes unchanged and its first random bit as
output. -/
theorem guessTM_runFrom_one (x τ : List Bool) (r : Bool) (l : List Bool) :
    guessTM.runFrom (randomizedStart guessTM.q₀ x τ (r :: l)) 1 =
      wordsCfg x none (Fin.cons τ (Fin.cons (r :: l) fun _ ↦ [])) [r] := by
  rw [MultiTapeTM.runFrom_succ, runFrom_zero, guessTM, step_ofTr]
  refine Cfg.ext rfl rfl ?_ ?_ ?_
  · funext i
    rfl
  · funext i
    simp [stepWith]
  · cases r <;> simp [stepWith, Cfg.workTapeSymbols, tapeOfList_zero]

/-- `guessTM` never outputs `⊥`, but on the input `[]` with the random bit `true` it outputs the
wrong answer, so with one random bit it does not decide `startsWithTrue` with zero error, whatever
the work space and the catalytic space. -/
example (s c : ℕ → ℕ) : ¬ ZeroErrorDecides guessTM s c (fun _ ↦ 1) startsWithTrue := by
  intro h
  obtain ⟨hrun, -⟩ := h [] fun _ ↦ false
  have h1 := (hrun fun _ ↦ true).answers
  change (guessTM.runFrom (randomizedStart guessTM.q₀ [] _ [true]) 1).output = _ ∨
    (guessTM.runFrom (randomizedStart guessTM.q₀ [] _ [true]) 1).output = [] at h1
  rw [guessTM_runFrom_one] at h1
  simp [startsWithTrue] at h1

/-! ### Bounds applied at the length of each input -/

/-- With the work-space bound `3` on the empty input and `2` on longer inputs, `walkTM`, which
visits three work-tape cells on every input, does not compute the answers of `startsWithTrue`
catalytically, whatever the catalytic space: the bound applies at the length of each input. -/
example (c : ℕ → ℕ) :
    ¬ CatalyticallyComputes walkTM (fun n ↦ if n = 0 then 3 else 2) c
      fun x ↦ [startsWithTrue x] := by
  intro h
  obtain ⟨T, hT⟩ := h [false] fun _ ↦ false
  exact walkTM_not_runsCatalytically_two _ _ _ _ _ hT

/-- With the work-space bound `3` on the empty input and `2` on longer inputs, `randWalkTM`, which
visits three work-tape cells on every input, does not decide `startsWithTrue` with zero error,
whatever the catalytic space, with two random bits: the bound applies at the length of each
input. -/
example (c : ℕ → ℕ) :
    ¬ ZeroErrorDecides randWalkTM (fun n ↦ if n = 0 then 3 else 2) c (fun _ ↦ 2)
      startsWithTrue := by
  intro h
  obtain ⟨hrun, -⟩ := h [false] fun _ ↦ false
  exact randWalkTM_not_runsZeroError_two _ _ _ _ _ _ (hrun fun _ ↦ false)

/-- Negate the catalytic bit under the head, output whether the first input bit is `true`, and
halt. The random tape is never written and no head moves. -/
noncomputable def flipAnswerRandTM : MultiTapeTM 2 Bool Unit :=
  MultiTapeTM.ofTr () fun _ a w ↦
    ⟨0, fun i ↦ (if i = 0 then flipCell (w 0) else none, 0), some (a == some true), none⟩

/-- One step of `flipAnswerRandTM` from a nonempty catalytic content negates its first bit,
outputs the answer and halts. -/
theorem flipAnswerRandTM_step (x : List Bool) (b : Bool) (l ρ : List Bool) :
    flipAnswerRandTM.step (randomizedStart flipAnswerRandTM.q₀ x (b :: l) ρ) =
      wordsCfg x none (Fin.cons ((!b) :: l) (Fin.cons ρ fun _ ↦ [])) [x.head? == some true] := by
  rw [flipAnswerRandTM, step_ofTr]
  refine Cfg.ext rfl ?_ ?_ ?_ ?_
  · simp [stepWith]
  · funext i
    fin_cases i
    · exact update_tapeOfList_cons b (!b) l
    · rfl
  · funext i
    simp [stepWith]
  · simp [stepWith, inputSymbol_of_inputPos_eq_one]

/-- With catalytic space `n`, the length of the input, `flipAnswerRandTM` does not decide
`startsWithTrue` with zero error, whatever the work space, with one random bit: from a one-bit
input its catalytic content has one bit, which it negates. -/
example (s : ℕ → ℕ) :
    ¬ ZeroErrorDecides flipAnswerRandTM s (fun n ↦ n) (fun _ ↦ 1) startsWithTrue := by
  intro h
  obtain ⟨hrun, -⟩ := h [false] fun _ ↦ false
  have hrestore := (hrun fun _ ↦ false).restores
  change (flipAnswerRandTM.runFrom
    (randomizedStart flipAnswerRandTM.q₀ [false] [false] [false]) 1).workTapes 0 =
      tapeOfList [false] at hrestore
  rw [MultiTapeTM.runFrom_succ, runFrom_zero, flipAnswerRandTM_step] at hrestore
  have h0 := congrFun hrestore 0
  simp [tapeOfList_zero] at h0

/-- Move the catalytic head right while it reads a bit; on the first blank, output whether the
first input bit is `true` and halt. Nothing is written and the random head never moves. -/
noncomputable def scanRandTM : MultiTapeTM 2 Bool Unit :=
  MultiTapeTM.ofTr () fun _ a w ↦
    if w 0 = none then ⟨0, fun _ ↦ (none, 0), some (a == some true), none⟩
    else ⟨0, fun i ↦ (none, if i = 0 then 1 else 0), none, some ()⟩

/-- After `j ≤ τ.length` steps, `scanRandTM` is running, with its catalytic head on cell `j`, its
random head on cell `0` and its tapes as they started. -/
theorem scanRandTM_runFrom_of_le (x τ ρ : List Bool) {j : ℕ} (hj : j ≤ τ.length) :
    scanRandTM.runFrom (randomizedStart scanRandTM.q₀ x τ ρ) j =
      { wordsCfg x (some ()) (Fin.cons τ (Fin.cons ρ fun _ ↦ [])) [] with
        workTapePos := ![(j : ℤ), 0] } := by
  induction j with
  | zero =>
    rw [runFrom_zero]
    refine Cfg.ext rfl rfl rfl ?_ rfl
    funext i
    fin_cases i <;> simp
  | succ j ih =>
    have hj' : j < τ.length := hj
    rw [MultiTapeTM.runFrom_succ, ih (by omega), scanRandTM, step_ofTr]
    refine Cfg.ext ?_ ?_ ?_ ?_ ?_
    · simp [stepWith, Cfg.workTapeSymbols, tapeOfList_ofNat, hj']
    · simp [stepWith, Cfg.workTapeSymbols, tapeOfList_ofNat, hj']
    · funext i
      simp [stepWith, Cfg.workTapeSymbols, tapeOfList_ofNat, hj']
    · funext i
      fin_cases i <;> simp [stepWith, Cfg.workTapeSymbols, tapeOfList_ofNat, hj']
    · simp [stepWith, Cfg.workTapeSymbols, tapeOfList_ofNat, hj']

/-- After `τ.length + 1` steps, `scanRandTM` is halted with the answer as output, its catalytic
head on the end cell `τ.length` and its tapes as they started. -/
theorem scanRandTM_runFrom_length_succ (x τ ρ : List Bool) :
    scanRandTM.runFrom (randomizedStart scanRandTM.q₀ x τ ρ) (τ.length + 1) =
      { wordsCfg x none (Fin.cons τ (Fin.cons ρ fun _ ↦ [])) [x.head? == some true] with
        workTapePos := ![(τ.length : ℤ), 0] } := by
  rw [MultiTapeTM.runFrom_succ, scanRandTM_runFrom_of_le x τ ρ le_rfl, scanRandTM, step_ofTr]
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_
  · simp [stepWith, Cfg.workTapeSymbols, tapeOfList_ofNat]
  · simp [stepWith, Cfg.workTapeSymbols, tapeOfList_ofNat]
  · funext i
    simp [stepWith, Cfg.workTapeSymbols, tapeOfList_ofNat]
    rfl
  · funext i
    fin_cases i <;> simp [stepWith, Cfg.workTapeSymbols, tapeOfList_ofNat]
  · simp [stepWith, Cfg.workTapeSymbols, tapeOfList_ofNat, inputSymbol_of_inputPos_eq_one]

/-- The random head of `scanRandTM` never leaves cell `0`, and its random tape never changes. -/
theorem scanRandTM_random (x τ ρ : List Bool) (j : ℕ) :
    (scanRandTM.runFrom (randomizedStart scanRandTM.q₀ x τ ρ) j).workTapePos 1 = 0 ∧
      (scanRandTM.runFrom (randomizedStart scanRandTM.q₀ x τ ρ) j).workTapes 1 =
        tapeOfList ρ := by
  rcases le_or_gt j τ.length with hj | hj
  · rw [scanRandTM_runFrom_of_le x τ ρ hj]
    exact ⟨rfl, rfl⟩
  · rw [MultiTapeTM.runFrom_eq_of_halt _ _ hj (by rw [scanRandTM_runFrom_length_succ]; rfl),
      scanRandTM_runFrom_length_succ]
    exact ⟨rfl, rfl⟩

/-- From every catalytic content `τ` and random string `ρ`, the run of `scanRandTM` is a zero-error
run with answer `startsWithTrue x`, in any work space, with catalytic space `τ.length` and
`τ.length + 1` steps. -/
theorem scanRandTM_runsZeroError (s : ℕ) (x τ ρ : List Bool) :
    RunsZeroError scanRandTM s τ.length x τ ρ (τ.length + 1) (startsWithTrue x) where
  halted := by rw [scanRandTM_runFrom_length_succ]; rfl
  answers := by rw [scanRandTM_runFrom_length_succ]; exact .inl rfl
  restores := by rw [scanRandTM_runFrom_length_succ]; rfl
  work_space _ _ := by simp
  catalytic_tape j := by
    rcases le_or_gt j τ.length with hj | hj
    · rw [scanRandTM_runFrom_of_le x τ ρ hj]
      exact ⟨⟨τ, rfl, rfl⟩, by dsimp only; simp, by dsimp only; simp; omega⟩
    · rw [MultiTapeTM.runFrom_eq_of_halt _ _ hj (by rw [scanRandTM_runFrom_length_succ]; rfl),
        scanRandTM_runFrom_length_succ]
      exact ⟨⟨τ, rfl, rfl⟩, by dsimp only; simp, by dsimp only; simp⟩
  random_read_only j := (scanRandTM_random x τ ρ j).2
  random_one_way j := by rw [(scanRandTM_random x τ ρ j).1, (scanRandTM_random x τ ρ (j + 1)).1]

/-- With catalytic space `n` and step bound `n + 1`, for inputs of length `n`, `scanRandTM`
decides `startsWithTrue` with zero error, in every work space: it never outputs `⊥`, and its
step bound grows with the input. -/
theorem scanRandTM_zeroErrorDecides (s : ℕ → ℕ) :
    ZeroErrorDecides scanRandTM s (fun n ↦ n) (fun n ↦ n + 1) startsWithTrue := by
  intro x τ
  refine ⟨fun ρ ↦ ?_, ?_⟩
  · have h := scanRandTM_runsZeroError (s x.length) x (List.ofFn τ) (List.ofFn ρ)
    rw [List.length_ofFn] at h
    exact h
  · have h : ∀ ρ : Fin (x.length + 1) → Bool,
        (scanRandTM.runFrom (randomizedStart scanRandTM.q₀ x (List.ofFn τ) (List.ofFn ρ))
          (x.length + 1)).output ≠ [] := by
      intro ρ
      have h1 := scanRandTM_runFrom_length_succ x (List.ofFn τ) (List.ofFn ρ)
      rw [List.length_ofFn] at h1
      rw [h1]
      simp
    have hset : {ρ : Fin (x.length + 1) → Bool | (scanRandTM.runFrom
        (randomizedStart scanRandTM.q₀ x (List.ofFn τ) (List.ofFn ρ)) (x.length + 1)).output =
          []} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ρ hρ ↦ h ρ hρ
    change 2 * Set.ncard {ρ : Fin (x.length + 1) → Bool | (scanRandTM.runFrom
      (randomizedStart scanRandTM.q₀ x (List.ofFn τ) (List.ofFn ρ)) (x.length + 1)).output = []} ≤
        2 ^ (x.length + 1)
    rw [hset, Set.ncard_empty]
    exact Nat.zero_le _

/-- From a catalytic content of length `n`, `scanRandTM` is still running after `n` steps, so with
catalytic space `n`, the length of the input, it decides no decision problem with zero error under
a constant step bound, whatever the work space. -/
example (s : ℕ → ℕ) (t : ℕ) (L : DecisionProblem) :
    ¬ ZeroErrorDecides scanRandTM s (fun n ↦ n) (fun _ ↦ t) L := by
  intro h
  obtain ⟨hrun, -⟩ := h (List.replicate t false) fun _ ↦ false
  have ht := (hrun fun _ ↦ false).halted
  rw [scanRandTM_runFrom_of_le _ _ _ (by simp)] at ht
  exact absurd ht (by simp)

/-- If the input is empty or the catalytic cell under the head is blank, output whether the first
input bit is `true`; otherwise output nothing (`⊥`). Halt after one step, without writing or moving
a head. -/
noncomputable def edgeAnswerTM : MultiTapeTM 2 Bool Unit :=
  MultiTapeTM.ofTr () fun _ a w ↦
    ⟨0, fun _ ↦ (none, 0), if a = none ∨ w 0 = none then some (a == some true) else none, none⟩

/-- After one step `edgeAnswerTM` is halted with its tapes unchanged, and outputs the answer
exactly when the input or the catalytic content is empty. -/
theorem edgeAnswerTM_runFrom_one (x τ ρ : List Bool) :
    edgeAnswerTM.runFrom (randomizedStart edgeAnswerTM.q₀ x τ ρ) 1 =
      wordsCfg x none (Fin.cons τ (Fin.cons ρ fun _ ↦ []))
        (if x.head? = none ∨ τ.head? = none then [x.head? == some true] else []) := by
  rw [MultiTapeTM.runFrom_succ, runFrom_zero, edgeAnswerTM, step_ofTr]
  refine Cfg.ext rfl rfl ?_ ?_ ?_
  · funext i
    rfl
  · funext i
    simp [stepWith]
  · by_cases hx : x.head? = none <;> by_cases hτ : τ.head? = none <;>
      simp [stepWith, Cfg.workTapeSymbols, tapeOfList_zero, inputSymbol_of_inputPos_eq_one, hx, hτ]

/-- From the input `[false]` and the catalytic content `[false]`, `edgeAnswerTM` outputs `⊥` on
every random string, so with catalytic space `1` it decides no decision problem with zero error,
whatever the work space and the step bound: the probability clause is checked on nonempty inputs
and catalytic contents, not only on the empty ones. -/
example (s t : ℕ → ℕ) (L : DecisionProblem) :
    ¬ ZeroErrorDecides edgeAnswerTM s (fun _ ↦ 1) t L := by
  intro h
  obtain ⟨-, hprob⟩ := h [false] fun _ ↦ false
  have hbot : ∀ (ρ : List Bool) (j : ℕ),
      (edgeAnswerTM.runFrom (randomizedStart edgeAnswerTM.q₀ [false] [false] ρ) j).output = [] := by
    intro ρ j
    rcases j with _ | j
    · rfl
    · rw [MultiTapeTM.runFrom_eq_of_halt _ _ (by omega : 1 ≤ j + 1)
        (by rw [edgeAnswerTM_runFrom_one]; rfl), edgeAnswerTM_runFrom_one]
      simp
  change 2 * Set.ncard {ρ : Fin (t 1) → Bool | (edgeAnswerTM.runFrom
    (randomizedStart edgeAnswerTM.q₀ [false] [false] (List.ofFn ρ)) (t 1)).output = []} ≤
      2 ^ t 1 at hprob
  simp only [hbot, Set.ofPred_true, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin] at hprob
  have hpos : 0 < 2 ^ t 1 := Nat.two_pow_pos _
  omega

/-- On the empty input, output the answer `false` at once. On a nonempty input, move the random
head right; then output whether the first input bit is `true`, negated if the random bit under the
head, the second one, is `true`, and halt. Nothing is written. -/
noncomputable def peekRandTM : MultiTapeTM 2 Bool Bool :=
  MultiTapeTM.ofTr false fun q a w ↦
    if q then
      ⟨0, fun _ ↦ (none, 0),
        some (if w 1 = some true then !(a == some true) else a == some true), none⟩
    else if a.isSome then ⟨0, fun i ↦ (none, if i = 1 then 1 else 0), none, some true⟩
    else ⟨0, fun _ ↦ (none, 0), some false, none⟩

/-- With step bound `n + 1`, so with `n + 1` random bits on inputs of length `n`, `peekRandTM` does
not decide `startsWithTrue` with zero error, whatever the work space and the catalytic space: on
the input `[false]` with the random bits `[false, true]` it outputs `[true]`. The run clause ranges
over the random strings of `t(n)` bits, for the length `n` of each input. -/
example (s c : ℕ → ℕ) : ¬ ZeroErrorDecides peekRandTM s c (fun n ↦ n + 1) startsWithTrue := by
  intro h
  obtain ⟨hrun, -⟩ := h [false] fun _ ↦ false
  have h1 := (hrun ![false, true]).answers
  change (peekRandTM.runFrom (randomizedStart peekRandTM.q₀ [false] _ [false, true]) 2).output =
      _ ∨ (peekRandTM.runFrom (randomizedStart peekRandTM.q₀ [false] _ [false, true]) 2).output =
      [] at h1
  rw [MultiTapeTM.runFrom_succ, MultiTapeTM.runFrom_succ, runFrom_zero, peekRandTM, step_ofTr,
    step_ofTr] at h1
  have h2 : tapeOfList [false, true] 1 = some true := rfl
  simp [stepWith, Cfg.workTapeSymbols, startsWithTrue, h2] at h1

/-! ### Exact outputs -/

/-- `flipTwiceTM` outputs one bit, so it does not compute the map with the empty output
catalytically, whatever the work space and the catalytic space: the output is exactly `f x`, not
only begins with it. -/
example (s c : ℕ → ℕ) : ¬ CatalyticallyComputes flipTwiceTM s c fun _ ↦ [] := by
  intro h
  obtain ⟨T, hT⟩ := h [] fun _ ↦ false
  rcases T with _ | _ | T
  · exact absurd hT.halted (by simp [catalyticStart])
  · exact absurd hT.halted (by rw [flipTwiceTM_runFrom_one]; simp)
  · have h' := hT.output_eq
    rw [MultiTapeTM.runFrom_eq_of_halt _ _ (by omega : 2 ≤ T + 1 + 1)
      (by rw [flipTwiceTM_runFrom_two]; rfl), flipTwiceTM_runFrom_two] at h'
    simp at h'

/-- `flipTwiceTM` outputs one bit, so it has no catalytic run whose output is the answer followed
by another bit: on every input and catalytic content, whatever the work space, the catalytic space
and the number of steps. -/
example (s c T : ℕ) (x τ : List Bool) (b : Bool) :
    ¬ RunsCatalytically flipTwiceTM s c x τ T [x.head? == some true, b] := by
  intro h
  rcases T with _ | _ | T
  · exact absurd h.halted (by simp [catalyticStart])
  · exact absurd h.halted (by rw [flipTwiceTM_runFrom_one]; simp)
  · have h' := h.output_eq
    rw [MultiTapeTM.runFrom_eq_of_halt _ _ (by omega : 2 ≤ T + 1 + 1)
      (by rw [flipTwiceTM_runFrom_two]; rfl), flipTwiceTM_runFrom_two] at h'
    simp at h'

/-- In state `false`, output whether the first input bit is `true` and go to state `true`; in state
`true`, output it again and halt. Nothing is written and no head moves. -/
noncomputable def twiceRandTM : MultiTapeTM 2 Bool Bool :=
  MultiTapeTM.ofTr false fun q a _ ↦
    ⟨0, fun _ ↦ (none, 0), some (a == some true), if q then none else some true⟩

/-- After two steps, `twiceRandTM` is halted with the answer twice as output. -/
theorem twiceRandTM_runFrom_two (x τ ρ : List Bool) :
    twiceRandTM.runFrom (randomizedStart twiceRandTM.q₀ x τ ρ) 2 =
      wordsCfg x none (Fin.cons τ (Fin.cons ρ fun _ ↦ []))
        [x.head? == some true, x.head? == some true] := by
  rw [MultiTapeTM.runFrom_succ, MultiTapeTM.runFrom_succ, runFrom_zero, twiceRandTM, step_ofTr,
    step_ofTr]
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_
  · simp [stepWith]
  · simp [stepWith]
  · rfl
  · funext i
    simp [stepWith]
  · simp [stepWith, inputSymbol_of_inputPos_eq_one]

/-- `twiceRandTM` outputs two bits, so on every input, catalytic content and random string,
whatever the work space, the catalytic space, the number of steps and the answer, its run is not a
zero-error run: the output is exactly the answer, not only begins with it. -/
example (s c T : ℕ) (x τ ρ : List Bool) (a : Bool) :
    ¬ RunsZeroError twiceRandTM s c x τ ρ T a := by
  intro h
  rcases T with _ | _ | T
  · exact absurd h.halted (by simp [randomizedStart])
  · exact absurd h.halted (by
      rw [MultiTapeTM.runFrom_succ, runFrom_zero, twiceRandTM, step_ofTr]
      simp [stepWith, Cfg.Halted])
  · have h' := h.answers
    rw [MultiTapeTM.runFrom_eq_of_halt _ _ (by omega : 2 ≤ T + 1 + 1)
      (by rw [twiceRandTM_runFrom_two]; rfl), twiceRandTM_runFrom_two] at h'
    simp at h'

/-! ### Runs judged on their own input, catalytic content and random string -/

/-- If the first input bit and the catalytic bit under the head are both `true`, output nothing
(`⊥`); otherwise output whether the first input bit is `true`. Halt after one step, without
writing or moving a head. -/
noncomputable def trueBotRandTM : MultiTapeTM 2 Bool Unit :=
  MultiTapeTM.ofTr () fun _ a w ↦
    ⟨0, fun _ ↦ (none, 0),
      if a = some true ∧ w 0 = some true then none else some (a == some true), none⟩

/-- After one step `trueBotRandTM` is halted with its tapes unchanged, and outputs `⊥` exactly when
the input and the catalytic content both start with `true`. -/
theorem trueBotRandTM_runFrom_one (x τ ρ : List Bool) :
    trueBotRandTM.runFrom (randomizedStart trueBotRandTM.q₀ x τ ρ) 1 =
      wordsCfg x none (Fin.cons τ (Fin.cons ρ fun _ ↦ []))
        (if x.head? = some true ∧ τ.head? = some true then [] else [x.head? == some true]) := by
  rw [MultiTapeTM.runFrom_succ, runFrom_zero, trueBotRandTM, step_ofTr]
  refine Cfg.ext rfl rfl ?_ ?_ ?_
  · funext i
    rfl
  · funext i
    simp [stepWith]
  · by_cases hx : x.head? = some true <;> by_cases hτ : τ.head? = some true <;>
      simp [stepWith, Cfg.workTapeSymbols, tapeOfList_zero, inputSymbol_of_inputPos_eq_one, hx, hτ]

/-- From the input `[true]` and the catalytic content `[true]`, `trueBotRandTM` outputs `⊥` on
every random string, so with catalytic space `1` it decides no decision problem with zero error,
whatever the work space and the step bound: `⊥` is counted on each input and catalytic content,
not on a fixed one of the same length with another first bit. -/
example (s t : ℕ → ℕ) (L : DecisionProblem) :
    ¬ ZeroErrorDecides trueBotRandTM s (fun _ ↦ 1) t L := by
  intro h
  obtain ⟨-, hprob⟩ := h [true] fun _ ↦ true
  have hbot : ∀ (ρ : List Bool) (j : ℕ),
      (trueBotRandTM.runFrom (randomizedStart trueBotRandTM.q₀ [true] [true] ρ) j).output = [] := by
    intro ρ j
    rcases j with _ | j
    · rfl
    · rw [MultiTapeTM.runFrom_eq_of_halt _ _ (by omega : 1 ≤ j + 1)
        (by rw [trueBotRandTM_runFrom_one]; rfl), trueBotRandTM_runFrom_one]
      simp
  change 2 * Set.ncard {ρ : Fin (t 1) → Bool | (trueBotRandTM.runFrom
    (randomizedStart trueBotRandTM.q₀ [true] [true] (List.ofFn ρ)) (t 1)).output = []} ≤
      2 ^ t 1 at hprob
  simp only [hbot, Set.ofPred_true, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin] at hprob
  have hpos : 0 < 2 ^ t 1 := Nat.two_pow_pos _
  omega

/-- If the first input bit and the catalytic bit under the head are both `true`, loop forever;
otherwise halt with no output. Nothing is written and no head moves. -/
noncomputable def loopTM : MultiTapeTM 1 Bool Unit :=
  MultiTapeTM.ofTr () fun _ a w ↦
    ⟨0, fun _ ↦ (none, 0), none, if a = some true ∧ w 0 = some true then some () else none⟩

/-- From an input and a catalytic content that both start with `true`, `loopTM` stays in its start
configuration forever. -/
theorem loopTM_runFrom (x l : List Bool) (j : ℕ) :
    loopTM.runFrom (catalyticStart loopTM.q₀ (true :: x) (true :: l)) j =
      catalyticStart loopTM.q₀ (true :: x) (true :: l) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [MultiTapeTM.runFrom_succ, ih, loopTM, step_ofTr]
    refine Cfg.ext ?_ ?_ ?_ ?_ ?_
    · simp [stepWith, Cfg.workTapeSymbols, tapeOfList_zero]
    · simp [stepWith]
    · funext i
      simp [stepWith]
    · funext i
      simp [stepWith]
    · simp [stepWith]

/-- From an input and a catalytic content that both start with `true`, `loopTM` never halts, so its
run is not a catalytic run, whatever the work space, the catalytic space, the number of steps and
the output: the machine must halt on its own input and catalytic content. -/
example (s c T : ℕ) (x l o : List Bool) :
    ¬ RunsCatalytically loopTM s c (true :: x) (true :: l) T o := by
  intro h
  have hT := h.halted
  rw [loopTM_runFrom] at hT
  exact absurd hT (by simp [catalyticStart])

/-- From the input `[true]` and the catalytic content `[true]`, `loopTM` never halts, so with
catalytic space `1` it is not halted within one step on every input and from every catalytic
content. -/
example : ¬ CatalyticTimeBoundedBy loopTM (fun _ ↦ 1) fun _ ↦ 1 := by
  intro h
  have h1 := h [true] fun _ ↦ true
  change (loopTM.runFrom (catalyticStart loopTM.q₀ [true] [true]) 1).Halted at h1
  rw [loopTM_runFrom] at h1
  exact absurd h1 (by simp [catalyticStart])

/-- Output whether the first input bit is `true`, negated if the catalytic bit under the head is
`true`, and halt. Nothing is written and no head moves. -/
noncomputable def trueWrongTM : MultiTapeTM 1 Bool Unit :=
  MultiTapeTM.ofTr () fun _ a w ↦
    ⟨0, fun _ ↦ (none, 0), some (if w 0 = some true then !(a == some true) else a == some true),
      none⟩

/-- From a catalytic content that starts with `true`, `trueWrongTM` outputs the negated answer, so
its run is not a catalytic run with the answer as output, on every input and whatever the work
space, the catalytic space and the number of steps: the output is that of the run from the
catalytic content itself, not from another one of the same length with another first bit. -/
example (s c T : ℕ) (x l : List Bool) :
    ¬ RunsCatalytically trueWrongTM s c x (true :: l) T [x.head? == some true] := by
  intro h
  rcases T with _ | T
  · exact absurd h.halted (by simp [catalyticStart])
  · have h' := h.output_eq
    rw [MultiTapeTM.runFrom_eq_of_halt _ _ (by omega : 1 ≤ T + 1)
      (by rw [MultiTapeTM.runFrom_succ, runFrom_zero, trueWrongTM, step_ofTr]; rfl),
      MultiTapeTM.runFrom_succ, runFrom_zero, trueWrongTM, step_ofTr] at h'
    simp [stepWith, Cfg.workTapeSymbols, tapeOfList_zero, inputSymbol_of_inputPos_eq_one] at h'

/-- Negate the catalytic bit under the head if the first input bit is `true`, and halt with no
output. No head moves. -/
noncomputable def flipIfTM : MultiTapeTM 1 Bool Unit :=
  MultiTapeTM.ofTr () fun _ a w ↦
    ⟨0, fun _ ↦ (if a = some true then flipCell (w 0) else none, 0), none, none⟩

/-- From an input that starts with `true`, `flipIfTM` negates a nonempty catalytic content, so its
run is not a catalytic run, whatever the work space, the catalytic space, the number of steps and
the output: the catalytic tape is restored on the run from its own input. -/
example (s c T : ℕ) (x : List Bool) (d : Bool) (l o : List Bool) :
    ¬ RunsCatalytically flipIfTM s c (true :: x) (d :: l) T o := by
  intro hT
  have hstep : flipIfTM.step (catalyticStart flipIfTM.q₀ (true :: x) (d :: l)) =
      wordsCfg (true :: x) none (Fin.cons ((!d) :: l) fun _ ↦ []) [] := by
    rw [flipIfTM, step_ofTr]
    refine Cfg.ext rfl ?_ ?_ ?_ rfl
    · simp [stepWith]
    · funext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simp only [stepWith]
      simp [Cfg.workTapeSymbols, tapeOfList_zero, flipCell]
      exact update_tapeOfList_cons d (!d) l
    · funext i
      simp [stepWith]
  have hrestore := hT.restores
  rcases T with _ | T
  · exact absurd hT.halted (by simp [catalyticStart])
  · rw [runFrom_succ', hstep, runFrom_of_halted rfl] at hrestore
    have h0 := congrFun hrestore 0
    simp [tapeOfList_zero] at h0

/-- If the first input bit and the catalytic bit under the head are both `true`, move the work head
(tape `1`) right; then halt with no output. Nothing is written and the catalytic head never
moves. -/
noncomputable def wideIfTM : MultiTapeTM 2 Bool Unit :=
  MultiTapeTM.ofTr () fun _ a w ↦
    ⟨0, fun i ↦ (none, if i = 1 ∧ a = some true ∧ w 0 = some true then 1 else 0), none, none⟩

/-- From an input and a catalytic content that both start with `true`, `wideIfTM` is halted after
one step with its work head on cell `1`. -/
theorem wideIfTM_runFrom_one (x l : List Bool) :
    wideIfTM.runFrom (catalyticStart wideIfTM.q₀ (true :: x) (true :: l)) 1 =
      { wordsCfg (true :: x) none (Fin.cons (true :: l) fun _ ↦ []) [] with
        workTapePos := ![0, 1] } := by
  rw [MultiTapeTM.runFrom_succ, runFrom_zero, wideIfTM, step_ofTr]
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_
  · simp [stepWith]
  · simp [stepWith]
  · rfl
  · funext i
    fin_cases i <;>
      simp [stepWith, Cfg.workTapeSymbols, tapeOfList_zero]
  · simp [stepWith]

/-- From an input and a catalytic content that both start with `true`, `wideIfTM` visits two cells
of its work tape, so it does not run catalytically in work space `1`, whatever the catalytic space,
the number of steps and the output: the work space is that of the run from its own input and
catalytic content. -/
example (c T : ℕ) (x l o : List Bool) :
    ¬ RunsCatalytically wideIfTM 1 c (true :: x) (true :: l) T o := by
  intro h
  have hp := h.work_space (MultiTapeNTM.RunPath.ofDeterministic wideIfTM
    (catalyticStart wideIfTM.q₀ (true :: x) (true :: l)) 1) rfl
  rw [Fin.sum_univ_one, Fin.succ_zero_eq_one] at hp
  have hsub : ({0, 1} : Finset ℤ) ⊆ MultiTapeNTM.RunPath.visitedByTapeHead
      (MultiTapeNTM.RunPath.ofDeterministic wideIfTM
        (catalyticStart wideIfTM.q₀ (true :: x) (true :: l)) 1) 1 := by
    intro z hz
    rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨_, ⟨0, rfl⟩, rfl⟩
    · refine ⟨_, ⟨1, rfl⟩, ?_⟩
      change (wideIfTM.runFrom (catalyticStart wideIfTM.q₀ (true :: x) (true :: l)) 1).workTapePos
        1 = 1
      rw [wideIfTM_runFrom_one]
      rfl
  have h2 : ({0, 1} : Finset ℤ).card = 2 := rfl
  have := Finset.card_le_card hsub
  unfold MultiTapeNTM.RunPath.spaceUsedByTape at hp
  omega

/-- If the first input bit and the catalytic bit under the head are both `true`, move the catalytic
head right twice; then halt with no output. Nothing is written. -/
noncomputable def wanderIfTM : MultiTapeTM 1 Bool Bool :=
  MultiTapeTM.ofTr false fun q a w ↦
    if q then ⟨0, fun _ ↦ (none, 1), none, none⟩
    else if a = some true ∧ w 0 = some true then ⟨0, fun _ ↦ (none, 1), none, some true⟩
    else ⟨0, fun _ ↦ (none, 0), none, none⟩

/-- From an input that starts with `true` and the catalytic content `[true]`, `wanderIfTM` moves its
catalytic head onto cell `2`, beyond the end cell `1` of the catalytic tape, so its run is not a
catalytic run, whatever the work space, the catalytic space, the number of steps and the output:
the catalytic tape is confined on the run from its own input and catalytic content. -/
example (s c T : ℕ) (x o : List Bool) :
    ¬ RunsCatalytically wanderIfTM s c (true :: x) [true] T o := by
  intro h
  have h2 : wanderIfTM.runFrom (catalyticStart wanderIfTM.q₀ (true :: x) [true]) 2 =
      ⟨none, 1, fun _ ↦ tapeOfList [true], fun _ ↦ 2, []⟩ := by
    rw [MultiTapeTM.runFrom_succ, MultiTapeTM.runFrom_succ, runFrom_zero, wanderIfTM, step_ofTr,
      step_ofTr]
    refine Cfg.ext ?_ ?_ ?_ ?_ ?_
    · simp [stepWith, Cfg.workTapeSymbols, tapeOfList_zero]
    · simp [stepWith, Cfg.workTapeSymbols, tapeOfList_zero]
    · funext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simp [stepWith, Cfg.workTapeSymbols, tapeOfList_zero]
      rfl
    · funext i
      simp [stepWith, Cfg.workTapeSymbols, tapeOfList_zero]
    · simp [stepWith, Cfg.workTapeSymbols, tapeOfList_zero]
  obtain rfl : 1 = c := length_eq_of_runsCatalytically h
  have hconf := h.catalytic_tape 2
  rw [h2] at hconf
  obtain ⟨-, -, hle⟩ := hconf
  simp at hle

/-- If the first input bit, the catalytic bit under the head and the random bit under the head are
all `true`, loop forever; otherwise halt with no output (`⊥`). Nothing is written and no head
moves. -/
noncomputable def loopRandTM : MultiTapeTM 2 Bool Unit :=
  MultiTapeTM.ofTr () fun _ a w ↦
    ⟨0, fun _ ↦ (none, 0), none,
      if a = some true ∧ w 0 = some true ∧ w 1 = some true then some () else none⟩

/-- From an input, a catalytic content and a random string that all start with `true`,
`loopRandTM` stays in its start configuration forever. -/
theorem loopRandTM_runFrom (x l m : List Bool) (j : ℕ) :
    loopRandTM.runFrom (randomizedStart loopRandTM.q₀ (true :: x) (true :: l) (true :: m)) j =
      randomizedStart loopRandTM.q₀ (true :: x) (true :: l) (true :: m) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [MultiTapeTM.runFrom_succ, ih, loopRandTM, step_ofTr]
    refine Cfg.ext ?_ ?_ ?_ ?_ ?_
    · simp [stepWith, Cfg.workTapeSymbols, tapeOfList_zero]
    · simp [stepWith]
    · funext i
      simp [stepWith]
    · funext i
      simp [stepWith]
    · simp [stepWith]

/-- From an input, a catalytic content and a random string that all start with `true`, `loopRandTM`
never halts, so its run is not a zero-error run, whatever the work space, the catalytic space, the
number of steps and the answer: the machine must halt on its own input, catalytic content and
random string. -/
example (s c T : ℕ) (x l m : List Bool) (a : Bool) :
    ¬ RunsZeroError loopRandTM s c (true :: x) (true :: l) (true :: m) T a := by
  intro h
  have hT := h.halted
  rw [loopRandTM_runFrom] at hT
  exact absurd hT (by simp [randomizedStart])

/-- Output whether the first input bit is `true`, negated if the catalytic bit under the head is
`true`, and halt. Nothing is written and no head moves. -/
noncomputable def trueWrongRandTM : MultiTapeTM 2 Bool Unit :=
  MultiTapeTM.ofTr () fun _ a w ↦
    ⟨0, fun _ ↦ (none, 0), some (if w 0 = some true then !(a == some true) else a == some true),
      none⟩

/-- From a catalytic content that starts with `true`, `trueWrongRandTM` outputs the negated answer,
so its run is not a zero-error run with answer `startsWithTrue x`, on every input and random string
and whatever the work space, the catalytic space and the number of steps: the answer is checked on
the run from the catalytic content itself, not from another one of the same length with another
first bit. -/
example (s c T : ℕ) (x l ρ : List Bool) :
    ¬ RunsZeroError trueWrongRandTM s c x (true :: l) ρ T (startsWithTrue x) := by
  intro h
  rcases T with _ | T
  · exact absurd h.halted (by simp [randomizedStart])
  · have h' := h.answers
    rw [MultiTapeTM.runFrom_eq_of_halt _ _ (by omega : 1 ≤ T + 1)
      (by rw [MultiTapeTM.runFrom_succ, runFrom_zero, trueWrongRandTM, step_ofTr]; rfl),
      MultiTapeTM.runFrom_succ, runFrom_zero, trueWrongRandTM, step_ofTr] at h'
    simp [stepWith, Cfg.workTapeSymbols, tapeOfList_zero, inputSymbol_of_inputPos_eq_one,
      startsWithTrue] at h'

/-- If the first input bit, the catalytic bit under the head and the random bit under the head are
all `true`, output the negated answer; otherwise output nothing (`⊥`). Halt after one step, without
writing or moving a head. -/
noncomputable def wrongBotRandTM : MultiTapeTM 2 Bool Unit :=
  MultiTapeTM.ofTr () fun _ a w ↦
    ⟨0, fun _ ↦ (none, 0),
      if a = some true ∧ w 0 = some true ∧ w 1 = some true then some !(a == some true) else none,
      none⟩

/-- From an input, a catalytic content and a random string that all start with `true`,
`wrongBotRandTM` outputs the negated answer, so its run is not a zero-error run with answer
`startsWithTrue (true :: x)`, whatever the work space, the catalytic space and the number of steps:
the output `⊥` is checked on the run from its own input, catalytic content and random string. -/
example (s c T : ℕ) (x l m : List Bool) :
    ¬ RunsZeroError wrongBotRandTM s c (true :: x) (true :: l) (true :: m) T
      (startsWithTrue (true :: x)) := by
  intro h
  rcases T with _ | T
  · exact absurd h.halted (by simp [randomizedStart])
  · have h' := h.answers
    rw [MultiTapeTM.runFrom_eq_of_halt _ _ (by omega : 1 ≤ T + 1)
      (by rw [MultiTapeTM.runFrom_succ, runFrom_zero, wrongBotRandTM, step_ofTr]; rfl),
      MultiTapeTM.runFrom_succ, runFrom_zero, wrongBotRandTM, step_ofTr] at h'
    simp [stepWith, Cfg.workTapeSymbols, tapeOfList_zero,
      startsWithTrue] at h'

/-- Negate the catalytic bit under the head if the first input bit and the random bit under the head
are both `true`, and halt with no output (`⊥`). The random tape is never written and no head
moves. -/
noncomputable def flipIfRandTM : MultiTapeTM 2 Bool Unit :=
  MultiTapeTM.ofTr () fun _ a w ↦
    ⟨0, fun i ↦ (if i = 0 ∧ a = some true ∧ w 1 = some true then flipCell (w 0) else none, 0),
      none, none⟩

/-- From an input and a random string that both start with `true`, `flipIfRandTM` negates a
nonempty catalytic content, so its run is not a zero-error run, whatever the work space, the
catalytic space, the number of steps and the answer: the catalytic tape is restored on the run from
its own input and random string. -/
example (s c T : ℕ) (x : List Bool) (d : Bool) (l m : List Bool) (a : Bool) :
    ¬ RunsZeroError flipIfRandTM s c (true :: x) (d :: l) (true :: m) T a := by
  intro h
  have hstep :
      flipIfRandTM.step (randomizedStart flipIfRandTM.q₀ (true :: x) (d :: l) (true :: m)) =
      wordsCfg (true :: x) none (Fin.cons ((!d) :: l) (Fin.cons (true :: m) fun _ ↦ [])) [] := by
    rw [flipIfRandTM, step_ofTr]
    refine Cfg.ext rfl ?_ ?_ ?_ rfl
    · simp [stepWith]
    · funext i
      fin_cases i
      · simp only [stepWith]
        simp [Cfg.workTapeSymbols, tapeOfList_zero, flipCell]
        exact update_tapeOfList_cons d (!d) l
      · simp [stepWith]
        rfl
    · funext i
      simp [stepWith]
  have hrestore := h.restores
  rcases T with _ | T
  · exact absurd h.halted (by simp [randomizedStart])
  · rw [runFrom_succ', hstep, runFrom_of_halted rfl] at hrestore
    have h0 := congrFun hrestore 0
    simp [tapeOfList_zero] at h0

/-- If the first input bit, the catalytic bit under the head and the random bit under the head are
all `true`, move the work head (tape `2`) right; then halt with no output (`⊥`). Nothing is written
and the catalytic and random heads never move. -/
noncomputable def wideIfRandTM : MultiTapeTM 3 Bool Unit :=
  MultiTapeTM.ofTr () fun _ a w ↦
    ⟨0, fun i ↦ (none, if i = 2 ∧ a = some true ∧ w 0 = some true ∧ w 1 = some true then 1 else 0),
      none, none⟩

/-- From an input, a catalytic content and a random string that all start with `true`,
`wideIfRandTM` is halted after one step with its work head on cell `1`. -/
theorem wideIfRandTM_runFrom_one (x l m : List Bool) :
    wideIfRandTM.runFrom (randomizedStart wideIfRandTM.q₀ (true :: x) (true :: l) (true :: m)) 1 =
      { wordsCfg (true :: x) none (Fin.cons (true :: l) (Fin.cons (true :: m) fun _ ↦ [])) [] with
        workTapePos := ![0, 0, 1] } := by
  rw [MultiTapeTM.runFrom_succ, runFrom_zero, wideIfRandTM, step_ofTr]
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_
  · simp [stepWith]
  · simp [stepWith]
  · rfl
  · funext i
    fin_cases i <;>
      simp [stepWith, Cfg.workTapeSymbols, tapeOfList_zero]
  · simp [stepWith]

/-- From an input, a catalytic content and a random string that all start with `true`,
`wideIfRandTM` visits two cells of its work tape, so it has no zero-error run in work space `1`,
whatever the catalytic space, the number of steps and the answer: the work space is that of the run
from its own input, catalytic content and random string. -/
example (c T : ℕ) (x l m : List Bool) (a : Bool) :
    ¬ RunsZeroError wideIfRandTM 1 c (true :: x) (true :: l) (true :: m) T a := by
  intro h
  have hp := h.work_space (MultiTapeNTM.RunPath.ofDeterministic wideIfRandTM
    (randomizedStart wideIfRandTM.q₀ (true :: x) (true :: l) (true :: m)) 1) rfl
  rw [Fin.sum_univ_one] at hp
  have hsub : ({0, 1} : Finset ℤ) ⊆ MultiTapeNTM.RunPath.visitedByTapeHead
      (MultiTapeNTM.RunPath.ofDeterministic wideIfRandTM
        (randomizedStart wideIfRandTM.q₀ (true :: x) (true :: l) (true :: m)) 1)
      (0 : Fin 1).succ.succ := by
    intro z hz
    rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨_, ⟨0, rfl⟩, rfl⟩
    · refine ⟨_, ⟨1, rfl⟩, ?_⟩
      change (wideIfRandTM.runFrom
        (randomizedStart wideIfRandTM.q₀ (true :: x) (true :: l) (true :: m)) 1).workTapePos 2 = 1
      rw [wideIfRandTM_runFrom_one]
      rfl
  have h2 : ({0, 1} : Finset ℤ).card = 2 := rfl
  have := Finset.card_le_card hsub
  unfold MultiTapeNTM.RunPath.spaceUsedByTape at hp
  omega

/-- If the first input bit, the catalytic bit under the head and the random bit under the head are
all `true`, move the catalytic head right twice; then halt with no output (`⊥`). Nothing is written
and the random head never moves. -/
noncomputable def wanderIfRandTM : MultiTapeTM 2 Bool Bool :=
  MultiTapeTM.ofTr false fun q a w ↦
    if q then ⟨0, fun i ↦ (none, if i = 0 then 1 else 0), none, none⟩
    else if a = some true ∧ w 0 = some true ∧ w 1 = some true then
      ⟨0, fun i ↦ (none, if i = 0 then 1 else 0), none, some true⟩
    else ⟨0, fun _ ↦ (none, 0), none, none⟩

/-- From an input and a random string that both start with `true`, and the catalytic content
`[true]`, `wanderIfRandTM` moves its catalytic head onto cell `2`, beyond the end cell `1` of the
catalytic tape, so its run is not a zero-error run, whatever the work space, the catalytic space,
the number of steps and the answer: the catalytic tape is confined on the run from its own input,
catalytic content and random string. -/
example (s c T : ℕ) (x m : List Bool) (a : Bool) :
    ¬ RunsZeroError wanderIfRandTM s c (true :: x) [true] (true :: m) T a := by
  intro h
  have h2 : (wanderIfRandTM.runFrom
      (randomizedStart wanderIfRandTM.q₀ (true :: x) [true] (true :: m)) 2).workTapePos 0 = 2 := by
    rw [MultiTapeTM.runFrom_succ, MultiTapeTM.runFrom_succ, runFrom_zero, wanderIfRandTM,
      step_ofTr, step_ofTr]
    simp [stepWith, Cfg.workTapeSymbols, tapeOfList_zero]
  obtain ⟨⟨w, hw, htape⟩, -⟩ := h.catalytic_tape 0
  have hd : tapeOfList [true] = tapeOfList w := htape
  rw [← tapeOfList_injective hd] at hw
  obtain ⟨-, -, hle⟩ := h.catalytic_tape 2
  rw [h2] at hle
  simp at hw
  omega

/-- Negate the random bit under the head if the first input bit and the catalytic bit under the head
are both `true`, and halt with no output (`⊥`). The catalytic tape is never written and no head
moves. -/
noncomputable def scribbleIfRandTM : MultiTapeTM 2 Bool Unit :=
  MultiTapeTM.ofTr () fun _ a w ↦
    ⟨0, fun i ↦ (if i = 1 ∧ a = some true ∧ w 0 = some true then flipCell (w 1) else none, 0),
      none, none⟩

/-- From an input and a catalytic content that both start with `true`, `scribbleIfRandTM` negates a
random bit, so from a nonempty random string its run is not a zero-error run, whatever the work
space, the catalytic space, the number of steps and the answer: the random tape is checked on the
run from its own input and catalytic content. -/
example (s c T : ℕ) (x l : List Bool) (r : Bool) (m : List Bool) (a : Bool) :
    ¬ RunsZeroError scribbleIfRandTM s c (true :: x) (true :: l) (r :: m) T a := by
  intro h
  have h1 : (scribbleIfRandTM.runFrom
      (randomizedStart scribbleIfRandTM.q₀ (true :: x) (true :: l) (r :: m)) 1).workTapes 1 =
        tapeOfList ((!r) :: m) := by
    rw [MultiTapeTM.runFrom_succ, runFrom_zero, scribbleIfRandTM, step_ofTr]
    simp only [stepWith]
    simp [Cfg.workTapeSymbols, tapeOfList_zero, flipCell]
    exact update_tapeOfList_cons r (!r) m
  have h0 := congrFun (h.random_read_only 1) 0
  rw [h1] at h0
  simp [tapeOfList_zero] at h0

/-- If the first input bit, the catalytic bit under the head and the random bit under the head are
all `true`, move the random head right and then back left, and halt; otherwise halt at once. There
is no output (`⊥`) and nothing is written. -/
noncomputable def rereadIfRandTM : MultiTapeTM 2 Bool Bool :=
  MultiTapeTM.ofTr false fun q a w ↦
    if q then ⟨0, fun i ↦ (none, if i = 1 then -1 else 0), none, none⟩
    else if a = some true ∧ w 0 = some true ∧ w 1 = some true then
      ⟨0, fun i ↦ (none, if i = 1 then 1 else 0), none, some true⟩
    else ⟨0, fun _ ↦ (none, 0), none, none⟩

/-- In state `false`, if the first input bit, the catalytic bit under the head and the random bit
under the head are all `true`, move the random head right and go to state `true`, and otherwise
move the random head right and stay in state `false`; in state `true`, move the random head back
left and halt. There is no output (`⊥`) and nothing is written. -/
noncomputable def rereadRunRandTM : MultiTapeTM 2 Bool Bool :=
  MultiTapeTM.ofTr false fun q a w ↦
    if q then ⟨0, fun i ↦ (none, if i = 1 then -1 else 0), none, none⟩
    else if a = some true ∧ w 0 = some true ∧ w 1 = some true then
      ⟨0, fun i ↦ (none, if i = 1 then 1 else 0), none, some true⟩
    else ⟨0, fun i ↦ (none, if i = 1 then 1 else 0), none, some false⟩

/-- From an input, a catalytic content and a random string that all start with `true`,
`rereadIfRandTM` and `rereadRunRandTM` move their random heads right and then back left, so neither
run is a zero-error run, whatever the work space, the catalytic space, the number of steps and the
answer: the head of the random tape is checked on the run from its own input, catalytic content and
random string, at each step and the next. -/
example (s c T : ℕ) (x l m : List Bool) (a : Bool) :
    ¬ RunsZeroError rereadIfRandTM s c (true :: x) (true :: l) (true :: m) T a ∧
      ¬ RunsZeroError rereadRunRandTM s c (true :: x) (true :: l) (true :: m) T a := by
  constructor
  · intro h
    have h1 : (rereadIfRandTM.runFrom
        (randomizedStart rereadIfRandTM.q₀ (true :: x) (true :: l) (true :: m)) 1).workTapePos 1 =
          1 := by
      rw [MultiTapeTM.runFrom_succ, runFrom_zero, rereadIfRandTM, step_ofTr]
      simp [stepWith, Cfg.workTapeSymbols, tapeOfList_zero]
    have h2 : (rereadIfRandTM.runFrom
        (randomizedStart rereadIfRandTM.q₀ (true :: x) (true :: l) (true :: m)) 2).workTapePos 1 =
          0 := by
      rw [MultiTapeTM.runFrom_succ, MultiTapeTM.runFrom_succ, runFrom_zero, rereadIfRandTM,
        step_ofTr, step_ofTr]
      simp [stepWith, Cfg.workTapeSymbols, tapeOfList_zero]
    have h12 := h.random_one_way 1
    rw [h1, h2] at h12
    simp at h12
  · intro h
    have h1 : (rereadRunRandTM.runFrom
        (randomizedStart rereadRunRandTM.q₀ (true :: x) (true :: l) (true :: m)) 1).workTapePos 1 =
          1 := by
      rw [MultiTapeTM.runFrom_succ, runFrom_zero, rereadRunRandTM, step_ofTr]
      simp [stepWith, Cfg.workTapeSymbols, tapeOfList_zero]
    have h2 : (rereadRunRandTM.runFrom
        (randomizedStart rereadRunRandTM.q₀ (true :: x) (true :: l) (true :: m)) 2).workTapePos 1 =
          0 := by
      rw [MultiTapeTM.runFrom_succ, MultiTapeTM.runFrom_succ, runFrom_zero, rereadRunRandTM,
        step_ofTr, step_ofTr]
      simp [stepWith, Cfg.workTapeSymbols, tapeOfList_zero]
    have h12 := h.random_one_way 1
    rw [h1, h2] at h12
    simp at h12

end CSLibExtTest.Computability.Complexity.CatalyticLogspace
