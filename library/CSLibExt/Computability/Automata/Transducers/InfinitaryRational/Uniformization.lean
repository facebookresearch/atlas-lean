/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Transducers.InfinitaryRational.Words
public import CSLibExt.Computability.Automata.Transducers.Sequential
public import Mathlib.Basic.Sign.Defs

/-!
# Computable, sequential and letter-to-letter sequential functions on infinite words

A partial function on infinite words is a function `f : d → ωSequence B` on a set `d` of infinite
words, as for the ω-rational functions of
`CSLibExt.Computability.Automata.Transducers.InfinitaryRational`. This module defines when such a
function *uniformizes* a relation between infinite words, and three ways to compute it.

* `IsOmegaComputable`: a deterministic machine with a one-way read-only input tape, a two-way work
  tape and a one-way write-only output tape (`TypeTwoMachine`) visits every input cell and writes
  arbitrarily long prefixes of the value.
* `IsOmegaSequential`: a finite-state `SequentialTransducer` writes the value, a finite word per
  input letter.
* `IsOmegaLetterToLetter`: a finite-state `MealyMachine` writes the value, one letter per input
  letter.

What the machine or transducer does on inputs outside `d` is not constrained.

## Main results

* `IsOmegaLetterToLetter.isOmegaSequential`, `IsOmegaLetterToLetter.isOmegaComputable`: a
  letter-to-letter sequential function is sequential and computable.
* `IsOmegaSequential.continuous`, `IsOmegaComputable.continuous`: sequential functions and
  computable functions are continuous on their domain.

## References

* E. Filiot and S. Winter, "Synthesizing Computable Functions from Rational Specifications Over
  Infinite Words", *International Journal of Foundations of Computer Science* 35(01n02), 2024,
  179–214, <https://arxiv.org/abs/2103.05674v4>, Section 2 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Automata

variable {State Work A B : Type*}

/-! ### Machines on infinite input words -/

/-- **One step of a machine on an infinite input word.** An action gives the successor state,
whether the input head advances by one cell (it never moves back), the symbol written on the work
tape in the cell under the work head (`none` is the blank), the move of the work head, and the
letter appended to the output tape, if any. -/
structure TypeTwoAction (State Work B : Type*) where
  /-- The successor state. -/
  state : State
  /-- Whether the input head moves one cell to the right; otherwise it stays. -/
  advance : Bool
  /-- The symbol written in the current work cell, `none` for the blank. -/
  write : Option Work
  /-- The move of the work head: left, none or right. -/
  move : SignType
  /-- The letter appended to the output tape, `none` if nothing is written. -/
  output : Option B

/-- **Deterministic machine on infinite input words.** It has a one-way read-only input tape over
`A`, a two-way work tape over `Work` with a blank, and a one-way write-only output tape over `B`.
The action depends on the state, the input letter under the input head and the symbol under the
work head. There is no halting state: the machine runs forever. No finiteness is assumed here;
`IsOmegaComputable` asks for finitely many states and work symbols. -/
structure TypeTwoMachine (State Work A B : Type*) where
  /-- The start state. -/
  start : State
  /-- The action in a state on the letter under the input head and the symbol under the work
  head. -/
  step : State → A → Option Work → TypeTwoAction State Work B

/-- **Configuration of a machine on an infinite input word:** its state, the position of the input
head, the contents of the work tape and the position of its head, and the word written so far on
the output tape. The input word itself is not part of the configuration. -/
structure TypeTwoCfg (State Work B : Type*) where
  /-- The current state. -/
  state : State
  /-- The number of the input cell under the input head, starting at zero. -/
  inputPos : ℕ
  /-- The contents of the work tape, which is infinite in both directions. -/
  work : ℤ → Option Work
  /-- The position of the work head. -/
  workPos : ℤ
  /-- The word written on the output tape. -/
  output : List B

namespace TypeTwoMachine

/-- **Initial configuration.** The machine is in its start state, both heads are at cell zero, the
work tape is blank and the output tape is empty. -/
def init (M : TypeTwoMachine State Work A B) : TypeTwoCfg State Work B :=
  ⟨M.start, 0, fun _ => none, 0, []⟩

/-- **Successor configuration on the input word `x`.** The machine reads the letter of `x` under
the input head and the symbol under the work head and carries out the action it prescribes. -/
def next (M : TypeTwoMachine State Work A B) (x : ωSequence A) (c : TypeTwoCfg State Work B) :
    TypeTwoCfg State Work B :=
  let a := M.step c.state (x c.inputPos) (c.work c.workPos)
  { state := a.state
    inputPos := c.inputPos + a.advance.toNat
    work := Function.update c.work c.workPos a.write
    workPos := c.workPos + a.move
    output := c.output ++ a.output.toList }

/-- **Run on the input word `x`:** the configuration after `n` steps from the initial one. -/
def run (M : TypeTwoMachine State Work A B) (x : ωSequence A) (n : ℕ) : TypeTwoCfg State Work B :=
  (M.next x)^[n] M.init

/-- **Computing a partial function on infinite words.** The machine `M` computes `f : d → B^ω` if
for every `x ∈ d` the run of `M` on `x` visits every input cell and, for every `i`, at some step
the output tape holds a word that extends the first `i` letters of `f x`. After any number of
steps `M` has read only a finite prefix of `x`. Nothing is required on inputs outside `d`. -/
def Computes (M : TypeTwoMachine State Work A B) {d : Set (ωSequence A)}
    (f : d → ωSequence B) : Prop :=
  ∀ x : d, (∀ k, ∃ n, (M.run x n).inputPos = k) ∧
    ∀ i, ∃ n, (f x).take i <+: (M.run x n).output

variable {M : TypeTwoMachine State Work A B}

/-- One more step of a run applies the successor function once more. -/
theorem run_succ (x : ωSequence A) (n : ℕ) : M.run x (n + 1) = M.next x (M.run x n) :=
  Function.iterate_succ_apply' _ _ _

/-- After `n` steps the input head has moved at most `n` cells. -/
theorem inputPos_run_le (x : ωSequence A) (n : ℕ) : (M.run x n).inputPos ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [run_succ]
    exact Nat.add_le_add ih (Bool.toNat_le _)

/-- The word on the output tape only grows, by appending letters. -/
theorem output_run_prefix (x : ωSequence A) {m n : ℕ} (h : m ≤ n) :
    (M.run x m).output <+: (M.run x n).output := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih =>
    rw [run_succ]
    exact ih.trans (List.prefix_append _ _)

/-- Two input words with the same first `n` letters give the same configuration after `n`
steps. -/
theorem run_eq_of_take_eq {x y : ωSequence A} {n : ℕ} (h : x.take n = y.take n) :
    M.run x n = M.run y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ωSequence.take_succ', ωSequence.take_succ'] at h
    obtain ⟨hinit, hlast⟩ := List.append_inj h (by simp)
    have hrun := ih hinit
    have hletter : x (M.run x n).inputPos = y (M.run x n).inputPos := by
      rcases Nat.lt_or_eq_of_le (inputPos_run_le (M := M) x n) with hlt | heq
      · have hget := congrArg (fun l => l[(M.run x n).inputPos]?) hinit
        simpa [ωSequence.getElem?_take hlt] using hget
      · rw [heq]
        exact List.singleton_injective hlast
    rw [run_succ, run_succ, ← hrun]
    simp only [next, hletter]

end TypeTwoMachine

/-! ### Classes of functions on infinite words -/

section Classes

variable {d : Set (ωSequence A)}

/-- **Computable function on infinite words.** A partial function `f` with domain `d ⊆ A^ω` and
values in `B^ω` is computable if some deterministic machine with finitely many states and work
symbols computes it: with a one-way read-only input tape, a two-way work tape and a one-way
write-only output tape, on every `x ∈ d` it visits every input cell and, for every `i`, writes an
output extending the first `i` letters of `f x` after reading some finite prefix of `x`.

The definition does not ask that the alphabets `A` and `B` be finite. It is meant for finite
alphabets, for which the machine has a finite transition table. -/
def IsOmegaComputable (f : d → ωSequence B) : Prop :=
  ∃ (State Work : Type) (_ : Finite State) (_ : Finite Work)
    (M : TypeTwoMachine State Work A B), M.Computes f

/-- **Output blocks of a sequential transducer on an infinite word.** The first block is the
initial output of `S`; block `n + 1` is the word `S` emits on letter number `n` of `x`, counted
from zero, in the state reached from the start state on the letters before it. Accepting states
and final outputs play no role on an infinite word. -/
def SequentialTransducer.omegaBlocks (S : SequentialTransducer State A B) (x : ωSequence A) :
    ωSequence (List B) :=
  ωSequence.cons S.initOut fun n => (S.step (S.runState S.start (x.take n)) (x n)).2

/-- **Sequential function on infinite words.** A partial function `f` with domain `d ⊆ A^ω` and
values in `B^ω` is sequential if some deterministic transducer with finitely many states computes
it: on every `x ∈ d` the words it emits spell `f x`. The alphabets `A` and `B` are not asked to be
finite. -/
def IsOmegaSequential (f : d → ωSequence B) : Prop :=
  ∃ (State : Type) (_ : Finite State) (S : SequentialTransducer State A B),
    ∀ x : d, (S.omegaBlocks x).Spells (f x)

/-- **Letter-to-letter sequential function on infinite words.** A partial function `f` with domain
`d ⊆ A^ω` and values in `B^ω` is letter-to-letter sequential if some deterministic transducer with
finitely many states that emits exactly one letter per input letter, that is, a Mealy machine,
computes it: for every `x ∈ d` and `n`, letter `n` of `f x` is the letter emitted on letter `n` of
`x` in the state reached on the letters before it. The alphabets `A` and `B` are not asked to be
finite. -/
def IsOmegaLetterToLetter (f : d → ωSequence B) : Prop :=
  ∃ (State : Type) (_ : Finite State) (M : MealyMachine State A B),
    ∀ (x : d) (n : ℕ), f x n = (M.step (M.runState M.start (x.val.take n)) (x.val n)).2

/-- **Uniformizer.** A partial function `f` with domain `d` uniformizes a relation `r` between
infinite words if `d` is the domain of `r`, the set of `x` related to some `y`, and `f x` is
related to `x` for every `x ∈ d`. -/
def Uniformizes (f : d → ωSequence B) (r : ωSequence A → ωSequence B → Prop) : Prop :=
  d = {x | ∃ y, r x y} ∧ ∀ x : d, r x (f x)

end Classes

/-- **Uniformizability in a class of functions.** A relation `r` between infinite words is
uniformizable in the class `C` of partial functions if some partial function in `C` uniformizes
it. -/
def UniformizableIn (C : ∀ d : Set (ωSequence A), (d → ωSequence B) → Prop)
    (r : ωSequence A → ωSequence B → Prop) : Prop :=
  ∃ (d : Set (ωSequence A)) (f : d → ωSequence B), Uniformizes f r ∧ C d f

/-! ### Comparison of the classes -/

section Comparison

variable {d : Set (ωSequence A)} {f : d → ωSequence B}

/-- **A letter-to-letter sequential function is sequential:** a Mealy machine is a sequential
transducer that emits one-letter words. -/
theorem IsOmegaLetterToLetter.isOmegaSequential (h : IsOmegaLetterToLetter f) :
    IsOmegaSequential f := by
  obtain ⟨State, hS, M, hM⟩ := h
  refine ⟨State, hS, M.toSequential, fun x => ?_⟩
  have hblocks : ∀ n, ((M.toSequential.omegaBlocks x).take (n + 1)).flatten = (f x).take n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ωSequence.take_succ', List.flatten_append, ih, ωSequence.take_succ', hM x n,
        ← M.seq_runState_eq]
      rfl
  refine ⟨fun n => ?_, fun k => ⟨k + 1, by simp [hblocks]⟩⟩
  cases n with
  | zero => rfl
  | succ n => simp [hblocks]

/-- **A letter-to-letter sequential function is computable:** a machine that never uses its work
tape reads and writes one letter in every step. -/
theorem IsOmegaLetterToLetter.isOmegaComputable (h : IsOmegaLetterToLetter f) :
    IsOmegaComputable f := by
  obtain ⟨State, hS, M, hM⟩ := h
  let T : TypeTwoMachine State Unit A B :=
    { start := M.start
      step := fun q a _ => ⟨(M.step q a).1, true, none, 0, some (M.step q a).2⟩ }
  have hrun : ∀ (x : d) (n : ℕ), (T.run x n).state = M.runState M.start (x.val.take n) ∧
      (T.run x n).inputPos = n ∧ (T.run x n).output = (f x).take n := by
    intro x n
    induction n with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ n ih =>
      obtain ⟨hstate, hpos, hout⟩ := ih
      rw [TypeTwoMachine.run_succ]
      refine ⟨?_, ?_, ?_⟩
      · change (M.step (T.run x n).state (x.val (T.run x n).inputPos)).1 = _
        rw [hstate, hpos, ωSequence.take_succ', ← M.seq_runState_eq, ← M.seq_runState_eq,
          SequentialTransducer.runState_append]
        rfl
      · exact congrArg (· + 1) hpos
      · change (T.run x n).output ++
          [(M.step (T.run x n).state (x.val (T.run x n).inputPos)).2] = _
        rw [hstate, hpos, hout, ωSequence.take_succ', hM x n]
  refine ⟨State, Unit, hS, inferInstance, T, fun x => ⟨fun k => ⟨k, (hrun x k).2.1⟩, fun i => ?_⟩⟩
  exact ⟨i, by rw [(hrun x i).2.2]⟩

private theorem mem_cylinder_iff_take_eq {x y : ωSequence A} {n : ℕ} :
    y ∈ x.cylinder n ↔ x.take n = y.take n := by
  rw [ωSequence.cylinder_def]
  constructor
  · intro h
    apply List.ext_getElem (by simp)
    intro i hi _
    rw [ωSequence.take_get, ωSequence.take_get]
    exact (h i (by simpa using hi)).symm
  · intro h i hi
    have hget := congrArg (fun l => l[i]?) h
    simpa [ωSequence.getElem?_take hi] using hget.symm

/-- A partial function is continuous if for each point `x` and each `i` some prefix of `x`
determines the first `i` letters of the value among the points of the domain. -/
private theorem continuous_of_prefix
    (h : ∀ (x : d) (i : ℕ), ∃ n, ∀ y : d, x.val.take n = y.val.take n →
      (f x).take i = (f y).take i) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x =>
    (ωSequence.continuousAt_subtype_iff_prefix f x).mpr fun i => ?_
  obtain ⟨n, hn⟩ := h x i
  exact ⟨n, fun y hy => mem_cylinder_iff_take_eq.mpr (hn y (mem_cylinder_iff_take_eq.mp hy))⟩

/-- **A sequential function is continuous on its domain,** where infinite words carry the prefix
topology and the domain the subspace topology. -/
theorem IsOmegaSequential.continuous (h : IsOmegaSequential f) : Continuous f := by
  obtain ⟨State, _, S, hS⟩ := h
  refine continuous_of_prefix fun x i => ?_
  obtain ⟨n, hn⟩ := (hS x).2 i
  refine ⟨n, fun y hxy => ?_⟩
  have hblocks : ∀ m ≤ n, (S.omegaBlocks x).take m = (S.omegaBlocks y).take m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [ωSequence.take_succ', ωSequence.take_succ', ih (by omega)]
      cases m with
      | zero => rfl
      | succ m =>
        have htake : ∀ k ≤ n, x.val.take k = y.val.take k := by
          intro k hk
          have := congrArg (List.take k) hxy
          simpa [ωSequence.take_take, Nat.min_eq_right hk] using this
        have hm1 := htake (m + 1) (by omega)
        rw [ωSequence.take_succ', ωSequence.take_succ'] at hm1
        obtain ⟨hprev, hlast⟩ := List.append_inj hm1 (by simp)
        have hletter : x.val m = y.val m := List.singleton_injective hlast
        change _ ++ [(S.step (S.runState S.start (x.val.take m)) (x.val m)).2] =
          _ ++ [(S.step (S.runState S.start (y.val.take m)) (y.val m)).2]
        rw [hprev, hletter]
  have hx := congrArg (List.take i) ((hS x).1 n)
  have hy := congrArg (List.take i) ((hS y).1 n)
  rw [← hblocks n le_rfl] at hy
  rw [ωSequence.take_take, Nat.min_eq_right hn] at hx hy
  exact hx.symm.trans hy

/-- **A computable function is continuous on its domain,** where infinite words carry the prefix
topology and the domain the subspace topology: the machine writes the first `i` letters of the
value after finitely many steps, hence after reading a finite prefix. -/
theorem IsOmegaComputable.continuous (h : IsOmegaComputable f) : Continuous f := by
  obtain ⟨State, Work, _, _, M, hM⟩ := h
  refine continuous_of_prefix fun x i => ?_
  obtain ⟨n, hn⟩ := (hM x).2 i
  refine ⟨n, fun y hxy => ?_⟩
  obtain ⟨m, hm⟩ := (hM y).2 i
  have hx : (f x).take i <+: (M.run y (max n m)).output := by
    rw [M.run_eq_of_take_eq hxy] at hn
    exact hn.trans (M.output_run_prefix _ (le_max_left n m))
  have hy := hm.trans (M.output_run_prefix y.val (le_max_right n m))
  exact List.IsPrefix.eq_of_length (List.prefix_of_prefix_length_le hx hy (by simp)) (by simp)

end Comparison

end Cslib.Automata
