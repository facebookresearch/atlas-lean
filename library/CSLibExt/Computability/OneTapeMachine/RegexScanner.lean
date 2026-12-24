/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.OneTapeMachine
public import CSLibExt.Computability.Languages.AntimirovPartialDerivatives
import Mathlib.Data.Nat.Find

/-!
# One-pass matching of fixed binary regular expressions

Compilation enumerates reachable sets of partial derivatives, numbers them, and tabulates
the resulting binary DFA. What runs on the input tape is only the resulting finite table:
no derivative calculation, search, or parsing of the expression is a tape-machine step.
-/

@[expose] public section

namespace CSLibExt.Computability.OneTapeMachine

/-- **Read-only recognition with an exact clock.** For a deterministic one-tape machine $M$ and
language $L$ of bit lists, on each input $w$ of length $n$ the head is at position $t$ and
the control has not halted at any time $t ≤ n$. At time $n + 1$ the machine is halted on the
first blank past the word and accepts precisely when the whole input belongs to $L$. Every
indicated configuration has the initial tape contents, including cells outside the input.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The read-only scan convention and the exact
halting time it requires are defined here. -/
def ExactScan (M : Machine) (L : Language Bool) : Prop :=
  ∀ w, (∀ t ≤ w.length, let c := run M w t
    ¬Halted c ∧ c.head = t ∧ c.tape = (initial M w).tape) ∧
    (let c := run M w (w.length + 1)
     Halted c ∧ (c.state = 1 ↔ w ∈ L) ∧ c.head = w.length ∧ c.tape = (initial M w).tape)

/-- **One-tape compiler for a numbered binary automaton.** Given a deterministic finite automaton
$A$ on bits with states numbered from zero up to but not including $k$ and decidable
membership in its accepting set, precompute a row per DFA state: a final-state flag and two
numbered destinations. Control $0$ starts at the initial automaton state; DFA state $i$ is
stored as $i + 3$ after a bit is read. Each bit moves the head right; a blank selects the
accepting or rejecting halt without moving. All transitions preserve the scanned cell.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The transition-table compiler from a
numbered binary automaton is defined here. -/
abbrev dfaScanner {k : ℕ} (A : DFA Bool (Fin k)) [DecidablePred (· ∈ A.accept)] : Machine :=
  let rows := Vector.ofFn fun i : Fin k =>
    (decide (i ∈ A.accept), (A.step i false).succ.succ.succ, (A.step i true).succ.succ.succ)
  { extraStates := k, extraSymbols := 0, transition := fun q s =>
      let i : Fin k := Fin.cases A.start (Fin.cases A.start (Fin.cases A.start id)) q
      let row := rows[i]
      if s = 0 then (if row.1 then 1 else 2, s, .stay)
      else (if s = 1 then row.2.1 else row.2.2, s, .right) }

private theorem readOnlyStep {B : Machine} {q q' : Fin (B.extraStates + 3)} {z : ℤ}
    {τ : ℤ → Fin (B.extraSymbols + 3)} {d : Move} (live : q ≠ 1 ∧ q ≠ 2)
    (tr : B.transition q (τ z) = (q', τ z, d)) :
    step B ⟨q, z, τ⟩ = ⟨q', z + d.displacement, τ⟩ := by
  simp [step, live.1, live.2, tr]

section Scanner

variable {k : ℕ} (A : DFA Bool (Fin k)) [DecidablePred (· ∈ A.accept)]

private abbrev M := dfaScanner A
private def ctrl (p : List Bool) : Fin (k + 3) :=
  if p.isEmpty then 0 else (A.eval p).succ.succ.succ

omit [DecidablePred (· ∈ A.accept)] in
private theorem live (p : List Bool) : ctrl A p ≠ 1 ∧ ctrl A p ≠ 2 := by
  cases p with
  | nil =>
    change (0 : Fin (k + 3)) ≠ 1 ∧ 0 ≠ (2 : Fin (k + 3))
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]; decide
  | cons b p =>
    change (A.eval (b :: p)).succ.succ.succ ≠ 1 ∧ (A.eval (b :: p)).succ.succ.succ ≠ 2
    simp only [ne_eq, Fin.ext_iff, Fin.val_succ, Fin.val_one, Fin.val_two]; omega

private theorem onBit (p : List Bool) (b : Bool) :
    (M A).transition (ctrl A p) (inputSymbol (M A) b) =
      (ctrl A (p ++ [b]), inputSymbol (M A) b, .right) := by
  cases p <;> cases b <;> simp [M, dfaScanner, ctrl, inputSymbol, DFA.eval, DFA.evalFrom] <;> rfl

private theorem onBlank (p : List Bool) :
    (M A).transition (ctrl A p) 0 = (if A.eval p ∈ A.accept then 1 else 2, 0, .stay) := by
  cases p <;> simp [M, dfaScanner, ctrl]
  rfl

private theorem prefixRun (p r : List Bool) :
    run (M A) (p ++ r) p.length = ⟨ctrl A p, p.length, (initial (M A) (p ++ r)).tape⟩ := by
  induction p using List.reverseRecOn generalizing r with
  | nil => rfl
  | append_singleton p b ih =>
    have old := ih (b :: r)
    have read : (initial (M A) (p ++ b :: r)).tape p.length = inputSymbol (M A) b := by
      simp [initial]
    have tr := onBit A p b
    rw [← read] at tr
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append]
    rw [run, Function.iterate_succ_apply', ← run, old, readOnlyStep (live A p) tr]
    simp [Move.displacement]

/-- **Exact running time for a binary DFA scan.** Fix a binary deterministic finite automaton $A$
with states numbered from zero up to but not including $k$ and a decidable accepting set. Its
compiled one-tape machine advances once per input bit, without changing any cell. For a word
of length $n$ the first halt is on transition $n + 1$, at the trailing blank, accepting
exactly the words accepted by $A$. The count concerns the fixed finite table, not
construction of that table.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The exact running time and unchanged-tape
property for the compiled scanner are proved here. -/
theorem dfaScanner_exact : ExactScan (dfaScanner A) A.accepts := by
  intro w
  constructor
  · intro t ht
    have h := prefixRun A (w.take t) (w.drop t)
    simp only [List.take_append_drop, List.length_take, Nat.min_eq_left ht] at h
    rw [h]
    exact ⟨not_or.mpr (live A _), rfl, rfl⟩
  · have last := prefixRun A w []
    simp only [List.append_nil] at last
    have blank : (initial (M A) w).tape w.length = 0 := by simp [initial]
    have tr := onBlank A w
    rw [← blank] at tr
    rw [run, Function.iterate_succ_apply', ← run, last, readOnlyStep (live A w) tr]
    have distinct : (2 : Fin (k + 3)) ≠ 1 := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_one, Fin.val_two]; decide
    by_cases h : A.eval w ∈ A.accept <;>
      simp [h, Move.displacement, Halted, DFA.mem_accepts, distinct]

end Scanner

-- A DFA state is a set of residual expressions. `layer r n` lists the states reached
-- within `n` bits. It includes previous layers and deduplicates before its next expansion.
private abbrev RX := RegularExpression Bool
private abbrev Resid := Finset RX
private def jump (s : Resid) (b : Bool) := s.biUnion (·.pder b)
private def layer (r : RX) : ℕ → List Resid
  | 0 => [{r}]
  | n + 1 => let old := layer r n
             (old ++ old.map (jump · false) ++ old.map (jump · true)).eraseDups

private theorem prev {r n s} (hs : s ∈ layer r n) : s ∈ layer r (n + 1) := by simp [layer, hs]
private theorem grow {r n s} (hs : s ∈ layer r n) (b : Bool) : jump s b ∈ layer r (n + 1) := by
  cases b <;> simp [layer] <;> grind
private theorem extendsLayer {r n m s} (hnm : n ≤ m) (hs : s ∈ layer r n) : s ∈ layer r m := by
  induction hnm with | refl => exact hs | step _ ih => exact prev ih

private def Closed (l : List Resid) := ∀ s ∈ l, jump s false ∈ l ∧ jump s true ∈ l
private instance (l : List Resid) : Decidable (Closed l) := inferInstanceAs (Decidable (∀ s ∈ l, _))

private theorem closes (r : RX) : ∃ n, Closed (layer r n) := by
  classical
  let f := fun w : List Bool => w.foldl jump ({r} : Resid)
  let R := Set.range f
  have fin : R.Finite := r.finite_range_foldl_biUnion_pder
  have enter (w : List Bool) : f w ∈ layer r w.length := by
    induction w using List.reverseRecOn with
    | nil => simp [f, layer]
    | append_singleton w b ih => simpa [f, List.foldl_append] using grow ih b
  have located (s : R) : ∃ n, s.val ∈ layer r n := by
    obtain ⟨w, hw⟩ := s.property
    exact ⟨w.length, hw ▸ enter w⟩
  let _ := fin.fintype
  let N := Finset.univ.sup (fun s : R => Nat.find (located s))
  have cover {s : Resid} (hs : s ∈ R) : s ∈ layer r N :=
    extendsLayer (Finset.le_sup (f := fun s : R => Nat.find (located s)) (Finset.mem_univ ⟨s, hs⟩))
      (Nat.find_spec (located ⟨s, hs⟩))
  have next {s : Resid} (hs : s ∈ R) (b : Bool) : jump s b ∈ R := by
    obtain ⟨w, rfl⟩ := hs
    exact ⟨w ++ [b], by simp [f, List.foldl_append]⟩
  have reached (n : ℕ) : ∀ s ∈ layer r n, s ∈ R := by
    induction n with
    | zero => intro s hs; have : s = {r} := by simpa [layer] using hs
              exact ⟨[], this.symm⟩
    | succ n ih =>
      intro s hs
      simp only [layer, List.mem_eraseDups, List.mem_append, List.mem_map] at hs
      rcases hs with (hs | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
      · exact ih _ hs
      · exact next (ih _ hv) false
      · exact next (ih _ hv) true
  exact ⟨N, fun s hs => ⟨cover (next (reached N s hs) false), cover (next (reached N s hs) true)⟩⟩

private def states (r : RX) := layer r (Nat.find (closes r))
private def index (l : List Resid) (s : Resid) (h : s ∈ l) : Fin l.length :=
  ⟨l.idxOf s, List.idxOf_lt_length_iff.mpr h⟩

private def numbered (r : RX) : DFA Bool (Fin (states r).length) where
  start := index _ {r} (extendsLayer (Nat.zero_le _) (by simp [layer]))
  step q b := index _ (jump (states r)[q] b) (by
    have h := Nat.find_spec (closes r) _ (List.getElem_mem q.isLt)
    cases b <;> tauto)
  accept := {q | ∃ t ∈ (states r)[q], t.matchEpsilon}

private instance (r : RX) : DecidablePred (· ∈ (numbered r).accept) :=
  fun q => inferInstanceAs (Decidable (∃ t ∈ (states r)[q], t.matchEpsilon))

private theorem numbered_correct (r : RX) : (numbered r).accepts = r.matches' := by
  have go (w : List Bool) (q : Fin (states r).length) :
      (numbered r).evalFrom q w ∈ (numbered r).accept ↔ ∃ t ∈ (states r)[q], w ∈ t.matches' := by
    induction w generalizing q with
    | nil => simp [numbered, RegularExpression.matchEpsilon_iff]
    | cons b w ih =>
      rw [DFA.evalFrom_cons, ih]
      simp only [numbered, index, jump, RegularExpression.cons_mem_matches'_iff_exists_pder]
      aesop
  ext w
  simpa [DFA.mem_accepts, DFA.eval, numbered, index] using go w (numbered r).start

/-- **Compiled one-tape matcher for a fixed binary expression.** Given a regular expression $r$
over bits, enumerate the deterministic automaton states reachable by partial derivatives and
number them. Precompute both bit transitions and the empty-suffix acceptance flag for each
state. The resulting one-tape machine scans the input once and uses the trailing blank to
decide membership of the entire word in the language denoted by $r$. Compilation takes no
input word as an argument.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
A. Maheshwari and M. Smid, *Introduction to
Theory of Computation*, 29 August 2024, Theorem 2.8.1, p. 57,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The authors characterize
regular languages by regular expressions. The particular finite-state compilation and one-tape
implementation are defined here. -/
@[no_expose] def regexScanner (r : RegularExpression Bool) : Machine := dfaScanner (numbered r)

/-- **Fixed binary regular expressions take exactly one scan.** For each regular expression over
bits, compile a finite deterministic automaton into a one-tape transition table before any
word is supplied. On every $n$-bit word the machine has not halted while passing the $n$
bits, and halts on the first blank at step $n + 1$. It preserves the entire tape and accepts
exactly when the whole word belongs to the expression's language. The linear step count is
for executing the resulting machine, not for compilation; the table size may depend on the
expression.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
A. Maheshwari and M. Smid, *Introduction to
Theory of Computation*, 29 August 2024, Theorem 2.8.1, p. 57,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The authors characterize
regular languages by regular expressions. The read-only one-tape execution and exact $n+1$ clock
after compilation are proved here. -/
theorem regexScanner_exact (r : RegularExpression Bool) :
    ExactScan (regexScanner r) r.matches' := by
  rw [← numbered_correct r]
  exact dfaScanner_exact (numbered r)

end CSLibExt.Computability.OneTapeMachine
