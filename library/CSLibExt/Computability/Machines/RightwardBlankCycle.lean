/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.TuringMachine.Tape
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-! # Deciding whether a machine ever turns left -/

@[expose] public section
namespace RightwardCycle

/-- **Control behavior until the first left instruction.**
The step table may halt, move left, or write a letter and move right into a new control.
Halt and left terminate this observation. `Machine.table` gives these actions for the
transitions of a `Machine`.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 7, §7.13, Theorem 19, p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the part of
the source machine observed by the decision procedure. -/
inductive Action (Q A : Type*) where
  | halt | left | right (next : Q) (written : A)
  deriving DecidableEq, Repr

/-- **Scan the finite input until a verdict or the first blank beyond it.**
The left alternative reports whether a left instruction was seen before exhausting input;
the right alternative returns control on reaching untouched blank tape. Halting is distinct
from a left instruction even at the first cell.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 7, §7.13, Theorem 19, p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture's
algorithm first simulates the rightward portion on the input. -/
def scan {Q A : Type*} (δ : Q → A → Action Q A) : Q → List A → Sum Bool Q
  | q,[] => .inr q
  | q,a::w => match δ q a with
    | .halt => .inl false | .left => .inl true | .right t _ => scan δ t w

private def follow {Q A} (δ : Q → A → Action Q A) (b : A) (q : Q) :=
  match δ q b with | .right t _ => t | _ => q
private def leftAt {Q A} (δ : Q → A → Action Q A) (b : A) (q : Q) :=
  match δ q b with | .left => true | _ => false

/-- **Finite first-left checker.**
If the input scan reaches blank tape, inspect at most as many blank control states as the
finite control has elements. Seen halt and left outcomes are absorbing for the blank scan.
On the action table of a `Machine`, `Machine.check_iff_eventuallyLeft` shows that the result
is `true` exactly when the machine's run eventually issues a left instruction, including one that
crashes at the left end of the tape.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 7, §7.13, Theorem 19, p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The finite bound
implements the repeated-blank-state argument of Theorem 19. -/
@[no_expose] def check {Q A : Type*} [Fintype Q] (δ : Q → A → Action Q A) (b : A) (q : Q)
    (w : List A) : Bool := match scan δ q w with
  | .inl v => v
  | .inr s => (List.range (Fintype.card Q)).any fun n => leftAt δ b ((follow δ b)^[n] s)

private theorem bounded {Q : Type*} [Fintype Q] (f : Q → Q) (P : Q → Prop) (s : Q)
    (h : ∃ n, P (f^[n] s)) : ∃ n < Fintype.card Q, P (f^[n] s) := by
  classical
  let n := Nat.find h
  have good : P (f^[n] s) := Nat.find_spec h
  have inj : Function.Injective (fun i : Fin (n+1) => f^[i.val] s) := by
    have sep (i j : Fin (n+1)) (lt : i < j) (e : f^[i.val] s = f^[j.val] s) : False := by
      let d := n-j.val
      have right : d+j.val = n := by dsimp [d]; omega
      have left : d+i.val < n := by dsimp [d]; omega
      have eq := congrArg (f^[d]) e
      rw [←Function.iterate_add_apply,←Function.iterate_add_apply,right] at eq
      exact Nat.find_min h left (eq ▸ good)
    intro i j e; rcases lt_trichotomy i j with lt|eq|gt
    · exact (sep i j lt e).elim
    · exact eq
    · exact (sep j i gt e.symm).elim
  have := Fintype.card_le_of_injective _ inj
  exact ⟨n,by simpa using this,good⟩

/-- **The bounded checker agrees with searching arbitrary finite rightward traces.**
Supply the finite input, initial control, blank symbol and a partial-motion table. A positive
answer is equivalent to seeing a left instruction on the input or after some finite number
of blank reads, where each blank read follows a `right` action and `halt` and `left` actions
leave the control unchanged.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 7, §7.13, Theorem 19, p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This proves the
decidable behavior criterion at the level of the table, not a general-purpose halting test. -/
theorem criterion {Q A : Type*} [Fintype Q] (δ : Q → A → Action Q A) (b : A) (q : Q)
    (w : List A) : check δ b q w = true ↔
    match scan δ q w with
    | .inl answer => answer = true
    | .inr s => ∃ n : Nat, (match δ ((fun t => match δ t b with
        | .right u _ => u | _ => t)^[n] s) b with | .left => true | _ => false) = true := by
  cases h : scan δ q w with
  | inl ans => simp [check,h]
  | inr s =>
    simp only [check,h,List.any_eq_true,List.mem_range]
    change (∃ n < Fintype.card Q, leftAt δ b ((follow δ b)^[n] s) = true) ↔
      ∃ n, leftAt δ b ((follow δ b)^[n] s) = true
    exact ⟨fun ⟨n,_,g⟩ => ⟨n,g⟩,bounded (follow δ b) (fun t => leftAt δ b t = true) s⟩

/-- **A head move.** A Turing machine head moves one cell left ($-1$) or right ($+1$); these are
Mathlib's `Turing.Dir`. -/
abbrev Move := Turing.Dir

/-- **A one-tape Turing machine with a left end.**
For a control `q` reading `a`, the value `δ q a` is `none` when the machine halts there; the value
`some (t, c, d)` writes `c`, changes to control `t` and attempts a head move in direction `d`. A
left attempt at the leftmost cell crashes. Whether the machine halts depends on the pair `(q, a)`,
not on `q` alone. The tape alphabet contains the blank `blank`.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source's
accept and reject controls are modeled as controls with no transition on any symbol. -/
structure Machine (Q A : Type*) where
  δ : Q → A → Option (Q × A × Move)
  blank : A

/-- **A configuration of a `Machine`.** The control `q`, the cells left of the head ordered
nearest first, and the cells from the head rightwards, followed by blanks. -/
structure Cfg (Q A : Type*) where
  q : Q
  left : List A
  right : List A

namespace Machine
variable {Q A : Type*} (M : Machine Q A)

/-- **The symbol under the head:** the first cell from the head rightwards, or the blank when
no such cell is stored. -/
def read (c : Cfg Q A) : A := c.right.headD M.blank

/-- **One step of a `Machine`.** For the control `q` and the symbol `a` under the head, there is no
successor when `δ q a` is `none` (the machine halts). When it is `some (t, c, d)`, the machine
writes `c`, changes to `t` and attempts the move `d`; a left attempt from the leftmost cell (no
cells to the left) crashes and has no successor. -/
def step (c : Cfg Q A) : Option (Cfg Q A) :=
  match M.δ c.q (M.read c) with
  | none => none
  | some (t, a, .right) => some ⟨t, a :: c.left, c.right.tail⟩
  | some (t, a, .left) => match c.left with
    | [] => none
    | x :: l => some ⟨t, l, x :: a :: c.right.tail⟩

/-- **The configuration after `n` steps,** or `none` if the machine halted or crashed first. -/
def run : Nat → Cfg Q A → Option (Cfg Q A)
  | 0, c => some c
  | n + 1, c => (M.step c).bind (run n)

/-- **The initial configuration** on input `w`: control `q`, head on the first input cell. -/
def init (q : Q) (w : List A) : Cfg Q A := ⟨q, [], w⟩

/-- **The configuration's transition issues a left instruction** (including one from the leftmost
cell, which crashes). -/
def movesLeft (c : Cfg Q A) : Prop := ∃ t a, M.δ c.q (M.read c) = some (t, a, .left)

/-- **Some step of the run issues a left instruction.** Starting from configuration `c`, the run
reaches, after some finite number of steps, a configuration whose transition issues a left
instruction (including one that crashes at the left end). -/
def EventuallyLeft (c : Cfg Q A) : Prop := ∃ n c', M.run n c = some c' ∧ M.movesLeft c'

/-- **The action table of a `Machine`.** For a control `q` reading `a`, a missing transition gives
`halt`, a left instruction gives `left`, and a right move into control `t` writing `c` gives
`right t c`. -/
def table (q : Q) (a : A) : Action Q A :=
  match M.δ q a with
  | none => .halt
  | some (_, _, .left) => .left
  | some (t, c, .right) => .right t c

private theorem unfold (c : Cfg Q A) : M.EventuallyLeft c ↔
    match M.table c.q (M.read c) with
    | .halt => False
    | .left => True
    | .right t a => M.EventuallyLeft ⟨t, a :: c.left, c.right.tail⟩ := by
  unfold table
  rcases h : M.δ c.q (M.read c) with _ | ⟨t, a, _ | _⟩
  · simp only
    refine iff_of_false ?_ id
    rintro ⟨n, c', r, t, a, e⟩
    cases n with
    | zero => cases r; rw [h] at e; cases e
    | succ n => simp [run, step, h] at r
  · exact iff_of_true ⟨0, c, rfl, t, a, h⟩ trivial
  · simp only
    constructor
    · rintro ⟨n, c', r, mv⟩
      cases n with
      | zero => cases r; obtain ⟨_, _, e⟩ := mv; rw [h] at e; cases e
      | succ n => exact ⟨n, c', by simpa [run, step, h] using r, mv⟩
    · rintro ⟨n, c', r, mv⟩
      exact ⟨n + 1, c', by simpa [run, step, h] using r, mv⟩

private theorem blankPart (q : Q) (l : List A) : M.EventuallyLeft ⟨q, l, []⟩ ↔
    ∃ n, leftAt M.table M.blank ((follow M.table M.blank)^[n] q) = true := by
  constructor
  · rintro ⟨n, c', r, mv⟩
    induction n generalizing q l with
    | zero =>
      cases r; obtain ⟨t, a, e⟩ := mv
      exact ⟨0, by simp [leftAt, table, read] at e ⊢; simp [e]⟩
    | succ n ih =>
      rcases h : M.δ q M.blank with _ | ⟨t, a, _ | _⟩
      · simp [run, step, read, h] at r
      · exact ⟨0, by simp [leftAt, table, h]⟩
      · obtain ⟨m, hm⟩ := ih t (a :: l) (by simpa [run, step, read, h] using r)
        refine ⟨m + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        have : follow M.table M.blank q = t := by simp [follow, table, h]
        rwa [this]
  · rintro ⟨n, hn⟩
    induction n generalizing q l with
    | zero =>
      simp only [Function.iterate_zero, id, leftAt, table] at hn
      rcases h : M.δ q M.blank with _ | ⟨t, a, _ | _⟩ <;> simp [h] at hn
      exact ⟨0, _, rfl, t, a, by simpa [read] using h⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply] at hn
      rcases h : M.δ q M.blank with _ | ⟨t, a, _ | _⟩
      · have : follow M.table M.blank q = q := by simp [follow, table, h]
        rw [this, Function.iterate_fixed this] at hn
        simp [leftAt, table, h] at hn
      · exact ⟨0, _, rfl, t, a, by simpa [read] using h⟩
      · have : follow M.table M.blank q = t := by simp [follow, table, h]
        rw [this] at hn
        obtain ⟨m, c', r, mv⟩ := ih t (a :: l) hn
        exact ⟨m + 1, c', by simpa [run, step, read, h] using r, mv⟩

/-- **A machine eventually issues a left instruction exactly when the bounded checker says so.**
For a machine with finitely many controls, start control `q` and input `w`, the checker
`check` applied to the machine's action table, its blank and `q`, `w` returns `true` exactly
when some step of the machine's run on `w` from `q`, with the head on the first input cell,
issues a left instruction (one that crashes at the leftmost cell counts).

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 7, §7.13, Theorem 19, p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. -/
theorem check_iff_eventuallyLeft [Fintype Q] (q : Q) (w : List A) :
    check M.table M.blank q w = true ↔ M.EventuallyLeft (init q w) := by
  rw [criterion]
  change _ ↔ M.EventuallyLeft ⟨q, [], w⟩
  generalize ([] : List A) = l
  induction w generalizing q l with
  | nil => exact (M.blankPart q l).symm
  | cons x w ih =>
    rw [M.unfold]
    simp only [scan, read, List.headD_cons, List.tail_cons]
    rcases M.table q x with _ | _ | ⟨t, a⟩
    · simp
    · simp
    · exact ih t (a :: l)

end Machine

end RightwardCycle
