/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.SingleTape.TapeView
public import Cslib.Computability.Machines.Turing.SingleTape.Deterministic

/-!
# Folding a two-sided Turing tape onto a half-line

A CSLib `SingleTapeTM` stores its tape relative to the head. To fold it about a fixed origin,
`encode` also takes the current integer head position. Physical column `i : ℕ` holds the cells at
`i` and `-(i+1)`; column zero carries an additional marker bit. Only the encoder uses the integer
position. The compiled transition sees the control and **one** physical symbol. It writes back
the marker unchanged, even when erasing a simulated cell.

Unlike the diagram in the lecture, we put `-1` under `0`, not under `+1`. At the marked end the
simulator can therefore cross the fold by changing tracks without moving. We use CSLib's optional
movement and optional next state: the final instruction still writes and moves, and a halted
configuration has no successor. The exact step count is for this stay-allowed target, starting
with the tape already encoded; it is not an input conversion or output-cleanup bound.

Source: J. Erickson, *Models of Computation* (28 December 2018), Lecture 6, §6.6, pp. 10–11,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes a marked fold with a reversed negative track and states a linear simulation bound.
The offset pairing, stationary crossing and exact step count starting on the encoded tape are
the conventions and result proved here.
-/

@[expose] public section

set_option autoImplicit false

open _root_.Turing Relation

namespace Cslib.Turing.SingleTapeTM.FoldedTape

/-- **Configuration on a half-line.** The head rests on a natural-numbered cell. The control
state is separate from the head position and the tape contents. -/
structure HalfCfg (Q A : Type) where
  /-- **Control state** at the current step. -/
  state : Q
  /-- **Physical head position**, counted from the left end. -/
  pos : ℕ
  /-- **Physical tape**, with one symbol per cell. -/
  tape : ℕ → A

/-- **Movement on a half-line.** A left move at the end leaves the head at zero. -/
def advance (i : ℕ) : Option Dir → ℕ
  | none => i
  | some .left => i.pred
  | some .right => i + 1

/-- **One step on the half-line.** The table sees only the control and the scanned symbol.
A missing instruction stops; otherwise the machine writes one symbol, changes state and moves
at most one cell. A left move at zero would stay there. -/
def HalfCfg.step {Q A : Type} (δ : Q → A → Option (Q × A × Option Dir)) (c : HalfCfg Q A) :
    Option (HalfCfg Q A) :=
  (δ c.state (c.tape c.pos)).map fun (q, a, d) ↦
    ⟨q, advance c.pos d, Function.update c.tape c.pos a⟩

/-- **Symbol on the folded tape.** A marker bit and two independently writable source cells.
The first cell represents the nonnegative track and the second the negative track. A blank is
`none` on either track. -/
abbrev Cell (Γ : Type) := Bool × Option Γ × Option Γ

/-- **Negative-track flag.** This bit selects the second component precisely at negative indices. -/
def negative : ℤ → Bool
  | .ofNat _ => false
  | .negSucc _ => true

/-- **Physical column.** The two positions $i$ and $-i-1$ share column $i$. -/
def column : ℤ → ℕ
  | .ofNat i | .negSucc i => i

private def index : Bool → ℕ → ℤ
  | false => Int.ofNat
  | true => Int.negSucc

private theorem index_column (z : ℤ) : index (negative z) (column z) = z := by cases z <;> rfl

/-- **Read the active track.** The other track and the marker do not affect the source symbol. -/
def readTrack {Γ : Type} (neg : Bool) (a : Cell Γ) : Option Γ :=
  if neg then a.2.2 else a.2.1

/-- **Write the active track.** The marker and the unselected source cell are unchanged. -/
def writeTrack {Γ : Type} (neg : Bool) (a : Cell Γ) (b : Option Γ) : Cell Γ :=
  if neg then (a.1, a.2.1, b) else (a.1, b, a.2.2)

/-- **Route a simulated move.** Given the track bit and the scanned marker, return the next
track and a physical move. Switching tracks at the marked end requires no physical motion. -/
def route : Bool → Bool → Option Dir → Bool × Option Dir
  | s, _, none => (s, none)
  | false, mark, some .left => if mark then (true, none) else (false, some .left)
  | true, mark, some .right => if mark then (false, none) else (true, some .left)
  | false, _, some .right => (false, some .right)
  | true, _, some .left => (true, some .right)

variable {Γ : Type} [Inhabited Γ] [Fintype Γ] (tm : SingleTapeTM Γ)

/-- **Finite control for the simulation.** The optional source state records whether the machine
has halted; the Boolean is true exactly on the negative track, even after a halting move. -/
abbrev Control := Option tm.State × Bool

/-- **Size of the compiled alphabet and control.** With $g$ nonblank symbols and $s$ running
states, there are $2(g+1)^2$ physical symbols and $2(s+1)$ control states. The factors
of two count the marker and the orientation, respectively. -/
theorem card_cell_and_control :
    Fintype.card (Cell Γ) = 2 * (Fintype.card Γ + 1) ^ 2 ∧
    Fintype.card (Control tm) = 2 * (Fintype.card tm.State + 1) := by
  simp [Cell, Control, pow_two, Nat.mul_comm 2]

/-- **Transition table of the folded machine.** Read the track selected by the control, run the
source instruction, and write only its selected track. Reverse the sense of motion on the
negative track. An inward move at the marker switches tracks without moving the physical head.
The table has no head-position argument. A halted source state gives no instruction.

Source: Jeff Erickson, *Models of Computation*, Lecture 6 (Fall 2016), §6.6, “Doubly-Infinite
Tape”, printed p. 10 (compilation dated 28 December 2018),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>, for the marked
fold. The stationary crossing and CSLib halting convention are choices of this simulation. -/
def transition : Control tm → Cell Γ → Option (Control tm × Cell Γ × Option Dir)
  | (none, _), _ => none
  | (some q, s), cell =>
    let (stmt, q') := tm.tr q (readTrack s cell)
    let (s', d) := route s cell.1 stmt.movement
    some ((q', s'), writeTrack s cell stmt.symbol, d)

/-- **Contents of a folded column.** With the source head at $z$, read both absolute positions
of column $i$ as offsets from that head, and mark the column if and only if $i=0$. -/
def foldCells (z : ℤ) (t : BiTape Γ) (i : ℕ) : Cell Γ :=
  (decide (i = 0), t.toTape.nth (Int.ofNat i - z), t.toTape.nth (Int.negSucc i - z))

/-- **Encoding a two-sided configuration.** Given the absolute head position $z$, put the
source cells at $i$ and $-i-1$ into physical column $i$, mark exactly column zero, and put the
head over the column containing $z$. The control remembers which track contains $z$.

Source: Jeff Erickson, *Models of Computation*, Lecture 6 (Fall 2016), §6.6, “Doubly-Infinite
Tape”, printed p. 10 (compilation dated 28 December 2018),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>, for the reverse
negative track. Pairing $-1$ with $0$ and keeping the marker in a bit are our conventions. -/
def encode (z : ℤ) (c : tm.Cfg) : HalfCfg (Control tm) (Cell Γ) :=
  ⟨(c.state, negative z), column z, foldCells z c.BiTape⟩

/-- **Folded input word.** At the initial head position zero the nonnegative track contains the
input word followed by blanks. The entire negative track is blank, and only zero is marked. -/
theorem encode_init_tape (w : List Γ) (i : ℕ) :
    (encode tm 0 (tm.initCfg w)).tape i = (decide (i = 0), w[i]?, none) := by
  simp only [encode, initCfg, foldCells, sub_zero, BiTape.nth_toTape_mk₁]
  simp

section
omit [Inhabited Γ] [Fintype Γ]

private theorem read_foldCells (z x : ℤ) (t : BiTape Γ) :
    readTrack (negative x) (foldCells z t (column x)) = t.toTape.nth (x - z) := by
  cases x <;> rfl

private theorem biTape_ext {t u : BiTape Γ} (h : ∀ i, t.toTape.nth i = u.toTape.nth i) :
    t = u := by
  apply BiTape.toTape_injective
  generalize t.toTape = T at h ⊢
  generalize u.toTape = U at h ⊢
  obtain ⟨a, l, r⟩ := T
  obtain ⟨b, s, v⟩ := U
  congr
  · exact h 0
  · exact ListBlank.ext fun n ↦ h (.negSucc n)
  · exact ListBlank.ext fun n ↦ h (.ofNat (n + 1))

end

/-- **The folded configuration determines its source.** Equality of two encodings implies
both equality of absolute head positions and equality of CSLib configurations, including their
whole tapes. This also distinguishes the two positions that share any one physical column. -/
theorem encode_injective : Function.Injective (fun p : ℤ × tm.Cfg ↦ encode tm p.1 p.2) := by
  rintro ⟨z, ⟨q, t⟩⟩ ⟨w, ⟨r, u⟩⟩ h
  have hz := congrArg (fun c ↦ index c.state.2 c.pos) h
  change index (negative z) (column z) = index (negative w) (column w) at hz
  simp only [index_column] at hz
  subst w
  have hq : q = r := congrArg (fun c ↦ c.state.1) h
  have ht : t = u := by
    apply biTape_ext
    intro i
    have e := congrArg (fun c ↦ readTrack (negative (i + z)) (c.tape (column (i + z)))) h
    simpa only [encode, read_foldCells, add_sub_cancel_right] using e
  cases ht; cases hq; rfl

private theorem route_correct (z : ℤ) (d : Option Dir) :
    let r := route (negative z) (decide (column z = 0)) d
    (r.1, advance (column z) r.2) =
      (negative (z + BiTape.optionMoveOffset d), column (z + BiTape.optionMoveOffset d)) := by
  rcases z with (_ | n) | (_ | n) <;> rcases d with _ | _ | _ <;> try rfl
  change (false, n) = (negative ((n + 1 : ℕ) - (1 : ℤ)), column ((n + 1 : ℕ) - (1 : ℤ)))
  rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega]
  rfl

section
omit [Inhabited Γ] [Fintype Γ]

private theorem absCell_after (t : BiTape Γ) (z x : ℤ) (a : Option Γ) (d : Option Dir) :
    ((t.write a).optionMove d).toTape.nth (x - (z + BiTape.optionMoveOffset d)) =
      if x = z then a else t.toTape.nth (x - z) := by
  simp only [BiTape.nth_toTape_write_optionMove,
    show x - (z + BiTape.optionMoveOffset d) + BiTape.optionMoveOffset d = x - z by omega,
    sub_eq_zero]

private theorem foldCells_after (t : BiTape Γ) (z : ℤ) (a : Option Γ) (d : Option Dir) :
    foldCells (z + BiTape.optionMoveOffset d) ((t.write a).optionMove d) =
      Function.update (foldCells z t) (column z)
        (writeTrack (negative z) (foldCells z t (column z)) a) := by
  funext i
  cases z with
  | ofNat k | negSucc k =>
    by_cases e : i = k
    · subst i
      simp only [column, negative, Function.update_self, foldCells, absCell_after, writeTrack]
      simp
      rfl
    · simp only [column, Function.update_of_ne e, foldCells, absCell_after]
      simp [e]

end

/-- **A single instruction is simulated in one step.** If the source in state $q$ reads the head
of $t$, writes $a$, moves by $d$ (possibly staying), and enters $q'$, the compiled step produces
exactly the encoding of that successor. This includes a write and move into the halted state. -/
theorem step_encode (z : ℤ) (q : tm.State) (t : BiTape Γ) (a : Option Γ) (d : Option Dir)
    (q' : Option tm.State) (h : tm.tr q t.head = (⟨a, d⟩, q')) :
    HalfCfg.step (transition tm) (encode tm z ⟨some q, t⟩) =
      some (encode tm (z + BiTape.optionMoveOffset d) ⟨q', (t.write a).optionMove d⟩) := by
  have hs := congrArg Prod.fst (route_correct z d)
  have hp := congrArg Prod.snd (route_correct z d)
  simp only [HalfCfg.step, encode, transition, read_foldCells, sub_self, Tape.nth_zero,
    BiTape.head_toTape, h, Option.map_some, Option.some.injEq, HalfCfg.mk.injEq]
  exact ⟨Prod.ext rfl hs, hp, (foldCells_after t z a d).symm⟩

/-- **Halting is preserved and reflected.** From any encoded configuration the half-line machine
has no next step exactly when the CSLib machine has no next step. -/
theorem step_encode_eq_none_iff (z : ℤ) (c : tm.Cfg) :
    HalfCfg.step (transition tm) (encode tm z c) = none ↔ tm.step c = none := by
  obtain ⟨_ | q, t⟩ := c
  · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · cases h : tm.tr q t.head with
    | mk stmt q' =>
      obtain ⟨a, d⟩ := stmt
      rw [step_encode tm z q t a d q' h]
      simp [SingleTapeTM.step, h]

/-- **A two-sided run of $n$ steps takes $n$ steps on the half-line.** Start with any source
configuration and its encoding at absolute head position $z$. For every source run of length
$n$, the folded machine reaches the encoding of the final configuration at some absolute head
position in exactly $n$ steps. The physical head is always a natural number. The target
may stay put,
and the step count starts at the encoded configuration.

Source: Jeff Erickson, *Models of Computation*, Lecture 6 (Fall 2016), §6.6, “Doubly-Infinite
Tape”, printed p. 10 (two-track construction) and p. 11 (linear step bound), compilation dated
28 December 2018, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>,
for linear overhead; the exact count with stay moves is proved here. -/
theorem relatesInSteps_encode {c c' : tm.Cfg} {n : ℕ}
    (h : RelatesInSteps tm.TransitionRelation c c' n) (z : ℤ) :
    ∃ w : ℤ, RelatesInSteps (fun x y ↦ HalfCfg.step (transition tm) x = some y)
      (encode tm z c) (encode tm w c') n := by
  induction h with
  | refl => exact ⟨z, .refl _⟩
  | tail mid last k _ hstep ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨_ | q, t⟩ := mid
    · cases hstep
    · cases he : tm.tr q t.head with
      | mk stmt q' =>
        obtain ⟨a, d⟩ := stmt
        change tm.step _ = some last at hstep
        simp only [SingleTapeTM.step, he, Option.some.injEq] at hstep
        subst last
        exact ⟨_, .tail _ _ _ k hw (step_encode tm w q t a d q' he)⟩

end Cslib.Turing.SingleTapeTM.FoldedTape
