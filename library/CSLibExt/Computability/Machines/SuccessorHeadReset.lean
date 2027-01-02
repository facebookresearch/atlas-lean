/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Machines.Turing.SingleTape.Deterministic
public import MathlibExt.Data.Nat.BitEncodingLaws
import Mathlib.Tactic

/-! # A single-tape binary successor with its head reset -/

@[expose] public section

namespace HeadSuccessor

/-- **Four phases of a binary successor head.**
The control seeks the right blank, propagates a carry towards the left, rewinds to the
left boundary, or stops. The stopped configuration makes no further transitions.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 4.4, p. 153, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The exercise specifies increment with the head returned; these phases implement it. -/
inductive Phase where | seek | carry | rewind | done deriving DecidableEq, Repr

/-- **Fenced tape at a head boundary.**
The two lists are the written row on the left (nearest first) and on the right (forward
order) of the boundary. A rightward step crosses the first right cell; a leftward one
crosses the first left cell. At either end the missing cell is blank.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 4.4, p. 153, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The zipper implements the single tape; phases below specify which side is scanned. -/
structure Tape where
  phase : Phase
  left : List Bool
  right : List Bool
  deriving DecidableEq, Repr

/-- **One local head action on the binary row.**
Seeking crosses one bit to the right; at the end the control switches to carry. Carry reads
the nearest left bit: replace one by zero and continue, or replace zero by one and rewind.
At the left blank, an outstanding carry writes a new leading one. Rewind crosses the
remaining prefix to the left; completion leaves the head boundary before the first bit.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 4.4, p. 153, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The transition and clock conventions are supplied here. -/
def tick : Tape → Tape
  | ⟨.seek,l,b::r⟩ => ⟨.seek,b::l,r⟩
  | ⟨.seek,l,[]⟩ => ⟨.carry,l,[]⟩
  | ⟨.carry,true::l,r⟩ => ⟨.carry,l,false::r⟩
  | ⟨.carry,false::l,r⟩ => ⟨.rewind,l,true::r⟩
  | ⟨.carry,[],r⟩ => ⟨.done,[],true::r⟩
  | ⟨.rewind,b::l,r⟩ => ⟨.rewind,l,b::r⟩
  | ⟨.rewind,[],r⟩ => ⟨.done,[],r⟩
  | t@⟨.done,_,_⟩ => t

/-- **Run for a specified number of local actions.**
Zero fuel leaves the given control and tapes unchanged. At positive fuel perform one action
and use the remaining fuel from the new configuration.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 4.4, p. 153, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The bound counts actions in this boundary-based implementation. -/
def run : Nat → Tape → Tape
  | 0,t => t
  | n+1,t => run n (tick t)

private def increment : List Bool → List Bool
  | [] => [true]
  | true :: xs => false :: increment xs
  | false :: xs => true :: xs

private theorem seek_all (r l : List Bool) (fuel : Nat) :
    run (r.length+1+fuel) ⟨.seek,l,r⟩ = run fuel ⟨.carry,r.reverse ++ l,[]⟩ := by
  induction r generalizing l with
  | nil => simp [run,tick,Nat.add_comm 1 fuel]
  | cons b r ih =>
    rw [List.length_cons,show r.length+1+1+fuel = (r.length+1+fuel)+1 by omega]
    simpa [run,tick,List.reverse_cons,List.append_assoc] using ih (b::l)

private theorem unwind (l r : List Bool) : run (l.length+1) ⟨.rewind,l,r⟩ =
    ⟨.done,[],l.reverse ++ r⟩ := by
  induction l generalizing r with
  | nil => rfl
  | cons b l ih => simpa [run,tick,List.reverse_cons,List.append_assoc] using ih (b::r)

private theorem propagate (l r : List Bool) : run (l.length+1) ⟨.carry,l,r⟩ =
    ⟨.done,[],(increment l).reverse ++ r⟩ := by
  induction l generalizing r with
  | nil => rfl
  | cons b l ih => cases b with
    | false =>
      simpa [run,tick,increment,List.reverse_cons,List.append_assoc] using unwind l (true::r)
    | true => simpa [run,tick,increment,List.reverse_cons,List.append_assoc] using ih (false::r)

/-- Incrementing the reversed row adds one to its big-endian value. -/
private theorem inc_val (l : List Bool) :
    Nat.ofBitsBE (increment l).reverse = Nat.ofBitsBE l.reverse + 1 := by
  have h0 : Nat.ofBitsBE [false] = 0 := rfl
  have h1 : Nat.ofBitsBE [true] = 1 := rfl
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b <;>
      simp only [increment, List.reverse_cons, Nat.ofBitsBE_append, ih, List.length_singleton,
        pow_one, h0, h1]
    omega

/-- **The finished tape holds the big-endian successor with the head reset.**
For any binary row `w` of length $n$, including padded inputs and the empty zero row, after
$2n+2$ boundary actions from the seeking control with the boundary before `w`, the control is
stopped with the boundary before the whole output row, and the big-endian value
(`Nat.ofBitsBE`) of that row is one more than the big-endian value of `w`. The count is of
local boundary actions; `machine_outputsWithinTime` gives the corresponding single-tape
machine statement.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 4.4, p. 153, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The prescribed output and head position are verified here under the stated encoding. -/
theorem result (w : List Bool) : ∃ out, run (2*w.length+2) ⟨.seek,[],w⟩ = ⟨.done,[],out⟩ ∧
    Nat.ofBitsBE out = Nat.ofBitsBE w + 1 := by
  refine ⟨(increment w.reverse).reverse,?_,?_⟩
  · rw [show 2*w.length+2 = w.length+1+(w.reverse.length+1) by simp; omega,seek_all]
    simpa using propagate w.reverse []
  · simpa using inc_val w.reverse

open Cslib.Turing Relation

/-- The four phases form a finite type. -/
instance : Fintype Phase :=
  ⟨{.seek, .carry, .rewind, .done}, fun x => by cases x <;> decide⟩

/-- **The binary successor as a single-tape Turing machine.**
A machine over the bits with states `seek`, `carry` and `rewind` (start state `seek`; the
state `done` halts at once, writing back the symbol read). In `seek`, a bit is kept and the
head moves right; on a blank the head moves left and the state becomes `carry`. In `carry`,
a one becomes a zero and the head moves left; a zero becomes a one, the head moves left and
the state becomes `rewind`; on a blank a one is written and the machine halts without
moving. In `rewind`, a bit is kept and the head moves left; on a blank the head moves right
and the machine halts.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 4.4, p. 153, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The exercise specifies the task; this transition table is supplied here. -/
def machine : SingleTapeTM Bool where
  State := Phase
  q₀ := Phase.seek
  tr
    | .seek, some b => (⟨some b, some .right⟩, some Phase.seek)
    | .seek, none => (⟨none, some .left⟩, some Phase.carry)
    | .carry, some true => (⟨some false, some .left⟩, some Phase.carry)
    | .carry, some false => (⟨some true, some .left⟩, some Phase.rewind)
    | .carry, none => (⟨some true, none⟩, none)
    | .rewind, some b => (⟨some b, some .left⟩, some Phase.rewind)
    | .rewind, none => (⟨none, some .right⟩, none)
    | .done, a => (⟨a, none⟩, none)

/-- The machine configuration matching a boundary configuration: in `seek` the head reads the
first cell right of the boundary; in `carry` and `rewind` it reads the first cell left of it;
`done` is the halted configuration with the head on the first cell of the right row. -/
private def toCfg : Tape → machine.Cfg
  | ⟨.seek,l,r⟩ => ⟨some Phase.seek, ⟨r.head?, StackTape.mapSome l, StackTape.mapSome r.tail⟩⟩
  | ⟨.carry,l,r⟩ => ⟨some Phase.carry, ⟨l.head?, StackTape.mapSome l.tail, StackTape.mapSome r⟩⟩
  | ⟨.rewind,l,r⟩ =>
    ⟨some Phase.rewind, ⟨l.head?, StackTape.mapSome l.tail, StackTape.mapSome r⟩⟩
  | ⟨.done,_,r⟩ => ⟨none, BiTape.mk₁ r⟩

private theorem mapSome_head (l : List Bool) : (StackTape.mapSome l).head = l.head? := by
  cases l <;> rfl

private theorem mapSome_tail (l : List Bool) :
    (StackTape.mapSome l).tail = StackTape.mapSome l.tail := by
  cases l <;> rfl

private theorem cons_mapSome (b : Bool) (l : List Bool) :
    StackTape.cons (some b) (StackTape.mapSome l) = StackTape.mapSome (b :: l) := rfl

private theorem cons_none_mapSome_nil :
    StackTape.cons none (StackTape.mapSome ([] : List Bool)) = StackTape.mapSome [] := rfl

/-- Away from `done`, one boundary action is one machine step. -/
private theorem step_toCfg (t : Tape) (h : t.phase ≠ .done) :
    machine.step (toCfg t) = some (toCfg (tick t)) := by
  obtain ⟨ph, l, r⟩ := t
  cases ph with
  | done => exact absurd rfl h
  | seek =>
    cases r with
    | nil =>
      simp only [toCfg, tick, SingleTapeTM.step, machine, List.head?_nil, BiTape.write,
        BiTape.optionMove, BiTape.move, BiTape.moveLeft, mapSome_head, mapSome_tail,
        List.tail_nil, cons_none_mapSome_nil]
    | cons b r =>
      simp only [toCfg, tick, SingleTapeTM.step, machine, List.head?_cons, List.tail_cons,
        BiTape.write, BiTape.optionMove, BiTape.move, BiTape.moveRight, mapSome_head,
        mapSome_tail, cons_mapSome]
  | carry =>
    rcases l with _ | ⟨_ | _, l⟩
    · rfl
    · simp only [toCfg, tick, SingleTapeTM.step, machine, List.head?_cons, List.tail_cons,
        BiTape.write, BiTape.optionMove, BiTape.move, BiTape.moveLeft, mapSome_head,
        mapSome_tail, cons_mapSome]
    · simp only [toCfg, tick, SingleTapeTM.step, machine, List.head?_cons, List.tail_cons,
        BiTape.write, BiTape.optionMove, BiTape.move, BiTape.moveLeft, mapSome_head,
        mapSome_tail, cons_mapSome]
  | rewind =>
    rcases l with _ | ⟨b, l⟩
    · cases r <;> rfl
    · simp only [toCfg, tick, SingleTapeTM.step, machine, List.head?_cons, List.tail_cons,
        BiTape.write, BiTape.optionMove, BiTape.move, BiTape.moveLeft, mapSome_head,
        mapSome_tail, cons_mapSome]

private theorem run_done (n : Nat) (l r : List Bool) : run n ⟨.done,l,r⟩ = ⟨.done,l,r⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- Each run of boundary actions is simulated by the machine within as many steps. -/
private theorem simulate (n : Nat) (t : Tape) :
    RelatesWithinSteps machine.TransitionRelation (toCfg t) (toCfg (run n t)) n := by
  induction n generalizing t with
  | zero => exact RelatesWithinSteps.refl _
  | succ n ih =>
    by_cases h : t.phase = .done
    · obtain ⟨ph, l, r⟩ := t
      subst h
      rw [run_done]
      exact RelatesWithinSteps.mono (Nat.zero_le _) (RelatesWithinSteps.refl _)
    · rw [show run (n+1) t = run n (tick t) from rfl, Nat.add_comm]
      exact (RelatesWithinSteps.single (r := machine.TransitionRelation)
        (step_toCfg t h)).trans (ih (tick t))

/-- **The single-tape machine computes the big-endian successor with its head reset.**
For every binary row `w` of length $n$, including padded rows and the empty row,
`machine` started in its start state with the head on the first bit of `w`, or on a blank
if `w` is empty (Cslib's `initCfg`) halts within $2n+2$ steps with the head on the first bit of an output row
(Cslib's `haltCfg`, `OutputsWithinTime`), and the big-endian value (`Nat.ofBitsBE`) of that
output row is one more than the big-endian value of `w`.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 4.4, p. 153, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The machine, the step bound and the proof are supplied here. -/
theorem machine_outputsWithinTime (w : List Bool) : ∃ out,
    machine.OutputsWithinTime w out (2*w.length+2) ∧ Nat.ofBitsBE out = Nat.ofBitsBE w + 1 := by
  obtain ⟨out, hrun, hval⟩ := result w
  refine ⟨out, ?_, hval⟩
  have hsim := simulate (2*w.length+2) ⟨.seek,[],w⟩
  rw [hrun] at hsim
  have hinit : toCfg ⟨.seek,[],w⟩ = machine.initCfg w := by
    cases w <;> rfl
  rw [hinit] at hsim
  exact hsim

end HeadSuccessor
