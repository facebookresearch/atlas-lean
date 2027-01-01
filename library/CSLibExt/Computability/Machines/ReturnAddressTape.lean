/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Chain
import Mathlib.Tactic

/-! # Compiling calls and returns to an auxiliary address tape -/

@[expose] public section
namespace ReturnTape

/-- **Subroutine instructions without local data.**
An ordinary instruction jumps to its target; a call gives both an entry and a continuation.
A return jumps to the most recently saved continuation. A missing instruction or a return
without a caller is undefined.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.7.1, p. 13,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture's
simplest call-stack model has no local memory. -/
inductive Instr (Q : Type*) where
  | jump (target : Q) | call (entry cont : Q) | ret
  deriving Repr, DecidableEq

/-- **One source step with a list of pending continuations.**
The list is in return order. A call pushes its explicit continuation and a return pops it.
The program table takes the current control as input; a missing instruction has no successor.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.7.1, p. 13,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The stack
operations implement the call and return convention in the lecture. -/
def source {Q : Type*} (program : Q → Option (Instr Q)) (x : Q × List Q) : Option (Q × List Q) := do
  match ← program x.1 with
  | .jump q => return (q,x.2)
  | .call q c => return (q,c::x.2)
  | .ret => match x.2 with | [] => none | q::rs => some (q,rs)

/-- **One physical action on a blank-ended address tape.**
A state is a control (`some q` for a program location, `none` for the pending phase of a
return), the cells left of the head ordered nearest first, and the cells at and right of the
head, followed by implicit blanks. On a normal state `(some q, l, [])`, whose head scans the
first blank beyond the stack: a jump to `s` gives `(some s, l, [])`; a call with entry `s`
and continuation `c` gives `(some s, c :: l, [])`; a return with `l = c :: ls` moves left to
the pending state `(none, ls, [c])`; a return with `l = []` or a missing instruction has no
successor. On a pending state `(none, l, c :: r)` the result is `(some c, l, r)`; for the
pending states `(none, ls, [c])` that returns produce, this reads and erases `c` and leaves
the head on that newly blank cell. Every other state (a normal state with cells at or right
of the head, or a pending state with none) has no successor.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.7.1, p. 13,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This makes the
auxiliary tape of the lecture and its read/erase phases explicit. -/
def tick {Q : Type*} (program : Q → Option (Instr Q)) :
    Option Q × List Q × List Q → Option (Option Q × List Q × List Q)
  | (some q,l,[]) => do
    match ← program q with
    | .jump s => return (some s,l,[])
    | .call s c => return (some s,c::l,[])
    | .ret => match l with | [] => none | c::ls => some (none,ls,[c])
  | (none,l,c::r) => some (some c,l,r)
  | _ => none

private def run {X : Type*} (f : X → Option X) : Nat → X → Option X
  | 0,x => some x
  | n+1,x => (f x).bind (run f n)

private theorem add {X} (f : X → Option X) (m n : Nat) (x y : X) (h : run f m x = some y) :
    run f (m+n) x = run f n y := by
  induction m generalizing x with
  | zero => cases h; simp
  | succ m ih => cases e : f x with
    | none => simp [run,e] at h
    | some z => rw [Nat.succ_add,run,e]; exact ih z (by simpa [run,e] using h)

private def isRet {Q} (p : Q → Option (Instr Q)) (x : Q × List Q) : Bool :=
  match p x.1 with | some .ret => true | _ => false
private def normal {Q} (x : Q × List Q) : Option Q × List Q × List Q := (some x.1,x.2,[])

/-- **A finite legal trace costs one physical tick per instruction plus one per return.**
Take a list of pre-instruction states followed by a final state. If each source transition
is legal, the physical run starts and ends in normal phase with the same control and stack.
Each return adds exactly one tick to this simulation schedule, including consecutive returns.
For an empty trace there is no instruction and the endpoint is unchanged.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.7.1, p. 13,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The timing
statement is proved here for the displayed tape protocol. -/
theorem simulation {Q : Type*} (program : Q → Option (Instr Q)) (xs : List (Q × List Q))
    (last : Q × List Q)
    (legal : List.IsChain (fun x y => source program x = some y) (xs ++ [last])) :
    (List.range (xs.length+(xs.filter (fun x => match program x.1 with
      | some .ret => true | _ => false)).length)).foldlM (fun x _ => tick program x)
        (some (xs.headD last).1,(xs.headD last).2,[]) = some (some last.1,last.2,[]) := by
  have trace (n : Nat) (s) : (List.range n).foldlM (fun x _ => tick program x) s =
      run (tick program) n s := by
    have anyList (l : List Nat) (y) : l.foldlM (fun x _ => tick program x) y =
        run (tick program) l.length y := by
      induction l generalizing y with
      | nil => rfl
      | cons a l ih =>
        simp only [List.foldlM_cons,List.length_cons,run]
        cases e : tick program y with
        | none => rfl
        | some z => exact ih z
    simpa using anyList (List.range n) s
  rw [trace]
  change run _ (xs.length+(xs.filter (isRet program)).length) (normal _) = some (normal _)
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have chain := List.isChain_cons.mp legal
    have hs : source program x = some (xs.headD last) := by cases xs <;> exact chain.1 _ rfl
    have blk : run (tick program) (if isRet program x then 2 else 1) (normal x) =
        some (normal (xs.headD last)) := by
      obtain ⟨q,st⟩ := x; cases e : program q with
      | none => simp [source,e] at hs
      | some op => cases op <;> cases st <;> simp [source,e] at hs <;>
                    simp [←hs,run,tick,normal,isRet,e]
    have eq : (x::xs).length+((x::xs).filter (isRet program)).length =
        (if isRet program x then 2 else 1)+(xs.length+(xs.filter (isRet program)).length) := by
      cases e : isRet program x <;> simp [e] <;> omega
    rw [eq,List.headD_cons,add _ _ _ _ _ blk]; exact ih chain.2

end ReturnTape
