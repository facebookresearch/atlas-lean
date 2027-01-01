/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import CSLibExt.Algorithms.Lean.CoalitionalGames.PositivePowerBinaryCountdown
import Mathlib.Tactic.Linarith

/-! # Moving a second tape head to a binary address

The control does not inspect the address as a natural number. The zipper describes which cell
is under the first head. Delimiters may be read but not crossed. The data tape does not change;
only its head position is recorded, since its symbols never affect this subroutine.
-/
@[expose] public section
namespace Cslib.Computability.TapeSeek

/-- **Delimited little-endian address tape with a movable head.**
The current cell is either a left delimiter, a digit, or a right delimiter. Digits to the left
of the head are stored nearest first; digits to its right are stored in forward order. The
delimiter constructors store the remaining digits and cover the empty row as well.

Source: Arora and Barak, joint 8 January 2007 draft, §1.2.3, Example 1.12, p. 22,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source states that a binary address on one tape can position the other head. Here the
address is stored in delimited little-endian form. -/
inductive Cursor where
  | leftEnd (right : List Bool)
  | digit (left : List Bool) (here : Bool) (right : List Bool)
  | rightEnd (left : List Bool)
deriving DecidableEq, Repr
private def front (l : List Bool) : List Bool → Cursor
  | [] => .rightEnd l | b::r => .digit l b r
private def back : List Bool → List Bool → Cursor
  | [], r => .leftEnd r | a::l, r => .digit l a r

/-- **Finite control of the head-positioning machine.**
A borrow searches for a one. A successful decrement rewinds to the left delimiter; underflow
instead clears the touched bits while rewinding and then halts. Each state inspects just the
current tape symbol, not the entire numerical address.

Source: Arora and Barak, joint 8 January 2007 draft, §1.2.3, Example 1.12, p. 22,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source states that a binary address on one tape can position the other head. The four
control states are supplied here. -/
inductive Mode where | borrow | rewind | clear | halt deriving DecidableEq, Repr

/-- **Start a seek at the low bit with the data head at an arbitrary position.**
The binary row may be empty or have redundant high zeros. The starting data head is an offset
on a one-sided tape; starting at zero seeks an absolute address, and any other start seeks a
relative address. The table of data symbols is immutable throughout.

Source: Arora and Barak, joint 8 January 2007 draft, §1.2.3, Example 1.12, p. 22,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source states that a binary address on one tape can position the other head. The initial
data-head offset and address-head convention are specified here. -/
@[no_expose] def start (w : List Bool) (p : ℕ) : Mode × Cursor × ℕ := (.borrow,front [] w,p)

/-- **One physical transition of the binary-address machine.**
This machine writes on its address tape. In borrow mode change a low zero to one and move
right. On a one, clear that digit, move left, and advance the data head one cell. At the right
delimiter start the final cleanup instead, which overwrites every digit with zero. The two return
phases move one cell left at a time, then step back onto the low-bit position. The data tape is
never written. Halts and ill-placed control/delimiter pairs have no successor.

Source: two-tape addressing assertion of Arora–Barak, 8 January 2007 joint draft, §1.2.3,
Example 1.12, p. 22, <https://theory.cs.princeton.edu/complexity/book.pdf>. This is a
writable-address variant: the address is consumed, not kept as a read-only input. The
transitions, destructive counter and cleanup convention are supplied here, not specified by the
book. -/
@[no_expose] def step : Mode × Cursor × ℕ → Option (Mode × Cursor × ℕ)
  | (.borrow,.digit l false r,p) => some (.borrow,front (true::l) r,p)
  | (.borrow,.digit l true r,p) => some (.rewind,back l (false::r),p+1)
  | (.borrow,.rightEnd l,p) => some (.clear,back l [],p)
  | (.rewind,.digit l b r,p) => some (.rewind,back l (b::r),p)
  | (.clear,.digit l _ r,p) => some (.clear,back l (false::r),p)
  | (.rewind,.leftEnd r,p) => some (.borrow,front [] r,p)
  | (.clear,.leftEnd r,p) => some (.halt,front [] r,p)
  | _ => none

/-- **Run a fixed number of actual tape transitions.**
Budget zero leaves the configuration untouched. Every unit of remaining budget must execute
one transition; asking for another step after a halt returns no configuration.

Source: Arora and Barak, joint 8 January 2007 draft, §1.2.3, Example 1.12, p. 22,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source states that a binary address on one tape can position the other head. The cost here
counts each local transition, including cleanup. -/
def run : ℕ → Mode × Cursor × ℕ → Option (Mode × Cursor × ℕ)
  | 0,c => some c | k+1,c => (step c).bind (run k)
private theorem cat {a b c d} (e : run a c = some d) : run (a+b) c = run b d := by
  induction a generalizing c with
  | zero => simpa [run] using congrArg (Option.bind · (run b)) e
  | succ a ih => rw [Nat.succ_add,run]; cases s : step c with
    | none => simp [run,s] at e
    | some y => simp [run,s] at e; simpa [s] using ih e
private def zeros (k : ℕ) := List.replicate k false
private theorem zeros_succ (k : ℕ) : zeros (k+1) = false::zeros k := rfl
private theorem cross (k : ℕ) (l r : List Bool) (p : ℕ) :
    run k (.borrow,front l (zeros k++r),p) =
      some (.borrow,front (List.replicate k true++l) r,p) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => change run k (.borrow,front (true::l) (zeros k++r),p) = _
                 rw [ih]; simp [List.replicate_succ',List.append_assoc]
private theorem rewind (l r : List Bool) (p : ℕ) :
    run (l.length+1) (.rewind,back l r,p) = some (.borrow,front [] (l.reverse++r),p) := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih => change run (l.length+1) (.rewind,back l (a::r),p) = _
                   rw [ih]; simp
private theorem clear (l r : List Bool) (p : ℕ) :
    run (l.length+1) (.clear,back l r,p) = some (.halt,front [] (zeros l.length++r),p) := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih => change run (l.length+1) (.clear,back l (false::r),p) = _
                   rw [ih]; simp [zeros,List.replicate_succ',List.append_assoc]
private theorem decrement (k : ℕ) (r : List Bool) (p : ℕ) :
    run (2*k+2) (start (zeros k++true::r) p) =
      some (start (List.replicate k true++false::r) (p+1)) := by
  rw [show 2*k+2 = k+(k+2) by omega,start,cat (cross k [] (true::r) p)]
  simp only [List.append_nil]
  change run (k+1) (.rewind,back (List.replicate k true) (false::r),p+1) = _
  simpa [start] using rewind (List.replicate k true) (false::r) (p+1)
private theorem finish (k p : ℕ) :
    run (2*k+2) (start (zeros k) p) = some (.halt,front [] (zeros k),p) := by
  have h := cross k [] [] p; simp only [List.append_nil] at h
  rw [show 2*k+2 = k+(k+2) by omega,start,cat h]; change run (k+1) (.clear,back _ [],p) = _
  simpa [zeros] using clear (List.replicate k true) [] p

/-- **Address denoted by the first tape.**
Interpret a finite unsigned little-endian row in base two, with zero for the empty row:
`Nat.ofDigits 2` of the row read as digits `0` and `1`, so high zeros do not change the value.

Source: Arora and Barak, joint 8 January 2007 draft, §1.2.3, Example 1.12, p. 22,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source states that a binary address on one tape can position the other head. The bit
orientation used to read the numerical address is specified here. -/
abbrev address (w : List Bool) : ℕ :=
  Cslib.Algorithms.Lean.CoalitionalGames.BinaryCounter.binVal w

/-- The shared binary counter value agrees with reading the bits as base-two digits. -/
theorem address_eq_ofDigits (w : List Bool) : address w = Nat.ofDigits 2 (w.map Bool.toNat) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (if b then 1 else 0) + 2 * address w = _
    rw [List.map_cons, Nat.ofDigits_cons, ih]
    cases b <;> rfl

private theorem split_low (w : List Bool) : w = zeros w.length ∨ ∃ k r, w = zeros k++true::r := by
  induction w with
  | nil => exact Or.inl rfl
  | cons b w ih => cases b with
    | true => exact Or.inr ⟨0,w,rfl⟩
    | false => rcases ih with h | ⟨k,r,rfl⟩
               · exact Or.inl (congrArg (false::·) h)
               · exact Or.inr ⟨k+1,r,rfl⟩
private theorem value_zero (k : ℕ) : address (zeros k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [address_eq_ofDigits] at ih
    simpa [zeros_succ, address_eq_ofDigits, Nat.ofDigits_cons] using ih
private theorem decr_value (k : ℕ) (r : List Bool) :
    address (zeros k++true::r) = address (List.replicate k true++false::r)+1 := by
  simp only [address_eq_ofDigits]
  induction k with
  | zero => simp [zeros, Nat.ofDigits_cons, Nat.add_comm]
  | succ k ih =>
    simp only [zeros_succ,List.replicate_succ,List.cons_append,List.map_cons,
      Nat.ofDigits_cons,Bool.toNat_false,Bool.toNat_true,Nat.zero_add] at ih ⊢; omega
private theorem zero_count (k : ℕ) : (List.replicate k false).count true = 0 := by
  simp [List.count_replicate]
private theorem seek (w : List Bool) (p : ℕ) : ∃ t,
    t+2*w.count true = 4*address w+2*w.length+2 ∧
    run t (start w p) = some (.halt,front [] (zeros w.length),p+address w) := by
  induction n : address w using Nat.strong_induction_on generalizing w p with
  | ind N ih =>
    rcases split_low w with eq | ⟨k,r,rfl⟩
    · have val : N = 0 := by rw [←n]; conv_lhs => rw [eq,value_zero]
      have pop : w.count true = 0 := by conv_lhs => rw [eq]; simp [zeros,zero_count]
      refine ⟨2*w.length+2,by omega,?_⟩
      rw [val,Nat.add_zero]; conv_lhs => rw [eq]
      simpa only [zeros,List.length_replicate,Nat.add_zero] using finish w.length p
    · let u := List.replicate k true++false::r
      have dec : address (zeros k++true::r) = address u+1 := decr_value k r
      obtain ⟨z,cost,out⟩ := ih (address u) (by omega) u (p+1) rfl
      refine ⟨2*k+2+z,?_,?_⟩
      · dsimp only [u] at dec
        simp [u,zeros,zero_count] at cost ⊢; omega
      · rw [cat (decrement k r p),←n,dec]
        simpa [u,zeros,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using out

/-- **The data head reaches the addressed cell at the first halt.**
From any finite address row of width $w$ and value $i$, and any initial data position $p$,
the final data position is $p+i$. The address head is back at the low end of a cleared row of
the original width. If $h$ input digits are one, the number $T$ of physical transitions obeys
$T+2h=4i+2w+2$. The timing is for this destructive routine and is not polynomial in binary
address width alone. Taking a further step fails, so this clock is not padded by post-halt steps.

Source: Arora–Barak, joint 8 January 2007 draft, §1.2.3, Example 1.12, p. 22,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source asserts the head-positioning
behavior. This theorem is for a writable-address variant: the machine (`step`) rewrites the
address tape and leaves it cleared, so the address is not kept as a read-only input. The
transition table, bit orientation, cleanup and cost identity are supplied here. -/
theorem seek_correct (w : List Bool) (p : ℕ) : ∃ t,
    t+2*w.count true = 4*address w+2*w.length+2 ∧
    run t (start w p) = some (.halt,(start (List.replicate w.length false) 0).2.1,p+address w) ∧
    run (t+1) (start w p) = none := by
  obtain ⟨t,cost,h⟩ := seek w p; exact ⟨t,cost,h,by rw [cat h]; rfl⟩

end Cslib.Computability.TapeSeek
