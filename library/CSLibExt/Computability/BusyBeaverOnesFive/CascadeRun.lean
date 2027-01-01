/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver
import all CSLibExt.Computability.BusyBeaverOnesFive.Semantics
import all CSLibExt.Computability.BusyBeaverOnesFive.Lanes
import all CSLibExt.Computability.BusyBeaverOnesFive.Tape
import all CSLibExt.Computability.BusyBeaverOnesFive.Regular
import all CSLibExt.Computability.BusyBeaverOnesFive.Cascade
import Mathlib.Tactic
import Lean.ToExpr
import Mathlib.Tactic.ToExpr

/-!
# An interpreter for the cascade machine

The left side of the tape is a list of blocks with their separators and digits. The interpreter
follows many particles at once and can use macros, which are statements about the first items of a
list that have been checked before. The kernel evaluates it, so all functions are given by
recursors.

A number of words is stored as `1024 * n + e`. For `e = 0` it is `n`; otherwise it is `n + 2 * v`
with the unknown number `v` that has the index `e`.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted.cascade

open Cslib.BusyBeaver Program

/-- A row of static blocks; `leaf k` has `2 * k + 3` words. -/
inductive Zone where
  | leaf (k : ℕ)
  | pow (n : ℕ)
  | node (a b : Zone)
  | var (i : ℕ)
  deriving Lean.ToExpr

/-- Items on the left side of the tape, the nearest item first. -/
inductive Items where
  /-- the part behind the items of a macro -/
  | hole
  /-- any cells -/
  | any
  /-- the blank part of the tape -/
  | blank
  /-- a separator and a block -/
  | stat (a : ℕ) (x : Items)
  /-- a digit and a block -/
  | digit (d c : ℕ) (x : Items)
  /-- a row of static blocks -/
  | zone (t : Zone) (x : Items)
  /-- the same row after a particle in state `C` has left it -/
  | comb (t : Zone) (x : Items)
  deriving Lean.ToExpr

/-- What to do in the next rounds. -/
inductive Hints where
  /-- no macro is used any more -/
  | stop
  /-- `n + 1` plain rounds -/
  | wait (n : ℕ) (h : Hints)
  /-- use the macro number `i` -/
  | use (i : ℕ) (h : Hints)
  /-- use the macro for the final cycle -/
  | cycle (h : Hints)
  deriving Lean.ToExpr

/-- The outcome of a number of arrivals; `h` are the hints that are left. -/
inductive Outcome where
  | fail
  /-- all particles left with the right phase -/
  | done (h : Hints) (b : ℕ) (x : Items)
  /-- `t` particles are left and the next one leaves with the wrong phase over `e` words -/
  | wrong (h : Hints) (t e : ℕ) (x : Items)
  /-- `t` particles are left and the next one uses up the words in front -/
  | used (h : Hints) (t : ℕ) (x : Items)

/-- A statement about the first items of a list: over `b` words, `t` particles leave with the right
phase; then there are `b'` words, or the next particle leaves over `e` words with the wrong
phase. -/
inductive Macro where
  | none
  | good (b t b' : ℕ) (p x : Items)
  | bad (b t e : ℕ) (p x : Items)
  deriving Lean.ToExpr

/-- The values of the unknowns of a macro. -/
inductive Env where
  | nil
  | num (a' a : ℕ) (E : Env)
  | zone (i : ℕ) (t : Zone) (E : Env)

/-- A table of macros. -/
inductive Table where
  | nil
  | node (M : Macro) (l r : Table)
  deriving Lean.ToExpr

section Kernel

variable {γ : Type}

/-- Runs a number of particles: hints, words in front, particles, list. -/
abbrev Runner := Hints → ℕ → ℕ → Items → Outcome

/-- Whether a number of words is odd. -/
noncomputable def par (a : ℕ) : Bool := Nat.beq (Nat.mod (Nat.div a 1024) 2) 1

/-- Two numbers have the same parity. -/
noncomputable def same (a b : ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.div a 1024) 2) (Nat.mod (Nat.div b 1024) 2)

/-- The negation of a truth value. -/
noncomputable def flip (a : Bool) : Bool := pickB a false true

/-- No rule for the case that the words in front are used up. -/
noncomputable def fail₂ (_ : Hints) (_ : ℕ) (_ : Items) : Outcome := .fail

/-! #### Zones -/

/-- Put the row `r`, if there is one, in front of the row `b`. -/
noncomputable def optNode (r : Option Zone) (b : Zone) : Zone :=
  Option.rec (motive := fun _ => Zone) b (fun r => .node r b) r

/-- Put the row `r`, if there is one, behind the row `a`. -/
noncomputable def optNode' (a : Zone) (r : Option Zone) : Zone :=
  Option.rec (motive := fun _ => Zone) a (fun r => .node a r) r

/-- A power of the row with the blocks 3077, 6153, 144285, 61653 and 601. -/
noncomputable def optPow (n : ℕ) : Option Zone := pickB (Nat.beq n 0) none (some (.pow n))

/-- Take the first block out of a row. -/
noncomputable def popFirst (t : Zone) : (ℕ → Option Zone → Outcome) → Outcome :=
  Zone.rec (motive := fun _ => (ℕ → Option Zone → Outcome) → Outcome) (fun k f => f k none)
    (fun n f => pickB (Nat.beq n 0) .fail (f 1537 (some (optNode' (.node (.leaf 3075)
      (.node (.leaf 72141) (.node (.leaf 30825) (.leaf 299)))) (optPow (Nat.pred n))))))
    (fun _ b iha _ f => iha fun k r => f k (some (optNode r b))) (fun _ _ => .fail) t

/-- Take the last block out of a row. -/
noncomputable def popLast (t : Zone) : (ℕ → Option Zone → Outcome) → Outcome :=
  Zone.rec (motive := fun _ => (ℕ → Option Zone → Outcome) → Outcome) (fun k f => f k none)
    (fun n f => pickB (Nat.beq n 0) .fail (f 299 (some (optNode (optPow (Nat.pred n))
      (.node (.leaf 1537) (.node (.leaf 3075) (.node (.leaf 72141) (.leaf 30825))))))))
    (fun a _ _ ihb f => ihb fun k r => f k (some (optNode' a r))) (fun _ _ => .fail) t

/-- Put the row `r`, if there is one, in front of a list. -/
noncomputable def optZone (r : Option Zone) (x : Items) : Items :=
  Option.rec (motive := fun _ => Items) x (fun r => .zone r x) r

/-- Put the row `r`, if there is one, in front of a list, in the form that it has after a particle
in state `C` has left it. -/
noncomputable def optComb (r : Option Zone) (x : Items) : Items :=
  Option.rec (motive := fun _ => Items) x (fun r => .comb r x) r

/-! #### Static blocks -/

/-- A particle leaves a static block with the wrong phase. -/
noncomputable def statBad (b : ℕ) (h : Hints) (t e : ℕ) (y : Items) : Outcome :=
  pickB (Nat.ble 2048 b) (.wrong h t (Nat.sub b 2048) (.stat 1024 (.digit 1 e y)))
    (pickB (Nat.beq b 1024) (.used h t (.digit 1 e y)) .fail)

/-- The second arrival at an inner level has left with the phase `A` or `C`. -/
noncomputable def turnEnd (ih : Runner) (b t : ℕ) (A : Bool) (h : Hints) (e : ℕ) (y : Items) :
    Outcome :=
  pickB A (pickB (Nat.ble 2048 b) (.wrong h t (Nat.sub b 2048) (.stat (Nat.add e 1024) y)) .fail)
    (pickB (Nat.ble 3072 b) (ih h (Nat.sub b 2048) (Nat.pred t) (.stat 1024 (.digit 1 e y)))
      (pickB (Nat.beq b 2048) (.used h t (.digit 1 e y)) .fail))

/-- The second arrival at an inner level has left with the right phase. -/
noncomputable def turnDone (ih : Runner) (b t f : ℕ) (h : Hints) (a : ℕ) (y : Items) : Outcome :=
  pickB (Nat.ble 1024 a) (turnEnd ih b t (par f) h (Nat.sub a 1024) y) .fail

/-- The second arrival at an inner level has left with the wrong phase. -/
noncomputable def turnWrong (ih : Runner) (b t f : ℕ) (h : Hints) (_ e : ℕ) (y : Items) : Outcome :=
  turnEnd ih b t (flip (par f)) h e y

/-- The second arrival at an inner level with `f` words in front. -/
noncomputable def turn (ih : Runner) (b t f : ℕ) (h : Hints) (y : Items) : Outcome :=
  Outcome.rec (motive := fun _ => Outcome) .fail (turnDone ih b t f) (turnWrong ih b t f) fail₂
    (ih h f 1 y)

/-- All particles have left a static block with the right phase. -/
noncomputable def statDone (b : ℕ) (h : Hints) (a : ℕ) (z : Items) :
    Outcome := .done h b (.stat a z)

/-- A particle has used up the words of a static block. -/
noncomputable def statUsed (ih : Runner) (b : ℕ) (h : Hints) (t : ℕ) (y : Items) :
    Outcome := turn ih b t 2048 h y

/-- A static block with an odd number of words. -/
noncomputable def statOdd (ih : Runner) (h : Hints) (b t a : ℕ) (z : Items) : Outcome :=
  Outcome.rec (motive := fun _ => Outcome) .fail (statDone b) (statBad b) (statUsed ih b)
    (ih h a t z)

/-- A particle has left a static block with an even number of words with the right phase. -/
noncomputable def evenDone (b t : ℕ) (h : Hints) (a : ℕ) (z : Items) : Outcome :=
  pickB (Nat.ble 1024 a) (statBad b h t (Nat.sub a 1024) z) .fail

/-- A particle has left a static block with an even number of words with the wrong phase. -/
noncomputable def evenWrong (ih : Runner) (b t : ℕ) (h : Hints) (_ e : ℕ) (y : Items) : Outcome :=
  ih h b (Nat.pred t) (.stat (Nat.add e 1024) y)

/-- A particle has used up an even number of words of a static block. -/
noncomputable def evenUsed (ih : Runner) (b t : ℕ) (h : Hints) (_ : ℕ) (y : Items) : Outcome :=
  turn ih b t 2048 h y

/-- A static block with an even number of words: one arrival. -/
noncomputable def statEven (ih : Runner) (h : Hints) (b t a : ℕ) (z : Items) : Outcome :=
  Outcome.rec (motive := fun _ => Outcome) .fail (evenDone b t) (evenWrong ih b t)
    (evenUsed ih b t) (ih h a 1 z)

/-- The block of a static item can belong to a row. -/
noncomputable def isLeaf (a : ℕ) : Bool :=
  and (Nat.beq (Nat.mod a 1024) 0) (and (par a) (Nat.ble 3072 a))

/-- The block of a static item as a row. -/
noncomputable def asLeaf (a : ℕ) (f : Zone → Outcome) : Outcome :=
  first (Nat.div (Nat.sub (Nat.div a 1024) 3) 2) fun k => f (.leaf k)

/-- A static block with an odd number of words; it is united with a row behind it. -/
noncomputable def statRow (ih : Runner) (h : Hints) (b t a : ℕ) (z : Items) : Outcome :=
  Items.rec (motive := fun _ => Outcome) (statOdd ih h b t a z) (statOdd ih h b t a z)
    (statOdd ih h b t a z) (fun a' y _ => pickB (and (isLeaf a) (isLeaf a'))
      (asLeaf a fun r => asLeaf a' fun r' => ih h b t (.zone (.node r r') y))
      (statOdd ih h b t a z))
    (fun _ _ _ _ => statOdd ih h b t a z) (fun r' y _ => pickB (isLeaf a)
      (asLeaf a fun r => ih h b t (.zone (.node r r') y)) (statOdd ih h b t a z))
    (fun _ _ _ => statOdd ih h b t a z) z

/-- Particles at a static block. -/
noncomputable def stat (ih : Runner) (h : Hints) (b t a : ℕ) (z : Items) (_ : Outcome) : Outcome :=
  pickB (par a) (statRow ih h b t a z) (pickB (Nat.ble 1024 a) (statEven ih h b t a z) .fail)

/-! #### Rows of static blocks -/

/-- All particles have left the list behind the row `r` with the right phase. -/
noncomputable def zoneDone (b : ℕ) (r : Zone) (h : Hints) (f : ℕ) (x : Items) : Outcome :=
  pickB (Nat.beq f 3072) (.done h b (.zone r x))
    (popLast r fun k r => .done h b (optZone r (.stat (Nat.add (Nat.mul 2048 k) f) x)))

/-- The words in front of a row are used up by a particle; `z` is the list behind the row `r`. -/
noncomputable def zoneOut (h : Hints) (t : ℕ) (z : Items) (r : Zone) : Outcome :=
  popFirst r fun k r => .used h t (.digit 1 (Nat.add (Nat.mul 2048 k) 1024) (optComb r z))

/-- A particle has left the list behind the row `r` with the wrong phase. -/
noncomputable def zoneWrong (b : ℕ) (r : Zone) (h : Hints) (t e : ℕ) (y : Items) : Outcome :=
  pickB (Nat.beq e 1024) (pickB (Nat.ble 2048 b) (.wrong h t (Nat.sub b 2048) (.comb r y))
      (pickB (Nat.beq b 1024) (zoneOut h t y r) .fail))
    (popLast r fun k r => first (Nat.add (Nat.mul 2048 k) e) fun c =>
      pickB (Nat.ble 2048 b)
        (.wrong h t (Nat.sub b 2048) (optComb r (.stat 1024 (.digit 1 c y))))
        (pickB (Nat.beq b 1024) (Option.rec (motive := fun _ => Outcome)
          (.used h t (.digit 1 c y)) (zoneOut h t (.stat 1024 (.digit 1 c y))) r) .fail))

/-- The outcome for the row `r` when `o` is the outcome behind it. -/
noncomputable def zoneEnd (b : ℕ) (r : Zone) (o : Outcome) : Outcome :=
  Outcome.rec (motive := fun _ => Outcome) .fail (zoneDone b r) (zoneWrong b r) fail₂ o

/-- The words behind the row are used up: take the last block out of it. -/
noncomputable def zoneUsed (ih : Runner) (b t : ℕ) (r : Zone) (x : Items) (h : Hints) (_ : ℕ)
    (_ : Items) : Outcome :=
  popLast r fun k r' => first (Nat.add (Nat.mul 2048 k) 3072) fun a =>
    Option.rec (motive := fun _ => Outcome) (statOdd ih h b t a x)
      (fun r' => zoneEnd b r' (statOdd ih h 3072 t a x)) r'

/-- Particles at the row `r` in front of the list `x`. -/
noncomputable def zoneRun (ih : Runner) (h : Hints) (b t : ℕ) (r : Zone) (x : Items) : Outcome :=
  Outcome.rec (motive := fun _ => Outcome) .fail (zoneDone b r) (zoneWrong b r)
    (zoneUsed ih b t r x) (ih h 3072 t x)

/-- Particles at a row, which is first united with the static blocks behind it. -/
noncomputable def zone (ih : Runner) (h : Hints) (b t : ℕ) (r : Zone) (x : Items) (_ : Outcome) :
    Outcome :=
  Items.rec (motive := fun _ => Outcome) (zoneRun ih h b t r x) (zoneRun ih h b t r x)
    (zoneRun ih h b t r x) (fun a y _ => pickB (isLeaf a)
      (asLeaf a fun r' => ih h b t (.zone (.node r r') y)) (zoneRun ih h b t r x))
    (fun _ _ _ _ => zoneRun ih h b t r x) (fun r' y _ => ih h b t (.zone (.node r r') y))
    (fun _ _ _ => zoneRun ih h b t r x) x

/-- Particles at a row that a particle in state `C` has left: write its first block as items. -/
noncomputable def comb (ih : Runner) (h : Hints) (b t : ℕ) (r : Zone) (x : Items) (_ : Outcome) :
    Outcome :=
  popFirst r fun k r =>
    ih h b t (.stat 1024 (.digit 1 (Nat.add (Nat.mul 2048 k) 1024) (optComb r x)))

/-! #### Digits -/

/-- A particle leaves with the right phase and `f` words are in front; the parity of the front may
have changed. -/
noncomputable def slideDone (t : ℕ) (h : Hints) (a : ℕ) (y : Items) : Outcome :=
  pickB (Nat.ble 1024 a) (.wrong h t (Nat.sub a 1024) y) .fail

/-- A particle leaves with the wrong phase over `e` words, and the others follow. -/
noncomputable def slideWrong (ih : Runner) (b t : ℕ) (h : Hints) (_ e : ℕ) (y : Items) : Outcome :=
  pickB (same (Nat.add e 1024) b) (ih h (Nat.add e 1024) (Nat.pred t) y) .fail

/-- `t` particles arrive when `f` words are in front instead of `b`. -/
noncomputable def slide' (ih : Runner) (b f : ℕ) (h : Hints) (y : Items) (t : ℕ) : Outcome :=
  pickB (Nat.beq t 0) (.done h f y) (pickB (same f b) (ih h f t y)
    (Outcome.rec (motive := fun _ => Outcome) .fail (slideDone t) (slideWrong ih b t) fail₂
      (ih h f 1 y)))

/-- The first of `t` particles is done; the others arrive with `f` words in front instead of `b`.
-/
noncomputable def slide (ih : Runner) (b t f : ℕ) (h : Hints) (y : Items) : Outcome :=
  slide' ih b f h y (Nat.pred t)

/-- No particle goes on to the next level: from the digit `d` to the digit `d'`. -/
noncomputable def few (h : Hints) (b d d' c : ℕ) (z : Items) : Outcome :=
  pickB (Nat.ble 2 d) (.done h b (.digit d' c z)) (pickB (Nat.ble 2 d')
    (pickB (Nat.ble 1024 c) (.done h (Nat.add b 2048) (.digit d' (Nat.sub c 1024) z)) .fail)
    (.done h b (.digit d' c z)))

/-- All particles left the next level with the right phase. -/
noncomputable def manyDone (ih : Runner) (b t d' : ℕ) (h : Hints) (f : ℕ) (z : Items) : Outcome :=
  first (pickB (Nat.ble 2 d') 2048 1024) fun m =>
    pickB (Nat.ble m f) (ih h b t (.digit d' (Nat.sub f m) z)) .fail

/-- A particle has left the next level with the wrong phase over `e` words; `b` words are in front.
-/
noncomputable def manyWrong' (ih : Runner) (t e t' : ℕ) (h : Hints) (y : Items) (b : ℕ) : Outcome :=
  turn ih b t (Nat.add e (Nat.mul 2048 t')) h y

/-- A particle has left the next level with the wrong phase, and `t'` more are to come there. -/
noncomputable def manyWrong (ih : Runner) (b t d i p : ℕ) (h : Hints) (t' e : ℕ) (y : Items) :
    Outcome :=
  first (Nat.add b (Nat.add (Nat.mul 4096 (Nat.sub i t')) (Nat.mul 2048 p)))
    (manyWrong' ih (Nat.sub t (Nat.sub (Nat.add (Nat.mul 4 (Nat.sub i t')) 3) d)) e t' h y)

/-- A particle has used up the words in front of the next level, and `b` words are in front. -/
noncomputable def manyUsed' (ih : Runner) (t t' : ℕ) (h : Hints) (y : Items) (b : ℕ) : Outcome :=
  pickB (Nat.beq t' 1) (slide ih b t (Nat.add b 3072) h y)
    (ih h (Nat.add b 2048) (Nat.pred t) (.digit 0 (Nat.sub (Nat.mul 2048 t') 3072) (.stat 1024 y)))

/-- A particle has used up the words in front of the next level, and `t'` more are to come there.
-/
noncomputable def manyUsed (ih : Runner) (b t d i p : ℕ) (h : Hints) (t' : ℕ) (y : Items) :
    Outcome :=
  first (Nat.add b (Nat.add (Nat.mul 4096 (Nat.sub i t')) (Nat.mul 2048 p)))
    (manyUsed' ih (Nat.sub t (Nat.sub (Nat.add (Nat.mul 4 (Nat.sub i t')) 3) d)) t' h y)

/-- `i` particles go on to the next level, and the digit becomes `d'`. -/
noncomputable def many₃ (ih : Runner) (h : Hints) (b t d c : ℕ) (z : Items) (p s i d' : ℕ) :
    Outcome :=
  Outcome.rec (motive := fun _ => Outcome) .fail
    (manyDone ih (Nat.add b (Nat.mul 2048 (Nat.add (Nat.pred (Nat.mul 2 i))
      (Nat.add p (pickB (Nat.ble 2 d') 1 0))))) (Nat.sub t (Nat.sub s d)) d')
    (manyWrong ih b t d i p) (manyUsed ih b t d i p)
    (ih h (Nat.sub c (Nat.mul 1024 (Nat.add p (Nat.mul 2 (Nat.pred i))))) i z)

/-- Particles arrive at the digit `d` until the sum of the digit and their number is `s`. -/
noncomputable def many₂ (ih : Runner) (h : Hints) (b t d c : ℕ) (z : Items) (p s : ℕ) : Outcome :=
  first (Nat.div s 4) fun i => first (Nat.mod s 4) (many₃ ih h b t d c z p s i)

/-- The smaller number. -/
noncomputable def least (m n : ℕ) : ℕ := pickB (Nat.ble m n) m n

/-- Follow as many particles at a digit as the words behind it allow. -/
noncomputable def many (ih : Runner) (h : Hints) (b t d c : ℕ) (z : Items) (p : ℕ) : Outcome :=
  first (least (Nat.add t d)
    (Nat.add (Nat.mul 4 (Nat.div (Nat.sub (Nat.div c 1024) p) 2)) 3)) (many₂ ih h b t d c z p)

/-! #### The last digit and one particle -/

/-- A particle at the last digit has left the next level with the right phase. -/
noncomputable def lastDone (ih : Runner) (b t : ℕ) (h : Hints) (a : ℕ) (y : Items) : Outcome :=
  turn ih b t (Nat.add a 1024) h y

/-- A particle at the last digit has left the next level with the wrong phase. -/
noncomputable def lastWrong (ih : Runner) (b t : ℕ) (h : Hints) (_ e : ℕ) (y : Items) : Outcome :=
  ih h (Nat.add b 2048) (Nat.pred t) (.digit 0 e y)

/-- A particle at the last digit has used up the words in front of the next level. -/
noncomputable def lastUsed (ih : Runner) (b t : ℕ) (h : Hints) (_ : ℕ) (y : Items) : Outcome :=
  slide ih b t (Nat.add b 3072) h y

/-- A particle has gone through the empty block and set the digits before and behind it to 0. -/
noncomputable def emptyEnd (ih : Runner) (b t : ℕ) (h : Hints) (e : ℕ) (y : Items) : Outcome :=
  ih h (Nat.add b 2048) (Nat.pred t) (.digit 0 1024 (.digit 0 e y))

/-- A particle has left the list behind an empty block and a digit with the right phase. -/
noncomputable def emptyDone (ih : Runner) (b t c : ℕ) (h : Hints) (a : ℕ) (y : Items) : Outcome :=
  pickB (par c) .fail (pickB (Nat.ble 1024 a) (emptyEnd ih b t h (Nat.sub a 1024) y) .fail)

/-- A particle has left the list behind an empty block and a digit with the wrong phase. -/
noncomputable def emptyWrong (ih : Runner) (b t c : ℕ) (h : Hints) (_ e : ℕ) (y : Items) :
    Outcome :=
  pickB (par c) (emptyEnd ih b t h e y) .fail

/-- A particle has left the list behind an empty and a static block with the phase `A` or `C`. -/
noncomputable def emptyStatEnd (ih : Runner) (b t : ℕ) (A : Bool) (h : Hints) (e : ℕ) (y : Items) :
    Outcome :=
  pickB A (pickB (Nat.beq (Nat.mul (Nat.mod b 1024) (Nat.mod e 1024)) 0)
      (slide ih b t (Nat.add b (Nat.add e 3072)) h y) .fail)
    (pickB (Nat.ble 2048 b) (.wrong h t (Nat.sub b 2048)
      (.stat 1024 (.digit 1 1024 (.digit 0 e y)))) .fail)

/-- A particle has left the list behind an empty and a static block with the right phase. -/
noncomputable def emptyStatDone (ih : Runner) (b t a₀ : ℕ) (h : Hints) (a : ℕ) (y : Items) :
    Outcome :=
  pickB (Nat.ble 1024 a) (emptyStatEnd ih b t (par a₀) h (Nat.sub a 1024) y) .fail

/-- A particle has left the list behind an empty and a static block with the wrong phase. -/
noncomputable def emptyStatWrong (ih : Runner) (b t a₀ : ℕ) (h : Hints) (_ e : ℕ) (y : Items) :
    Outcome :=
  emptyStatEnd ih b t (flip (par a₀)) h e y

/-- One particle at the last digit in front of an empty and a static block. -/
noncomputable def emptyStat (ih : Runner) (h : Hints) (b t a : ℕ) (z : Items) (_ : Outcome) :
    Outcome :=
  pickB (Nat.ble 1024 a) (Outcome.rec (motive := fun _ => Outcome) .fail (emptyStatDone ih b t a)
    (emptyStatWrong ih b t a) fail₂ (ih h a 1 z)) .fail

/-- A particle has left the list behind two empty blocks and a static one with the right phase. -/
noncomputable def twiceDone (ih : Runner) (b t a₀ : ℕ) (h : Hints) (a : ℕ) (y : Items) : Outcome :=
  pickB (and (par a₀) (Nat.ble 1024 a))
    (ih h (Nat.add b 2048) (Nat.pred t) (.digit 0 (Nat.add (Nat.sub a 1024) 2048) y)) .fail

/-- A particle has left the list behind two empty blocks and a static one with the wrong phase. -/
noncomputable def twiceWrong (ih : Runner) (b t a₀ : ℕ) (h : Hints) (_ e : ℕ) (y : Items) :
    Outcome :=
  pickB (par a₀) .fail (ih h (Nat.add b 2048) (Nat.pred t) (.digit 0 (Nat.add e 2048) y))

/-- One particle at the last digit in front of two empty blocks and a static one. -/
noncomputable def twiceStat (ih : Runner) (h : Hints) (b t a : ℕ) (z : Items) (_ : Outcome) :
    Outcome :=
  pickB (Nat.ble 1024 a) (Outcome.rec (motive := fun _ => Outcome) .fail (twiceDone ih b t a)
    (twiceWrong ih b t a) fail₂ (ih h a 1 z)) .fail

/-- No rule for a row. -/
noncomputable def failZone (_ : Zone) (_ : Items) (_ : Outcome) : Outcome := .fail

/-- Two empty blocks with the last digit in front of a static block. -/
noncomputable def twice (ih : Runner) (h : Hints) (b t : ℕ) (z : Items) : Outcome :=
  Items.rec (motive := fun _ => Outcome) .fail .fail .fail (twiceStat ih h b t)
    (fun _ _ _ _ => .fail) failZone failZone z

/-- One particle at the last digit in front of an empty block and the digit `d`. -/
noncomputable def emptyDigit (ih : Runner) (h : Hints) (b t d c : ℕ) (z : Items) (_ : Outcome) :
    Outcome :=
  pickB (Nat.beq d 0) (ih h b t (.stat (Nat.add c 1024) z))
    (pickB (Nat.beq d 2) (ih h b t (.stat 1024 (.digit 0 c z)))
      (pickB (Nat.ble 1024 c) (pickB (Nat.beq d 1)
        (ih h (Nat.add b 2048) (Nat.pred t) (.digit 0 1024 (.digit 2 (Nat.sub c 1024) z)))
        (pickB (Nat.beq d 3) (Outcome.rec (motive := fun _ => Outcome) .fail (emptyDone ih b t c)
          (emptyWrong ih b t c) fail₂ (ih h c 1 z)) .fail))
        (pickB (and (Nat.beq d 3) (Nat.beq c 0)) (twice ih h b t z) .fail)))

/-- One particle at the last digit in front of an empty block and a row: take out its first block.
-/
noncomputable def emptyZone (ih : Runner) (h : Hints) (b t : ℕ) (r : Zone) (x : Items)
    (_ : Outcome) : Outcome :=
  popFirst r fun k r =>
    ih h b t (.digit 3 0 (.stat (Nat.add (Nat.mul 2048 k) 3072) (optZone r x)))

/-- One particle at the last digit in front of an empty block and the blank part of the tape. -/
noncomputable def emptyBlank (h : Hints) (b t : ℕ) : Outcome :=
  pickB (Nat.ble 2048 b) (.wrong h t (Nat.sub b 2048) (.stat 1024 (.digit 1 1024 .blank))) .fail

/-- An empty block behind the last digit. -/
noncomputable def empty (ih : Runner) (h : Hints) (b t : ℕ) (z : Items) : Outcome :=
  Items.rec (motive := fun _ => Outcome) .fail .fail (emptyBlank h b t) (emptyStat ih h b t)
    (emptyDigit ih h b t) (emptyZone ih h b t) failZone z

/-- One particle at the last digit. -/
noncomputable def last (ih : Runner) (h : Hints) (b t c : ℕ) (z : Items) : Outcome :=
  pickB (Nat.ble 1024 c) (pickB (par c) (Outcome.rec (motive := fun _ => Outcome) .fail
    (lastDone ih b t) (lastWrong ih b t) (lastUsed ih b t) (ih h c 1 z)) .fail)
    (pickB (Nat.beq c 0) (empty ih h b t z) .fail)

/-- Go on to the last digit, or one particle at the last digit. -/
noncomputable def one (ih : Runner) (h : Hints) (b t d c : ℕ) (z : Items) : Outcome :=
  pickB (Nat.beq d 3) (last ih h b t c z) (pickB (Nat.beq d 2) (ih h b (Nat.pred t) (.digit 3 c z))
    (pickB (Nat.ble 1024 c) (ih h (Nat.add b 2048) (Nat.sub t (Nat.sub 3 d))
      (.digit 3 (Nat.sub c 1024) z)) .fail))

/-- Particles at a digit. -/
noncomputable def digit (ih : Runner) (h : Hints) (b t d c : ℕ) (z : Items) (_ : Outcome) :
    Outcome :=
  pickB (Nat.ble (Nat.add t d) 3) (few h b d (Nat.add t d) c z)
    (pickB (Nat.ble 2 d)
      (pickB (and (flip (par c)) (Nat.ble 2048 c)) (many ih h b t d c z 0) (one ih h b t d c z))
      (pickB (and (par c) (Nat.ble 3072 c)) (many ih h b t d c z 1) (one ih h b t d c z)))

/-! #### Macros -/

/-- The unknown number `e` has no value yet. -/
noncomputable def newNum (E : Env) (e : ℕ) : Bool :=
  Env.rec (motive := fun _ => Bool) true
    (fun _ a _ ih => pickB (Nat.beq (Nat.mod a 1024) e) false ih) (fun _ _ _ ih => ih) E

/-- The unknown row `i` has no value yet. -/
noncomputable def newZone (E : Env) (i : ℕ) : Bool :=
  Env.rec (motive := fun _ => Bool) true (fun _ _ _ ih => ih)
    (fun j _ _ ih => pickB (Nat.beq j i) false ih) E

/-- Compare the number `a` of a macro with a number and note the value of its unknown. -/
noncomputable def matchNum (a a' : ℕ) (E : Env) (f : Env → Outcome) : Outcome :=
  first (Nat.mod a 1024) fun e => pickB (Nat.beq e 0) (pickB (Nat.beq a a') (f E) .fail)
    (pickB (and (newNum E e) (and (Nat.ble (Nat.sub a e) a') (same a a')))
      (f (.num a' a E)) .fail)

/-- Compare a row `r` of a macro with a row. -/
noncomputable def matchZone (r : Zone) : Zone → Env → (Env → Outcome) → Outcome :=
  Zone.rec (motive := fun _ => Zone → Env → (Env → Outcome) → Outcome)
    (fun k r' E f => Zone.rec (motive := fun _ => Outcome)
      (fun k' => pickB (Nat.beq k k') (f E) .fail) (fun _ => .fail) (fun _ _ _ _ => .fail)
      (fun _ => .fail) r')
    (fun n r' E f => Zone.rec (motive := fun _ => Outcome) (fun _ => .fail)
      (fun n' => pickB (Nat.beq n n') (f E) .fail) (fun _ _ _ _ => .fail) (fun _ => .fail) r')
    (fun _ _ iha ihb r' E f => Zone.rec (motive := fun _ => Outcome) (fun _ => .fail)
      (fun _ => .fail) (fun a b _ _ => iha a E fun E => ihb b E f) (fun _ => .fail) r')
    (fun i r' E f => pickB (newZone E i) (f (.zone i r' E)) .fail) r

/-- Compare the items `p` of a macro with a list. -/
noncomputable def matchItems (p : Items) :
    Items → Env → (Env → Items → Outcome) → Outcome :=
  Items.rec (motive := fun _ => Items → Env → (Env → Items → Outcome) → Outcome)
    (fun x E f => f E x) (fun _ E f => f E .any)
    (fun x E f => Items.rec (motive := fun _ => Outcome) .fail .fail (f E .any)
      (fun _ _ _ => .fail) (fun _ _ _ _ => .fail) failZone failZone x)
    (fun a _ ih x E f => Items.rec (motive := fun _ => Outcome) .fail .fail .fail
      (fun a' x _ => matchNum a a' E fun E => ih x E f) (fun _ _ _ _ => .fail) failZone failZone x)
    (fun d c _ ih x E f => Items.rec (motive := fun _ => Outcome) .fail .fail .fail
      (fun _ _ _ => .fail) (fun d' c' x _ => pickB (Nat.beq d d')
        (matchNum c c' E fun E => ih x E f) .fail) failZone failZone x)
    (fun r _ ih x E f => Items.rec (motive := fun _ => Outcome) .fail .fail .fail
      (fun _ _ _ => .fail) (fun _ _ _ _ => .fail)
      (fun r' x _ => matchZone r r' E fun E => ih x E f) failZone x)
    (fun r _ ih x E f => Items.rec (motive := fun _ => Outcome) .fail .fail .fail
      (fun _ _ _ => .fail) (fun _ _ _ _ => .fail) failZone
      (fun r' x _ => matchZone r r' E fun E => ih x E f) x) p

/-- Put the value of its unknown into a number of a macro. -/
noncomputable def putNum (E : Env) (a : ℕ) : ℕ :=
  first (Nat.mod a 1024) fun e => pickB (Nat.beq e 0) a
    (Env.rec (motive := fun _ => ℕ) (Nat.sub a e) (fun a' a₀ _ ih =>
      pickB (Nat.beq (Nat.mod a₀ 1024) e) (Nat.sub (Nat.add a a') a₀) ih) (fun _ _ _ ih => ih) E)

/-- The row that is the value of the unknown `i`. -/
noncomputable def putVar (E : Env) (i : ℕ) : Zone :=
  Env.rec (motive := fun _ => Zone) (.leaf 0) (fun _ _ _ ih => ih)
    (fun j r _ ih => pickB (Nat.beq i j) r ih) E

/-- Put the values of the unknowns into a row of a macro. -/
noncomputable def putZone (E : Env) (r : Zone) : Zone :=
  Zone.rec (motive := fun _ => Zone) (fun k => .leaf k) (fun n => .pow n)
    (fun _ _ iha ihb => .node iha ihb) (putVar E) r

/-- Put the values of the unknowns and the rest `z` of the list into the result of a macro. -/
noncomputable def putItems (E : Env) (z x : Items) : Items :=
  Items.rec (motive := fun _ => Items) z .any .blank (fun a _ ih => .stat (putNum E a) ih)
    (fun d c _ ih => .digit d (putNum E c) ih) (fun r _ ih => .zone (putZone E r) ih)
    (fun r _ ih => .comb (putZone E r) ih) x

/-- The words in front fit to a macro that was checked over `b₀` words. -/
noncomputable def frontOk (b₀ b : ℕ) : Bool :=
  and (Nat.ble (Nat.mul 1024 b₀) b) (same (Nat.mul 1024 b₀) b)

/-- Use the macro `M` for the list `x` and follow the particles after it. -/
noncomputable def applyMacro (ih : Runner) (h : Hints) (b t : ℕ) (x : Items) (M : Macro) :
    Outcome :=
  Macro.rec (motive := fun _ => Outcome) .fail
    (fun b₀ t₀ b₁ p y => pickB (and (frontOk b₀ b) (Nat.ble t₀ t)) (matchItems p x .nil fun E z =>
      slide' ih b (Nat.sub (Nat.add b (Nat.mul 1024 b₁)) (Nat.mul 1024 b₀)) h (putItems E z y)
        (Nat.sub t t₀)) .fail)
    (fun b₀ t₀ e p y => pickB (and (frontOk b₀ b) (Nat.blt t₀ t)) (matchItems p x .nil fun E z =>
      .wrong h (Nat.sub t t₀) (Nat.sub (Nat.add b (Nat.mul 1024 e)) (Nat.mul 1024 b₀))
        (putItems E z y)) .fail) M

/-- The macro with number `i`. -/
noncomputable def look (T : Table) : ℕ → Macro :=
  Table.rec (motive := fun _ => ℕ → Macro) (fun _ => .none) (fun M _ _ ihl ihr i =>
    pickB (Nat.beq i 0) M (pickB (Nat.beq (Nat.mod i 2) 1) (ihl (Nat.div i 2))
      (ihr (Nat.pred (Nat.div i 2))))) T

/-! #### The interpreter -/

/-- A round without a macro. -/
noncomputable def plain (ih : Runner) (b t : ℕ) (x : Items) (h : Hints) : Outcome :=
  Items.rec (motive := fun _ => Outcome) .fail .fail .fail (stat ih h b t) (digit ih h b t)
    (zone ih h b t) (comb ih h b t) x

/-- The first of `n + 1` rounds without a macro. -/
noncomputable def wait (ih : Runner) (b t : ℕ) (x : Items) (n : ℕ) (h : Hints) (_ : Outcome) :
    Outcome :=
  Nat.rec (motive := fun _ => Outcome) (plain ih b t x h) (fun n _ => plain ih b t x (.wait n h)) n

/-- A round with the macro number `i`. -/
noncomputable def useMacro (f : ℕ → Macro) (ih : Runner) (b t : ℕ) (x : Items) (i : ℕ)
    (h : Hints) (_ : Outcome) : Outcome := applyMacro ih h b t x (f i)

/-- The number of periods of the final cycle that can be done at once. -/
noncomputable def turns (t : ℕ) (x : Items) : ℕ :=
  Items.rec (motive := fun _ => ℕ) 0 0 0 (fun _ _ _ => 0) (fun _ c _ _ =>
    least (Nat.div t 215779) (Nat.div (Nat.sub (Nat.div c 1024) 101) 107892))
    (fun _ _ _ => 0) (fun _ _ _ => 0) x

/-- A round with the macro for the final cycle, for as many periods as possible. -/
noncomputable def useCycle (R : ℕ → Macro) (ih : Runner) (b t : ℕ) (x : Items) (h : Hints)
    (_ : Outcome) : Outcome := first (turns t x) fun n => applyMacro ih h b t x (R n)

/-- One round. -/
noncomputable def round (T R : ℕ → Macro) (ih : Runner) (h : Hints) (x : Items) (b t : ℕ) :
    Outcome :=
  pickB (Nat.beq t 0) (.done h b x) (Hints.rec (motive := fun _ => Outcome) (plain ih b t x .stop)
    (wait ih b t x) (useMacro T ih b t x) (useCycle R ih b t x) h)

/-- Follow `t` particles that come over `b` words to the list `x`. The families `T` and `R` hold the
macros. -/
noncomputable def run (T R : ℕ → Macro) (n : ℕ) : Runner :=
  Nat.rec (motive := fun _ => Runner) (fun _ _ _ _ => .fail)
    (fun _ ih h b t x => first b fun b => first t (round T R ih h x b)) n

end Kernel

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted.cascade
