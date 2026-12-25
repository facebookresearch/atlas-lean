/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeRun
import Mathlib.Tactic

/-!
# Reading the data for the cascade machine

The macros and hints for the run of the cascade machine were found by a search outside of Lean. They
are written as texts. A character stands for a digit in base 32 and says if more digits follow, the
lowest digit first; so a text is a list of numbers. The functions below turn it into macros, hints
and lists of items. Nothing has to be proved about them: the kernel checks what they give.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted.cascade

/-- The number of a character: `A` to `Z`, `a` to `z`, `0` to `9`, `+`, `/`. -/
def code (c : Char) : ℕ :=
  if c.isUpper then c.toNat - 65 else if c.isLower then c.toNat - 71
  else if c.isDigit then c.toNat + 4 else if c = '+' then 62 else 63

/-- The numbers of a text; `v` is the number read so far and `k` the weight of the next digit. -/
def numbers : List Char → (v k : ℕ) → List ℕ
  | [], _, _ => []
  | c :: s, v, k => if code c < 32 then (v + k * code c) :: numbers s 0 1
    else numbers s (v + k * (code c - 32)) (k * 32)

/-- Functions that read from a list of numbers. -/
abbrev Reader := StateM (List ℕ)

/-- The next number; it is 0 at the end of the text. -/
def nextNumber : Reader ℕ := fun s => (s.headD 0, s.tail)

/-- Read a row. -/
def readZone : ℕ → Reader Zone
  | 0 => return .leaf 0
  | n + 1 => do
    match ← nextNumber with
    | 0 => return .leaf (← nextNumber)
    | 1 => return .pow (← nextNumber)
    | 2 => return .node (← readZone n) (← readZone n)
    | _ => return .var (← nextNumber)

/-- Read items. In the pattern of a macro the item with number `i` has the unknown `i`; otherwise
the index of the unknown is given. -/
def readItems (pattern : Bool) : ℕ → (i : ℕ) → Reader Items
  | 0, _ => return .any
  | n + 1, i => do
    match ← nextNumber with
    | 0 => return .hole
    | 1 => return .any
    | 2 => return .blank
    | 3 => return .zone (← readZone n) (← readItems pattern n (i + 1))
    | 4 => return .comb (← readZone n) (← readItems pattern n (i + 1))
    | k + 5 =>
      let c ← nextNumber
      let e ← if k < 5 then pure 0 else if pattern then pure i else nextNumber
      let x ← readItems pattern n (i + 1)
      return if k % 5 = 0 then .stat (1024 * c + e) x else .digit (k % 5 - 1) (1024 * c + e) x

/-- Read hints. -/
def readHints : ℕ → Reader Hints
  | 0 => return .stop
  | n + 1 => do
    match ← nextNumber with
    | 0 => return .stop
    | 1 => return .cycle (← readHints n)
    | k + 2 =>
      let h ← readHints n
      return if k % 2 = 0 then .use (k / 2) h else .wait (k / 2) h

/-- Read a macro and the hints for its check. -/
def readMacro : Reader (Macro × Hints) := do
  let good := (← nextNumber) == 1
  let b ← nextNumber
  let t ← nextNumber
  let e ← nextNumber
  let p ← readItems true 1000 1
  let x ← readItems false 1000 1
  return (if good then .good b t e p x else .bad b t e p x, ← readHints 10000)

/-- Read `n` macros. -/
def readMacros (n : ℕ) (s : String) : List (Macro × Hints) :=
  ((List.replicate n ()).mapM fun _ => readMacro).run' (numbers s.toList 0 1)

/-- The items of a text. -/
def readList (s : String) : Items := (readItems false 1000 1).run' (numbers s.toList 0 1)

/-- The hints of a text. -/
def readHintList (s : String) : Hints := (readHints 10000).run' (numbers s.toList 0 1)

/-- Take every other element. -/
def everyOther : List Macro → List Macro
  | [] => []
  | [M] => [M]
  | M :: _ :: l => M :: everyOther l

/-- A table for `look`. -/
def tableOf : ℕ → List Macro → Table
  | 0, _ => .nil
  | _ + 1, [] => .nil
  | n + 1, M :: l => .node M (tableOf n (everyOther l)) (tableOf n (everyOther l.tail))

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted.cascade
