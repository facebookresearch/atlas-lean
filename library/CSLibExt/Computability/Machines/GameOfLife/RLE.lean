/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Basic
public import Mathlib.Algebra.Group.Pi.Basic
import Lean.Elab.Tactic.Omega

/-! # Checked finite RLE bodies and infinite-plane cell semantics

The decoder rejects zero runs, unknown characters, missing terminators,
trailing tokens and cells outside the supplied rectangle. A successful result
contains bounded horizontal live runs, without enumerating their cells.
Headers and provenance of a particular exported file are separate obligations.
-/
@[expose] public section
namespace Cslib.Computability.GameOfLife.RLE

/-- Operators emitted by the RLE body scanner. -/
inductive Token where
  | dead (count : ℕ)
  | live (count : ℕ)
  | rows (count : ℕ)
  | stop
  deriving DecidableEq, Repr

/-- A nonempty horizontal run whose cells all lie in the supplied rectangle. -/
structure Run (width height : ℕ) where
  column : Fin width
  row : Fin height
  count : ℕ
  positive : 0 < count
  within : column.val + count ≤ width
  deriving Repr

/-- Whitespace ignored by the body scanner, including wrapped lines. -/
def whitespace (c : Char) : Bool :=
  c == ' ' || c == '\n' || c == '\r' || c == '\t'

/-- Read positive decimal counts and the four standard RLE body operators. -/
def scan : List Char → ℕ → Bool → Option (List Token)
  | [], _, digits => if digits then none else some []
  | c :: cs, count, digits =>
    if '0' ≤ c ∧ c ≤ '9' then
      scan cs (10 * count + c.toNat - '0'.toNat) true
    else if whitespace c then scan cs count digits
    else
      let n := if digits then count else 1
      if n = 0 then none
      else if c = 'b' then (scan cs 0 false).map (Token.dead n :: ·)
      else if c = 'o' then (scan cs 0 false).map (Token.live n :: ·)
      else if c = '$' then (scan cs 0 false).map (Token.rows n :: ·)
      else if c = '!' ∧ n = 1 ∧ cs.all whitespace then some [.stop]
      else none

/-- Interpret tokens with explicit bounds on every live and dead run. -/
def decodeAt (width height : ℕ) : List Token → ℕ → ℕ → Option (List (Run width height))
  | [], _, _ => none
  | .stop :: rest, _, _ => if rest.isEmpty then some [] else none
  | .dead n :: rest, x, y =>
    if 0 < n ∧ x + n ≤ width ∧ y < height then decodeAt width height rest (x + n) y
    else none
  | .live n :: rest, x, y =>
    if h : 0 < n ∧ x + n ≤ width ∧ y < height then
      let r : Run width height :=
        ⟨⟨x, by omega⟩, ⟨y, h.2.2⟩, n, h.1, h.2.1⟩
      (decodeAt width height rest (x + n) y).map (r :: ·)
    else none
  | .rows n :: rest, _, y =>
    if 0 < n ∧ y + n ≤ height then decodeAt width height rest 0 (y + n)
    else none

/-- Decode the complete body, starting at the top left of the rectangle. -/
def decodeBody (width height : ℕ) (body : String) : Option (List (Run width height)) := do
  let tokens ← scan body.toList 0 false
  decodeAt width height tokens 0 0

/-- Membership of an integer point in a bounded horizontal run. -/
def Run.Contains {width height : ℕ} (r : Run width height) (p : Fin 2 → ℤ) : Prop :=
  p 1 = r.row.val ∧ (r.column.val : ℤ) ≤ p 0 ∧ p 0 < r.column.val + r.count

instance instDecidableContains {width height : ℕ} (r : Run width height)
    (p : Fin 2 → ℤ) : Decidable (r.Contains p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Read a point directly from finite run data. -/
def sample {width height : ℕ} (runs : List (Run width height)) (p : Fin 2 → ℤ) : Bool :=
  runs.any fun r => decide (r.Contains p)

/-- The decoded live-cell set on the infinite integer plane at an explicit origin. -/
def state {width height : ℕ} (origin : Fin 2 → ℤ)
    (runs : List (Run width height)) : Set (Fin 2 → ℤ) :=
  {p | sample runs (p - origin) = true}

/-- The Boolean read operation has exact finite-run membership semantics. -/
theorem sample_iff {width height : ℕ} (runs : List (Run width height)) (p : Fin 2 → ℤ) :
    sample runs p = true ↔ ∃ r ∈ runs, r.Contains p := by
  simp [sample]

/-- A decoded state has no live cells outside its translated header rectangle. -/
theorem state_bounds {width height : ℕ} (origin : Fin 2 → ℤ)
    (runs : List (Run width height)) {p : Fin 2 → ℤ} (hp : p ∈ state origin runs) :
    origin 0 ≤ p 0 ∧ p 0 < origin 0 + width ∧
    origin 1 ≤ p 1 ∧ p 1 < origin 1 + height := by
  obtain ⟨r, _, hr⟩ := (sample_iff runs (p - origin)).mp hp
  have hc := r.column.isLt
  have hy := r.row.isLt
  have hu := r.within
  simp only [Run.Contains, Pi.sub_apply] at hr
  omega

/-- A translated decoded state contains exactly the cells of its retained live runs. -/
theorem mem_state_iff {width height : ℕ} (origin : Fin 2 → ℤ)
    (runs : List (Run width height)) (p : Fin 2 → ℤ) :
    p ∈ state origin runs ↔ ∃ r ∈ runs, r.Contains (p - origin) :=
  sample_iff runs (p - origin)

end Cslib.Computability.GameOfLife.RLE
