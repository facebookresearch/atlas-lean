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

/-! # Checked finite RLE bodies and infinite-plane cell semantics

The decoder rejects zero runs, unknown characters, missing terminators,
trailing tokens and cells outside the supplied rectangle. A successful result
contains bounded horizontal live runs, without enumerating their cells.
The supported two-state subset uses `b`, `o`, `$` and a mandatory final `!`.
The `.`/`A` synonyms and optional terminator allowed by Golly are outside this API.
Whitespace is allowed between operators, including wrapped lines, but not inside
a decimal count or between a count and its operator; counts cannot start with zero.
Headers and comments are outside this body decoder.

## References

* [Golly developers, *Golly Help: File Formats*, Golly 5.1 (2026),
  section "Extended RLE format"][golly2026FileFormats]. That specification credits
  Dave Buckingham as the creator of the original RLE format.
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

/-- Whitespace accepted between body operators, including wrapped lines. -/
def whitespace (c : Char) : Bool :=
  c == ' ' || c == '\n' || c == '\r' || c == '\t'

/-- Read positive decimal counts and the two-state operators `b`, `o`, `$`, `!`.

This subset requires the final `!` and excludes Golly's `.`/`A` synonyms.
Whitespace cannot split a count or separate it from its operator. Leading zeros
are rejected, including a count consisting only of zero. -/
def scan : List Char → ℕ → Bool → Option (List Token)
  | [], _, digits => if digits then none else some []
  | c :: cs, count, digits =>
    if '0' ≤ c ∧ c ≤ '9' then
      if digits = false ∧ c = '0' then none
      else scan cs (10 * count + c.toNat - '0'.toNat) true
    else if whitespace c then if digits then none else scan cs count false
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

/-- Decode a two-state body using only `b`, `o`, `$` and a mandatory final `!`.

The cursor starts at the rectangle's top left; row indices increase downward.
Headers, comments, `.`/`A` synonyms and optional terminators are outside this API. -/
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

/-- The live-cell set on the infinite integer plane at an explicit origin.

Body row `r` has coordinate `p 1 = origin 1 + r`; the second coordinate grows
downward, following Golly's top-to-bottom row order. -/
def state {width height : ℕ} (origin : Fin 2 → ℤ)
    (runs : List (Run width height)) : Set (Fin 2 → ℤ) :=
  {p | sample runs (p - origin) = true}

/-- The Boolean read operation has exact finite-run membership semantics. -/
theorem sample_iff {width height : ℕ} (runs : List (Run width height)) (p : Fin 2 → ℤ) :
    sample runs p = true ↔ ∃ r ∈ runs, r.Contains p := by
  simp [sample]

/-- A state built from runs in a `width × height` rectangle has no live cells outside
that rectangle translated by `origin`. -/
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
