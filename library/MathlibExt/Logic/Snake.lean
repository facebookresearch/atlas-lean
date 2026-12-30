/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ENat.Basic
public import Mathlib.Order.Interval.Set.Nat
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.SplitIfs

/-!
# Snake structures

A point is a column and a row, both numbered from zero. The snake descends even columns
and ascends odd ones. The interpretation on a set of points retains the top markers of
the full columns, including when an initial segment stops partway up a column.
-/

@[expose] public section

namespace MathlibExt.Logic.Snake

local notation "Point" => ℕ × ℕ

/-- The snake ordering compares columns first. Within a column it compares rows in
decreasing order for even columns and increasing order for odd columns.

Source: [B. Bednarczyk and E. Kieroński, *Guarded Fragments Meet Dynamic Logic: The Story of
Regular Guards* (§5, Definition 5.1 and Figure 3, p. 96)][bednarczyk2025rgf] (not read; unverified).

Source: [B. Bednarczyk and E. Kieroński, *Guarded Fragments Meet Dynamic Logic: The Story of
Regular Guards (Extended Version)* (§5, Definition 5.1, p. 8 and Appendix C.2,
p. 16)][bednarczyk2025rgfarxiv] (not read; unverified). -/
def Precedes (x y : Point) : Prop :=
  x.1 < y.1 ∨ x.1 = y.1 ∧
    ((x.1 % 2 = 0 ∧ y.2 < x.2) ∨ (x.1 % 2 = 1 ∧ x.2 < y.2))

/-- A structure for the snake signature on a set of grid points. The three unary
top markers are indexed by `Fin 3`. The distinguished regular predicate is `P`,
and the remaining predicates are ordinary first-order relations.

Source: [B. Bednarczyk and E. Kieroński, *Guarded Fragments Meet Dynamic Logic: The Story of
Regular Guards* (§5, Definition 5.1 and Figure 3, p. 96)][bednarczyk2025rgf] (not read; unverified).

Source: [B. Bednarczyk and E. Kieroński, *Guarded Fragments Meet Dynamic Logic: The Story of
Regular Guards (Extended Version)* (§5, Definition 5.1, p. 8 and Appendix C.2,
p. 16)][bednarczyk2025rgfarxiv] (not read; unverified). -/
structure Model where
  /-- Domain of the structure. -/
  carrier : Set Point
  /-- Even columns. -/
  E : Set Point
  /-- Bottom row. -/
  B : Set Point
  /-- The row at each of the three distances from the top. -/
  T : Fin 3 → Set Point
  /-- Directed vertical edges. -/
  V : Point → Point → Prop
  /-- Directed horizontal edges. -/
  H : Point → Point → Prop
  /-- The path relation. -/
  P : Point → Point → Prop

/-- Interpret the snake predicates on a set of points. The bottom marker means row
zero in every column. The top markers use distance from row
`n + n % 2` of the original column. Vertical edges descend even columns and ascend odd
ones. Horizontal edges go one column right. Both endpoints of every edge and of every
pair in the strict snake order must belong to the set.

Source: [B. Bednarczyk and E. Kieroński, *Guarded Fragments Meet Dynamic Logic: The Story of
Regular Guards* (§5, Definition 5.1 and Figure 3, p. 96)][bednarczyk2025rgf] (not read; unverified).

Source: [B. Bednarczyk and E. Kieroński, *Guarded Fragments Meet Dynamic Logic: The Story of
Regular Guards (Extended Version)* (§5, Definition 5.1, p. 8 and Appendix C.2,
p. 16)][bednarczyk2025rgfarxiv] (not read; unverified). -/
def onSet (s : Set Point) : Model where
  carrier := s
  E := {x ∈ s | x.1 % 2 = 0}
  B := {x ∈ s | x.2 = 0}
  T i := {x ∈ s | x.2 + i.val = x.1 + x.1 % 2}
  V x y := x ∈ s ∧ y ∈ s ∧ x.1 = y.1 ∧
    ((x.1 % 2 = 0 ∧ y.2 + 1 = x.2) ∨ (x.1 % 2 = 1 ∧ x.2 + 1 = y.2))
  H x y := x ∈ s ∧ y ∈ s ∧ x.1 + 1 = y.1 ∧ x.2 = y.2
  P x y := x ∈ s ∧ y ∈ s ∧ Precedes x y

/-- The snake through column `N`, or the infinite snake for `N = ⊤`. In column `n ≤ N`
the rows run from zero through `n` for even `n` and through `n + 1` for odd `n`.
`E` marks even columns, `B` marks row zero and `T i` marks the point `i` steps below
its column top for each `i` from zero to two. The vertical edges `V` follow the alternating
order within columns, and `H` goes one column right in the same row. The distinguished
predicate `P` is the strict order with columns increasing and rows descending in even
columns and ascending in odd columns.

Source: [B. Bednarczyk and E. Kieroński, *Guarded Fragments Meet Dynamic Logic: The Story of
Regular Guards* (§5, Definition 5.1 and Figure 3, p. 96)][bednarczyk2025rgf] (not read; unverified).

Source: [B. Bednarczyk and E. Kieroński, *Guarded Fragments Meet Dynamic Logic: The Story of
Regular Guards (Extended Version)* (§5, Definition 5.1, p. 8 and Appendix C.2,
p. 16)][bednarczyk2025rgfarxiv] (not read; unverified). -/
def snake (N : ℕ∞) : Model :=
  onSet {x | (x.1 : ℕ∞) ≤ N ∧ x.2 ≤ x.1 + x.1 % 2}

/-- The point after `x` in the infinite snake. Descend even columns until row zero,
then enter the next column at zero. Ascend odd columns until row `n + 1`, then
enter column `n + 1` at that same row.

Source: [B. Bednarczyk and E. Kieroński, *Guarded Fragments Meet Dynamic Logic: The Story of
Regular Guards* (§5, Definition 5.1 and Figure 3, p. 96)][bednarczyk2025rgf] (not read; unverified).

Source: [B. Bednarczyk and E. Kieroński, *Guarded Fragments Meet Dynamic Logic: The Story of
Regular Guards (Extended Version)* (§5, Definition 5.1, p. 8 and Appendix C.2,
p. 16)][bednarczyk2025rgfarxiv] (not read; unverified). -/
def successor (x : (snake ⊤).carrier) : Point :=
  let n := x.val.1
  let m := x.val.2
  if n % 2 = 0 then
    if m = 0 then (n + 1, 0) else (n, m - 1)
  else
    if m = n + 1 then (n + 1, n + 1) else (n, m + 1)

/-- The successor lies in the infinite snake strictly after `x`. Every point after
`x` either equals this successor or comes strictly after it. -/
theorem successor_spec (x : (snake ⊤).carrier) :
    (snake ⊤).P x (successor x) ∧
      ∀ y, (snake ⊤).P x y → successor x = y ∨ (snake ⊤).P (successor x) y := by
  obtain ⟨⟨n, m⟩, hx⟩ := x
  simp only [snake, onSet, Set.mem_ofPred_eq, le_top, true_and] at hx
  constructor
  · simp only [snake, onSet, Set.mem_ofPred_eq, le_top, true_and, successor, Precedes]
    split_ifs <;> dsimp <;> omega
  · rintro ⟨a, b⟩ hy
    simp only [snake, onSet, Set.mem_ofPred_eq, le_top, true_and, Precedes] at hy
    simp only [snake, onSet, Set.mem_ofPred_eq, le_top, true_and, successor, Precedes, Prod.ext_iff]
    split_ifs <;> dsimp <;> omega

/-- The snake order is lexicographic order on the column and the signed row, with
rows negated in even columns. The comparison uses `Prod.Lex.toLex_lt_toLex`. -/
theorem precedes_iff_lex (x y : Point) :
    Precedes x y ↔
      toLex (x.1, if x.1 % 2 = 0 then -(x.2 : ℤ) else (x.2 : ℤ)) <
        toLex (y.1, if y.1 % 2 = 0 then -(y.2 : ℤ) else (y.2 : ℤ)) := by
  rw [Precedes, Prod.Lex.toLex_lt_toLex]
  dsimp
  split_ifs <;> omega

/-- In the snake order, failure to precede another point means equality or strict
precedence in the reverse direction. -/
theorem not_precedes_iff (x y : Point) : ¬ Precedes x y ↔ x = y ∨ Precedes y x := by
  rw [Prod.ext_iff]
  unfold Precedes
  omega

/-- On any set of grid points, the distinguished path relation is transitive
by `lt_trans` in the lexicographic order of `precedes_iff_lex`. -/
theorem path_trans {s : Set Point} {x y z : Point} (hxy : (onSet s).P x y)
    (hyz : (onSet s).P y z) : (onSet s).P x z :=
  ⟨hxy.1, hyz.2.1, (precedes_iff_lex _ _).2
    (lt_trans ((precedes_iff_lex _ _).1 hxy.2.2) ((precedes_iff_lex _ _).1 hyz.2.2))⟩

/-- Each column `n ≤ N` contains `n + 1` points when even and `n + 2` when odd,
by `Set.ncard_Iic_nat` for the interval of row numbers. -/
theorem ncard_column {N : ℕ∞} {n : ℕ} (hn : (n : ℕ∞) ≤ N) :
    {m | (n, m) ∈ (snake N).carrier}.ncard = if n % 2 = 0 then n + 1 else n + 2 := by
  have h : {m | (n, m) ∈ (snake N).carrier} = Set.Iic (n + n % 2) := by
    ext m
    simp only [snake, onSet, Set.mem_ofPred_eq, hn, true_and, Set.mem_Iic]
  rw [h, Set.ncard_Iic_nat]
  split <;> omega

/-- The carrier is finite exactly for a finite column bound. At infinity the bottom
row alone is infinite, by `Set.infinite_of_injective_forall_mem`. -/
theorem finite_carrier_iff (N : ℕ∞) : (snake N).carrier.Finite ↔ N ≠ ⊤ := by
  induction N using ENat.recTopCoe with
  | top =>
    have h : (snake ⊤).carrier.Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n, 0))
        (fun _ _ he => congrArg Prod.fst he) (fun _ => ⟨le_top, Nat.zero_le _⟩)
    simp only [ne_eq, not_true_eq_false, iff_false]
    exact h
  | coe n =>
    refine ⟨fun _ => ENat.natCast_ne_top n, fun _ => ?_⟩
    apply ((Set.finite_Iic n).prod (Set.finite_Iic (n + 1))).subset
    rintro ⟨i, j⟩ ⟨hi, hj⟩
    change (i : ℕ∞) ≤ n at hi
    rw [ENat.natCast_le_natCast] at hi
    change j ≤ i + i % 2 at hj
    exact ⟨hi, show j ≤ n + 1 by omega⟩

/-- The zero snake consists only of the origin. -/
theorem carrier_zero : (snake 0).carrier = {(0, 0)} := by
  ext ⟨n, m⟩
  change (n : ℕ∞) ≤ ↑(0 : ℕ) ∧ m ≤ n + n % 2 ↔ (n, m) = (0, 0)
  rw [ENat.natCast_le_natCast, Prod.ext_iff]
  dsimp
  omega

/-- The marker `T i` holds at a point of the snake exactly when the row `i` steps
above it belongs to the column and the next row does not. -/
theorem mem_top_iff (N : ℕ∞) (x : Point) (i : Fin 3) :
    x ∈ (snake N).T i ↔ x ∈ (snake N).carrier ∧
      (x.1, x.2 + i.val + 1) ∉ (snake N).carrier ∧ (x.1, x.2 + i.val) ∈ (snake N).carrier := by
  simp only [snake, onSet, Set.mem_ofPred_eq]
  by_cases hn : (x.1 : ℕ∞) ≤ N
  · simp only [hn, true_and]
    omega
  · simp only [hn, false_and]

/-- The initial segment ending at a point of the infinite snake. All eight predicates
are restricted to the points at or before the endpoint, so top markers keep their
original meanings even in an incomplete last column.

Source: [B. Bednarczyk and E. Kieroński, *Guarded Fragments Meet Dynamic Logic: The Story of
Regular Guards* (§5, Definition 5.1 and Figure 3, p. 96)][bednarczyk2025rgf] (not read; unverified).

Source: [B. Bednarczyk and E. Kieroński, *Guarded Fragments Meet Dynamic Logic: The Story of
Regular Guards (Extended Version)* (§5, Definition 5.1, p. 8 and Appendix C.2,
p. 16)][bednarczyk2025rgfarxiv] (not read; unverified). -/
def initialSegment (a : (snake ⊤).carrier) : Model :=
  onSet {x ∈ (snake ⊤).carrier | Precedes x a ∨ x = a.val}

/-- The last point visited in column `n` is at row zero for even `n` and at
row `n + 1` for odd `n`.

Source: [B. Bednarczyk and E. Kieroński, *Guarded Fragments Meet Dynamic Logic: The Story of
Regular Guards* (§5, Definition 5.1 and Figure 3, p. 96)][bednarczyk2025rgf] (not read; unverified).

Source: [B. Bednarczyk and E. Kieroński, *Guarded Fragments Meet Dynamic Logic: The Story of
Regular Guards (Extended Version)* (§5, Definition 5.1, p. 8 and Appendix C.2,
p. 16)][bednarczyk2025rgfarxiv] (not read; unverified). -/
def finalPair (n : ℕ) : (snake ⊤).carrier :=
  ⟨(n, if n % 2 = 0 then 0 else n + 1), by
    simp only [snake, onSet, Set.mem_ofPred_eq, le_top, true_and]
    split <;> omega⟩

/-- Cutting the infinite snake at the final pair of column `n` gives the entire
finite snake through column `n`, with all eight relations. -/
theorem initialSegment_finalPair (n : ℕ) : initialSegment (finalPair n) = snake n := by
  unfold initialSegment snake
  apply congrArg onSet
  ext ⟨i, j⟩
  simp only [onSet, Set.mem_ofPred_eq, le_top, true_and, finalPair, Precedes, Prod.ext_iff,
    ENat.natCast_le_natCast]
  split <;> omega

end MathlibExt.Logic.Snake
