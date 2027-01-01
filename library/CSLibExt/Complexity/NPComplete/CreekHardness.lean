/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CreekDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ExactHittingSetSatDecPolyManyOneRedExactHittingSet
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD

/-!
# SAT reduces to CREEK

Use one row of 6 × 6 tiles per set in an exact hitting set instance and one column per
occurring label. The north and west ports carry the selection bit and the running total.
The south and east ports carry the complements of the outgoing values. A clue requiring
one blue square at each interface inverts the signal again. A tile adds its selection bit
to the total if the label belongs to the set (a hit), and leaves it unchanged otherwise.
Zero clues on the left and right enforce an initial total of zero and a final total of one.

Only the forward implication needs connectivity. The chosen fillings let every white square
reach the top left corner of its tile, and these corners connect across tile boundaries.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Creek

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open ExactHittingSet (ExactHittingSetInstance ExactHittingSetFeasible exactHittingSetDec)

/-! ## The two tiles -/

private abbrev Paint := ℕ → ℕ → ℕ

-- Each port counts two squares. A clue between consecutive pairs complements their sum.
private def north (t : Paint) := t 0 2 + t 0 3
private def south (t : Paint) := t 5 2 + t 5 3
private def west (t : Paint) := t 2 0 + t 3 0
private def east (t : Paint) := t 2 5 + t 3 5

private def four (t : Paint) (r c : ℕ) := t r c + t r (c+1) + (t (r+1) c + t (r+1) (c+1))

-- Coordinates here are lattice points 1 through 5. In a hit tile, move the fourth
-- horizontal clue down one square and clear the three indicated patches.
private def mark (hit : Bool) (a b : ℕ) : ℕ :=
  if b = 3 then 2
  else if hit && decide (b = 4) then if a = 4 then 2 else if a = 5 then 1 else 0
  else if a = 3 then 2
  else if hit && decide (a = 2) && (decide (b = 2) || decide (b = 5)) then 1
  else 0

private def Fits (hit : Bool) (t : Paint) : Prop :=
  ∀ r < 5, ∀ c < 5, mark hit (r+1) (c+1) ≠ 0 →
    four t r c = mark hit (r+1) (c+1) - 1

-- The vertical and horizontal lines share their middle clue. In the hit case, the
-- shifted clue omits the upper right square of the central block, of value `north t`.
private theorem ports {hit : Bool} {t : Paint} (h : Fits hit t) :
    north t + south t = 1 ∧ west t + east t + (if hit then north t else 0) = 1 := by
  unfold north south west east
  have v (i : ℕ) (hi : i < 5) : four t i 2 = 1 := h i hi 2 (by decide) (by simp [mark])
  have v₀ := v 0 (by decide)
  have v₁ := v 1 (by decide)
  have v₂ := v 2 (by decide)
  have v₃ := v 3 (by decide)
  have v₄ := v 4 (by decide)
  cases hit
  · have l := h 2 (by decide) 0 (by decide) (by decide)
    have m := h 2 (by decide) 1 (by decide) (by decide)
    have n := h 2 (by decide) 3 (by decide) (by decide)
    have p := h 2 (by decide) 4 (by decide) (by decide)
    simp [four, mark] at *
    omega
  · have l := h 2 (by decide) 0 (by decide) (by decide)
    have m := h 2 (by decide) 1 (by decide) (by decide)
    have n := h 3 (by decide) 3 (by decide) (by decide)
    have p := h 2 (by decide) 4 (by decide) (by decide)
    have x := h 1 (by decide) 1 (by decide) (by decide)
    have y := h 1 (by decide) 4 (by decide) (by decide)
    have z := h 4 (by decide) 3 (by decide) (by decide)
    simp [four, mark] at *
    omega

-- The central 2 × 2 block has one blue square, in its first row iff v = 1 and its
-- first column iff w = 1. Only the two rightmost squares of the middle row depend on hit.
private def fill (hit : Bool) (v w : ℕ) : Paint
  | 0, 3 => v
  | 1, 3 => 1 - v
  | 2, 2 => v * w
  | 2, 3 => v * (1 - w)
  | 3, 0 => w
  | 3, 1 => 1 - w
  | 3, 2 => (1 - v) * w
  | 3, 3 => (1 - v) * (1 - w)
  | 3, 4 => w + (if hit then v else 0)
  | 3, 5 => 1 - (w + (if hit then v else 0))
  | 4, 2 => v
  | 5, 2 => 1 - v
  | _, _ => 0

-- The two possible obstructions on the top and left edges cost two extra steps.
private def distance (v w r c : ℕ) : ℕ :=
  r + c + if (r = 0 ∧ 4 ≤ c ∧ v = 1) ∨ (c = 0 ∧ 4 ≤ r ∧ w = 1) then 2 else 0

private def Step (r c a b : ℕ) : Prop :=
  ((r + 1 = a ∨ a + 1 = r) ∧ c = b) ∨ ((c + 1 = b ∨ b + 1 = c) ∧ r = a)

private def Filling (hit : Bool) (v w : ℕ) : Prop :=
  let t := fill hit v w
  Fits hit t ∧ north t = v ∧ west t = w ∧
    ∀ r < 6, ∀ c < 6, t r c ≤ 1 ∧ (t r c = 0 → r + c ≠ 0 →
      ∃ a < 6, ∃ b < 6, Step r c a b ∧ t a b = 0 ∧ distance v w a b < distance v w r c)

-- Check all seven legal inputs, including a descent step from every non-root white square.
set_option synthInstance.maxSize 8192 in
private theorem filling {hit : Bool} {v w : ℕ} (hv : v ≤ 1)
    (hw : w + (if hit then v else 0) ≤ 1) : Filling hit v w := by
  have aux : ∀ h : Bool, ∀ x < 2, ∀ y < 2, y + (if h then x else 0) ≤ 1 → Filling h x y := by
    simp only [Filling, Fits, Step]
    decide +kernel
  exact aux hit v (by omega) w (by omega) hw

/-! ## Reading and writing an incidence matrix -/

private abbrev MatrixBits := ℕ → ℕ → Bool
private abbrev Tiles := ℕ → ℕ → Paint

private def tally (h : MatrixBits) (v : ℕ → ℕ) (i j : ℕ) :=
  ∑ k ∈ Finset.range j, if h i k then v k else 0

private theorem tally_succ (h : MatrixBits) (v : ℕ → ℕ) (i j : ℕ) :
    tally h v i (j+1) = tally h v i j + (if h i j then v j else 0) :=
  Finset.sum_range_succ _ _

private def Select (m n : ℕ) (h : MatrixBits) : Prop :=
  ∃ v : ℕ → ℕ, (∀ j < n, v j ≤ 1) ∧ ∀ i < m, tally h v i n = 1

private structure Layout (m n : ℕ) (h : MatrixBits) (T : Tiles) : Prop where
  localClues : ∀ i < m, ∀ j < n, Fits (h i j) (T i j)
  down : ∀ i, i + 1 < m → ∀ j < n, south (T i j) + north (T (i+1) j) = 1
  across : ∀ i < m, ∀ j, j + 1 < n → east (T i j) + west (T i (j+1)) = 1
  left : ∀ i < m, west (T i 0) = 0
  right : ∀ i < m, east (T i (n-1)) = 0

variable {m n : ℕ} {h : MatrixBits}

private theorem readTiles (hm : 0 < m) (hn : 0 < n) {T : Tiles} (l : Layout m n h T) :
    Select m n h := by
  let v := fun j => north (T 0 j)
  have col (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < n) : north (T i j) = v j := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have := (ports (l.localClues i (by omega) j hj)).1
      have := l.down i hi j hj
      have := ih (by omega)
      omega
  refine ⟨v, fun j hj => Nat.le_of_add_right_le ((ports (l.localClues 0 hm j hj)).1.le), ?_⟩
  intro i hi
  have row (j : ℕ) (hj : j < n) :
      tally h v i (j+1) + east (T i j) = 1 := by
    induction j with
    | zero =>
      have p := (ports (l.localClues i hi 0 hj)).2
      rw [col i hi 0 hj, l.left i hi] at p
      rw [tally_succ, show tally h v i 0 = 0 by simp [tally]]
      omega
    | succ j ih =>
      have p := (ports (l.localClues i hi (j+1) hj)).2
      rw [col i hi _ hj] at p
      have := l.across i hi j hj
      have := ih (by omega)
      rw [tally_succ]
      omega
  simpa [l.right i hi, Nat.sub_add_cancel hn] using row (n-1) (by omega)

private def writeTiles (h : MatrixBits) (v : ℕ → ℕ) : Tiles :=
  fun i j => fill (h i j) (v j) (tally h v i j)

private theorem writeTiles_spec (hn : 0 < n) {v : ℕ → ℕ} (hv : ∀ j < n, v j ≤ 1)
    (hs : ∀ i < m, tally h v i n = 1) :
    Layout m n h (writeTiles h v) ∧
      ∀ i < m, ∀ j < n, Filling (h i j) (v j) (tally h v i j) := by
  have good (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < n) :
      Filling (h i j) (v j) (tally h v i j) := by
    apply filling (hv j hj)
    rw [← tally_succ]
    apply le_trans _ (hs i hi).le
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) (by intros; omega)
  have localClues := fun i hi j hj => (good i hi j hj).1
  have top (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < n) : north (writeTiles h v i j) = v j :=
    (good i hi j hj).2.1
  have side (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < n) :
      west (writeTiles h v i j) = tally h v i j := (good i hi j hj).2.2.1
  have out (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < n) :
      east (writeTiles h v i j) + tally h v i (j+1) = 1 := by
    have p := (ports (localClues i hi j hj)).2
    change west (writeTiles h v i j) + east (writeTiles h v i j) +
      (if h i j then north (writeTiles h v i j) else 0) = 1 at p
    rw [top i hi j hj, side i hi j hj] at p
    rw [tally_succ]
    omega
  refine ⟨⟨localClues, ?_, ?_, ?_, ?_⟩, good⟩
  · intro i hi j hj
    rw [top _ hi j hj, ← top i (by omega) j hj, Nat.add_comm]
    exact (ports (localClues i (by omega) j hj)).1
  · intro i hi j hj
    rw [side i hi _ hj]
    exact out i hi j (by omega)
  · intro i hi
    rw [side i hi 0 hn]
    simp [tally]
  · intro i hi
    have := out i hi (n-1) (by omega)
    rw [Nat.sub_add_cancel hn, hs i hi] at this
    omega

/-! ## Placing the clues and counting incident squares -/

private def clue (m n : ℕ) (h : MatrixBits) (a b : ℕ) : ℕ :=
  if a % 6 = 0 then
    if decide (0 < a) && decide (a < 6*m) && decide (b % 6 = 3) then 2 else 0
  else if b % 6 = 0 then
    if a % 6 = 3 then if decide (b = 0) || decide (b = 6*n) then 1 else 2 else 0
  else mark (h (a / 6) (b / 6)) (a % 6) (b % 6)

private def board (m n : ℕ) (h : MatrixBits) : CreekInstance :=
  (List.range (6*m + 1)).map fun a => (List.range (6*n + 1)).map (clue m n h a)

private theorem height : (board m n h).length = 6*m + 1 := by simp [board]

private theorem width : ((board m n h).headD []).length = 6*n + 1 := by
  simp [board, List.headD_eq_head?_getD, List.head?_range]

private theorem getEntry {a b : ℕ} (ha : a ≤ 6 * m) (hb : b ≤ 6 * n) :
    entry (board m n h) a b = clue m n h a b := by
  rw [entry, List.getD_eq_getElem (board m n h) [] (by rw [height]; omega)]
  simp only [board, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using hb)]
  simp

private theorem wellFormed (hm : 0 < m) (hn : 0 < n) : WellFormed (board m n h) := by
  unfold WellFormed
  rw [height, width]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro row hr
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
    simp
  · intro row hr e he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp he
    unfold clue mark
    split_ifs <;> decide

private abbrev Blue (p q : ℕ) := Finset (Fin p × Fin q)

variable {p q : ℕ} {B : Blue p q} {T : Tiles}

private def countAt (B : Blue p q) (a b : ℕ) := (B.filter (Touches a b)).card

private def pixel (B : Blue p q) (r c : ℕ) :=
  (B.filter fun x => x.1.val = r ∧ x.2.val = c).card

private theorem count_four (B : Blue p q) (r c : ℕ) :
    countAt B (r+1) (c+1) = four (pixel B) r c := by
  simp only [countAt, four, pixel, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  unfold Touches
  split_ifs <;> omega

private def Samples (m n : ℕ) (B : Blue p q) (T : Tiles) : Prop :=
  ∀ i < m, ∀ j < n, ∀ r < 6, ∀ c < 6, pixel B (6*i+r) (6*j+c) = T i j r c

private def Matches (m n : ℕ) (h : MatrixBits) (B : Blue p q) : Prop :=
  ∀ a ≤ 6*m, ∀ b ≤ 6*n, clue m n h a b ≠ 0 → countAt B a b = clue m n h a b - 1

private theorem onBoard (B : Blue (rows (board m n h)) (cols (board m n h))) :
    (∀ a < (board m n h).length, ∀ b < ((board m n h).headD []).length,
      entry (board m n h) a b ≠ 0 → countAt B a b = entry (board m n h) a b - 1) ↔
      Matches m n h B := by
  simp only [height, width, Nat.lt_succ_iff, Matches]
  exact forall_congr' fun a => forall_congr' fun ha => forall_congr' fun b =>
    forall_congr' fun hb => by rw [getEntry ha hb]

private theorem inner (s : Samples m n B T) {i j r c : ℕ} (hi : i < m) (hj : j < n)
    (hr : r < 5) (hc : c < 5) :
    countAt B (6*i+r+1) (6*j+c+1) = four (T i j) r c := by
  rw [count_four, four, four]
  simp only [Nat.add_assoc, s i hi j hj r (by omega) c (by omega),
    s i hi j hj r (by omega) (c+1) (by omega), s i hi j hj (r+1) (by omega) c (by omega),
    s i hi j hj (r+1) (by omega) (c+1) (by omega)]

private theorem vertical (s : Samples m n B T) {i j : ℕ} (hi : i + 1 < m) (hj : j < n) :
    countAt B (6*(i+1)) (6*j+3) = south (T i j) + north (T (i+1) j) := by
  rw [show 6*(i+1) = 6*i+5+1 by omega, count_four, four, south, north]
  rw [s i (by omega) j hj 5 (by decide) 2 (by decide),
    s i (by omega) j hj 5 (by decide) 3 (by decide), show 6*i+5+1 = 6*(i+1)+0 by omega,
    s _ hi j hj 0 (by decide) 2 (by decide), s _ hi j hj 0 (by decide) 3 (by decide)]

private theorem horizontal (s : Samples m n B T) {i j : ℕ} (hi : i < m) (hj : j + 1 < n) :
    countAt B (6*i+3) (6*(j+1)) = east (T i j) + west (T i (j+1)) := by
  rw [show 6*(j+1) = 6*j+5+1 by omega, count_four, four, east, west]
  rw [s i hi j (by omega) 2 (by decide) 5 (by decide),
    s i hi j (by omega) 3 (by decide) 5 (by decide), show 6*j+5+1 = 6*(j+1)+0 by omega,
    s i hi _ hj 2 (by decide) 0 (by decide), s i hi _ hj 3 (by decide) 0 (by decide)]
  omega

private theorem edges (hn : 0 < n) (hq : q = 6 * n) (s : Samples m n B T) {i : ℕ} (hi : i < m) :
    countAt B (6*i+3) 0 = west (T i 0) ∧ countAt B (6*i+3) (6*n) = east (T i (n-1)) := by
  unfold west east
  rw [← s i hi 0 hn 2 (by decide) 0 (by decide), ← s i hi 0 hn 3 (by decide) 0 (by decide),
    ← s i hi (n-1) (by omega) 2 (by decide) 5 (by decide),
    ← s i hi (n-1) (by omega) 3 (by decide) 5 (by decide)]
  simp only [countAt, pixel, Finset.card_filter, ← Finset.sum_add_distrib]
  constructor <;> apply Finset.sum_congr rfl <;> intro x _ <;> unfold Touches <;>
    split_ifs <;> grind

private theorem insideClue {i j r c : ℕ} (hr : r < 5) (hc : c < 5) :
    clue m n h (6*i+r+1) (6*j+c+1) = mark (h i j) (r+1) (c+1) := by
  simp only [clue, Nat.add_assoc, Nat.mul_add_mod, Nat.mul_add_div (by decide : 6 > 0),
    Nat.mod_eq_of_lt (show r + 1 < 6 by omega), Nat.mod_eq_of_lt (show c + 1 < 6 by omega),
    Nat.div_eq_of_lt (show r + 1 < 6 by omega), Nat.div_eq_of_lt (show c + 1 < 6 by omega),
    Nat.succ_ne_zero, ↓reduceIte, Nat.add_zero]

private theorem downClue {i j : ℕ} (hi : i + 1 < m) :
    clue m n h (6*(i+1)) (6*j+3) = 2 := by
  simp [clue, hi]

private theorem acrossClue {i j : ℕ} (hj : j + 1 < n) :
    clue m n h (6*i+3) (6*(j+1)) = 2 := by
  simp [clue, ne_of_lt hj]

private theorem layout_iff (hn : 0 < n) (hq : q = 6 * n) (s : Samples m n B T) :
    Matches m n h B ↔ Layout m n h T := by
  have left (i : ℕ) : clue m n h (6*i+3) 0 = 1 := by simp [clue]
  have right (i : ℕ) : clue m n h (6*i+3) (6*n) = 1 := by simp [clue]
  constructor
  · intro e
    constructor
    · intro i hi j hj r hr c hc
      have t := e (6*i+r+1) (by omega) (6*j+c+1) (by omega)
      rwa [insideClue hr hc, inner s hi hj hr hc] at t
    · intro i hi j hj
      have t := e (6*(i+1)) (by omega) (6*j+3) (by omega)
      rw [downClue hi, vertical s hi hj] at t
      exact t (by decide)
    · intro i hi j hj
      have t := e (6*i+3) (by omega) (6*(j+1)) (by omega)
      rw [acrossClue hj, horizontal s hi hj] at t
      exact t (by decide)
    · intro i hi
      have t := e (6*i+3) (by omega) 0 (by omega)
      rw [left, (edges hn hq s hi).1] at t
      exact t (by decide)
    · intro i hi
      have t := e (6*i+3) (by omega) (6*n) le_rfl
      rw [right, (edges hn hq s hi).2] at t
      exact t (by decide)
  · intro l a ha b hb nz
    by_cases ha₀ : a % 6 = 0
    · have ha' : 0 < a ∧ a < 6*m ∧ b % 6 = 3 := by
        simpa [clue, ha₀, and_assoc] using nz
      obtain ⟨i, hi, rfl⟩ : ∃ i, i + 1 < m ∧ a = 6*(i+1) := ⟨a / 6 - 1, by omega, by omega⟩
      obtain ⟨j, hj, rfl⟩ : ∃ j, j < n ∧ b = 6*j+3 := ⟨b / 6, by omega, by omega⟩
      rw [downClue hi, vertical s hi hj, l.down i hi j hj]
    by_cases hb₀ : b % 6 = 0
    · have ha' : a % 6 = 3 := by
        by_contra he
        simp [clue, ha₀, hb₀, he] at nz
      obtain ⟨i, hi, rfl⟩ : ∃ i, i < m ∧ a = 6*i+3 := ⟨a / 6, by omega, by omega⟩
      by_cases bl : b = 0
      · rw [bl, left, (edges hn hq s hi).1, l.left i hi]
      by_cases br : b = 6*n
      · rw [br, right, (edges hn hq s hi).2, l.right i hi]
      obtain ⟨j, hj, rfl⟩ : ∃ j, j + 1 < n ∧ b = 6*(j+1) := ⟨b / 6 - 1, by omega, by omega⟩
      rw [acrossClue hj, horizontal s hi hj, l.across i hi j hj]
    obtain ⟨i, hi, r, hr, rfl⟩ : ∃ i < m, ∃ r < 5, a = 6*i+r+1 :=
      ⟨a / 6, by omega, a % 6 - 1, by omega, by omega⟩
    obtain ⟨j, hj, c, hc, rfl⟩ : ∃ j < n, ∃ c < 5, b = 6*j+c+1 :=
      ⟨b / 6, by omega, b % 6 - 1, by omega, by omega⟩
    rw [insideClue hr hc] at nz ⊢
    rw [inner s hi hj hr hc]
    exact l.localClues i hi j hj r hr c hc nz

/-! ## White connectivity -/

private def assemble (T : Tiles) : Paint := fun r c => T (r / 6) (c / 6) (r % 6) (c % 6)

private theorem assemble_eq (T : Tiles) (i j : ℕ) {r c : ℕ} (hr : r < 6) (hc : c < 6) :
    assemble T (6*i+r) (6*j+c) = T i j r c := by
  simp only [assemble, Nat.mul_add_div (by decide : 6 > 0), Nat.mul_add_mod,
    Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hc,
    Nat.add_zero]

private def blueSet (p q : ℕ) (t : Paint) : Blue p q :=
  Finset.univ.filter fun x => t x.1.val x.2.val ≠ 0

private theorem sampled (hp : p = 6 * m) (hq : q = 6 * n)
    (hT : ∀ i < m, ∀ j < n, ∀ r < 6, ∀ c < 6, T i j r c ≤ 1) :
    Samples m n (blueSet p q (assemble T)) T := by
  intro i hi j hj r hr c hc
  let z : Fin p × Fin q := (⟨6*i+r, by omega⟩, ⟨6*j+c, by omega⟩)
  have e (x : Fin p × Fin q) : (x.1.val = 6*i+r ∧ x.2.val = 6*j+c) ↔ x = z := by
    simp [z, Prod.ext_iff, Fin.ext_iff]
  have eq : pixel (blueSet p q (assemble T)) (6*i+r) (6*j+c) =
      if T i j r c = 0 then 0 else 1 := by
    simp only [pixel, e, Finset.filter_eq', blueSet, Finset.mem_filter, Finset.mem_univ,
      true_and, z, assemble_eq T i j hr hc]
    split_ifs <;> simp_all
  have := hT i hi j hj r hr c hc
  split at eq <;> omega

private def Descent (p q : ℕ) (t d : Paint) : Prop :=
  ∀ r < p, ∀ c < q, t r c = 0 → r + c ≠ 0 →
    ∃ a < p, ∃ b < q, Step r c a b ∧ t a b = 0 ∧ d a b < d r c

private theorem connected {t d : Paint} (hp : 0 < p) (hq : 0 < q) (ht : t 0 0 = 0)
    (hd : Descent p q t d) :
    ((SimpleGraph.pathGraph p □ SimpleGraph.pathGraph q).induce
      {x | x ∉ blueSet p q t}).Connected := by
  let S := {x | x ∉ blueSet p q t}
  let G := (SimpleGraph.pathGraph p □ SimpleGraph.pathGraph q).induce S
  have white (x : Fin p × Fin q) : x ∈ S ↔ t x.1.val x.2.val = 0 := by simp [S, blueSet]
  let root : S := ⟨(⟨0, hp⟩, ⟨0, hq⟩), (white _).mpr ht⟩
  have reach (x : S) : G.Reachable x root := by
    induction x using WellFounded.induction (measure fun x : S => d x.val.1.val x.val.2.val).wf with
    | h x ih =>
      by_cases hx : x.val.1.val + x.val.2.val = 0
      · have : x = root := Subtype.ext (Prod.ext (Fin.ext (by change _ = 0; omega))
          (Fin.ext (by change _ = 0; omega)))
        rw [this]
      obtain ⟨a, ha, b, hb, adj, hw, lt⟩ := hd _ x.val.1.isLt _ x.val.2.isLt
        ((white _).mp x.property) hx
      let y : S := ⟨(⟨a, ha⟩, ⟨b, hb⟩), (white _).mpr hw⟩
      have edge : G.Adj x y := by
        simpa only [Step, G, y, SimpleGraph.induce_adj, SimpleGraph.boxProd_adj,
          SimpleGraph.pathGraph_adj, Fin.ext_iff] using adj
      exact edge.reachable.trans (ih y lt)
  exact { preconnected := fun x y => (reach x).trans (reach y).symm, nonempty := ⟨root⟩ }

-- A move inside a tile decreases its local distance. From its top left corner we
-- step into the preceding tile, where the local distance is at most twelve.
private theorem descent {v : ℕ → ℕ} (hp : p = 6 * m) (hq : q = 6 * n)
    (good : ∀ i < m, ∀ j < n, Filling (h i j) (v j) (tally h v i j)) :
    ∃ d, Descent p q (assemble (writeTiles h v)) d := by
  let D : Tiles := fun i j r c => 13 * (i+j) + distance (v j) (tally h v i j) r c
  refine ⟨assemble D, ?_⟩
  intro y hy x hx
  obtain ⟨i, hi, r, hr, rfl⟩ : ∃ i < m, ∃ r < 6, y = 6*i+r :=
    ⟨y / 6, by omega, y % 6, by omega, (Nat.div_add_mod y 6).symm⟩
  obtain ⟨j, hj, c, hc, rfl⟩ : ∃ j < n, ∃ c < 6, x = 6*j+c :=
    ⟨x / 6, by omega, x % 6, by omega, (Nat.div_add_mod x 6).symm⟩
  rw [assemble_eq _ i j hr hc, assemble_eq _ i j hr hc]
  intro hw nz
  by_cases hrc : r + c = 0
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hrc
    by_cases h₀ : i = 0
    · refine ⟨6*i+0, by omega, 6*(j-1)+5, by omega, by unfold Step; omega, ?_, ?_⟩
      · rw [assemble_eq _ i (j-1) (by decide) (by decide)]
        rfl
      · rw [assemble_eq _ i (j-1) (by decide) (by decide)]
        unfold D distance
        split_ifs <;> omega
    · refine ⟨6*(i-1)+5, by omega, 6*j+0, by omega, by unfold Step; omega, ?_, ?_⟩
      · rw [assemble_eq _ (i-1) j (by decide) (by decide)]
        rfl
      · rw [assemble_eq _ (i-1) j (by decide) (by decide)]
        unfold D distance
        split_ifs <;> omega
  obtain ⟨a, ha, b, hb, step, hwhite, hd⟩ := (good i hi j hj).2.2.2 r hr c hc |>.2 hw hrc
  refine ⟨6*i+a, by omega, 6*j+b, by omega, by unfold Step at *; omega, ?_, ?_⟩
  · rw [assemble_eq _ i j ha hb]
    exact hwhite
  · rw [assemble_eq _ i j ha hb]
    exact Nat.add_lt_add_left hd _

private theorem board_iff (hm : 0 < m) (hn : 0 < n) :
    CreekFeasible (board m n h) ↔ Select m n h := by
  have hp : rows (board m n h) = 6 * m := by rw [rows, height]; omega
  have hq : cols (board m n h) = 6 * n := by rw [cols, width]; omega
  constructor
  · rintro ⟨B, he, -⟩
    let U : Tiles := fun i j r c => pixel B (6*i+r) (6*j+c)
    have s : Samples m n B U := fun _ _ _ _ _ _ _ _ => rfl
    exact readTiles hm hn ((layout_iff hn hq s).mp ((onBoard B).mp he))
  · rintro ⟨v, hv, hs⟩
    obtain ⟨l, good⟩ := writeTiles_spec hn hv hs
    obtain ⟨d, hd⟩ := descent hp hq good
    have s := sampled (T := writeTiles h v) hp hq (fun i hi j hj r hr c hc =>
      ((good i hi j hj).2.2.2 r hr c hc).1)
    exact ⟨_, (onBoard _).mpr ((layout_iff hn hq s).mpr l),
      connected (by omega) (by omega) rfl hd⟩

/-! ## From exact hitting sets to incidence matrices -/

-- Keep just the occurring labels, not the whole binary-encoded universe. Reversing
-- before deduplication keeps the first occurrence of each label in reverse order.
private def keys (s : List ℕ) := s.reverse.dedup

private def incidence (L : List (List ℕ)) (X : List ℕ) : MatrixBits :=
  fun i j => decide (X.getD j 0 ∈ L.getD i [])

private theorem tally_eq {L : List (List ℕ)} {X : List ℕ} (hx : X.Nodup)
    {i : ℕ} (hi : i < L.length) (hs : L[i].Nodup) (sub : L[i] ⊆ X)
    (W : Finset ℕ) {v : ℕ → ℕ} (hv : ∀ j < X.length, v j = if X.getD j 0 ∈ W then 1 else 0) :
    tally (incidence L X) v i X.length = (L[i].filter (· ∈ W)).length := by
  have e : (X.toFinset.filter (· ∈ L[i])) = L[i].toFinset := by
    ext x
    simp only [Finset.mem_filter, List.mem_toFinset]
    exact ⟨And.right, fun h => ⟨sub h, h⟩⟩
  calc
    _ = ∑ x ∈ X.toFinset, if x ∈ L[i] then (if x ∈ W then 1 else 0 : ℕ) else 0 := by
      refine Finset.sum_bij (fun j _ => X.getD j 0) ?_ ?_ ?_ ?_
      · intro j hj
        rw [List.getD_eq_getElem _ _ (Finset.mem_range.mp hj), List.mem_toFinset]
        exact List.getElem_mem _
      · intro j hj k hk
        rw [List.getD_eq_getElem _ _ (Finset.mem_range.mp hj),
          List.getD_eq_getElem _ _ (Finset.mem_range.mp hk)]
        exact hx.getElem_inj_iff.mp
      · intro x hx'
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx')
        exact ⟨j, Finset.mem_range.mpr hj, List.getD_eq_getElem _ _ hj⟩
      · intro j hj
        simp only [incidence, List.getD_eq_getElem _ _ hi, decide_eq_true_eq,
          hv j (Finset.mem_range.mp hj)]
    _ = _ := by
      rw [← Finset.sum_filter, e, ← Finset.card_filter, List.filter_toFinset,
        List.toFinset_card_of_nodup (hs.filter _)]

private theorem incidence_iff {u : ℕ} {L : List (List ℕ)} (hw : ExactHittingSet.WellFormed (u, L)) :
    Select L.length (keys L.flatten).length (incidence L (keys L.flatten)) ↔
      ExactHittingSetFeasible (u, L) := by
  let X := keys L.flatten
  have hx : X.Nodup := List.nodup_dedup _
  have sub (s : List ℕ) (hs : s ∈ L) : s ⊆ X := fun x h => by
    simpa [X, keys] using (show x ∈ L.flatten from List.mem_flatten.mpr ⟨s, hs, h⟩)
  constructor
  · rintro ⟨v, hv, ht⟩
    let W := ((Finset.range X.length).filter fun j => v j = 1).image fun j => X.getD j 0
    have he (j : ℕ) (hj : j < X.length) : v j = if X.getD j 0 ∈ W then 1 else 0 := by
      have hvj := hv j hj
      split
      next hm =>
        obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hm
        obtain ⟨hk, hvk⟩ := Finset.mem_filter.mp hk
        rw [List.getD_eq_getElem _ _ (Finset.mem_range.mp hk), List.getD_eq_getElem _ _ hj] at he
        rwa [← hx.getElem_inj_iff.mp he]
      next hm =>
        have : v j ≠ 1 := fun h => hm (Finset.mem_image.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, h⟩, rfl⟩)
        omega
    refine ⟨W, ?_, ?_⟩
    · intro x hx'
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx'
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      rw [List.getD_eq_getElem _ _ hlt]
      have hxj : X[j] ∈ L.flatten :=
        List.mem_reverse.mp (List.mem_dedup.mp (List.getElem_mem hlt))
      obtain ⟨s, hs, hj'⟩ := List.mem_flatten.mp hxj
      exact (hw s hs).2 _ hj'
    · intro s hs
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (show s ∈ L from hs)
      rw [← tally_eq hx hi (hw _ hs).1 (sub _ hs) W he]
      exact ht i hi
  · rintro ⟨W, -, hs⟩
    refine ⟨fun j => if X.getD j 0 ∈ W then 1 else 0, fun j _ => ?_, ?_⟩
    · dsimp only
      split <;> decide
    intro i hi
    have hmem := List.getElem_mem (show i < L.length from hi)
    rw [tally_eq hx hi (hw _ hmem).1 (sub _ hmem) W (fun _ _ => rfl)]
    exact hs _ hmem

private def valid (I : ExactHittingSetInstance) : Bool :=
  I.2.all fun s => decide ((keys s).length = s.length) && s.all fun x => decide (x < I.1)

private theorem valid_iff (I : ExactHittingSetInstance) :
    valid I = true ↔ ExactHittingSet.WellFormed I := by
  have e (s : List ℕ) : (keys s).length = s.length ↔ s.Nodup := by
    simpa [keys] using (List.nodup_iff_length_dedup_eq (l := s.reverse)).symm
  simp [valid, ExactHittingSet.WellFormed, e]

private def emit (I : ExactHittingSetInstance) : CreekInstance :=
  if valid I then
    if I.2.length = 0 then board 1 1 (fun _ _ => true)
    else board I.2.length (keys I.2.flatten).length (incidence I.2 (keys I.2.flatten))
  else []

private theorem emit_iff (I : ExactHittingSetInstance) :
    WellFormed (emit I) ∧ CreekFeasible (emit I) ↔
      ExactHittingSet.WellFormed I ∧ ExactHittingSetFeasible I := by
  obtain ⟨u, L⟩ := I
  by_cases hw : ExactHittingSet.WellFormed (u, L)
  · simp only [emit, (valid_iff _).mpr hw, ↓reduceIte, hw, true_and]
    by_cases hm : L.length = 0
    · have hyes : Select 1 1 (fun _ _ => true) :=
        ⟨fun _ => 1, fun _ _ => le_rfl, fun _ _ => by simp [tally]⟩
      have hef : ExactHittingSetFeasible (u, L) := by
        rw [List.length_eq_zero_iff.mp hm]
        exact ⟨∅, by simp, by simp⟩
      simp only [hm, ↓reduceIte, hef, iff_true]
      exact ⟨wellFormed (by decide) (by decide), (board_iff (by decide) (by decide)).mpr hyes⟩
    simp only [hm, ↓reduceIte, ← incidence_iff hw]
    by_cases hn : (keys L.flatten).length = 0
    · constructor
      · intro he
        have := he.1.2.1
        rw [width, hn] at this
        omega
      · rintro ⟨v, -, hv⟩
        have := hv 0 (by omega)
        simp [tally, hn] at this
    · rw [board_iff (by omega) (by omega), and_iff_right (wellFormed (by omega) (by omega))]
  · have bad := mt (valid_iff (u, L)).mp hw
    simp [emit, bad, hw, WellFormed]

/-! ## Polynomial time on the actual encodings -/

open PolyRaw FrameLoop

variable {α : Type} [BitstringEncoding α]

private theorem rawKeys : PolyRaw keys := by
  have h : PolyRaw (fun p : List ℕ × ℕ => p.2 :: p.1) := cons snd fst
  have bound (l c : List ℕ) :
      (bitEncode (l.foldl (fun s x => x :: s) c)).length =
        (bitEncode c).length + (bitEncode l).length := by
    induction l generalizing c with
    | nil => simp [encode_nil]
    | cons a l ih =>
      simp only [List.foldl_cons, ih, encode_cons, List.length_append]
      omega
  have hf := PolyRaw.foldl h Polynomial.X fun c l => by
    rw [Polynomial.eval_X, encode_pair, List.length_append, length_delimit, bound]
    omega
  apply dedup_comp (l := List.reverse)
  exact (comp (pair (const []) PolyRaw.id) hf).congr fun l => by simp

private theorem rawValid : PolyRaw valid := by
  have hn : PolyRaw (fun p : ExactHittingSetInstance × List ℕ =>
      decide ((keys p.2).length = p.2.length)) :=
    BinaryNatGcd.eq2 (length_comp (comp snd rawKeys)) (length_comp snd)
  have hb := all_comp (l := fun p : ExactHittingSetInstance × List ℕ => p.2)
    (p := fun p x => decide (x < p.1.1)) snd (by fun_prop)
  exact all_comp (p := fun I s => decide ((keys s).length = s.length) &&
    s.all fun x => decide (x < I.1)) snd (and_comp hn hb)

private theorem rawMark {u : α → Bool} {a b : α → ℕ}
    (hu : PolyRaw u) (ha : PolyRaw a) (hb : PolyRaw b) : PolyRaw fun x => mark (u x) (a x) (b x) :=
  ite_comp (decide_eq hb (const 3)) (const 2)
    (PolyRaw.ite (and_comp hu (decide_eq hb (const 4)))
      (ite_comp (decide_eq ha (const 4)) (const 2)
        (ite_comp (decide_eq ha (const 5)) (const 1) (const 0)))
      (ite_comp (decide_eq ha (const 3)) (const 2)
        (PolyRaw.ite (and_comp (and_comp hu (decide_eq ha (const 2)))
          (or_comp (decide_eq hb (const 2)) (decide_eq hb (const 5)))) (const 1) (const 0))))

private theorem rawClue {L : α → List (List ℕ)} {X : α → List ℕ} {a b : α → ℕ}
    (hl : PolyRaw L) (hx : PolyRaw X) (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw fun x => clue (L x).length (X x).length (incidence (L x) (X x)) (a x) (b x) := by
  have hr := BinaryNatGcd.mod2 ha (const 6)
  have hc := BinaryNatGcd.mod2 hb (const 6)
  have hhit := decide_mem (getD_comp hx (natDiv hb (const 6)) 0)
    (getD_comp hl (natDiv ha (const 6)) [])
  have hmid := and_comp (decide_lt (const 0) ha) (decide_lt ha (natMul (const 6) (length_comp hl)))
  have hend := or_comp (decide_eq hb (const 0)) (decide_eq hb (natMul (const 6) (length_comp hx)))
  exact ite_comp (decide_eq hr (const 0))
    (PolyRaw.ite (and_comp hmid (decide_eq hc (const 3))) (const 2) (const 0))
    (ite_comp (decide_eq hc (const 0))
      (ite_comp (decide_eq hr (const 3)) (PolyRaw.ite hend (const 1) (const 2)) (const 0))
      (rawMark hhit hr hc))

private theorem rawSpan : PolyRaw fun l : List α => List.range (6*l.length + 1) := by
  apply PolyRaw.range (comp (natMul (const 6) PolyRaw.length) succ)
    (Polynomial.C 6 * Polynomial.X + 1)
  intro l
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  have := length_le_encode_list l
  omega

private theorem rawBoard : PolyRaw fun p : List (List ℕ) × List ℕ =>
    board p.1.length p.2.length (incidence p.1 p.2) := by
  let f := fun (p : List (List ℕ) × List ℕ) => clue p.1.length p.2.length (incidence p.1 p.2)
  refine listMap (f := fun p a => (List.range (6*p.2.length + 1)).map (f p a))
    (comp fst rawSpan) ?_
  refine listMap (f := fun p b => f p.1 p.2 b) (comp (comp fst snd) rawSpan) ?_
  have hp := fst (α := (List (List ℕ) × List ℕ) × ℕ) (β := ℕ)
  have hu := comp hp fst
  have hcell := rawClue (comp hu fst) (comp hu snd) (comp hp snd) (snd (β := ℕ))
  exact hcell

private theorem rawEmit : PolyRaw emit :=
  PolyRaw.ite rawValid
    (ite_comp (decide_eq (length_comp snd) (const 0)) (const (board 1 1 fun _ _ => true))
      (comp (pair snd (comp (comp snd flatten) rawKeys)) rawBoard)) nil

/-- **SAT reduces to CREEK.** The reduction is polynomial-time and preserves the decision on every
bit string.

For the underlying NP-hardness result: Uejima and Oe (2020), Theorem 1. -/
public theorem satDec_polyManyOneRed_creek :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec creekDec := by
  refine ExactHittingSet.satDec_polyManyOneRed_exactHittingSet.trans
    ⟨fun x => bitEncode ((bitDecode (α := ExactHittingSetInstance) x).elim [] emit),
      (decodeElim (polyCanonical_prod polyCanonical_nat (polyCanonical_list
        (polyCanonical_list polyCanonical_nat))) (polyDecodable_prod polyDecodable_nat
        (polyDecodable_list (polyDecodable_list polyDecodable_nat))) rawEmit []).comp
        MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := ExactHittingSetInstance) x with
  | none => simp [exactHittingSetDec, creekDec, hx, bitDecode_bitEncode, WellFormed]
  | some I =>
    simp only [exactHittingSetDec, creekDec, hx, Option.elim_some, bitDecode_bitEncode]
    exact decide_eq_decide.mpr (emit_iff I).symm

end MetaMathlibExt.Complexity.NPComplete.Creek
