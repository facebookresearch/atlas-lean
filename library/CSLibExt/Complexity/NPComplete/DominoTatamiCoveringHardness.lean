/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DominoTatamiCoveringDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to domino tatami covering

The proof of `satDec_polyManyOneRed_dominoTatamiCovering` uses three tracks per vertex in each
of two directions. The ends select one of the three colors. At a crossing, one of two small
regions either passes both signals independently or forbids both tracks being selected. The
latter rules out unequal colors at two copies of one vertex and equal colors at endpoints of
an edge.

Each tile occupies part of a ten-by-ten square. A signal is a domino crossing the boundary
between two squares. `sweep_correct` proves the finite check of the port patterns, and
`assembly` shows that these patterns describe the covering problem exactly, including the
condition on every two-by-two block. The construction and proof are derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominoTatamiCovering

open Cslib.Complexity Karp PolynomialEncoding
open MetaMathlibExt.BitstringEncoding

private abbrev Cells := List (ℕ × ℕ)
private abbrev Lines := ℕ → ℕ → Bool

-- H x y and V x y are the edges entering (x,y) from the left and below, respectively.
private def full (s : Cells) (x y : ℕ) : Bool :=
  decide ((x, y) ∈ s ∧ (x + 1, y) ∈ s ∧ (x, y + 1) ∈ s ∧ (x + 1, y + 1) ∈ s)

private def rule (s : Cells) (x y : ℕ) (l r b t u v : Bool) : Bool :=
  decide (l.toNat + r.toNat + b.toNat + t.toNat = if (x, y) ∈ s then 1 else 0) &&
    (!full s x y || r || t || u || v)

private def fits (s : Cells) (H V : Lines) (x y : ℕ) : Prop :=
  rule s x y (H x y) (H (x + 1) y) (V x y) (V x (y + 1))
    (H (x + 1) (y + 1)) (V (x + 1) (y + 1))

private def pin (a : Bool) (i j : ℕ) := a && decide (i = j)

private structure Tile where
  cells : Cells
  col : ℕ
  row : ℕ

private def realizes (s : Tile) (l r b t : Bool) (H V : Lines) : Prop :=
  (∀ i < 10, H 0 i = pin l s.row i ∧ H 10 i = pin r s.row i ∧
    V i 0 = pin b s.col i ∧ V i 10 = pin t s.col i) ∧
  ∀ x < 10, ∀ y < 10, fits s.cells H V x y

private def cross : Tile :=
  ⟨[(4, 4), (5, 4), (3, 4), (4, 3), (6, 4), (5, 5), (5, 3), (2, 4), (4, 2), (7, 4), (6, 5), (6, 3),
    (5, 2), (1, 4), (4, 1), (8, 4), (7, 5), (7, 3), (6, 6), (6, 2), (0, 4), (4, 0), (9, 4), (8, 3),
    (7, 6), (7, 2), (6, 7), (8, 2), (8, 6), (5, 7), (8, 7), (4, 7), (4, 8), (4, 9)], 4, 4⟩

private def exclude : Tile :=
  ⟨[(4, 4), (5, 4), (3, 4), (4, 5), (4, 3), (6, 4), (5, 3), (2, 4), (3, 5), (3, 3), (4, 2), (7, 4),
    (1, 4), (2, 5), (2, 3), (3, 6), (3, 2), (4, 1), (8, 4), (0, 4), (2, 6), (2, 2), (3, 7), (4, 0),
    (9, 4), (4, 7), (4, 8), (4, 9)], 4, 4⟩

-- Sweep from the upper right. Each step fixes only the two edges at the new index;
-- all other edges of the block based there are already known.
private def setBit (n i : ℕ) (a : Bool) := if n.testBit i = a then n else n ^^^ 2 ^ i

private def put (n k : ℕ) (a b : Bool) := setBit (setBit n (2 * k) a) (2 * k + 1) b

private def hor (s : Tile) (r : Bool) (n x y : ℕ) :=
  if x = 10 then pin r s.row y else n.testBit (2 * (x + 10 * y))

private def ver (s : Tile) (t : Bool) (n x y : ℕ) :=
  if y = 10 then pin t s.col x else n.testBit (2 * (x + 10 * y) + 1)

private def step (s : Tile) (l r b t : Bool) (n x y : ℕ) (a c : Bool) :=
  (if x = 0 then decide (a = pin l s.row y) else !a || decide ((x - 1, y) ∈ s.cells)) &&
  (if y = 0 then decide (c = pin b s.col x) else !c || decide ((x, y - 1) ∈ s.cells)) &&
  rule s.cells x y a (hor s r n (x + 1) y) c (ver s t n x (y + 1))
    (hor s r n (x + 1) (y + 1)) (ver s t n (x + 1) (y + 1))

private def sweep (s : Tile) (l r b t : Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, n =>
    let next := fun a c => step s l r b t n (k % 10) (k / 10) a c &&
      sweep s l r b t k (put n k a c)
    next false false || next true false || next false true

private theorem get_set (n i j : ℕ) (a : Bool) :
    (setBit n i a).testBit j = if i = j then a else n.testBit j := by
  unfold setBit
  by_cases h : i = j
  · subst j
    cases e : n.testBit i <;> cases a <;> simp [e, Nat.testBit_xor]
  · split <;> simp [Nat.testBit_xor, h]

private def agrees (s : Tile) (r t : Bool) (k n : ℕ) (H V : Lines) : Prop :=
  (∀ i < 10, H 10 i = pin r s.row i ∧ V i 10 = pin t s.col i) ∧
  ∀ x < 10, ∀ y < 10, k ≤ x + 10 * y →
    H x y = n.testBit (2 * (x + 10 * y)) ∧ V x y = n.testBit (2 * (x + 10 * y) + 1)

private theorem put_iff {s : Tile} {r t a c : Bool} {k n : ℕ} {H V : Lines} (hk : k < 100) :
    agrees s r t k (put n k a c) H V ↔ agrees s r t (k + 1) n H V ∧
      H (k % 10) (k / 10) = a ∧ V (k % 10) (k / 10) = c := by
  have eq (x y : ℕ) (h : k + 1 ≤ x + 10 * y) :
      ((put n k a c).testBit (2 * (x + 10 * y)) = n.testBit (2 * (x + 10 * y))) ∧
      ((put n k a c).testBit (2 * (x + 10 * y) + 1) = n.testBit (2 * (x + 10 * y) + 1)) := by
    simp only [put, get_set]
    split_ifs <;> first | exact ⟨rfl, rfl⟩ | omega
  have he : k % 10 + 10 * (k / 10) = k := by omega
  have atK : (put n k a c).testBit (2 * k) = a ∧ (put n k a c).testBit (2 * k + 1) = c := by
    simp [put, get_set]
  constructor
  · rintro ⟨ht, h⟩
    refine ⟨⟨ht, fun x hx y hy hxy => ?_⟩, ?_⟩
    · simpa only [(eq x y hxy).1, (eq x y hxy).2] using h x hx y hy (by omega)
    · simpa only [he, atK.1, atK.2] using h (k % 10) (by omega) (k / 10) (by omega) (by omega)
  · rintro ⟨⟨ht, h⟩, ha, hc⟩
    refine ⟨ht, fun x hx y hy hxy => ?_⟩
    rcases hxy.eq_or_lt with e | e
    · rw [← e, atK.1, atK.2]
      rwa [show x = k % 10 by omega, show y = k / 10 by omega, and_iff_right ha]
    · rw [(eq x y e).1, (eq x y e).2]
      exact h x hx y hy e

private def localRule (s : Tile) (l b : Bool) (H V : Lines) (x y : ℕ) : Prop :=
  (if x = 0 then H x y = pin l s.row y else H x y = false ∨ (x - 1, y) ∈ s.cells) ∧
  (if y = 0 then V x y = pin b s.col x else V x y = false ∨ (x, y - 1) ∈ s.cells) ∧
  fits s.cells H V x y

private def bounded (s : Tile) : Prop := ∀ p ∈ s.cells, p.1 < 10 ∧ p.2 < 10

private theorem step_iff {s : Tile} (hs : bounded s) {l r b t : Bool} {x y n : ℕ}
    {H V : Lines} (hx : x < 10) (hy : y < 10) (h : agrees s r t (x + 10 * y + 1) n H V) :
    step s l r b t n x y (H x y) (V x y) = true ↔ localRule s l b H V x y := by
  have hr : hor s r n (x + 1) y = H (x + 1) y := by
    unfold hor
    split
    · rename_i e; rw [e, (h.1 y hy).1]
    · exact (h.2 _ (by omega) y hy (by omega)).1.symm
  have ht : ver s t n x (y + 1) = V x (y + 1) := by
    unfold ver
    split
    · rename_i e; rw [e, (h.1 x hx).2]
    · exact (h.2 x hx _ (by omega) (by omega)).2.symm
  have diag : full s.cells x y = false ∨
      hor s r n (x + 1) (y + 1) = H (x + 1) (y + 1) ∧
      ver s t n (x + 1) (y + 1) = V (x + 1) (y + 1) := by
    cases e : full s.cells x y
    · exact .inl rfl
    simp only [full, decide_eq_true_eq] at e
    obtain ⟨hu, hv⟩ := hs _ e.2.2.2
    change x + 1 < 10 at hu
    change y + 1 < 10 at hv
    have he := h.2 _ hu _ hv (by omega)
    right
    simp [hor, ver, hu.ne, hv.ne, he.1, he.2]
  simp only [step, localRule, fits, hr, ht, Bool.and_eq_true, and_assoc]
  refine and_congr (by split <;> simp) (and_congr (by split <;> simp) ?_)
  rcases diag with he | ⟨e, f⟩
  · simp [rule, he]
  · rw [e, f]

private theorem sweep_iff (s : Tile) (hs : bounded s) (l r b t : Bool) (k n : ℕ) (hk : k ≤ 100) :
    sweep s l r b t k n = true ↔ ∃ H V, agrees s r t k n H V ∧
      ∀ x < 10, ∀ y < 10, x + 10 * y < k → localRule s l b H V x y := by
  induction k generalizing n with
  | zero =>
    refine iff_of_true rfl ⟨hor s r n, ver s t n, ⟨?_, ?_⟩, by intros; omega⟩
    · simp [hor, ver]
    · intro x hx y hy _; simp [hor, ver, hx.ne, hy.ne]
  | succ k ih =>
    have hx : k % 10 < 10 := by omega
    have hy : k / 10 < 10 := by omega
    have he : k % 10 + 10 * (k / 10) = k := by omega
    have aux (a c : Bool) :
        (step s l r b t n (k % 10) (k / 10) a c && sweep s l r b t k (put n k a c)) = true ↔
        ∃ H V, (agrees s r t (k + 1) n H V ∧
          ∀ x < 10, ∀ y < 10, x + 10 * y < k + 1 → localRule s l b H V x y) ∧
          H (k % 10) (k / 10) = a ∧ V (k % 10) (k / 10) = c := by
      rw [Bool.and_eq_true, ih _ (by omega)]
      simp only [put_iff (show k < 100 by omega)]
      constructor
      · rintro ⟨hstep, H, V, ⟨h, rfl, rfl⟩, hprev⟩
        refine ⟨H, V, ⟨h, fun x u y v w => ?_⟩, rfl, rfl⟩
        by_cases e : x + 10 * y < k
        · exact hprev _ u _ v e
        rw [show x = k % 10 by omega, show y = k / 10 by omega]
        exact (step_iff hs hx hy (by rwa [he] : agrees s r t _ n H V)).mp hstep
      · rintro ⟨H, V, ⟨h, hp⟩, rfl, rfl⟩
        refine ⟨?_, H, V, ⟨h, rfl, rfl⟩, fun x u y v w => hp _ u _ v (by omega)⟩
        exact (step_iff hs hx hy (by rwa [he] : agrees s r t _ n H V)).mpr
          (hp _ hx _ hy (by omega))
    rw [sweep]
    simp only [Bool.or_eq_true, aux]
    constructor
    · rintro ((⟨H, V, h, _⟩ | ⟨H, V, h, _⟩) | ⟨H, V, h, _⟩) <;> exact ⟨H, V, h⟩
    · rintro ⟨H, V, h⟩
      cases a : H (k % 10) (k / 10) <;> cases c : V (k % 10) (k / 10)
      · exact .inl (.inl ⟨H, V, h, a, c⟩)
      · exact .inr ⟨H, V, h, a, c⟩
      · exact .inl (.inr ⟨H, V, h, a, c⟩)
      · have bad := (h.2 _ hx _ hy (by omega)).2.2
        simp only [fits, rule, Bool.and_eq_true, decide_eq_true_eq, a, c, Bool.toNat_true] at bad
        split at bad <;> omega

private theorem counts {s : Cells} {H V : Lines} {x y : ℕ} (h : fits s H V x y) :
    (H x y).toNat + (H (x + 1) y).toNat + (V x y).toNat + (V x (y + 1)).toNat =
      if (x, y) ∈ s then 1 else 0 := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

private theorem sweep_correct (s : Tile) (hs : bounded s) (l r b t : Bool) :
    sweep s l r b t 100 0 = true ↔ ∃ H V, realizes s l r b t H V := by
  rw [sweep_iff s hs l r b t 100 0 le_rfl]
  constructor
  · rintro ⟨H, V, ⟨hr, _⟩, h⟩
    refine ⟨H, V, fun i hi => ?_, fun x hx y hy => (h x hx y hy (by omega)).2.2⟩
    exact ⟨by simpa using (h 0 (by decide) i hi (by omega)).1, (hr i hi).1,
      by simpa using (h i hi 0 (by decide) (by omega)).2.1, (hr i hi).2⟩
  · rintro ⟨H, V, he, h⟩
    refine ⟨H, V, ⟨fun i hi => ⟨(he i hi).2.1, (he i hi).2.2.2⟩, by intros; omega⟩,
      fun x hx y hy _ => ⟨?_, ?_, h x hx y hy⟩⟩
    · cases x with
      | zero => exact (he y hy).1
      | succ x =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
        by_cases e : (x, y) ∈ s.cells
        · exact .inr e
        have eq := counts (h x (by omega) y hy)
        rw [ite_eq_right e] at eq
        left; cases a : H (x + 1) y <;> simp [a] at eq ⊢
    · cases y with
      | zero => exact (he x hx).2.2.1
      | succ y =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
        by_cases e : (x, y) ∈ s.cells
        · exact .inr e
        have eq := counts (h x hx y (by omega))
        rw [ite_eq_right e] at eq
        left; cases a : V x (y + 1) <;> simp [a] at eq ⊢

-- Lane numbers 0,1,2 stand for colors. Indices 3 and 4 are the two ends of a track,
-- and 5 is outside the square. Only one cell on each side can participate in a seam.
private abbrev Lane := Fin 6

private def axis (i : Lane) := if i = 3 then 7 else if i = 4 then 2 else 4

private def cap (side k : Lane) : Cells :=
  let x := axis side
  [(x, 4)] ++ (if side = 3 then [(8, 4), (9, 4)] else [(1, 4), (0, 4)]) ++
    (if k = 0 then [] else [(x, 3), (x, 2), (x, 1), (x, 0)]) ++
    (if k = 2 then [] else [(x, 5), (x, 6), (x, 7), (x, 8), (x, 9)])

private def shape (i j : Lane) (bad : Bool) : Tile :=
  ⟨if i < 3 then
     if j < 3 then (if bad then exclude else cross).cells
     else if j < 5 then (cap j i).map Prod.swap else []
   else if i < 5 ∧ j < 3 then cap i j else [], axis i, axis j⟩

-- The state along an end counts selections in the current triple. Reset after the third.
private def select (k : Lane) (a u v : Bool) : Prop :=
  (k = 0 → u = false) ∧ (k = 2 → v = false) ∧
    u.toNat + a.toNat = if k = 2 then 1 else v.toNat

private def sideLaw (i k : Lane) (l r b t : Bool) : Prop :=
  if i = 3 then l = false ∧ select k r b t else r = false ∧ select k l b t

private def allowed (i j : Lane) (bad l r b t : Bool) : Prop :=
  if i < 3 then
    if j < 3 then l = r ∧ b = t ∧ (bad = true → l = true → b = false)
    else if j < 5 then sideLaw j i b t l r else l = false ∧ r = false ∧ b = false ∧ t = false
  else if i < 5 ∧ j < 3 then sideLaw i j l r b t
  else l = false ∧ r = false ∧ b = false ∧ t = false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Check all sixteen choices of boundary edges for each tile by kernel reduction.
set_option synthInstance.maxSize 1024 in
private theorem tables : ∀ (i j : Lane) (bad l r b t : Bool),
    sweep (shape i j bad) l r b t 100 0 = true ↔ allowed i j bad l r b t := by
  simp only [allowed, sideLaw, select, ite_prop_iff_or]
  decide +kernel

private def neighbors (p q : ℕ × ℕ) : Bool :=
  decide (((p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) ∧ p.2 = q.2) ∨
    ((p.2 + 1 = q.2 ∨ q.2 + 1 = p.2) ∧ p.1 = q.1))

private def grows : Cells → Cells → Bool
  | _, [] => true
  | seen, p :: ps => ((decide (p ∈ seen) || seen.any (neighbors p)) && grows (p :: seen) ps)

private def geometry (s : Tile) : Prop :=
  bounded s ∧ s.cells.Nodup ∧ s.col < 9 ∧ s.row < 9 ∧
  (∀ p ∈ s.cells, ((p.1 = 0 ∨ p.1 = 9) → p.2 = s.row) ∧
    ((p.2 = 0 ∨ p.2 = 9) → p.1 = s.col)) ∧
  grows [(s.col, s.row)] s.cells = true

private theorem geom : ∀ (i j : Lane) (bad : Bool), geometry (shape i j bad) := by
  unfold geometry bounded
  decide +kernel

/-! ### Edge indicators and the list definition of a covering -/

private abbrev Pieces := List ((ℕ × ℕ) × Bool)

private def west (d : Pieces) (x y : ℕ) :=
  if x = 0 then 0 else d.count ((x - 1, y), true)

private def south (d : Pieces) (x y : ℕ) :=
  if y = 0 then 0 else d.count ((x, y - 1), false)

private theorem multiplicity (d : Pieces) (x y : ℕ) :
    (d.flatMap dominoCells).count (x, y) =
      west d x y + d.count ((x, y), true) + south d x y + d.count ((x, y), false) := by
  induction d with
  | nil => simp [west, south]
  | cons p d ih =>
    obtain ⟨⟨i, j⟩, b⟩ := p
    rw [List.flatMap_cons, List.count_append, ih]
    have ex : x = i + 1 ↔ x ≠ 0 ∧ x - 1 = i := by omega
    have ey : y = j + 1 ↔ y ≠ 0 ∧ y - 1 = j := by omega
    cases b <;> simp [dominoCells, west, south, List.count_cons, beq_iff_eq,
      Prod.ext_iff, eq_comm (a := i), eq_comm (a := j), eq_comm (a := i + 1), eq_comm (a := j + 1),
      ex, ey] <;> split_ifs <;> omega

private def edges (d : Pieces) (H V : Lines) : Prop :=
  (∀ i, H 0 i = false ∧ V i 0 = false) ∧
  ∀ x y, (H (x + 1) y = true ↔ ((x, y), true) ∈ d) ∧
    (V x (y + 1) = true ↔ ((x, y), false) ∈ d)

private theorem read_count {d : Pieces} {H V : Lines} (hd : d.Nodup) (he : edges d H V)
    (x y : ℕ) : (d.flatMap dominoCells).count (x, y) =
      (H x y).toNat + (H (x + 1) y).toNat + (V x y).toNat + (V x (y + 1)).toNat := by
  have ho (a b : ℕ) : d.count ((a, b), true) = (H (a + 1) b).toNat := by
    simp only [hd.count, ← (he.2 a b).1]; cases H (a + 1) b <;> rfl
  have ve (a b : ℕ) : d.count ((a, b), false) = (V a (b + 1)).toNat := by
    simp only [hd.count, ← (he.2 a b).2]; cases V a (b + 1) <;> rfl
  rw [multiplicity, ho, ve]
  congr 2
  · congr 1
    cases x <;> simp [west, (he.1 y).1, ho]
  · cases y <;> simp [south, (he.1 x).2, ve]

private theorem block_iff {d : Pieces} {H V : Lines} (he : edges d H V) (x y : ℕ) :
    (∃ a ∈ d, ∀ c ∈ dominoCells a, c ∈ blockCells (x, y)) ↔
      H (x + 1) y = true ∨ V x (y + 1) = true ∨ H (x + 1) (y + 1) = true ∨
      V (x + 1) (y + 1) = true := by
  rw [(he.2 x y).1, (he.2 x y).2, (he.2 x (y + 1)).1, (he.2 (x + 1) y).2]
  constructor
  · rintro ⟨⟨⟨i, j⟩, b⟩, h, e⟩
    have h0 := e (i, j) (by cases b <;> simp [dominoCells])
    cases b
    · have h1 := e (i, j + 1) (by simp [dominoCells])
      simp [blockCells, Prod.ext_iff] at h0 h1
      grind
    · have h1 := e (i + 1, j) (by simp [dominoCells])
      simp [blockCells, Prod.ext_iff] at h0 h1
      grind
  · rintro (h | h | h | h) <;> exact ⟨_, h, by simp [dominoCells, blockCells]⟩

private theorem covering_iff {s : Cells} (hs : s.Nodup) :
    DominoTatamiCoveringFeasible s ↔ ∃ H V : Lines,
      (∀ i, H 0 i = false ∧ V i 0 = false) ∧ ∀ x y, fits s H V x y := by
  have aux (H V : Lines) (d : Pieces) (hd : d.Nodup) (he : edges d H V) :
      ((d.flatMap dominoCells).Perm s ∧ ∀ p, (∀ c ∈ blockCells p, c ∈ s) →
        ∃ a ∈ d, ∀ c ∈ dominoCells a, c ∈ blockCells p) ↔ ∀ x y, fits s H V x y := by
    have hfull (x y : ℕ) : (∀ c ∈ blockCells (x, y), c ∈ s) ↔ full s x y = true := by
      simp only [blockCells, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, full, decide_eq_true_eq]
    simp only [fits, rule, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, or_assoc, forall_and]
    apply and_congr
    · simp only [List.perm_iff_count, Prod.forall, read_count hd he, hs.count]
    · rw [Prod.forall]
      simp only [hfull, block_iff he]
      simp only [imp_iff_not_or, Bool.not_eq_true]
  constructor
  · rintro ⟨d, hp, ht⟩
    have hd : d.Nodup := by
      apply List.nodup_iff_count_le_one.mpr
      rintro ⟨⟨x, y⟩, b⟩
      have h := List.nodup_iff_count_le_one.mp (hp.nodup_iff.mpr hs) (x, y)
      rw [multiplicity] at h
      cases b <;> omega
    let H : Lines := fun x y => decide (x ≠ 0 ∧ ((x - 1, y), true) ∈ d)
    let V : Lines := fun x y => decide (y ≠ 0 ∧ ((x, y - 1), false) ∈ d)
    have he : edges d H V := by simp [edges, H, V]
    exact ⟨H, V, he.1, (aux H V d hd he).mp ⟨hp, ht⟩⟩
  · rintro ⟨H, V, h0, hr⟩
    let d := (s.map (fun p => (p, true)) ++ s.map (fun p => (p, false))).filter fun a =>
      if a.2 then H (a.1.1 + 1) a.1.2 else V a.1.1 (a.1.2 + 1)
    have hd : d.Nodup := by
      apply List.Nodup.filter
      rw [List.nodup_append]
      refine ⟨hs.map (by intros a b h; exact congrArg Prod.fst h),
        hs.map (by intros a b h; exact congrArg Prod.fst h), ?_⟩
      simp
    have he : edges d H V := by
      refine ⟨h0, fun x y => ?_⟩
      by_cases hm : (x, y) ∈ s
      · simp [d, hm]
      have eq := counts (hr x y)
      rw [ite_eq_right hm] at eq
      cases a : H (x + 1) y <;> cases b : V x (y + 1) <;> simp [a, b, d, hm] at eq ⊢
    exact ⟨d, (aux H V d hd he).mpr hr⟩

/-! ### Joining the tiles -/

private def lane (n i : ℕ) : Lane :=
  if i = 0 then 3 else if i ≤ 3 * n then ⟨(i - 1) % 3, by omega⟩
  else if i = 3 * n + 1 then 4 else 5

private def conflict (es : Cells) (i j : ℕ) : Bool :=
  let u := (i - 1) / 3
  let v := (j - 1) / 3
  let same := decide ((i - 1) % 3 = (j - 1) % 3)
  if u = v then !same else same && decide ((u, v) ∈ es)

private def tile (n : ℕ) (es : Cells) (i j : ℕ) : Tile :=
  shape (lane n i) (lane n j) (conflict es i j)

private def pos (i x : ℕ) := 10 * i + x

private def place (i j : ℕ) (p : ℕ × ℕ) := (pos i p.1, pos j p.2)

private def board (n : ℕ) (es : Cells) :=
  (List.range (3 * n + 2)).flatMap fun i => (List.range (3 * n + 2)).flatMap fun j =>
    (tile n es i j).cells.map (place i j)

variable {n : ℕ} {es : Cells}

private theorem info (n : ℕ) (es : Cells) (i j : ℕ) : geometry (tile n es i j) :=
  geom _ _ _

private theorem place_unique {i j a b : ℕ} {p q : ℕ × ℕ} (hp : p ∈ (tile n es i j).cells)
    (hq : q ∈ (tile n es a b).cells) (he : place i j p = place a b q) :
    i = a ∧ j = b ∧ p = q := by
  have hu := (info n es i j).1 _ hp
  have hv := (info n es a b).1 _ hq
  simp only [place, pos, Prod.mk.injEq] at he
  rw [Prod.ext_iff (x := p) (y := q)]
  omega

private theorem unique_board (n : ℕ) (es : Cells) : (board n es).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => List.nodup_flatMap.mpr ⟨fun j _ =>
    (info n es i j).2.1.map_on ?_, List.nodup_range.pairwise_of_forall_ne ?_⟩,
      List.nodup_range.pairwise_of_forall_ne ?_⟩
  · exact fun _ hp _ hq e => (place_unique hp hq e).2.2
  · intro j _ k _ h x hx hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, hq, e⟩ := List.mem_map.mp hy
    exact h (place_unique hp hq e.symm).2.1
  · intro i _ a _ h x hx hy
    obtain ⟨j, _, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨b, _, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, hq, e⟩ := List.mem_map.mp hy
    exact h (place_unique hp hq e.symm).1

private theorem in_board (n : ℕ) (es : Cells) (i j : ℕ) {x y : ℕ} (hx : x < 10) (hy : y < 10) :
    (pos i x, pos j y) ∈ board n es ↔ (x, y) ∈ (tile n es i j).cells := by
  simp only [board, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨a, _, b, _, ⟨u, v⟩, hm, he⟩
    have hb := (info n es a b).1 _ hm
    change u < 10 ∧ v < 10 at hb
    simp only [place, pos, Prod.mk.injEq] at he
    rwa [show i = a by omega, show j = b by omega, show x = u by omega, show y = v by omega]
  · intro hm
    have bounds : ∀ a b : Lane, ∀ c : Bool, (shape a b c).cells ≠ [] → a < 5 ∧ b < 5 := by
      decide +kernel
    have h := bounds (lane n i) (lane n j) (conflict es i j) (List.ne_nil_of_mem hm)
    have aux (p : ℕ) (hp : lane n p < 5) : p < 3 * n + 2 := by
      unfold lane at hp
      split_ifs at hp <;> first | omega | contradiction
    exact ⟨i, aux _ h.1, j, aux _ h.2, (x, y), hm, rfl⟩

private theorem full_board (n : ℕ) (es : Cells) (i j : ℕ) {x y : ℕ} (hx : x < 10) (hy : y < 10) :
    full (board n es) (pos i x) (pos j y) = full (tile n es i j).cells x y := by
  apply Bool.eq_iff_iff.mpr
  simp only [full, decide_eq_true_eq, show pos i x + 1 = pos i (x + 1) by rfl,
    show pos j y + 1 = pos j (y + 1) by rfl, in_board n es i j hx hy]
  have g := info n es i j
  constructor
  · rintro ⟨h, hr, ht, hrt⟩
    have hu : x + 1 < 10 := by
      by_contra! e
      have hx' : x = 9 := by omega
      have he : y = (tile n es i j).row := (g.2.2.2.2.1 _ h).1 (.inr hx')
      have hlt := g.2.2.2.1
      have ha := (in_board n es i j hx (show y + 1 < 10 by omega)).mp ht
      have : y + 1 = (tile n es i j).row := (g.2.2.2.2.1 _ ha).1 (.inr hx')
      omega
    have hv : y + 1 < 10 := by
      by_contra! e
      have hy' : y = 9 := by omega
      have he : x = (tile n es i j).col := (g.2.2.2.2.1 _ h).2 (.inr hy')
      have ha := (in_board n es i j hu hy).mp hr
      have : x + 1 = (tile n es i j).col := (g.2.2.2.2.1 _ ha).2 (.inr hy')
      omega
    exact ⟨h, (in_board n es i j hu hy).mp hr, (in_board n es i j hx hv).mp ht,
      (in_board n es i j hu hv).mp hrt⟩
  · rintro ⟨h, hr, ht, hrt⟩
    obtain ⟨hu, hv⟩ := g.1 _ hrt
    exact ⟨h, (in_board n es i j hu hy).mpr hr, (in_board n es i j hx hv).mpr ht,
      (in_board n es i j hu hv).mpr hrt⟩

private def zoom (H : Lines) (i j x y : ℕ) := H (pos i x) (pos j y)

private theorem fit_zoom (n : ℕ) (es : Cells) (H V : Lines) (i j : ℕ) {x y : ℕ}
    (hx : x < 10) (hy : y < 10) : fits (board n es) H V (pos i x) (pos j y) ↔
      fits (tile n es i j).cells (zoom H i j) (zoom V i j) x y := by
  simp only [fits, rule, full_board n es i j hx hy, in_board n es i j hx hy]
  rfl

private def network (n : ℕ) (es : Cells) (A B : Lines) : Prop :=
  (∀ i, A 0 i = false ∧ B i 0 = false) ∧
  ∀ i j, allowed (lane n i) (lane n j) (conflict es i j) (A i j) (A (i + 1) j) (B i j) (B i (j + 1))

private def join (f : ℕ → ℕ → Lines) (x y : ℕ) := f (x / 10) (y / 10) (x % 10) (y % 10)

private theorem inner (f : ℕ → ℕ → Lines) (i j : ℕ) {x y : ℕ} (hx : x < 10) (hy : y < 10) :
    zoom (join f) i j x y = f i j x y := by
  simp only [zoom, pos, join, show (10 * i + x) / 10 = i by omega,
    show (10 * j + y) / 10 = j by omega,
    show (10 * i + x) % 10 = x by omega, show (10 * j + y) % 10 = y by omega]

private theorem right_seam (H : Lines) (i j y : ℕ) :
    zoom H i j 10 y = zoom H (i + 1) j 0 y := by
  simp only [zoom, pos, Nat.mul_add, Nat.mul_one, Nat.add_zero]

private theorem top_seam (V : Lines) (i j x : ℕ) :
    zoom V i j x 10 = zoom V i (j + 1) x 0 := by
  simp only [zoom, pos, Nat.mul_add, Nat.mul_one, Nat.add_zero]

private theorem assembly (n : ℕ) (es : Cells) :
    DominoTatamiCoveringFeasible (board n es) ↔ ∃ A B, network n es A B := by
  have cert (i j : ℕ) (l r b t : Bool) :
      allowed (lane n i) (lane n j) (conflict es i j) l r b t ↔
      ∃ H V, realizes (tile n es i j) l r b t H V :=
    (tables _ _ _ _ _ _ _).symm.trans (sweep_correct _ (info n es i j).1 _ _ _ _)
  rw [covering_iff (unique_board n es)]
  constructor
  · rintro ⟨H, V, h0, h⟩
    let A := fun i j => zoom H i j 0 (axis (lane n j))
    let B := fun i j => zoom V i j (axis (lane n i)) 0
    have loc (i j : ℕ) (x : ℕ) (hx : x < 10) (y : ℕ) (hy : y < 10) :=
      (fit_zoom n es H V i j hx hy).mp (h _ _)
    have left (i j y : ℕ) (hy : y < 10) : zoom H i j 0 y = pin (A i j) (axis (lane n j)) y := by
      by_cases he : axis (lane n j) = y
      · subst y; simp [pin, A]
      have hm : (0, y) ∉ (tile n es i j).cells := fun hm =>
        he ((info n es i j).2.2.2.2.1 _ hm |>.1 (.inl rfl)).symm
      have eq := counts (loc i j 0 (by decide) y hy)
      cases a : zoom H i j 0 y <;> simp [pin, he, a, hm] at eq ⊢
    have down (i j x : ℕ) (hx : x < 10) : zoom V i j x 0 = pin (B i j) (axis (lane n i)) x := by
      by_cases he : axis (lane n i) = x
      · subst x; simp [pin, B]
      have hm : (x, 0) ∉ (tile n es i j).cells := fun hm =>
        he ((info n es i j).2.2.2.2.1 _ hm |>.2 (.inl rfl)).symm
      have eq := counts (loc i j x hx 0 (by decide))
      cases a : zoom V i j x 0 <;> simp [pin, he, a, hm] at eq ⊢
    refine ⟨A, B, fun i => ⟨(h0 _).1, (h0 _).2⟩, fun i j => (cert i j _ _ _ _).mpr
      ⟨zoom H i j, zoom V i j, fun k hk => ?_, loc i j⟩⟩
    rw [right_seam, top_seam]
    exact ⟨left _ _ _ hk, left _ _ _ hk, down _ _ _ hk, down _ _ _ hk⟩
  · rintro ⟨A, B, h0, h⟩
    choose H V hv using fun i j => (cert i j _ _ _ _).mp (h i j)
    refine ⟨join H, join V, ?_, ?_⟩
    · intro p
      have hr := (hv 0 (p / 10)).1 (p % 10) (by omega)
      have ht := (hv (p / 10) 0).1 (p % 10) (by omega)
      change H 0 (p / 10) 0 (p % 10) = false ∧ V (p / 10) 0 (p % 10) 0 = false
      simp [hr.1, ht.2.2.1, (h0 _).1, (h0 _).2, pin]
    suffices ∀ i j x y, x < 10 → y < 10 → fits (board n es) (join H) (join V) (pos i x) (pos j y) by
      intro u v
      simpa only [pos, Nat.div_add_mod] using
        this (u / 10) (v / 10) (u % 10) (v % 10) (by omega) (by omega)
    intro i j x y hx hy
    have hr : zoom (join H) i j (x + 1) y = H i j (x + 1) y := by
      rcases lt_or_eq_of_le (show x + 1 ≤ 10 from hx) with e | e
      · exact inner _ _ _ e hy
      rw [e, right_seam, inner H _ _ (by decide) hy, ((hv (i + 1) j).1 y hy).1,
        ((hv i j).1 y hy).2.1]
      rfl
    have ht : zoom (join V) i j x (y + 1) = V i j x (y + 1) := by
      rcases lt_or_eq_of_le (show y + 1 ≤ 10 from hy) with e | e
      · exact inner _ _ _ hx e
      rw [e, top_seam, inner V _ _ hx (by decide), ((hv i (j + 1)).1 x hx).2.2.1,
        ((hv i j).1 x hx).2.2.2]
      rfl
    have hfit := (hv i j).2 x hx y hy
    rw [fit_zoom _ _ _ _ i j hx hy, fits, inner H i j hx hy, inner V i j hx hy, hr, ht]
    cases he : full (tile n es i j).cells x y
    · simpa only [fits, rule, he, Bool.not_false, Bool.true_or] using hfit
    · simp only [full, decide_eq_true_eq] at he
      obtain ⟨hu, hw⟩ := (info n es i j).1 _ he.2.2.2
      rw [inner H i j hu hw, inner V i j hu hw]
      exact hfit

/-! ### Connectivity -/

set_option synthInstance.maxSize 512 in
private theorem support : ∀ (i j : Lane) (d : Bool),
    ((shape i j d).cells ≠ [] → i < 3 ∨ j < 3) ∧
    ((shape i j d).cells ≠ [] → (axis i, axis j) ∈ (shape i j d).cells) ∧
    (i < 4 → j < 3 → (9, 4) ∈ (shape i j d).cells) ∧
    (j < 4 → i < 3 → (4, 9) ∈ (shape i j d).cells) ∧
    (i < 5 → i ≠ 3 → j < 3 → (0, 4) ∈ (shape i j d).cells) ∧
    (j < 5 → j ≠ 3 → i < 3 → (4, 0) ∈ (shape i j d).cells) := by
  decide +kernel

private theorem lane_bounds (n p : ℕ) :
    (lane n p < 3 ↔ 1 ≤ p ∧ p ≤ 3 * n) ∧ (p ≤ 3 * n → lane n p < 4) ∧
    (p ≤ 3 * n → lane n (p + 1) < 5 ∧ lane n (p + 1) ≠ 3) := by
  simp only [Fin.lt_def, ne_eq, Fin.ext_iff]
  unfold lane
  split_ifs <;> norm_num <;> first | contradiction | omega

private theorem spread {P : ℕ × ℕ → Prop} {Q : Prop} (s : Cells)
    (step : ∀ p ∈ s, ∀ q ∈ s, neighbors p q = true → (P p ↔ P q)) (ps qs : Cells)
    (h : grows ps qs = true) (hp : ps ⊆ s) (hq : qs ⊆ s) (h0 : ∀ p ∈ ps, P p ↔ Q) :
    ∀ q ∈ qs, P q ↔ Q := by
  induction qs generalizing ps with
  | nil => simp
  | cons q qs ih =>
    simp only [grows, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    have eq : P q ↔ Q := by
      rcases h.1 with hq' | ⟨p, hm, he⟩
      · exact h0 _ hq'
      exact (step q (hq (by simp)) p (hp hm) he).trans (h0 _ hm)
    simp only [List.cons_subset] at hq
    rw [List.forall_mem_cons]
    exact ⟨eq, ih _ h.2 (List.cons_subset.mpr ⟨hq.1, hp⟩) hq.2
      (List.forall_mem_cons.mpr ⟨eq, h0⟩)⟩

private theorem connected (hn : 0 < n) (es : Cells) : WellFormed (board n es) := by
  let s := board n es
  have h1 := (lane_bounds n 1).1.mpr (by omega)
  let mid := fun i j => place i j (axis (lane n i), axis (lane n j))
  have mem (i j : ℕ) (p : ℕ × ℕ) (h : p ∈ (tile n es i j).cells) : place i j p ∈ s :=
    (in_board n es i j ((info n es i j).1 p h).1 ((info n es i j).1 p h).2).mpr h
  have hub (i j : ℕ) (h : (tile n es i j).cells ≠ []) :
      (axis (lane n i), axis (lane n j)) ∈ (tile n es i j).cells :=
    (support _ _ (conflict es i j)).2.1 h
  have hbase : mid 1 1 ∈ s := mem _ _ _ (hub 1 1 (List.ne_nil_of_mem
    ((support _ _ (conflict es 1 1)).2.2.1 ((lane_bounds n 1).2.1 (by omega)) h1)))
  obtain ⟨root, hr⟩ := List.mem_iff_get.mp hbase
  let G := latticeGraph.comap s.get
  let P := fun p => ∃ a, s.get a = p ∧ G.Reachable root a
  have link (p : ℕ × ℕ) (hp : p ∈ s) (q : ℕ × ℕ) (hq : q ∈ s) (e : neighbors p q = true) :
      P p ↔ P q := by
    have a : latticeGraph.Adj p q := by
      simpa only [latticeGraph, SimpleGraph.boxProd_adj, SimpleGraph.hasse_adj,
        Nat.covBy_iff_add_one_eq, neighbors, decide_eq_true_eq] using e
    constructor
    · rintro ⟨i, rfl, h⟩
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hq
      exact ⟨j, rfl, h.trans (show G.Adj i j from a).reachable⟩
    · rintro ⟨j, rfl, h⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
      exact ⟨i, rfl, h.trans (show G.Adj i j from a).symm.reachable⟩
  have atCell (i j : ℕ) (p : ℕ × ℕ) (h : p ∈ (tile n es i j).cells) :
      P (place i j p) ↔ P (mid i j) := by
    have hh := hub i j (List.ne_nil_of_mem h)
    refine spread (P := fun q => P (place i j q)) (tile n es i j).cells ?_
      [(axis (lane n i), axis (lane n j))] _ (info n es i j).2.2.2.2.2
      (by simpa using hh) (List.Subset.refl _) (by simp [mid]) p h
    intro u hu v hv e
    apply link _ (mem _ _ _ hu) _ (mem _ _ _ hv)
    simpa only [neighbors, place, pos, Nat.add_assoc, Nat.add_left_cancel_iff] using e
  have horiz (i j : ℕ) (hi : i ≤ 3 * n) (hj : lane n j < 3) : P (mid i j) ↔ P (mid (i + 1) j) := by
    have ha : (9, 4) ∈ (tile n es i j).cells :=
      (support _ _ (conflict es i j)).2.2.1 ((lane_bounds n i).2.1 hi) hj
    obtain ⟨ht, hne⟩ := (lane_bounds n i).2.2 hi
    have hb : (0, 4) ∈ (tile n es (i + 1) j).cells :=
      (support _ _ (conflict es (i + 1) j)).2.2.2.2.1 ht hne hj
    rw [← atCell _ _ _ ha, ← atCell _ _ _ hb]
    apply link _ (mem _ _ _ ha) _ (mem _ _ _ hb)
    simp [neighbors, place, pos, Nat.mul_add]
  have vert (i j : ℕ) (hi : lane n i < 3) (hj : j ≤ 3 * n) : P (mid i j) ↔ P (mid i (j + 1)) := by
    have ha : (4, 9) ∈ (tile n es i j).cells :=
      (support _ _ (conflict es i j)).2.2.2.1 ((lane_bounds n j).2.1 hj) hi
    obtain ⟨ht, hne⟩ := (lane_bounds n j).2.2 hj
    have hb : (4, 0) ∈ (tile n es i (j + 1)).cells :=
      (support _ _ (conflict es i (j + 1))).2.2.2.2.2 ht hne hi
    rw [← atCell _ _ _ ha, ← atCell _ _ _ hb]
    apply link _ (mem _ _ _ ha) _ (mem _ _ _ hb)
    simp [neighbors, place, pos, Nat.mul_add]
  have walk (Q : ℕ → Prop) (h : ∀ i ≤ 3 * n, Q i ↔ Q (i + 1)) (base : Q 1) :
      ∀ i < 3 * n + 2, Q i := by
    intro i hi
    induction i with
    | zero => exact (h 0 (by omega)).mpr base
    | succ i ih => exact (h i (by omega)).mp (ih (by omega))
  have start : P (mid 1 1) := ⟨root, hr, .refl _⟩
  have all (a : Fin s.length) : G.Reachable root a := by
    have ha : P (s.get a) := by
      have hm := s.get_mem a
      simp only [s, board, List.mem_flatMap, List.mem_range, List.mem_map] at hm
      obtain ⟨i, hi, j, hj, p, hp, e⟩ := hm
      change place i j p = s.get a at e
      rw [← e, atCell i j p hp]
      rcases (support (lane n i) (lane n j) (conflict es i j)).1 (List.ne_nil_of_mem hp) with u | v
      · exact walk (fun k => P (mid i k)) (vert i · u)
          (walk (fun k => P (mid k 1)) (fun k hk => horiz k 1 hk h1) start i hi) j hj
      · exact walk (fun k => P (mid k j)) (fun k hk => horiz k j hk v)
          (walk (fun k => P (mid 1 k)) (vert 1 · h1) start j hj) i hi
    obtain ⟨b, he, hb⟩ := ha
    rwa [← List.nodup_iff_injective_get.mp (unique_board n es) he]
  let : Nonempty (Fin s.length) := ⟨root⟩
  exact ⟨unique_board n es, ⟨fun a b => (all a).symm.trans (all b)⟩⟩

/-! ### A configuration of signals is equivalent to a coloring -/

private def track (u : ℕ) (k : Fin 3) := 3 * u + k.val + 1

private theorem inner_lane {i : ℕ} (hi : lane n i < 3) :
    lane n i = ⟨(i - 1) % 3, by omega⟩ := by
  obtain ⟨hu, hv⟩ := (lane_bounds n i).1.mp hi
  simp [lane, show i ≠ 0 by omega, hv]

private theorem track_in {u : ℕ} (hu : u < n) (k : Fin 3) : lane n (track u k) < 3 := by
  rw [(lane_bounds n _).1]
  unfold track; omega

private theorem selected {u : ℕ} (hu : u < n) (f g : ℕ → Bool)
    (h : ∀ i, lane n i < 3 → select (lane n i) (f i) (g i) (g (i + 1))) :
    ∃ k, f (track u k) = true := by
  have a := h _ (track_in hu 0)
  have b := h _ (track_in hu 1)
  have c := h _ (track_in hu 2)
  rw [inner_lane (track_in hu 0)] at a
  rw [inner_lane (track_in hu 1)] at b
  rw [inner_lane (track_in hu 2)] at c
  have eq (k : Fin 3) : (track u k - 1) % 3 = k.val := by unfold track; omega
  simp only [select, eq] at a b c
  by_contra! hn
  have a' := hn 0
  have b' := hn 1
  have c' := hn 2
  simp only [a', b', c', Bool.toNat_false, Nat.add_zero] at a b c
  change select 0 false (g (3 * u + 1)) (g (3 * u + 2)) at a
  change select 1 false (g (3 * u + 2)) (g (3 * u + 3)) at b
  change select 2 false (g (3 * u + 3)) (g (3 * u + 4)) at c
  norm_num [select] at a b c
  grind

private theorem propagate (f : ℕ → Bool)
    (h : ∀ i, lane n i < 3 → f i = f (i + 1)) (i : ℕ) (hi : lane n i < 3) : f 1 = f i := by
  rw [(lane_bounds n i).1] at hi
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases he : i = 0
    · subst i; rfl
    exact (ih (by omega)).trans (h i ((lane_bounds n _).1.mpr (by omega)))

private theorem extract {A B : Lines} (h : network n es A B)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) : ∃ c, ColProper c es := by
  have zero : lane n 0 = 3 := by simp [lane]
  have pickA (u : ℕ) (hu : u < n) : ∃ k, A 1 (track u k) = true := by
    apply selected hu (A 1) (B 0)
    intro i hi
    simpa [allowed, zero, hi, sideLaw, (h.1 i).1] using h.2 0 i
  have pickB (u : ℕ) : ∃ k, u < n → B (track u k) 1 = true := by
    by_cases hu : u < n
    · obtain ⟨k, hk⟩ := selected hu (fun i => B i 1) (fun i => A i 0) (by
        intro i hi
        simpa [allowed, zero, hi, sideLaw, (h.1 i).2] using h.2 i 0)
      exact ⟨k, fun _ => hk⟩
    exact ⟨0, by simp [hu]⟩
  choose c hc using pickB
  have core (i j : ℕ) (hi : lane n i < 3) (hj : lane n j < 3) :
      A i j = A (i + 1) j ∧ B i j = B i (j + 1) ∧
        (conflict es i j = true → A i j = true → B i j = false) := by
    simpa only [allowed, hi, hj, ↓reduceIte] using h.2 i j
  have pair (u v : ℕ) (hu : u < n) (hv : v < n) (k : Fin 3) (hk : A 1 (track v k) = true) :
      (if u = v then decide (c u ≠ k) else decide (c u = k) && decide ((u, v) ∈ es)) = false := by
    have hi := track_in hu (c u)
    have hj := track_in hv k
    have ha := propagate (fun i => A i (track v k)) (fun i h' => (core _ _ h' hj).1) _ hi
    have hbb := propagate (B (track u (c u))) (fun j h' => (core _ _ hi h').2.1) _ hj
    have no : conflict es (track u (c u)) (track v k) = false := by
      cases he : conflict es (track u (c u)) (track v k)
      · rfl
      · have e := (core _ _ hi hj).2.2 he (ha.symm.trans hk)
        exact absurd (hbb.symm.trans (hc u hu)) (by simp [e])
    have first (a : ℕ) (b : Fin 3) : (track a b - 1) / 3 = a := by unfold track; omega
    have rem (a : ℕ) (b : Fin 3) : (track a b - 1) % 3 = b.val := by unfold track; omega
    simpa [conflict, first, rem, Fin.ext_iff] using no
  refine ⟨c, fun e he => ?_⟩
  obtain ⟨hu, hv, hs⟩ := hb e he
  obtain ⟨k, hk⟩ := pickA _ hv
  have eq := pair _ _ hv hv k hk
  simp at eq
  have ne := pair _ _ hu hv k hk
  simpa [hs, he, ← eq] using ne

private def chosen (c : ℕ → Fin 3) (i : ℕ) := decide ((c ((i - 1) / 3)).val = (i - 1) % 3)

private def before (c : ℕ → Fin 3) (i : ℕ) := decide ((c ((i - 1) / 3)).val < (i - 1) % 3)

private def wire (c : ℕ → Fin 3) (n i j : ℕ) : Bool :=
  if 1 ≤ i ∧ i ≤ 3 * n + 1 then
    if lane n j < 3 then chosen c j else if lane n j < 5 then before c i else false
  else false

private theorem increment (c : ℕ → Fin 3) {i : ℕ} (hi : lane n i < 3) :
    select (lane n i) (chosen c i) (before c i) (before c (i + 1)) := by
  have hlo := ((lane_bounds n i).1.mp hi).1
  rw [inner_lane hi]
  have val (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
    by_cases hp : p <;> simp [hp]
  simp only [select, chosen, before, Nat.add_sub_cancel, Fin.ext_iff, Fin.val_zero, val]
  by_cases h : (i - 1) % 3 = 2
  · have he : i % 3 = 0 := by omega
    norm_num [h, he]
    split_ifs <;> omega
  · have he : i / 3 = (i - 1) / 3 := by omega
    norm_num [he, h]
    split_ifs <;> omega

private theorem decorate {c : ℕ → Fin 3} (hc : ColProper c es) (n : ℕ) :
    network n es (wire c n) (fun i j => wire c n j i) := by
  have live (i j : ℕ) (hi : lane n i < 3) (hj : lane n j < 3) :
      wire c n i j = chosen c j ∧ wire c n (i + 1) j = chosen c j := by
    obtain ⟨lo, hu⟩ := (lane_bounds n i).1.mp hi
    simp [wire, hj, lo, show i ≤ 3 * n + 1 by omega, hu]
  have side (i j : ℕ) (hi : ¬lane n i < 3) (ht : lane n i < 5) (hj : lane n j < 3) :
      sideLaw (lane n i) (lane n j) (wire c n i j) (wire c n (i + 1) j)
        (wire c n j i) (wire c n (j + 1) i) := by
    have he : (i = 0 ∧ lane n i = 3) ∨ (i = 3 * n + 1 ∧ lane n i = 4) := by
      by_cases h0 : i = 0
      · exact .inl ⟨h0, by simp [h0, lane]⟩
      rw [(lane_bounds n i).1] at hi
      have hu : ¬i ≤ 3 * n := by omega
      simp [lane, h0, hu] at ht ⊢
      split at ht <;> simp_all
    obtain ⟨lo, hu⟩ := (lane_bounds n j).1.mp hj
    have h1 : wire c n j i = before c j ∧ wire c n (j + 1) i = before c (j + 1) := by
      simp [wire, hi, ht, lo, hu, show j ≤ 3 * n + 1 by omega]
    rw [h1.1, h1.2]
    rcases he with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ <;>
      simpa [sideLaw, hk, wire, hj] using increment c hj
  have corner (i j : ℕ) (hi : ¬lane n i < 3) (hj : ¬lane n j < 3) :
      wire c n i j = false ∧ wire c n (i + 1) j = false := by
    rw [(lane_bounds n i).1] at hi
    rcases show i = 0 ∨ i = 3 * n + 1 ∨ i > 3 * n + 1 by omega with rfl | rfl | hu
    · simp [wire, hj, before]
    · simp [wire, hj, before]
    · simp [wire, show ¬i ≤ 3 * n + 1 by omega, show ¬i ≤ 3 * n by omega]
  have off (i j : ℕ) (hi : ¬lane n i < 5) :
      wire c n i j = false ∧ wire c n (i + 1) j = false ∧
      wire c n j i = false ∧ wire c n (j + 1) i = false := by
    have hu : 3 * n + 1 < i := by
      by_contra! e
      rcases e.eq_or_lt with e | e
      · subst i; simp [lane] at hi
      · exact hi (lt_trans ((lane_bounds n i).2.1 (by omega)) (by decide))
    have hr : ¬lane n i < 3 := fun h => hi (lt_trans h (by decide))
    simp [wire, hi, hr, show ¬i ≤ 3 * n + 1 by omega, show ¬i ≤ 3 * n by omega]
  refine ⟨by simp [wire], fun i j => ?_⟩
  by_cases hi : lane n i < 3
  · by_cases hj : lane n j < 3
    · obtain ⟨a, b⟩ := live i j hi hj
      obtain ⟨u, v⟩ := live j i hj hi
      simp only [allowed, hi, hj, ↓reduceIte, a, b, u, v, true_and]
      simp only [conflict, chosen, decide_eq_true_eq, decide_eq_false_iff_not]
      split
      · rename_i e
        rw [e]
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq]
        rintro ⟨hs, hm⟩ he he'
        exact hc _ hm (Fin.ext (he'.trans (hs.trans he.symm)))
    by_cases ht : lane n j < 5
    · simpa only [allowed, hi, hj, ht, ↓reduceIte] using side j i hj ht hi
    obtain ⟨a, b, u, v⟩ := off j i ht
    simp [allowed, hi, hj, ht, a, b, u, v]
  by_cases hj : lane n j < 3
  · by_cases ht : lane n i < 5
    · simpa only [allowed, hi, hj, ht, ↓reduceIte, and_self] using side i j hi ht hj
    obtain ⟨a, b, u, v⟩ := off i j ht
    simp [allowed, hi, ht, a, b, u, v]
  obtain ⟨a, b⟩ := corner i j hi hj
  obtain ⟨u, v⟩ := corner j i hj hi
  simp [allowed, hi, hj, a, b, u, v]

/-! ### Polynomial time on the actual bit encodings -/

section

variable {α : Type} [MetaMathlibExt.BitstringEncoding α]

private theorem raw_rem {f : α → ℕ} (hf : PolyRaw f) : PolyRaw (fun x => f x % 3) :=
  (hf.pair (PolyRaw.const 3)).comp BinaryNatArith.natMod_raw

private theorem raw_lane {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => (lane (f x) (g x)).val) := by
  have size := (PolyRaw.const 3).natMul hf
  have z := (hg.pair (PolyRaw.const 0)).comp PolyRaw.natEq
  have endp := (hg.pair (size.comp PolyRaw.succ)).comp PolyRaw.natEq
  have gt := (size.pair hg).comp PolyRaw.natLt
  refine (z.ite (PolyRaw.const 3) (gt.ite (endp.ite (PolyRaw.const 4) (PolyRaw.const 5))
    (raw_rem (hg.natSub (PolyRaw.const 1))))).congr ?_
  intro x
  simp only [lane, decide_eq_true_eq]
  split_ifs <;> first | rfl | omega

private theorem raw_has {e : α → Cells} {u v : α → ℕ} (he : PolyRaw e) (hu : PolyRaw u)
    (hv : PolyRaw v) : PolyRaw (fun a => decide ((u a, v a) ∈ e a)) := by
  have test : PolyRaw (fun p : α × (ℕ × ℕ) =>
      decide (p.2.1 = u p.1) && decide (p.2.2 = v p.1)) :=
    PolyRaw.boolOp (· && ·)
      ((PolyRaw.snd_fst.pair (PolyRaw.fst.comp hu)).comp PolyRaw.natEq)
      ((PolyRaw.snd_snd.pair (PolyRaw.fst.comp hv)).comp PolyRaw.natEq)
  have hits := PolyRaw.listFlatMap (f := fun a (p : ℕ × ℕ) =>
    if decide (p.1 = u a) && decide (p.2 = v a) then [true] else []) he
    (test.ite (PolyRaw.const [true]) PolyRaw.nil)
  refine (((PolyRaw.const 0).pair (hits.comp PolyRaw.length)).comp PolyRaw.natLt).congr ?_
  intro a
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, List.length_pos_iff_exists_mem]
  simp only [List.mem_flatMap, Prod.exists, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨b, i, j, hm, hb⟩
    split at hb
    · rename_i eq; rwa [← eq.1, ← eq.2]
    · contradiction
  · exact fun h => ⟨true, u a, v a, h, by simp⟩

private theorem raw_conflict {e : α → Cells} {i j : α → ℕ} (he : PolyRaw e) (hi : PolyRaw i)
    (hj : PolyRaw j) : PolyRaw (fun a => conflict (e a) (i a) (j a)) := by
  have a := hi.natSub (PolyRaw.const 1)
  have b := hj.natSub (PolyRaw.const 1)
  have u := a.natDiv (PolyRaw.const 3)
  have v := b.natDiv (PolyRaw.const 3)
  have same := ((raw_rem a).pair (raw_rem b)).comp PolyRaw.natEq
  refine (((u.pair v).comp PolyRaw.natEq).ite (PolyRaw.boolOp (fun x _ => !x) same same)
    (PolyRaw.boolOp (· && ·) same (raw_has he u v))).congr ?_
  intro x; simp only [conflict, decide_eq_true_eq]

-- Select from a fixed table using the binary numeral of a lane.
private theorem raw_lookup {f : α → Lane} (hf : PolyRaw (fun a => (f a).val))
    (g : α → Lane → Cells) (hg : ∀ k, PolyRaw (fun a => g a k)) :
    PolyRaw (fun a => g a (f a)) := by
  suffices ∀ l : List Lane, PolyRaw (fun a => if f a ∈ l then g a (f a) else []) by
    exact (this [0, 1, 2, 3, 4, 5]).congr fun a => ite_eq_left (show f a ∈ [0, 1, 2, 3, 4, 5] from
      (by decide : ∀ i : Lane, i ∈ [0, 1, 2, 3, 4, 5]) (f a))
  intro l
  induction l with
  | nil => simpa using (PolyRaw.nil (α := α) (β := ℕ × ℕ))
  | cons k l ih =>
    refine (((hf.pair (PolyRaw.const k.val)).comp PolyRaw.natEq).ite (hg k) ih).congr ?_
    intro a
    by_cases h : f a = k <;> simp [← Fin.ext_iff, h]

private theorem raw_tile {m i j : α → ℕ} {e : α → Cells} (hm : PolyRaw m) (he : PolyRaw e)
    (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun a => (tile (m a) (e a) (i a) (j a)).cells.map (place (i a) (j a))) := by
  have cell : PolyRaw (fun a => (tile (m a) (e a) (i a) (j a)).cells) := by
    refine raw_lookup (raw_lane hm hi)
      (fun a u => (shape u (lane (m a) (j a)) (conflict (e a) (i a) (j a))).cells) fun u => ?_
    refine raw_lookup (raw_lane hm hj)
      (fun a v => (shape u v (conflict (e a) (i a) (j a))).cells) fun v => ?_
    refine ((raw_conflict he hi hj).ite (PolyRaw.const (shape u v true).cells)
      (PolyRaw.const (shape u v false).cells)).congr ?_
    intro a; cases conflict (e a) (i a) (j a) <;> rfl
  refine PolyRaw.listMap (f := fun a => place (i a) (j a)) cell ?_
  exact (((PolyRaw.const 10).natMul (PolyRaw.fst.comp hi)).natAdd PolyRaw.snd_fst).pair
    (((PolyRaw.const 10).natMul (PolyRaw.fst.comp hj)).natAdd PolyRaw.snd_snd)

private theorem raw_board {x : α → List Bool} {e : α → Cells} (hx : PolyRaw x) (he : PolyRaw e) :
    PolyRaw (fun a => board (x a).length (e a)) := by
  have size : PolyRaw (fun a => List.range (3 * (x a).length + 2)) := by
    refine ((((hx.append hx).append hx).append (PolyRaw.const [true, true])).comp
      PolyRaw.rangeLength).congr ?_
    intro a
    simp only [List.length_append, List.length_cons, List.length_nil]
    congr 1; omega
  refine PolyRaw.listFlatMap (f := fun a i => (List.range (3 * (x a).length + 2)).flatMap fun j =>
    (tile (x a).length (e a) i j).cells.map (place i j)) size ?_
  refine PolyRaw.listFlatMap (f := fun (p : α × ℕ) j =>
    (tile (x p.1).length (e p.1) p.2 j).cells.map (place p.2 j)) (PolyRaw.fst.comp size) ?_
  exact raw_tile (PolyRaw.fst.comp (PolyRaw.fst.comp (hx.comp PolyRaw.length)))
    (PolyRaw.fst.comp (PolyRaw.fst.comp he)) (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd

end

open GraphColoring.Hardness GraphColoring.Transducer StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

-- The unary source gives a list long enough for all vertices of the translated graph.
-- The surplus vertices are isolated. No loop iterates to a binary-encoded bound.
private def padding (x : List Bool) := x ++ x ++ x

private theorem correct (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = dominoTatamiCoveringDec
      (bitEncode (board (padding (encodeE n es)).length (gad n es))) := by
  have hsize : 2 * es.length ≤ (edgeBits es).length := by
    clear hb
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      omega
  let m := (padding (encodeE n es)).length
  have large : n + 3 * es.length < m := by
    simp only [m, padding, encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    omega
  have src : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  have tgt : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨_, h₁, h₂, h₃, _⟩ := (gad_good n es n le_rfl src).2 e he
    exact ⟨h₁, h₂, h₃⟩
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, and_iff_right src, ← colorable_target_iff hb]
  simp only [dominoTatamiCoveringDec, bitDecode_bitEncode, decide_eq_true_eq]
  change (edgeGraph (n + 3 * es.length) (gad n es)).Colorable 3 ↔
    WellFormed (board m (gad n es)) ∧ DominoTatamiCoveringFeasible (board m (gad n es))
  rw [colorable_iff_exists_colProper tgt, and_iff_right (connected (by omega) _), assembly]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨_, _, decorate hc m⟩
  · rintro ⟨A, B, h⟩
    apply extract h
    intro e he
    obtain ⟨hu, hv, ne⟩ := tgt e he
    exact ⟨hu.trans large, hv.trans large, ne⟩

/-- **SAT reduces to DOMINO TATAMI COVERING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Erickson and Ruskey (2013). -/
public theorem satDec_polyManyOneRed_dominoTatamiCovering :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dominoTatamiCoveringDec := by
  have raw : PolyRaw (fun p : List Bool × GraphColoring.GraphColoringInstance =>
      board p.1.length p.2.2.1) := raw_board PolyRaw.fst (PolyRaw.snd.comp PolyRaw.snd_fst)
  obtain ⟨emit, hemit, spec⟩ := raw
  have pad : IsPolyTime padding := polyAppend (polyAppend polyId polyId) polyId
  let pack := fun x => delimit (bitEncode (padding x)) ++ convF x
  have hp : IsPolyTime pack :=
    polyAppend ((pad.comp polyEncode).comp polyDelimit) isPolyTime_convF
  refine ⟨fun x => emit (pack (reduceCol x)), (isPolyTime_reduceCol.comp hp).comp hemit, ?_⟩
  intro x
  obtain ⟨n, es, he, hb⟩ := reduceCol_range x
  change Cslib.CookLevin.satDec x = dominoTatamiCoveringDec (emit (pack (reduceCol x)))
  rw [satDec_eq_col3Dec_reduceCol, he]
  unfold pack
  rw [convF_encodeE, ← PolyRaw.encode_pair, spec]
  exact correct hb

end MetaMathlibExt.Complexity.NPComplete.DominoTatamiCovering
