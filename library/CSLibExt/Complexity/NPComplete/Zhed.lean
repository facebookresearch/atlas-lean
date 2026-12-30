/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# ZHED is NP-complete

Source:
S. Saha and E. D. Demaine, "ZHED is NP-complete", arXiv:2112.07914 (2021).
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Basic
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Zhed

/-!
# ZHED is NP-complete

INSTANCE: an `n × n` grid, a target square, and numbered tiles on some other squares, each
numbered between `1` and `n - 1`.
QUESTION: is there a sequence of moves of distinct tiles that fills the target square, where a
move of a tile numbered `k` in one of the four directions fills the `k` closest unfilled squares
in that direction?

Representation. Squares are `(row, column)` pairs, `0 ≤ row, column < n`; the moves work in
`ℤ × ℤ` so that steps up and left subtract. The squares in a direction from a square, nearest
first, are those of the board along that ray; a move fills the first `k` of them that are not
yet filled, or all of them if fewer than `k` remain (the board has no squares past its edge).
Filled squares stay filled, and a selected tile loses its number, so each tile moves at most
once; the blank tiles placed by moves carry no number and never move. The board is given
explicitly, row by row, with binary numbers below `n`, so the instance has size `O(n² log n)`,
polynomial in `n`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).

Proof. This file proves `zhed_npComplete`. For membership in `NP`, a certificate lists the moves,
and the verifier plays them on squares with natural-number coordinates. For hardness, MONOTONE
3-SAT reduces to ZHED by a board in the manner of Saha and Demaine. A wire tile for each literal
of the formula sits in the middle column. The wire of the first literal of a variable sets the
variable, to true when it moves right and to false when it moves left; the other wires play no
part. Each clause has a column, right of the middle for a positive clause and left of it for a
negative one, with one tile numbered `1` per wire and one large tile at the top. Together these
tiles reach the last row only if the wire that sets a variable of the clause crosses the column.
The tile at the left end of the last row reaches the target only if every clause column, and the
middle column, has reached that row. This board uses tiles with large numbers, so it does not
show hardness for boards with all tiles numbered `1`.
-/

/-- An instance: the board, row by row (`0` for an empty square, `k ≥ 1` for a tile numbered
`k`), and the target square `(row, column)`. -/
abbrev ZhedInstance := List (List ℕ) × (ℕ × ℕ)

/-- The side length `n` of the board. -/
def size (i : ZhedInstance) : ℕ := i.1.length

/-- The entry of square `(r, c)`: `0` if empty, else the number of its tile. -/
def entry (i : ZhedInstance) (r c : ℕ) : ℕ := (i.1.getD r []).getD c 0

/-- Well-formedness: an `n × n` board with tile numbers at most `n - 1`, and a target square on
the board that holds no tile. -/
def WellFormed (i : ZhedInstance) : Prop :=
  (∀ row ∈ i.1, row.length = size i ∧ ∀ e ∈ row, e ≤ size i - 1) ∧
    i.2.1 < size i ∧ i.2.2 < size i ∧ entry i i.2.1 i.2.2 = 0

/-- Whether a square of `ℤ × ℤ` lies on the `n × n` board. -/
def onBoard (n : ℕ) (q : ℤ × ℤ) : Bool := 0 ≤ q.1 && q.1 < n && 0 ≤ q.2 && q.2 < n

/-- The four directions as unit steps `(Δrow, Δcolumn)`: up, down, left, right. -/
def dir : Fin 4 → ℤ × ℤ := ![(-1, 0), (1, 0), (0, -1), (0, 1)]

/-- The squares of the board in direction `d` from `p`, nearest first (at distances
`1, …, n`, which reach past every edge). -/
def ray (n : ℕ) (p d : ℤ × ℤ) : List (ℤ × ℤ) :=
  ((List.range n).map fun j : ℕ => (p.1 + (j + 1) * d.1, p.2 + (j + 1) * d.2)).filter
    (onBoard n)

/-- The filled squares after moving a tile at `p` numbered `k` in direction `d`, starting from
the filled squares `F`: the `k` closest unfilled squares of the ray are added, or all of
them when fewer than `k` remain. -/
def move (n : ℕ) (F : List (ℤ × ℤ)) (p : ℤ × ℤ) (k : ℕ) (d : ℤ × ℤ) : List (ℤ × ℤ) :=
  F ++ ((ray n p d).filter fun q => decide (q ∉ F)).take k

/-- The squares filled at the start: the squares of the tiles. -/
def initialFilled (i : ZhedInstance) : List (ℤ × ℤ) :=
  (List.range (size i)).flatMap fun r =>
    ((List.range (size i)).filter fun c => 0 < entry i r c).map fun c => ((r : ℤ), (c : ℤ))

/-- The filled squares after playing the moves `ms` in order; a move `((r, c), d)` moves the
tile on square `(r, c)` in direction `dir d`. -/
def play (i : ZhedInstance) (ms : List ((ℕ × ℕ) × Fin 4)) : List (ℤ × ℤ) :=
  ms.foldl (fun F m => move (size i) F ((m.1.1 : ℤ), (m.1.2 : ℤ)) (entry i m.1.1 m.1.2)
    (dir m.2)) (initialFilled i)

/-- Some sequence of moves, each selecting a different square that holds a numbered tile, fills
the target square. -/
def ZhedFeasible (i : ZhedInstance) : Prop :=
  ∃ ms : List ((ℕ × ℕ) × Fin 4), (ms.map Prod.fst).Nodup ∧
    (∀ m ∈ ms, 0 < entry i m.1.1 m.1.2) ∧ ((i.2.1 : ℤ), (i.2.2 : ℤ)) ∈ play i ms

open Classical in
/-- ZHED as a decision problem over bitstrings. -/
noncomputable def zhedDec : MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := ZhedInstance) x with
  | some i => decide (WellFormed i ∧ ZhedFeasible i)
  | none => false

/-! ### Moves -/

-- The square at distance `t + 1` from `p` in direction `d`.
private def sq (p d : ℤ × ℤ) (t : ℕ) : ℤ × ℤ := (p.1 + (t + 1) * d.1, p.2 + (t + 1) * d.2)

-- The square `(r, c)` with natural coordinates.
private def cell (p : ℕ × ℕ) : ℤ × ℤ := ((p.1 : ℤ), (p.2 : ℤ))

private theorem cell_inj {p q : ℕ × ℕ} (h : cell p = cell q) : p = q := by
  simp only [cell, Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext h.1 h.2

private theorem mem_ray {n : ℕ} {p d q : ℤ × ℤ} :
    q ∈ ray n p d ↔ ∃ t < n, q = sq p d t ∧ onBoard n q = true := by
  simp only [ray, List.mem_filter, List.mem_map, List.mem_range, sq]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hb⟩
    exact ⟨t, ht, rfl, hb⟩
  · rintro ⟨t, ht, rfl, hb⟩
    exact ⟨⟨t, ht, rfl⟩, hb⟩

-- A ray splits at each of its squares.
private theorem ray_split {n t : ℕ} (ht : t < n) (p d : ℤ × ℤ) (hb : onBoard n (sq p d t) = true) :
    ∃ l, ray n p d = ((List.range t).map (sq p d)).filter (onBoard n) ++ sq p d t :: l := by
  obtain ⟨m, rfl⟩ : ∃ m, n = t + (m + 1) := ⟨n - t - 1, by omega⟩
  have e : ray (t + (m + 1)) p d =
      ((List.range (t + (m + 1))).map (sq p d)).filter (onBoard (t + (m + 1))) := rfl
  rw [e, List.range_add, List.map_append, List.filter_append, List.range_succ_eq_map]
  refine ⟨((((List.range m).map Nat.succ).map (t + ·)).map (sq p d)).filter
    (onBoard (t + (m + 1))), ?_⟩
  have h0 : sq p d (t + 0) = sq p d t := rfl
  rw [List.map_cons, List.map_cons, List.filter_cons, h0, ite_eq_left hb]

private theorem take_closed {α : Type} {P : α → Bool} {l₁ l₂ : List α} {x y : α} {k : ℕ}
    (hx : x ∉ l₁) (h : x ∈ ((l₁ ++ x :: l₂).filter P).take k) (hy : y ∈ l₁) (hP : P y = true) :
    y ∈ ((l₁ ++ x :: l₂).filter P).take k := by
  rw [List.filter_append, List.take_append, List.mem_append] at h ⊢
  rcases h with h | h
  · exact absurd (List.mem_of_mem_filter (List.mem_of_mem_take h)) hx
  · left
    have hk : (l₁.filter P).length ≤ k := by
      by_contra hc
      rw [Nat.sub_eq_zero_of_le (by omega), List.take_zero] at h
      simp at h
    rw [List.take_of_length_le hk]
    exact List.mem_filter.mpr ⟨hy, hP⟩

private theorem take_reach {α : Type} {P : α → Bool} {l₁ l₂ : List α} {x : α} {k : ℕ}
    (hx : P x = true) (h : (l₁.filter P).length < k) :
    x ∈ ((l₁ ++ x :: l₂).filter P).take k := by
  rw [List.filter_append, List.take_append, List.mem_append, List.filter_cons]
  right
  rw [ite_eq_left hx]
  obtain ⟨m, hm⟩ : ∃ m, k - (l₁.filter P).length = m + 1 := ⟨k - (l₁.filter P).length - 1, by omega⟩
  rw [hm, List.take_succ_cons]
  exact List.mem_cons_self

private theorem subset_move (n : ℕ) (F : List (ℤ × ℤ)) (p : ℤ × ℤ) (k : ℕ) (d : ℤ × ℤ) :
    F ⊆ move n F p k d := List.subset_append_left _ _

-- A square newly filled by a move lies on its ray, and the nearer squares are filled.
private theorem move_closer {n : ℕ} {F : List (ℤ × ℤ)} {p d q : ℤ × ℤ} {k : ℕ}
    (h : q ∈ move n F p k d) (hF : q ∉ F) :
    ∃ t < n, q = sq p d t ∧ onBoard n q = true ∧
      ∀ s < t, onBoard n (sq p d s) = true → sq p d s ∈ move n F p k d := by
  classical
  have h' := (List.mem_append.mp h).resolve_left hF
  have hr := List.mem_of_mem_filter (List.mem_of_mem_take h')
  have hex : ∃ t, t < n ∧ q = sq p d t ∧ onBoard n q = true := mem_ray.mp hr
  obtain ⟨ht, hq, hb⟩ := Nat.find_spec hex
  have hmin := fun s => Nat.find_min (H := hex) (m := s)
  generalize Nat.find hex = t at ht hq hb hmin
  refine ⟨t, ht, hq, hb, fun s hs hsb => ?_⟩
  by_cases hsF : sq p d s ∈ F
  · exact subset_move _ _ _ _ _ hsF
  obtain ⟨l, hl⟩ := ray_split ht p d (hq ▸ hb)
  refine List.mem_append_right _ ?_
  rw [hl, hq] at h'
  rw [hl]
  refine take_closed ?_ h' (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩,
    hsb⟩) (by simpa using hsF)
  intro hc
  obtain ⟨u, hu, hue⟩ := List.mem_map.mp (List.mem_of_mem_filter hc)
  exact hmin u (List.mem_range.mp hu) ⟨(List.mem_range.mp hu).trans ht, hq.trans hue.symm, hb⟩

-- A move reaches a square when few of the squares up to it are unfilled.
private theorem move_reach {n : ℕ} {F : List (ℤ × ℤ)} {p d : ℤ × ℤ} {k t : ℕ} (ht : t < n)
    (hb : onBoard n (sq p d t) = true)
    (hk : ((Finset.range (t + 1)).filter fun s => sq p d s ∉ F).card ≤ k) :
    sq p d t ∈ move n F p k d := by
  classical
  by_cases hF : sq p d t ∈ F
  · exact subset_move _ _ _ _ _ hF
  obtain ⟨l, hl⟩ := ray_split ht p d hb
  refine List.mem_append_right _ ?_
  rw [hl]
  refine take_reach (by simpa using hF) (lt_of_lt_of_le ?_ hk)
  rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hF,
    Finset.card_insert_of_notMem (by simp)]
  refine Nat.lt_succ_of_le ?_
  rw [List.filter_filter, List.filter_map, List.length_map]
  have e : ((Finset.range t).filter fun s => sq p d s ∉ F).card =
      ((List.range t).filter fun s => decide (sq p d s ∉ F)).length := rfl
  rw [e]
  refine (List.monotone_filter_right (List.range t) fun s hs => ?_).length_le
  simp only [Function.comp_apply, Bool.and_eq_true] at hs
  exact hs.1

-- A move fills at most `k` new squares.
private theorem move_card {n : ℕ} {F : List (ℤ × ℤ)} {p d : ℤ × ℤ} {k : ℕ}
    {A : Finset (ℤ × ℤ)} (h : ∀ q ∈ A, q ∈ move n F p k d ∧ q ∉ F) : A.card ≤ k := by
  classical
  have hs : A ⊆ (((ray n p d).filter fun q => decide (q ∉ F)).take k).toFinset := fun q hq =>
    List.mem_toFinset.mpr ((List.mem_append.mp (h q hq).1).resolve_left (h q hq).2)
  exact (Finset.card_le_card hs).trans ((List.toFinset_card_le _).trans (List.length_take_le _ _))

/-! ### Sequences of moves -/

-- The squares filled by the moves `ms` from `F`, when the tile at `p` is numbered `w p`.
private def run (n : ℕ) (w : ℕ × ℕ → ℕ) (F : List (ℤ × ℤ)) (ms : List ((ℕ × ℕ) × Fin 4)) :
    List (ℤ × ℤ) :=
  ms.foldl (fun F m => move n F (cell m.1) (w m.1) (dir m.2)) F

private theorem run_append (n : ℕ) (w : ℕ × ℕ → ℕ) (F : List (ℤ × ℤ))
    (l l' : List ((ℕ × ℕ) × Fin 4)) : run n w F (l ++ l') = run n w (run n w F l) l' :=
  List.foldl_append

private theorem subset_run (n : ℕ) (w : ℕ × ℕ → ℕ) (ms : List ((ℕ × ℕ) × Fin 4)) :
    ∀ F, F ⊆ run n w F ms := by
  induction ms with
  | nil => exact fun F => List.Subset.refl F
  | cons m ms ih => exact fun F _ h => ih _ (subset_move _ _ _ _ _ h)

-- Every square filled by a sequence of moves has a move that filled it.
private theorem run_source (n : ℕ) (w : ℕ × ℕ → ℕ) (ms : List ((ℕ × ℕ) × Fin 4)) :
    ∀ F, (ms.map Prod.fst).Nodup → ∃ src : ℤ × ℤ → (ℕ × ℕ) × Fin 4,
      (∀ q ∈ run n w F ms, q ∉ F → src q ∈ ms ∧ ∃ t < n,
        q = sq (cell (src q).1) (dir (src q).2) t ∧ onBoard n q = true ∧
        ∀ s < t, onBoard n (sq (cell (src q).1) (dir (src q).2) s) = true →
          sq (cell (src q).1) (dir (src q).2) s ∈ run n w F ms) ∧
      ∀ p, ∀ A : Finset (ℤ × ℤ), (∀ q ∈ A, q ∈ run n w F ms ∧ q ∉ F ∧ (src q).1 = p) →
        A.card ≤ w p := by
  classical
  induction ms with
  | nil =>
    refine fun F _ => ⟨fun _ => ((0, 0), 0), fun q hq hF => absurd hq hF, fun p A hA => ?_⟩
    rw [Finset.eq_empty_of_forall_notMem fun q hq => (hA q hq).2.1 (hA q hq).1]
    exact Nat.zero_le _
  | cons m ms ih =>
    intro F hnd
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨src, h₁, h₂⟩ := ih (move n F (cell m.1) (w m.1) (dir m.2)) hnd.2
    have hsub := subset_run n w ms (move n F (cell m.1) (w m.1) (dir m.2))
    refine ⟨fun q => if q ∈ move n F (cell m.1) (w m.1) (dir m.2) then m else src q,
      fun q hq hF => ?_, fun p A hA => ?_⟩
    · by_cases hm : q ∈ move n F (cell m.1) (w m.1) (dir m.2)
      · simp only [ite_eq_left hm]
        obtain ⟨t, ht, he, hb, hs⟩ := move_closer hm hF
        exact ⟨List.mem_cons_self, t, ht, he, hb, fun s hst hsb => hsub (hs s hst hsb)⟩
      · simp only [ite_eq_right hm]
        obtain ⟨hmem, h⟩ := h₁ q hq hm
        exact ⟨List.mem_cons_of_mem _ hmem, h⟩
    · by_cases hp : p = m.1
      · subst hp
        refine move_card (n := n) (F := F) (p := cell m.1) (d := dir m.2) fun q hq => ?_
        obtain ⟨hr, hF, hsrc⟩ := hA q hq
        refine ⟨?_, hF⟩
        by_contra hm
        simp only [ite_eq_right hm] at hsrc
        exact hnd.1 (hsrc ▸ List.mem_map_of_mem (f := Prod.fst) (h₁ q hr hm).1)
      · refine h₂ p A fun q hq => ?_
        obtain ⟨hr, hF, hsrc⟩ := hA q hq
        have hm : q ∉ move n F (cell m.1) (w m.1) (dir m.2) := by
          intro hm
          simp only [ite_eq_left hm] at hsrc
          exact hp hsrc.symm
        simp only [ite_eq_right hm] at hsrc
        exact ⟨hr, hm, hsrc⟩

-- How the move `m` fills the square `q`: it moves the tile along the row or column of `q`
-- towards `q`, and the squares between them are filled.
private def Fills (G : ℕ × ℕ → Prop) (q : ℕ × ℕ) (m : (ℕ × ℕ) × Fin 4) : Prop :=
  (m.2 = 0 ∧ m.1.2 = q.2 ∧ q.1 < m.1.1 ∧ ∀ x, q.1 < x → x < m.1.1 → G (x, q.2)) ∨
  (m.2 = 1 ∧ m.1.2 = q.2 ∧ m.1.1 < q.1 ∧ ∀ x, m.1.1 < x → x < q.1 → G (x, q.2)) ∨
  (m.2 = 2 ∧ m.1.1 = q.1 ∧ q.2 < m.1.2 ∧ ∀ x, q.2 < x → x < m.1.2 → G (q.1, x)) ∨
  (m.2 = 3 ∧ m.1.1 = q.1 ∧ m.1.2 < q.2 ∧ ∀ x, m.1.2 < x → x < q.2 → G (q.1, x))

private theorem onBoard_iff {n : ℕ} {q : ℤ × ℤ} :
    onBoard n q = true ↔ 0 ≤ q.1 ∧ q.1 < n ∧ 0 ≤ q.2 ∧ q.2 < n := by
  simp [onBoard, and_assoc]

private theorem onBoard_cell {n r c : ℕ} (hr : r < n) (hc : c < n) :
    onBoard n (cell (r, c)) = true := by
  rw [onBoard_iff]
  simp only [cell]
  omega

private theorem dir_zero : dir 0 = (-1, 0) := rfl
private theorem dir_one : dir 1 = (1, 0) := rfl
private theorem dir_two : dir 2 = (0, -1) := rfl
private theorem dir_three : dir 3 = (0, 1) := rfl

private theorem cell_eq {r c : ℕ} {q : ℤ × ℤ} (h₁ : (r : ℤ) = q.1) (h₂ : (c : ℤ) = q.2) :
    cell (r, c) = q := Prod.ext h₁ h₂

-- Each filled square with natural coordinates has a move that fills it, and the number of
-- squares filled by the tiles of a set is at most the sum of their numbers.
private theorem cell_source {n : ℕ} {w : ℕ × ℕ → ℕ} {F : List (ℤ × ℤ)}
    {ms : List ((ℕ × ℕ) × Fin 4)} (hnd : (ms.map Prod.fst).Nodup)
    (hb : ∀ m ∈ ms, m.1.1 < n ∧ m.1.2 < n) :
    ∃ src : ℕ × ℕ → (ℕ × ℕ) × Fin 4,
      (∀ q, cell q ∈ run n w F ms → cell q ∉ F →
        src q ∈ ms ∧ Fills (fun q => cell q ∈ run n w F ms) q (src q)) ∧
      ∀ S A : Finset (ℕ × ℕ), (∀ q ∈ A, cell q ∈ run n w F ms ∧ cell q ∉ F ∧ (src q).1 ∈ S) →
        A.card ≤ ∑ p ∈ S, w p := by
  classical
  obtain ⟨src, h₁, h₂⟩ := run_source n w ms F hnd
  refine ⟨fun q => src (cell q), fun q hq hF => ?_, fun S A hA => ?_⟩
  · obtain ⟨hmem, t, ht, he, hbq, hs⟩ := h₁ (cell q) hq hF
    refine ⟨hmem, ?_⟩
    obtain ⟨hr, hc⟩ := hb _ hmem
    change Fills _ q (src (cell q))
    generalize src (cell q) = m at he hs hr hc
    obtain ⟨⟨a, b⟩, e⟩ := m
    obtain ⟨r, c⟩ := q
    rw [onBoard_iff] at hbq
    simp only [cell] at hbq hr hc
    simp only [Fills]
    have he₁ := congrArg Prod.fst he
    have he₂ := congrArg Prod.snd he
    have key : ∀ x y s : ℕ, x < n → y < n → s < t →
        cell (x, y) = sq (cell (a, b)) (dir e) s → cell (x, y) ∈ run n w F ms := by
      intro x y s hx hy hst hxy
      rw [hxy]
      exact hs s hst (hxy ▸ onBoard_cell hx hy)
    fin_cases e
    · left
      simp only [Fin.zero_eta, dir_zero, sq, cell] at he₁ he₂ key
      refine ⟨rfl, by omega, by omega, fun x hx hx' => ?_⟩
      exact key x c (a - x - 1) (by omega) (by omega) (by omega)
        (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    · right; left
      simp only [Fin.mk_one, dir_one, sq, cell] at he₁ he₂ key
      refine ⟨rfl, by omega, by omega, fun x hx hx' => ?_⟩
      exact key x c (x - a - 1) (by omega) (by omega) (by omega)
        (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    · right; right; left
      simp only [Fin.reduceFinMk, dir_two, sq, cell] at he₁ he₂ key
      refine ⟨rfl, by omega, by omega, fun x hx hx' => ?_⟩
      exact key r x (b - x - 1) (by omega) (by omega) (by omega)
        (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    · right; right; right
      simp only [Fin.reduceFinMk, dir_three, sq, cell] at he₁ he₂ key
      refine ⟨rfl, by omega, by omega, fun x hx hx' => ?_⟩
      exact key r x (x - b - 1) (by omega) (by omega) (by omega)
        (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  · rw [Finset.card_eq_sum_card_fiberwise (f := fun q => (src (cell q)).1) (t := S)
      fun q hq => (hA q hq).2.2]
    refine Finset.sum_le_sum fun p _ => ?_
    have := h₂ p ((A.filter fun q => (src (cell q)).1 = p).image cell) fun q hq => by
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hq', hp⟩ := Finset.mem_filter.mp hq'
      exact ⟨(hA q' hq').1, (hA q' hq').2.1, hp⟩
    rwa [Finset.card_image_of_injective _ fun _ _ => cell_inj] at this

/-! ### The board of the reduction -/

-- The middle column, and the numbers of padding rows, of the last row and of the last tile.
private def mid (M : ℕ) : ℕ := (M + 1) * (M + 1)
private def pad (K M : ℕ) : ℕ := 2 * mid M + K
private def last (K M : ℕ) : ℕ := 2 * K + pad K M + 1
private def lastTile (M : ℕ) : ℕ := (M + 1) * (M + 1 + M)

-- Whether `c` is the column of clause `j`: right of the middle for a positive clause, left of
-- it for a negative one.
private def isCol (M : ℕ) (sgn : ℕ → Bool) (c j : ℕ) : Bool :=
  if sgn j then decide (c = mid M + (j + 1) * (M + 1))
  else decide (c + (j + 1) * (M + 1) = mid M)

-- The number of the tile on square `(r, c)`, or `0`.
private def board (K M : ℕ) (occ : ℕ → ℕ → Bool) (sgn : ℕ → Bool) (r c : ℕ) : ℕ :=
  if decide (r = last K M) then (if decide (c = 0) then lastTile M else 0)
  else if decide (c = mid M) then
    (if decide (r = 0) || (List.range K).any (fun i => decide (r = 2 * i + 1)) then last K M
      else 0)
  else if decide (r = 0) then
    (if (List.range M).any (fun j => isCol M sgn c j) then pad K M else 0)
  else if (List.range M).any (fun j => isCol M sgn c j &&
      (List.range K).any fun i => decide (r = 2 * i + 1 + if occ i j then 1 else 0)) then 1
  else 0

-- The instance of the reduction.
private def grid (K M : ℕ) (occ : ℕ → ℕ → Bool) (sgn : ℕ → Bool) : ZhedInstance :=
  ((List.range (last K M + 1)).map fun r => (List.range (last K M + 1)).map fun c =>
    board K M occ sgn r c, (last K M, 2 * mid M))

private def col (M : ℕ) (sgn : ℕ → Bool) (j : ℕ) : ℕ :=
  if sgn j then mid M + (j + 1) * (M + 1) else mid M - (j + 1) * (M + 1)

-- The row of the filler of variable `i` in the column of clause `j`.
private def fil (occ : ℕ → ℕ → Bool) (i j : ℕ) : ℕ := 2 * i + 1 + if occ i j then 1 else 0

section Board

variable {K M : ℕ} {occ : ℕ → ℕ → Bool} {sgn : ℕ → Bool}

private theorem lastTile_eq (M : ℕ) : lastTile M + (M + 1) = 2 * mid M := by
  unfold lastTile mid
  ring

private theorem le_mid (M : ℕ) : M + 1 ≤ mid M := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

private theorem mul_le_mid {j M : ℕ} (hj : j < M) : (j + 1) * (M + 1) + (M + 1) ≤ mid M := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem le_mul_succ (j M : ℕ) : M + 1 ≤ (j + 1) * (M + 1) :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

private theorem isCol_iff {c j : ℕ} (hj : j < M) :
    isCol M sgn c j = true ↔ c = col M sgn j := by
  have := mul_le_mid hj
  unfold isCol col
  cases sgn j
  · simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq]
    omega
  · simp

private theorem col_pos {j : ℕ} (hj : j < M) (h : sgn j = true) :
    mid M + (M + 1) ≤ col M sgn j ∧ col M sgn j + (M + 1) ≤ 2 * mid M := by
  have := mul_le_mid hj
  have := le_mul_succ j M
  simp only [col, h, ite_true]
  omega

private theorem col_neg {j : ℕ} (hj : j < M) (h : sgn j = false) :
    M + 1 ≤ col M sgn j ∧ col M sgn j + (M + 1) ≤ mid M := by
  have := mul_le_mid hj
  have := le_mul_succ j M
  simp only [col, h, Bool.false_eq_true, ite_false]
  omega

private theorem col_bounds {j : ℕ} (hj : j < M) :
    M + 1 ≤ col M sgn j ∧ col M sgn j + (M + 1) ≤ 2 * mid M ∧
      (col M sgn j + (M + 1) ≤ mid M ∨ mid M + (M + 1) ≤ col M sgn j) := by
  have := le_mid M
  cases h : sgn j
  · have := col_neg hj h
    omega
  · have := col_pos hj h
    omega

-- Two clause columns are at least `M + 1` apart.
private theorem col_sep {j j' : ℕ} (hj : j < M) (hj' : j' < M)
    (h : col M sgn j < col M sgn j') : col M sgn j + (M + 1) ≤ col M sgn j' := by
  have h₁ := mul_le_mid hj
  have h₂ := mul_le_mid hj'
  have step : ∀ a b : ℕ, a < b → (a + 1) * (M + 1) + (M + 1) ≤ (b + 1) * (M + 1) := by
    intro a b hab
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  rcases lt_trichotomy j j' with hlt | rfl | hlt
  · have := step _ _ hlt
    revert h
    simp only [col]
    cases sgn j <;> cases sgn j' <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  · omega
  · have := step _ _ hlt
    revert h
    simp only [col]
    cases sgn j <;> cases sgn j' <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

private theorem col_inj {j j' : ℕ} (hj : j < M) (hj' : j' < M)
    (h : col M sgn j = col M sgn j') : j = j' := by
  have h₁ := mul_le_mid hj
  have h₂ := mul_le_mid hj'
  have := le_mul_succ j M
  have := le_mul_succ j' M
  have e : (j + 1) * (M + 1) = (j' + 1) * (M + 1) := by
    revert h
    simp only [col]
    cases sgn j <;> cases sgn j' <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  have := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos M) e
  omega

private theorem last_eq (K M : ℕ) : last K M = 2 * K + pad K M + 1 := rfl
private theorem pad_eq (K M : ℕ) : pad K M = 2 * mid M + K := rfl

-- The tiles of the board.
private theorem board_cases {r c : ℕ} (h : 0 < board K M occ sgn r c) :
    (r = last K M ∧ c = 0) ∨ (r = 0 ∧ c = mid M) ∨ (∃ i < K, r = 2 * i + 1 ∧ c = mid M) ∨
      (∃ j < M, r = 0 ∧ c = col M sgn j) ∨
      ∃ j < M, ∃ i < K, r = fil occ i j ∧ c = col M sgn j := by
  unfold board at h
  simp only [decide_eq_true_eq] at h
  split at h
  · split at h
    · exact .inl ⟨by assumption, by assumption⟩
    · omega
  split at h
  · split at h
    · rename_i hc hr
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at hr
      rcases hr with hr | ⟨i, hi, hr⟩
      · exact .inr (.inl ⟨hr, hc⟩)
      · exact .inr (.inr (.inl ⟨i, hi, hr, hc⟩))
    · omega
  split at h
  · split at h
    · rename_i hr hc
      simp only [List.any_eq_true, List.mem_range] at hc
      obtain ⟨j, hj, hc⟩ := hc
      exact .inr (.inr (.inr (.inl ⟨j, hj, hr, (isCol_iff hj).mp hc⟩)))
    · omega
  split at h
  · rename_i hc
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨j, hj, hc, i, hi, hr⟩ := hc
    exact .inr (.inr (.inr (.inr ⟨j, hj, i, hi, hr, (isCol_iff hj).mp hc⟩)))
  · omega

private theorem board_last : board K M occ sgn (last K M) 0 = lastTile M := by
  simp [board]

private theorem board_top_mid : board K M occ sgn 0 (mid M) = last K M := by
  have : ¬ 0 = last K M := by rw [last_eq]; omega
  simp [board, this]

private theorem board_wire {i : ℕ} (hi : i < K) :
    board K M occ sgn (2 * i + 1) (mid M) = last K M := by
  have : ¬ 2 * i + 1 = last K M := by rw [last_eq]; omega
  have h : (List.range K).any (fun i' => decide (2 * i + 1 = 2 * i' + 1)) = true :=
    List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi, by simp⟩
  simp only [board, this, h, decide_false, Bool.false_eq_true, ite_false, decide_true, ite_true,
    Bool.or_true]

private theorem board_top {j : ℕ} (hj : j < M) :
    board K M occ sgn 0 (col M sgn j) = pad K M := by
  have : ¬ 0 = last K M := by rw [last_eq]; omega
  have hm : ¬ col M sgn j = mid M := by have := col_bounds (sgn := sgn) hj; omega
  have h : (List.range M).any (fun j' => isCol M sgn (col M sgn j) j') = true :=
    List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, (isCol_iff hj).mpr rfl⟩
  simp only [board, this, hm, h, decide_false, Bool.false_eq_true, ite_false, decide_true, ite_true]

private theorem fil_bounds (occ : ℕ → ℕ → Bool) (i j : ℕ) :
    2 * i + 1 ≤ fil occ i j ∧ fil occ i j ≤ 2 * i + 2 := by
  unfold fil
  split <;> omega

private theorem board_fil {i j : ℕ} (hi : i < K) (hj : j < M) :
    board K M occ sgn (fil occ i j) (col M sgn j) = 1 := by
  have hf := fil_bounds occ i j
  have h₁ : ¬ fil occ i j = last K M := by rw [last_eq]; omega
  have h₂ : ¬ fil occ i j = 0 := by omega
  have hm : ¬ col M sgn j = mid M := by have := col_bounds (sgn := sgn) hj; omega
  have h : (List.range M).any (fun j' => isCol M sgn (col M sgn j) j' &&
      (List.range K).any fun i' => decide (fil occ i j = 2 * i' + 1 + if occ i' j' then 1 else 0)) =
        true := by
    refine List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
    rw [(isCol_iff hj).mpr rfl, Bool.true_and]
    exact List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi, by simp [fil]⟩
  simp only [board, h₁, h₂, hm, h, decide_false, Bool.false_eq_true, ite_false, ite_true]

private theorem size_grid : size (grid K M occ sgn) = last K M + 1 := by
  simp [size, grid]

private theorem entry_grid {r c : ℕ} (hr : r < last K M + 1) (hc : c < last K M + 1) :
    entry (grid K M occ sgn) r c = board K M occ sgn r c := by
  simp [entry, grid, List.getD_eq_getElem?_getD, hr, hc]

private theorem entry_grid_pos {r c : ℕ} (h : 0 < entry (grid K M occ sgn) r c) :
    r < last K M + 1 ∧ c < last K M + 1 := by
  by_contra hn
  have : entry (grid K M occ sgn) r c = 0 := by
    by_cases hr : r < last K M + 1
    · have hc : ¬ c < last K M + 1 := fun hc => hn ⟨hr, hc⟩
      simp [entry, grid, List.getD_eq_getElem?_getD, hr, hc]
    · simp [entry, grid, List.getD_eq_getElem?_getD, hr]
  omega

private theorem mem_initialFilled {i : ZhedInstance} {q : ℕ × ℕ} :
    cell q ∈ initialFilled i ↔ q.1 < size i ∧ q.2 < size i ∧ 0 < entry i q.1 q.2 := by
  obtain ⟨r, c⟩ := q
  simp only [initialFilled, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap, List.mem_map,
    List.mem_filter, List.mem_range, List.mem_singleton, cell, Prod.mk.injEq, Nat.cast_inj,
    decide_eq_true_eq]
  constructor
  · rintro ⟨r', hr, _, ⟨c', ⟨hc, he⟩, rfl⟩, rfl, h⟩
    rw [Nat.cast_inj] at h
    subst h
    exact ⟨hr, hc, he⟩
  · rintro ⟨hr, hc, he⟩
    exact ⟨r, hr, c, ⟨c, ⟨hc, he⟩, rfl⟩, rfl, rfl⟩

private theorem play_eq (i : ZhedInstance) (ms : List ((ℕ × ℕ) × Fin 4)) :
    play i ms = run (size i) (fun p => entry i p.1 p.2) (initialFilled i) ms := rfl

private theorem board_le (r c : ℕ) : board K M occ sgn r c ≤ last K M := by
  have h₁ := lastTile_eq M
  have h₂ := last_eq K M
  have h₃ := pad_eq K M
  have h₄ := le_mid M
  unfold board
  split_ifs <;> omega

private theorem wellFormed_grid : WellFormed (grid K M occ sgn) := by
  have h₁ := last_eq K M
  have h₂ := pad_eq K M
  have h₃ := le_mid M
  refine ⟨fun row hrow => ?_, ?_, ?_, ?_⟩
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
    refine ⟨by simp [size_grid], fun e he => ?_⟩
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp he
    rw [size_grid]
    exact board_le r c
  · rw [size_grid]
    exact Nat.lt_succ_self _
  · rw [size_grid]
    change 2 * mid M < _
    omega
  · change entry (grid K M occ sgn) (last K M) (2 * mid M) = 0
    rw [entry_grid (by omega) (by omega)]
    have : ¬ 2 * mid M = 0 := by omega
    simp [board, this]

end Board

/-! ### Soundness of the reduction -/

section Sound

variable {K M : ℕ} {occ : ℕ → ℕ → Bool} {sgn : ℕ → Bool}

-- What is used of a sequence of moves `ms`: `G` holds on the filled squares, and `src` gives
-- the move that fills a square.
private structure Played (K M : ℕ) (occ : ℕ → ℕ → Bool) (sgn : ℕ → Bool) (G : ℕ × ℕ → Prop)
    (src : ℕ × ℕ → (ℕ × ℕ) × Fin 4) (ms : List ((ℕ × ℕ) × Fin 4)) : Prop where
  nodup : (ms.map Prod.fst).Nodup
  pos : ∀ m ∈ ms, m.1.1 ≤ last K M ∧ 0 < board K M occ sgn m.1.1 m.1.2
  source : ∀ q, q.1 ≤ last K M → q.2 ≤ last K M → G q → board K M occ sgn q.1 q.2 = 0 →
    src q ∈ ms ∧ Fills G q (src q)
  card : ∀ S A : Finset (ℕ × ℕ), (∀ q ∈ A, q.1 ≤ last K M ∧ q.2 ≤ last K M ∧ G q ∧
    board K M occ sgn q.1 q.2 = 0 ∧ (src q).1 ∈ S) → A.card ≤ ∑ p ∈ S, board K M occ sgn p.1 p.2

private theorem played (h : ZhedFeasible (grid K M occ sgn)) :
    ∃ G src ms, Played K M occ sgn G src ms ∧ G (last K M, 2 * mid M) := by
  obtain ⟨ms, hnd, hpos, ht⟩ := h
  rw [play_eq, size_grid] at ht
  have hb : ∀ m ∈ ms, m.1.1 < last K M + 1 ∧ m.1.2 < last K M + 1 :=
    fun m hm => entry_grid_pos (hpos m hm)
  obtain ⟨src, h₁, h₂⟩ := cell_source (n := last K M + 1)
    (w := fun p => entry (grid K M occ sgn) p.1 p.2) (F := initialFilled (grid K M occ sgn)) hnd hb
  have hF : ∀ q : ℕ × ℕ, q.1 ≤ last K M → q.2 ≤ last K M → board K M occ sgn q.1 q.2 = 0 →
      cell q ∉ initialFilled (grid K M occ sgn) := by
    intro q hr hc h0 hq
    have := (mem_initialFilled.mp hq).2.2
    rw [entry_grid (by omega) (by omega)] at this
    omega
  refine ⟨_, src, ms, ⟨hnd, fun m hm => ?_, fun q hr hc hG h0 => h₁ q hG (hF q hr hc h0),
    fun S A hA => ?_⟩, ht⟩
  · have := hpos m hm
    obtain ⟨hr, hc⟩ := hb m hm
    rw [entry_grid hr hc] at this
    exact ⟨by omega, this⟩
  · refine (h₂ S A fun q hq => ?_).trans (Finset.sum_le_sum fun p _ => ?_)
    · obtain ⟨hr, hc, hG, h0, hS⟩ := hA q hq
      exact ⟨hG, hF q hr hc h0, hS⟩
    · by_cases hp : p.1 < last K M + 1 ∧ p.2 < last K M + 1
      · exact (entry_grid hp.1 hp.2).le
      · have : ¬ 0 < entry (grid K M occ sgn) p.1 p.2 := fun h => hp (entry_grid_pos h)
        omega

private theorem board_last_row {c : ℕ} (hc : c ≠ 0) : board K M occ sgn (last K M) c = 0 := by
  simp [board, hc]

-- The tiles in the column of a clause.
private theorem tile_row {r j : ℕ} (hj : j < M) (h : 0 < board K M occ sgn r (col M sgn j)) :
    r = 0 ∨ ∃ i < K, r = fil occ i j := by
  have hc := col_bounds (sgn := sgn) hj
  rcases board_cases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨i, _, _, h⟩ | ⟨j', _, h, _⟩ | ⟨j', hj', i, hi, h, he⟩
  · omega
  · omega
  · omega
  · exact .inl h
  · rw [col_inj hj hj' he]
    exact .inr ⟨i, hi, h⟩

-- The tiles in the rows of the variables.
private theorem tile_col {r c : ℕ} (hr : r ≠ 0) (hr' : r ≠ last K M)
    (h : 0 < board K M occ sgn r c) : c = mid M ∨ ∃ j < M, c = col M sgn j := by
  rcases board_cases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨i, _, _, h⟩ | ⟨j', _, h, _⟩ | ⟨j', hj', i, hi, h, he⟩
  · exact absurd h hr'
  · exact absurd h hr
  · exact .inl h
  · exact absurd h hr
  · exact .inr ⟨j', hj', he⟩

private theorem board_col_le {r j : ℕ} (hj : j < M) (hr : r ≠ 0) (hr' : r ≠ last K M) :
    board K M occ sgn r (col M sgn j) ≤ 1 := by
  have hm : ¬ col M sgn j = mid M := by have := col_bounds (sgn := sgn) hj; omega
  simp only [board, hr, hr', hm, decide_false, Bool.false_eq_true, ite_false]
  split <;> omega

variable {G : ℕ × ℕ → Prop} {src : ℕ × ℕ → (ℕ × ℕ) × Fin 4} {ms : List ((ℕ × ℕ) × Fin 4)}

-- The last row is filled up to the target, each clause column by a tile of that column.
private theorem Played.last_row (h : Played K M occ sgn G src ms) (ht : G (last K M, 2 * mid M))
    {j : ℕ} (hj : j < M) :
    G (last K M, col M sgn j) ∧ (src (last K M, col M sgn j)).1.2 = col M sgn j ∧
      ∀ x, (src (last K M, col M sgn j)).1.1 < x → x ≤ last K M → G (x, col M sgn j) := by
  classical
  have h₁ := last_eq K M
  have h₂ := pad_eq K M
  have h₃ := le_mid M
  have h₄ := lastTile_eq M
  have hrow : ∀ c, 0 < board K M occ sgn (last K M) c → c = 0 := fun c hc => by
    by_contra h0
    rw [board_last_row h0] at hc
    omega
  have hG : ∀ x, 0 < x → x ≤ 2 * mid M → G (last K M, x) := by
    intro x hx hx'
    rcases hx'.eq_or_lt with rfl | hlt
    · exact ht
    obtain ⟨hmem, hf⟩ := h.source _ le_rfl (by dsimp only; omega) ht (board_last_row (by omega))
    obtain ⟨_, hp⟩ := h.pos _ hmem
    have hcol : (src (last K M, 2 * mid M)).1.2 ≠ 2 * mid M := by
      intro he
      rw [he] at hp
      rcases board_cases hp with ⟨_, h⟩ | ⟨_, h⟩ | ⟨i, _, _, h⟩ | ⟨j', hj', _, h⟩ |
          ⟨j', hj', i, hi, _, h⟩
      · omega
      · omega
      · omega
      · have := col_bounds (sgn := sgn) hj'
        omega
      · have := col_bounds (sgn := sgn) hj'
        omega
    rcases hf with ⟨_, he, _⟩ | ⟨_, he, _⟩ | ⟨_, he, hl, _⟩ | ⟨_, he, _, hb⟩
    · exact absurd he hcol
    · exact absurd he hcol
    · rw [he] at hp
      have := hrow _ hp
      omega
    · rw [he] at hp
      exact hb x (by have := hrow _ hp; omega) hlt
  have hc := col_bounds (sgn := sgn) hj
  have hsrc : ∀ x, 0 < x → x ≤ 2 * mid M → (src (last K M, x)).1.2 ≠ x →
      (src (last K M, x)).1 = (last K M, 0) := by
    intro x hx hx' hne
    obtain ⟨hmem, hf⟩ := h.source (last K M, x) le_rfl (by dsimp only; omega) (hG x hx hx')
      (board_last_row (by omega))
    obtain ⟨_, hp⟩ := h.pos _ hmem
    have he : (src (last K M, x)).1.1 = last K M := by
      rcases hf with ⟨_, he, _⟩ | ⟨_, he, _⟩ | ⟨_, he, _⟩ | ⟨_, he, _⟩
      · exact absurd he hne
      · exact absurd he hne
      · exact he
      · exact he
    rw [he] at hp
    exact Prod.ext he (hrow _ hp)
  obtain ⟨hmem, hf⟩ := h.source (last K M, col M sgn j) le_rfl (by dsimp only; omega)
    (hG _ (by omega) (by omega)) (board_last_row (by omega))
  have hv : (src (last K M, col M sgn j)).1.2 = col M sgn j := by
    by_contra hne
    let T : Finset ℕ := insert (mid M) ((Finset.range M).image (col M sgn))
    let A : Finset ℕ := Finset.Icc 1 (2 * mid M) \ T
    have hT : T.card ≤ M + 1 := (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (Finset.card_image_le.trans (by simp)))
    have hA : 2 * mid M ≤ A.card + (M + 1) := by
      have := Finset.le_card_sdiff T (Finset.Icc 1 (2 * mid M))
      rw [Nat.card_Icc] at this
      have e : A.card = (Finset.Icc 1 (2 * mid M) \ T).card := rfl
      omega
    have hjA : col M sgn j ∉ A := by
      intro hc'
      refine (Finset.mem_sdiff.mp hc').2 (Finset.mem_insert_of_mem ?_)
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)
    have := h.card {(last K M, 0)} ((insert (col M sgn j) A).image fun x => (last K M, x)) (by
      intro q hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      have hx' : 0 < x ∧ x ≤ 2 * mid M ∧ (src (last K M, x)).1.2 ≠ x := by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨by omega, by omega, hne⟩
        obtain ⟨hx₁, hx₂⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨hx₃, hx₄⟩ := Finset.mem_Icc.mp hx₁
        refine ⟨hx₃, hx₄, fun he => hx₂ ?_⟩
        obtain ⟨hmem, _⟩ := h.source (last K M, x) le_rfl (by dsimp only; omega) (hG x hx₃ hx₄)
          (board_last_row (by omega))
        obtain ⟨_, hp⟩ := h.pos _ hmem
        rw [he] at hp
        rcases board_cases hp with ⟨_, h⟩ | ⟨_, h⟩ | ⟨i, _, _, h⟩ | ⟨j', hj', _, h⟩ |
          ⟨j', hj', i, hi, _, h⟩
        · omega
        · exact Finset.mem_insert.mpr (.inl h)
        · exact Finset.mem_insert.mpr (.inl h)
        · exact Finset.mem_insert_of_mem (h ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj'))
        · exact Finset.mem_insert_of_mem (h ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj'))
      exact ⟨le_rfl, by dsimp only; omega, hG x hx'.1 hx'.2.1, board_last_row (by omega),
        Finset.mem_singleton.mpr (hsrc x hx'.1 hx'.2.1 hx'.2.2)⟩)
    rw [Finset.card_image_of_injective _ fun _ _ he => (Prod.mk.inj he).2,
      Finset.card_insert_of_notMem hjA, Finset.sum_singleton, board_last] at this
    omega
  refine ⟨hG _ (by omega) (by omega), hv, fun x hx hx' => ?_⟩
  rcases hx'.eq_or_lt with rfl | hlt
  · exact hG _ (by omega) (by omega)
  obtain ⟨hr, _⟩ := h.pos _ hmem
  rcases hf with ⟨_, _, hl, _⟩ | ⟨_, _, _, hb⟩ | ⟨_, _, hl, _⟩ | ⟨_, _, hl, _⟩
  · dsimp only at hl
    omega
  · exact hb x hx hlt
  · dsimp only at hl
    omega
  · dsimp only at hl
    omega

-- No tile of the row of a variable fills a square of a clause column, unless the tile of the
-- middle column moves towards it: the other tiles of the row are numbered `1`, and there are
-- fewer of them than squares between two clause columns.
private theorem Played.no_cross (h : Played K M occ sgn G src ms) {r j : ℕ} (hj : j < M)
    (hr : r ≠ 0) (hr' : r < last K M) (hG : G (r, col M sgn j))
    (h0 : board K M occ sgn r (col M sgn j) = 0)
    (hw : ∀ d, ((r, mid M), d) ∈ ms →
      (mid M < col M sgn j → d ≠ 3) ∧ (col M sgn j < mid M → d ≠ 2)) :
    (src (r, col M sgn j)).1.2 = col M sgn j := by
  classical
  have h₁ := last_eq K M
  have h₂ := pad_eq K M
  have h₃ := le_mid M
  have hc := col_bounds (sgn := sgn) hj
  by_contra hne
  let S : Finset (ℕ × ℕ) := (Finset.range M).image fun j' => (r, col M sgn j')
  have hS : ∑ p ∈ S, board K M occ sgn p.1 p.2 ≤ M := by
    refine (Finset.sum_le_card_nsmul S _ 1 fun p hp => ?_).trans ?_
    · obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hp
      exact board_col_le (Finset.mem_range.mp hj') hr hr'.ne
    · rw [smul_eq_mul, mul_one]
      exact Finset.card_image_le.trans (by simp)
  -- The squares near the clause column, on either side, hold no tile and are filled from `S`.
  have near : ∀ x, x < col M sgn j + (M + 1) → col M sgn j < x + (M + 1) → G (r, x) →
      x ≤ last K M ∧ board K M occ sgn r x = 0 ∧ (src (r, x)).1 ∈ S := by
    intro x hx hx' hGx
    have hxl : x ≤ last K M := by omega
    have hz : x ≠ col M sgn j → board K M occ sgn r x = 0 := by
      intro hxc
      by_contra hb
      rcases tile_col hr hr'.ne (Nat.pos_of_ne_zero hb) with he | ⟨j', hj', he⟩
      · omega
      · rcases lt_or_gt_of_ne hxc with hlt | hlt
        · have := col_sep hj' hj (he ▸ hlt)
          omega
        · have := col_sep hj hj' (he ▸ hlt)
          omega
    have hx0 : board K M occ sgn r x = 0 := by
      by_cases hxc : x = col M sgn j
      · rw [hxc, h0]
      · exact hz hxc
    obtain ⟨hmem, hf⟩ := h.source (r, x) hr'.le hxl hGx hx0
    obtain ⟨_, hp⟩ := h.pos _ hmem
    have hvert : (src (r, x)).1.2 ≠ x := by
      intro he
      by_cases hxc : x = col M sgn j
      · subst hxc
        exact hne he
      rw [he] at hp
      by_cases hs0 : (src (r, x)).1.1 = 0 ∨ (src (r, x)).1.1 = last K M
      · rcases board_cases hp with ⟨_, h⟩ | ⟨_, h⟩ | ⟨i, _, _, h⟩ | ⟨j', hj', _, h⟩ |
          ⟨j', hj', i, hi, _, h⟩
        · omega
        · omega
        · omega
        · rcases lt_or_gt_of_ne hxc with hlt | hlt
          · have := col_sep hj' hj (h ▸ hlt)
            omega
          · have := col_sep hj hj' (h ▸ hlt)
            omega
        · rcases lt_or_gt_of_ne hxc with hlt | hlt
          · have := col_sep hj' hj (h ▸ hlt)
            omega
          · have := col_sep hj hj' (h ▸ hlt)
            omega
      · rw [not_or] at hs0
        rcases tile_col hs0.1 hs0.2 hp with h | ⟨j', hj', h⟩
        · omega
        · rcases lt_or_gt_of_ne hxc with hlt | hlt
          · have := col_sep hj' hj (h ▸ hlt)
            omega
          · have := col_sep hj hj' (h ▸ hlt)
            omega
    refine ⟨hxl, hx0, ?_⟩
    have hmid : (src (r, x)).1.1 = r → (src (r, x)).1.2 = mid M →
        (mid M < x → (src (r, x)).2 ≠ 3) ∧ (x < mid M → (src (r, x)).2 ≠ 2) := by
      intro e₁ e₂
      have e : src (r, x) = ((r, mid M), (src (r, x)).2) := Prod.ext (Prod.ext e₁ e₂) rfl
      have := hw _ (e ▸ hmem)
      exact ⟨fun hlt => this.1 (by omega), fun hlt => this.2 (by omega)⟩
    have hin : (src (r, x)).1.1 = r → (src (r, x)).1.2 ≠ mid M → (src (r, x)).1 ∈ S := by
      intro e₁ e₂
      rw [e₁] at hp
      rcases tile_col hr hr'.ne hp with h | ⟨j', hj', h⟩
      · exact absurd h e₂
      · exact Finset.mem_image.mpr ⟨j', Finset.mem_range.mpr hj', Prod.ext e₁.symm h.symm⟩
    rcases hf with ⟨_, he, _⟩ | ⟨_, he, _⟩ | ⟨hd, he, hl, _⟩ | ⟨hd, he, hl, _⟩
    · exact absurd he hvert
    · exact absurd he hvert
    · exact hin he fun hm => (hmid he hm).2 (hm ▸ hl) hd
    · exact hin he fun hm => (hmid he hm).1 (hm ▸ hl) hd
  have done : ∀ f : ℕ → ℕ, Function.Injective f ∨ Set.InjOn f (Finset.range (M + 1)) →
      (∀ s < M + 1, f s < col M sgn j + (M + 1) ∧ col M sgn j < f s + (M + 1) ∧ G (r, f s)) →
      False := by
    intro f hinj hf
    have := h.card S ((Finset.range (M + 1)).image fun s => (r, f s)) (by
      intro q hq
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨h₁, h₂, h₃⟩ := hf s (Finset.mem_range.mp hs)
      obtain ⟨h₄, h₅, h₆⟩ := near _ h₁ h₂ h₃
      exact ⟨hr'.le, h₄, h₃, h₅, h₆⟩)
    rw [Finset.card_image_of_injOn, Finset.card_range] at this
    · omega
    · intro s hs s' hs' he
      rcases hinj with hinj | hinj
      · exact hinj (Prod.mk.inj he).2
      · exact hinj hs hs' (Prod.mk.inj he).2
  obtain ⟨hmem, hf⟩ := h.source (r, col M sgn j) hr'.le (by dsimp only; omega) hG h0
  obtain ⟨_, hp⟩ := h.pos _ hmem
  -- The tile that fills the square is at least `M + 1` columns away.
  have far : (src (r, col M sgn j)).1.1 = r →
      (src (r, col M sgn j)).1.2 + (M + 1) ≤ col M sgn j ∨
        col M sgn j + (M + 1) ≤ (src (r, col M sgn j)).1.2 := by
    intro e
    rw [e] at hp
    rcases tile_col hr hr'.ne hp with he | ⟨j', hj', he⟩
    · omega
    · rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := col_sep hj' hj (he ▸ hlt)
        omega
      · have := col_sep hj hj' (he ▸ hlt)
        omega
  rcases hf with ⟨_, he, _⟩ | ⟨_, he, _⟩ | ⟨_, he, hl, hb⟩ | ⟨_, he, hl, hb⟩
  · exact hne he
  · exact hne he
  · have := far he
    dsimp only at hl hb
    refine done (fun s => col M sgn j + s) (.inl fun s s' he => by dsimp only at he; omega) ?_
    intro s hs
    refine ⟨by omega, by omega, ?_⟩
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · exact hG
    · exact hb _ (by omega) (by omega)
  · have := far he
    dsimp only at hl hb
    refine done (fun s => col M sgn j - s) (.inr ?_) ?_
    · intro s hs s' hs' he
      have := Finset.mem_range.mp hs
      have := Finset.mem_range.mp hs'
      dsimp only at he
      omega
    intro s hs
    refine ⟨by omega, by omega, ?_⟩
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · exact hG
    · exact hb _ (by omega) (by omega)

-- Some variable of each clause has its tile moved towards the column of the clause.
private theorem Played.clause (h : Played K M occ sgn G src ms) (ht : G (last K M, 2 * mid M))
    {j : ℕ} (hj : j < M)
    (hw : ∀ i < K, occ i j = true → ∀ d, ((2 * i + 1, mid M), d) ∈ ms →
      (mid M < col M sgn j → d ≠ 3) ∧ (col M sgn j < mid M → d ≠ 2)) : False := by
  classical
  have h₁ := last_eq K M
  have h₂ := pad_eq K M
  have h₃ := le_mid M
  have hc := col_bounds (sgn := sgn) hj
  obtain ⟨hGl, hv, hb⟩ := h.last_row ht hj
  -- Every filled square of the column is filled by a tile of the column.
  have vert : ∀ r, 0 < r → r ≤ last K M → G (r, col M sgn j) →
      board K M occ sgn r (col M sgn j) = 0 → (src (r, col M sgn j)).1.2 = col M sgn j := by
    intro r hr hr' hG h0
    rcases hr'.eq_or_lt with rfl | hlt
    · exact hv
    refine h.no_cross hj hr.ne' hlt hG h0 fun d hd => ?_
    obtain ⟨_, hp⟩ := h.pos _ hd
    rcases board_cases hp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨i, hi, h, _⟩ | ⟨j', hj', h, _⟩ |
      ⟨j', hj', i, hi, _, h⟩
    · dsimp only at h
      omega
    · dsimp only at h
      omega
    · dsimp only at h
      subst h
      refine hw i hi ?_ d hd
      by_contra ho
      have e : fil occ i j = 2 * i + 1 := by simp [fil, ho]
      rw [← e, board_fil hi hj] at h0
      omega
    · dsimp only at h
      omega
    · have := col_bounds (sgn := sgn) hj'
      dsimp only at h
      omega
  have tile : ∀ r, 0 < r → r ≤ last K M → G (r, col M sgn j) →
      board K M occ sgn r (col M sgn j) = 0 → (src (r, col M sgn j)).1 = (0, col M sgn j) ∨
        ∃ i < K, (src (r, col M sgn j)).1 = (fil occ i j, col M sgn j) := by
    intro r hr hr' hG h0
    have e := vert r hr hr' hG h0
    obtain ⟨_, hp⟩ := h.pos _ (h.source (r, col M sgn j) hr' (by dsimp only; omega) hG h0).1
    rw [e] at hp
    rcases tile_row hj hp with h | ⟨i, hi, h⟩
    · exact .inl (Prod.ext h e)
    · exact .inr ⟨i, hi, Prod.ext h e⟩
  let S : Finset (ℕ × ℕ) := (Finset.range K).image fun i => (fil occ i j, col M sgn j)
  have hS : ∑ p ∈ S, board K M occ sgn p.1 p.2 ≤ K := by
    refine (Finset.sum_le_card_nsmul S _ 1 fun p hp => ?_).trans ?_
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      exact (board_fil (Finset.mem_range.mp hi) hj).le
    · rw [smul_eq_mul, mul_one]
      exact Finset.card_image_le.trans (by simp)
  have empty : ∀ r, 0 < r → (∀ i < K, r ≠ fil occ i j) →
      board K M occ sgn r (col M sgn j) = 0 := by
    intro r hr hne
    by_contra hb
    rcases tile_row hj (Nat.pos_of_ne_zero hb) with h | ⟨i, hi, h⟩
    · omega
    · exact hne i hi h
  -- The padding rows are filled, as the last square is filled from above them.
  have hpad : ∀ x, 2 * K < x → x ≤ last K M → G (x, col M sgn j) ∧
      board K M occ sgn x (col M sgn j) = 0 := by
    intro x hx hx'
    refine ⟨hb x ?_ hx', empty x (by omega) fun i hi => ?_⟩
    · rcases tile _ (by omega) le_rfl hGl (board_last_row (by omega)) with h | ⟨i, hi, h⟩
      · rw [h]
        dsimp only
        omega
      · rw [h]
        have := fil_bounds occ i j
        dsimp only
        omega
    · have := fil_bounds occ i j
      omega
  -- The top tile fills one of them.
  obtain ⟨x, hx, hx', htop⟩ : ∃ x, 2 * K < x ∧ x ≤ last K M ∧
      (src (x, col M sgn j)).1 = (0, col M sgn j) := by
    by_contra hno
    have := h.card S ((Finset.Icc (2 * K + 1) (last K M)).image fun x => (x, col M sgn j)) (by
      intro q hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_Icc.mp hx
      obtain ⟨hG, h0⟩ := hpad x hx₁ hx₂
      refine ⟨hx₂, by dsimp only; omega, hG, h0, ?_⟩
      rcases tile x (by omega) hx₂ hG h0 with h | ⟨i, hi, h⟩
      · exact absurd ⟨x, hx₁, hx₂, h⟩ hno
      · rw [h]
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))
    rw [Finset.card_image_of_injective _ fun _ _ he => (Prod.mk.inj he).1, Nat.card_Icc] at this
    omega
  have hall : ∀ y, 0 < y → y ≤ last K M → G (y, col M sgn j) := by
    intro y hy hy'
    by_cases hyx : 2 * K < y
    · exact (hpad y hyx hy').1
    obtain ⟨hG, h0⟩ := hpad x hx hx'
    obtain ⟨_, hf⟩ := h.source (x, col M sgn j) hx' (by dsimp only; omega) hG h0
    rw [Fills, htop] at hf
    rcases hf with ⟨_, _, hl, _⟩ | ⟨_, _, _, hb⟩ | ⟨_, hl, _⟩ | ⟨_, hl, _⟩
    · dsimp only at hl
      omega
    · exact hb y hy (by dsimp only; omega)
    · dsimp only at hl
      omega
    · dsimp only at hl
      omega
  -- So the column holds more filled squares than its tiles can fill.
  let e : ℕ → ℕ := fun s => if s < K then 2 * s + 1 + (if occ s j then 0 else 1) else K + s + 1
  have he : ∀ s < K + pad K M + 1, 0 < e s ∧ e s ≤ last K M ∧ ∀ i < K, e s ≠ fil occ i j := by
    intro s hs
    simp only [e, fil]
    split
    · refine ⟨by omega, by split <;> omega, fun i hi heq => ?_⟩
      obtain rfl : s = i := by split at heq <;> split at heq <;> omega
      split at heq <;> omega
    · refine ⟨by omega, by omega, fun i hi heq => ?_⟩
      split at heq <;> omega
  have hinj : Function.Injective fun s => (e s, col M sgn j) := by
    intro s s' heq
    have := (Prod.mk.inj heq).1
    simp only [e] at this
    split at this <;> split at this <;> (try split at this) <;> (try split at this) <;> omega
  have hcard := h.card (insert (0, col M sgn j) S)
    ((Finset.range (K + pad K M + 1)).image fun s => (e s, col M sgn j)) (by
      intro q hq
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨h₁, h₂, h₃⟩ := he s (Finset.mem_range.mp hs)
      have hG := hall _ h₁ h₂
      have h0 := empty _ h₁ h₃
      refine ⟨h₂, by dsimp only; omega, hG, h0, ?_⟩
      rcases tile _ h₁ h₂ hG h0 with h | ⟨i, hi, h⟩
      · rw [h]
        exact Finset.mem_insert_self _ _
      · rw [h]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)))
  have hn : (0, col M sgn j) ∉ S := by
    intro hm
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    have := fil_bounds occ i j
    have := (Prod.mk.inj hi).1
    omega
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range, Finset.sum_insert hn] at hcard
  dsimp only at hcard
  rw [board_top hj] at hcard
  omega

private theorem grid_sound (h : ZhedFeasible (grid K M occ sgn)) :
    ∃ a : ℕ → Bool, ∀ j < M, ∃ i < K, occ i j = true ∧ a i = sgn j := by
  classical
  obtain ⟨G, src, ms, h, ht⟩ := played h
  refine ⟨fun i => decide (((2 * i + 1, mid M), 3) ∈ ms), fun j hj => ?_⟩
  by_contra hno
  refine h.clause ht hj fun i hi ho d hd => ?_
  have hne : decide (((2 * i + 1, mid M), 3) ∈ ms) ≠ sgn j := fun he => hno ⟨i, hi, ho, he⟩
  cases hs : sgn j
  · have hm : ((2 * i + 1, mid M), 3) ∈ ms := by
      rw [hs] at hne
      simpa using hne
    have := col_neg hj hs
    refine ⟨fun hlt => by omega, fun _ hd2 => ?_⟩
    have := List.inj_on_of_nodup_map h.nodup hd hm rfl
    rw [hd2] at this
    exact absurd (Prod.mk.inj this).2 (by decide)
  · have hm : ((2 * i + 1, mid M), 3) ∉ ms := by
      rw [hs] at hne
      simpa using hne
    have := col_pos hj hs
    exact ⟨fun _ hd3 => hm (hd3 ▸ hd), fun hlt => by omega⟩

end Sound


/-! ### Completeness of the reduction -/

section Complete

variable {K M : ℕ} {occ : ℕ → ℕ → Bool} {sgn : ℕ → Bool}

private theorem sq_down (r c s : ℕ) : sq (cell (r, c)) (dir 1) s = cell (r + s + 1, c) := by
  rw [dir_one]
  refine Prod.ext ?_ ?_ <;> simp only [sq, cell] <;> omega

private theorem sq_right (r c s : ℕ) : sq (cell (r, c)) (dir 3) s = cell (r, c + s + 1) := by
  rw [dir_three]
  refine Prod.ext ?_ ?_ <;> simp only [sq, cell] <;> omega

private theorem sq_left {r c s : ℕ} (h : s < c) :
    sq (cell (r, c)) (dir 2) s = cell (r, c - (s + 1)) := by
  rw [dir_two]
  refine Prod.ext ?_ ?_ <;> simp only [sq, cell] <;> omega

-- What a block of moves fills from every larger set of squares is filled by the whole sequence.
private theorem run_block {n : ℕ} {w : ℕ × ℕ → ℕ} {F₁ F : List (ℤ × ℤ)} {q : ℤ × ℤ}
    (l₁ l l₂ : List ((ℕ × ℕ) × Fin 4)) (h : ∀ F, F₁ ⊆ F → q ∈ run n w F l) (hF : F₁ ⊆ F) :
    q ∈ run n w F (l₁ ++ (l ++ l₂)) := by
  rw [run_append, run_append]
  exact subset_run n w l₂ _ (h _ (List.Subset.trans hF (subset_run n w l₁ F)))

private theorem run_flatMap {n : ℕ} {w : ℕ × ℕ → ℕ} {F₁ F : List (ℤ × ℤ)} {q : ℤ × ℤ} {j : ℕ}
    {l : List ℕ} {f : ℕ → List ((ℕ × ℕ) × Fin 4)} (hj : j ∈ l)
    (h : ∀ F, F₁ ⊆ F → q ∈ run n w F (f j)) (hF : F₁ ⊆ F) : q ∈ run n w F (l.flatMap f) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hj
  rw [List.flatMap_append, List.flatMap_cons]
  exact run_block _ _ _ h hF

private theorem run_single {n : ℕ} {w : ℕ × ℕ → ℕ} {F : List (ℤ × ℤ)} {m : (ℕ × ℕ) × Fin 4} :
    run n w F [m] = move n F (cell m.1) (w m.1) (dir m.2) := rfl

private theorem move_far {n : ℕ} {F : List (ℤ × ℤ)} {p d : ℤ × ℤ} {k t : ℕ} (ht : t < n)
    (hb : onBoard n (sq p d t) = true) (hk : t + 1 ≤ k) : sq p d t ∈ move n F p k d :=
  move_reach ht hb ((Finset.card_filter_le _ _).trans (by simpa using hk))

-- The number of unfilled squares of column `c` in the rows `1, …, L`.
private def free (L c : ℕ) (F : List (ℤ × ℤ)) : ℕ :=
  ((Finset.Icc 1 L).filter fun x => cell (x, c) ∉ F).card

-- A tile numbered `1` that moves down fills a square, while the last row is not reached.
private theorem free_move {n L r c : ℕ} {F : List (ℤ × ℤ)} (hL : L < n) (hc : c < n) (hr : r < L)
    (h : cell (L, c) ∉ move n F (cell (r, c)) 1 (dir 1)) :
    free L c (move n F (cell (r, c)) 1 (dir 1)) + 1 ≤ free L c F := by
  classical
  have hex : ∃ s, r + s + 1 ≤ L ∧ cell (r + s + 1, c) ∉ F :=
    ⟨L - r - 1, by omega, by
      rw [show r + (L - r - 1) + 1 = L by omega]
      exact fun hF => h (subset_move _ _ _ _ _ hF)⟩
  obtain ⟨hs, hsF⟩ := Nat.find_spec hex
  have hmin := fun s => Nat.find_min (H := hex) (m := s)
  generalize Nat.find hex = s at hs hsF hmin
  have hmem : cell (r + s + 1, c) ∈ move n F (cell (r, c)) 1 (dir 1) := by
    rw [← sq_down]
    refine move_reach (by omega) (by rw [sq_down]; exact onBoard_cell (by omega) hc) ?_
    refine (Finset.card_le_card (t := {s}) fun u hu => ?_).trans (by simp)
    obtain ⟨hu, huF⟩ := Finset.mem_filter.mp hu
    rw [sq_down] at huF
    have := Finset.mem_range.mp hu
    rw [Finset.mem_singleton]
    by_contra hne
    exact hmin u (by omega) ⟨by omega, huF⟩
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => ?_).mpr ?_)
  · obtain ⟨hx, hxF⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx, fun hF => hxF (subset_move _ _ _ _ _ hF)⟩
  · exact ⟨r + s + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hs⟩, hsF⟩,
      fun hx => (Finset.mem_filter.mp hx).2 hmem⟩

private theorem free_run {n L c : ℕ} {w : ℕ × ℕ → ℕ} (hL : L < n) (hc : c < n) (l : List ℕ) :
    ∀ F, (∀ r ∈ l, r < L ∧ w (r, c) = 1) →
      cell (L, c) ∉ run n w F (l.map fun r => ((r, c), 1)) →
      free L c (run n w F (l.map fun r => ((r, c), 1))) + l.length ≤ free L c F := by
  induction l with
  | nil => exact fun F _ _ => le_rfl
  | cons r l ih =>
    intro F hl h
    obtain ⟨hr, hw⟩ := hl r List.mem_cons_self
    have e : run n w F ((r :: l).map fun r => ((r, c), 1)) =
        run n w (move n F (cell (r, c)) 1 (dir 1)) (l.map fun r => ((r, c), 1)) := by
      rw [← hw]
      rfl
    rw [e] at h ⊢
    have h₁ := ih _ (fun r hr => hl r (List.mem_cons_of_mem _ hr)) h
    have h₂ := free_move hL hc hr fun hF => h (subset_run _ _ _ _ hF)
    rw [List.length_cons]
    omega

-- The moves in the column of a clause: the fillers, and then the top tile, all of them down.
private def colMoves (K M : ℕ) (occ : ℕ → ℕ → Bool) (sgn : ℕ → Bool) (j : ℕ) :
    List ((ℕ × ℕ) × Fin 4) :=
  ((List.range K).map fun i => fil occ i j).map (fun r => ((r, col M sgn j), 1)) ++
    [((0, col M sgn j), 1)]

private theorem col_run {n : ℕ} {w : ℕ × ℕ → ℕ} (hn : n = last K M + 1)
    (hw : ∀ r c, r ≤ last K M → c ≤ last K M → w (r, c) = board K M occ sgn r c)
    {i j : ℕ} (hi : i < K) (hj : j < M) (ho : occ i j = true) {F : List (ℤ × ℤ)}
    (hF : ∀ i < K, cell (fil occ i j, col M sgn j) ∈ F)
    (hiF : cell (2 * i + 1, col M sgn j) ∈ F) :
    cell (last K M, col M sgn j) ∈ run n w F (colMoves K M occ sgn j) := by
  classical
  have h₁ := last_eq K M
  have h₂ := pad_eq K M
  have hc := col_bounds (sgn := sgn) hj
  have hm := le_mid M
  rw [colMoves, run_append]
  set F' := run n w F (((List.range K).map fun i => fil occ i j).map
    fun r => ((r, col M sgn j), 1)) with hF'
  by_cases h : cell (last K M, col M sgn j) ∈ F'
  · exact subset_run _ _ _ _ h
  have hfree := free_run (n := n) (L := last K M) (c := col M sgn j) (w := w) (by omega) (by omega)
    ((List.range K).map fun i => fil occ i j) F (fun r hr => by
      obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hr
      have hi' := List.mem_range.mp hi'
      have := fil_bounds occ i' j
      exact ⟨by omega, by rw [hw _ _ (by omega) (by omega), board_fil hi' hj]⟩) h
  rw [List.length_map, List.length_range, ← hF'] at hfree
  have hfilled : free (last K M) (col M sgn j) F + (K + 1) ≤ last K M := by
    let T : Finset ℕ := insert (2 * i + 1) ((Finset.range K).image fun i => fil occ i j)
    have hT : T.card = K + 1 := by
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn, Finset.card_range]
      · intro a _ b _ hab
        have := fil_bounds occ a j
        have := fil_bounds occ b j
        dsimp only at hab
        omega
      · intro hmem
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
        have := fil_bounds occ a j
        obtain rfl : a = i := by omega
        simp [fil, ho] at ha
    have hTs : T ⊆ Finset.Icc 1 (last K M) := by
      intro x hx
      rw [Finset.mem_Icc]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · omega
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        have := fil_bounds occ a j
        have := Finset.mem_range.mp ha
        omega
    have hle : free (last K M) (col M sgn j) F ≤ (Finset.Icc 1 (last K M) \ T).card := by
      refine Finset.card_le_card fun x hx => ?_
      obtain ⟨hx, hxF⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_sdiff.mpr ⟨hx, fun hxT => hxF ?_⟩
      rcases Finset.mem_insert.mp hxT with rfl | hxT
      · exact hiF
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxT
        exact hF a (Finset.mem_range.mp ha)
    rw [Finset.card_sdiff_of_subset hTs, Nat.card_Icc, hT] at hle
    omega
  rw [run_single]
  dsimp only
  rw [hw _ _ (Nat.zero_le _) (by omega), board_top hj]
  have e : cell (last K M, col M sgn j) = sq (cell (0, col M sgn j)) (dir 1) (last K M - 1) := by
    rw [sq_down, show 0 + (last K M - 1) + 1 = last K M by omega]
  rw [e]
  refine move_reach (by omega) (by rw [← e]; exact onBoard_cell (by omega) (by omega)) ?_
  refine le_trans (Finset.card_le_card_of_injOn (t := (Finset.Icc 1 (last K M)).filter
    fun x => cell (x, col M sgn j) ∉ F') (fun s => s + 1) (fun s hs => ?_)
    fun s _ s' _ hss => by dsimp only at hss; omega) (show free _ _ F' ≤ _ by omega)
  obtain ⟨hs, hsF⟩ := Finset.mem_filter.mp hs
  rw [sq_down, Nat.zero_add] at hsF
  have := Finset.mem_range.mp hs
  change s + 1 ∈ _
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hsF⟩

-- The winning moves of a satisfying assignment `a`.
private def wins (K M : ℕ) (occ : ℕ → ℕ → Bool) (sgn : ℕ → Bool) (a : ℕ → Bool) :
    List ((ℕ × ℕ) × Fin 4) :=
  ((List.range K).map fun i => ((2 * i + 1, mid M), if a i then 3 else 2)) ++
    ([((0, mid M), 1)] ++ ((List.range M).flatMap (colMoves K M occ sgn) ++ [((last K M, 0), 3)]))

private theorem mem_colMoves {j : ℕ} {m : (ℕ × ℕ) × Fin 4} (h : m ∈ colMoves K M occ sgn j) :
    m.1.2 = col M sgn j ∧ m.1.1 ≤ 2 * K ∧ (m.1.1 = 0 ∨ ∃ i < K, m.1.1 = fil occ i j) := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    have hi := List.mem_range.mp hi
    have := fil_bounds occ i j
    exact ⟨rfl, by dsimp only; omega, .inr ⟨i, hi, rfl⟩⟩
  · rw [List.mem_singleton.mp h]
    exact ⟨rfl, Nat.zero_le _, .inl rfl⟩

private theorem nodup_colMoves (j : ℕ) : ((colMoves K M occ sgn j).map Prod.fst).Nodup := by
  rw [colMoves, List.map_append, List.map_map, List.map_map, List.nodup_append]
  refine ⟨List.Nodup.map_on (fun a _ b _ hab => ?_) List.nodup_range, by simp, ?_⟩
  · have := fil_bounds occ a j
    have := fil_bounds occ b j
    have := (Prod.mk.inj hab).1
    dsimp only at this
    omega
  · intro p hp q hq hpq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq
    rw [hq] at hpq
    have := fil_bounds occ i j
    have := (Prod.mk.inj hpq).1
    dsimp only at this
    omega

private theorem nodup_wins (a : ℕ → Bool) : ((wins K M occ sgn a).map Prod.fst).Nodup := by
  have h₁ := last_eq K M
  have hm := le_mid M
  have hflat : (((List.range M).flatMap (colMoves K M occ sgn)).map Prod.fst).Nodup := by
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun j _ => nodup_colMoves j, ?_⟩
    refine List.Pairwise.imp_of_mem (fun {j j'} hj hj' hne => ?_) List.nodup_range
    rw [Function.onFun, List.disjoint_left]
    intro p hp hp'
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
    obtain ⟨m', hm', he⟩ := List.mem_map.mp hp'
    refine hne (col_inj (sgn := sgn) (List.mem_range.mp hj) (List.mem_range.mp hj') ?_)
    rw [← (mem_colMoves hm).1, ← (mem_colMoves hm').1, he]
  have hcol : ∀ p ∈ ((List.range M).flatMap (colMoves K M occ sgn)).map Prod.fst,
      p.2 ≠ mid M ∧ p.1 ≤ 2 * K := by
    intro p hp
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
    obtain ⟨j, hj, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨e, hr, _⟩ := mem_colMoves hm
    have := col_bounds (sgn := sgn) (List.mem_range.mp hj)
    exact ⟨by omega, hr⟩
  simp only [wins, List.map_append, List.map_cons, List.map_nil, List.map_map]
  rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨List.Nodup.map_on (fun a _ b _ hab => ?_) List.nodup_range,
    ⟨by simp, ⟨hflat, by simp, ?_⟩, ?_⟩, ?_⟩
  · have := (Prod.mk.inj hab).1
    omega
  · intro p hp q hq hpq
    rw [List.mem_singleton] at hq
    have := (hcol p hp).2
    rw [hpq, hq] at this
    dsimp only at this
    omega
  · intro p hp q hq hpq
    rw [List.mem_singleton] at hp
    rw [← hpq, hp] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact (hcol _ hq).1 rfl
    · have := (Prod.mk.inj (List.mem_singleton.mp hq)).1
      omega
  · intro p hp q hq hpq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    rw [← hpq] at hq
    dsimp only [Function.comp_apply] at hq
    rcases List.mem_append.mp hq with hq | hq
    · have := (Prod.mk.inj (List.mem_singleton.mp hq)).1
      omega
    rcases List.mem_append.mp hq with hq | hq
    · exact (hcol _ hq).1 rfl
    · have := (Prod.mk.inj (List.mem_singleton.mp hq)).2
      omega

private theorem wins_pos (a : ℕ → Bool) : ∀ m ∈ wins K M occ sgn a,
    m.1.1 ≤ last K M ∧ m.1.2 ≤ last K M ∧ 0 < board K M occ sgn m.1.1 m.1.2 := by
  have h₁ := last_eq K M
  have h₂ := pad_eq K M
  have hm := le_mid M
  intro m h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    have hi := List.mem_range.mp hi
    dsimp only
    rw [board_wire hi]
    omega
  rcases List.mem_append.mp h with h | h
  · rw [List.mem_singleton.mp h]
    dsimp only
    rw [board_top_mid]
    omega
  rcases List.mem_append.mp h with h | h
  · obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp h
    have hj := List.mem_range.mp hj
    obtain ⟨e, hr, h⟩ := mem_colMoves h
    have := col_bounds (sgn := sgn) hj
    refine ⟨by omega, by omega, ?_⟩
    rw [e]
    rcases h with h | ⟨i, hi, h⟩
    · rw [h, board_top hj]
      omega
    · rw [h, board_fil hi hj]
      exact Nat.one_pos
  · rw [List.mem_singleton.mp h]
    dsimp only
    rw [board_last]
    exact ⟨le_rfl, Nat.zero_le _, Nat.mul_pos (Nat.succ_pos _) (by omega)⟩

private theorem grid_complete {a : ℕ → Bool}
    (ha : ∀ j < M, ∃ i < K, occ i j = true ∧ a i = sgn j) :
    ZhedFeasible (grid K M occ sgn) := by
  classical
  have h₁ := last_eq K M
  have h₂ := pad_eq K M
  have h₃ := le_mid M
  have h₄ := lastTile_eq M
  refine ⟨wins K M occ sgn a, nodup_wins a, fun m hm => ?_, ?_⟩
  · obtain ⟨hr, hc, hp⟩ := wins_pos a m hm
    rwa [entry_grid (by omega) (by omega)]
  rw [play_eq, size_grid]
  change cell (last K M, 2 * mid M) ∈ _
  set w : ℕ × ℕ → ℕ := fun p => entry (grid K M occ sgn) p.1 p.2 with hwdef
  have hw : ∀ r c, r ≤ last K M → c ≤ last K M → w (r, c) = board K M occ sgn r c :=
    fun r c hr hc => entry_grid (by omega) (by omega)
  set F₀ := initialFilled (grid K M occ sgn) with hF₀
  rw [wins, run_append]
  set F₁ := run (last K M + 1) w F₀
    ((List.range K).map fun i => ((2 * i + 1, mid M), if a i then 3 else 2)) with hF₁
  have h01 : F₀ ⊆ F₁ := subset_run _ _ _ _
  -- The tile of variable `i` fills its row on the side of its value.
  have cross : ∀ i < K, ∀ j < M, a i = sgn j → cell (2 * i + 1, col M sgn j) ∈ F₁ := by
    intro i hi j hj hij
    have hc := col_bounds (sgn := sgn) hj
    rw [hF₁, List.map_eq_flatMap]
    refine run_flatMap (F₁ := F₀) (List.mem_range.mpr hi) (fun F _ => ?_) (List.Subset.refl _)
    rw [run_single]
    dsimp only
    rw [hw _ _ (by omega) (by omega), board_wire hi]
    cases hs : sgn j
    · have hcn := col_neg hj hs
      have hm := mul_le_mid hj
      have hp := le_mul_succ j M
      rw [hij, hs]
      have e : cell (2 * i + 1, col M sgn j) =
          sq (cell (2 * i + 1, mid M)) (dir 2) (mid M - col M sgn j - 1) := by
        rw [sq_left (by omega)]
        congr 2
        omega
      simp only [Bool.false_eq_true, ite_false]
      rw [e]
      exact move_far (by omega) (by rw [← e]; exact onBoard_cell (by omega) (by omega)) (by omega)
    · have hcp := col_pos hj hs
      have hp := le_mul_succ j M
      rw [hij, hs]
      have e : cell (2 * i + 1, col M sgn j) =
          sq (cell (2 * i + 1, mid M)) (dir 3) (col M sgn j - mid M - 1) := by
        rw [sq_right]
        congr 2
        omega
      simp only [ite_true]
      rw [e]
      exact move_far (by omega) (by rw [← e]; exact onBoard_cell (by omega) (by omega)) (by omega)
  have fillers : ∀ i < K, ∀ j < M, cell (fil occ i j, col M sgn j) ∈ F₀ := by
    intro i hi j hj
    have hc := col_bounds (sgn := sgn) hj
    have := fil_bounds occ i j
    rw [hF₀, mem_initialFilled, size_grid]
    refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
    dsimp only
    rw [entry_grid (by omega) (by omega), board_fil hi hj]
    exact Nat.one_pos
  rw [← List.append_assoc, run_append]
  set F₂ := run (last K M + 1) w F₁
    ([((0, mid M), 1)] ++ (List.range M).flatMap (colMoves K M occ sgn)) with hF₂
  have hmid : cell (last K M, mid M) ∈ F₂ := by
    rw [hF₂, run_append]
    refine subset_run _ _ _ _ ?_
    rw [run_single]
    dsimp only
    rw [hw _ _ (by omega) (by omega), board_top_mid]
    have e : cell (last K M, mid M) = sq (cell (0, mid M)) (dir 1) (last K M - 1) := by
      rw [sq_down, show 0 + (last K M - 1) + 1 = last K M by omega]
    rw [e]
    exact move_far (by omega) (by rw [← e]; exact onBoard_cell (by omega) (by omega)) (by omega)
  have hcols : ∀ j < M, cell (last K M, col M sgn j) ∈ F₂ := by
    intro j hj
    obtain ⟨i, hi, ho, hij⟩ := ha j hj
    rw [hF₂, run_append]
    refine run_flatMap (F₁ := F₁) (List.mem_range.mpr hj) (fun F hF => ?_) (subset_run _ _ _ _)
    exact col_run rfl hw hi hj ho (fun i' hi' => hF (h01 (fillers i' hi' j hj)))
      (hF (cross i hi j hj hij))
  rw [run_single]
  dsimp only
  rw [hw _ _ le_rfl (Nat.zero_le _), board_last]
  have e : cell (last K M, 2 * mid M) = sq (cell (last K M, 0)) (dir 3) (2 * mid M - 1) := by
    rw [sq_right, show 0 + (2 * mid M - 1) + 1 = 2 * mid M by omega]
  rw [e]
  refine move_reach (by omega) (by rw [← e]; exact onBoard_cell (by omega) (by omega)) ?_
  let T : Finset ℕ := insert (mid M - 1) ((Finset.range M).image fun j => col M sgn j - 1)
  have hT : T.card = M + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn, Finset.card_range]
    · intro j hj j' hj' hjj
      have hj := Finset.mem_range.mp hj
      have hj' := Finset.mem_range.mp hj'
      have := col_bounds (sgn := sgn) hj
      have := col_bounds (sgn := sgn) hj'
      dsimp only at hjj
      exact col_inj (sgn := sgn) hj hj' (by omega)
    · intro hmem
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hmem
      have := col_bounds (sgn := sgn) (Finset.mem_range.mp hj)
      omega
  have hTs : T ⊆ Finset.range (2 * mid M - 1 + 1) := by
    intro x hx
    rw [Finset.mem_range]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · omega
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have := col_bounds (sgn := sgn) (Finset.mem_range.mp hj)
      omega
  refine (Finset.card_le_card (t := Finset.range (2 * mid M - 1 + 1) \ T) fun s hs => ?_).trans ?_
  · obtain ⟨hs, hsF⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_sdiff.mpr ⟨hs, fun hsT => hsF ?_⟩
    rw [sq_right, Nat.zero_add]
    rcases Finset.mem_insert.mp hsT with rfl | hsT
    · rw [show mid M - 1 + 1 = mid M by omega]
      exact hmid
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hsT
      have hj := Finset.mem_range.mp hj
      have := col_bounds (sgn := sgn) hj
      rw [show col M sgn j - 1 + 1 = col M sgn j by omega]
      exact hcols j hj
  · rw [Finset.card_sdiff_of_subset hTs, Finset.card_range, hT]
    omega

end Complete


/-! ### Polynomial-time maps -/

section Poly

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem raw_eq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a = g a)) :=
  (hf.pair hg).comp (g := fun p : ℕ × ℕ => decide (p.1 = p.2)) PolyRaw.natEq

private theorem raw_lt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a < g a)) :=
  (hf.pair hg).comp (g := fun p : ℕ × ℕ => decide (p.1 < p.2)) PolyRaw.natLt

private theorem raw_not {p : α → Bool} (hp : PolyRaw p) : PolyRaw (fun a => !p a) :=
  hp.boolOp (fun b _ => !b) hp

private theorem raw_and {p q : α → Bool} (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw (fun a => p a && q a) := hp.boolOp (· && ·) hq

private theorem raw_or {p q : α → Bool} (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw (fun a => p a || q a) := hp.boolOp (· || ·) hq

private theorem raw_any {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun x : α × β => p x.1 x.2) : PolyRaw (fun a => (l a).any (p a)) := by
  have h : PolyRaw fun a => (l a).flatMap fun b => if p a b then [true] else [] :=
    PolyRaw.listFlatMap (f := fun a b => if p a b then [true] else []) hl
      (hp.ite (PolyRaw.const [true]) (PolyRaw.const []))
  refine (raw_lt (PolyRaw.const 0) (h.comp PolyRaw.length)).congr fun a => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.length_pos_iff_exists_mem, List.any_eq_true]
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨x, b, hb, hx⟩
    refine ⟨b, hb, ?_⟩
    by_contra hn
    simp [hn] at hx
  · rintro ⟨b, hb, hx⟩
    exact ⟨true, b, hb, by simp [hx]⟩

private theorem raw_all {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun x : α × β => p x.1 x.2) : PolyRaw (fun a => (l a).all (p a)) :=
  (raw_not (raw_any (p := fun a b => !p a b) hl (raw_not hp))).congr fun a => by
    simp [List.all_eq_not_any_not]

private theorem raw_filter {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun x : α × β => p x.1 x.2) : PolyRaw (fun a => (l a).filter (p a)) := by
  have h : PolyRaw fun a => (l a).flatMap fun b => if p a b then [b] else [] :=
    PolyRaw.listFlatMap (f := fun a b => if p a b then [b] else []) hl
      (hp.ite PolyRaw.snd.singleton (PolyRaw.const []))
  refine h.congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons b l ih => rw [List.flatMap_cons, ih, List.filter_cons]; split <;> simp

omit [BitstringEncoding β] in
private theorem take_eq (k : ℕ) (l : List β) : ∀ n, n ≤ k →
    ((l.zipIdx n).flatMap fun x => if decide (x.2 < k) then [x.1] else []) = l.take (k - n) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    intro n hn
    rw [List.zipIdx_cons, List.flatMap_cons]
    by_cases h : n < k
    · obtain ⟨m, hm⟩ : ∃ m, k - n = m + 1 := ⟨k - n - 1, by omega⟩
      have hm' : k - (n + 1) = m := by omega
      rw [ih (n + 1) h, hm, hm', List.take_succ_cons]
      simp [h]
    · obtain rfl : n = k := by omega
      rw [Nat.sub_self, List.take_zero]
      simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
      refine ⟨by simp, fun x hx => ?_⟩
      have := List.le_snd_of_mem_zipIdx hx
      have : ¬ x.2 < n := by omega
      simp [this]

private theorem raw_take {l : α → List β} {k : α → ℕ} (hl : PolyRaw l) (hk : PolyRaw k) :
    PolyRaw (fun a => (l a).take (k a)) := by
  have h : PolyRaw fun a => ((l a).zipIdx).flatMap fun x =>
      if decide (x.2 < k a) then [x.1] else [] :=
    PolyRaw.listFlatMapIdx (f := fun a x => if decide (x.2 < k a) then [x.1] else []) hl
      ((raw_lt (PolyRaw.snd.comp PolyRaw.snd) (PolyRaw.fst.comp hk)).ite
        (PolyRaw.snd.comp PolyRaw.fst).singleton (PolyRaw.const []))
  exact h.congr fun a => take_eq (k a) (l a) 0 (Nat.zero_le _)

-- A left fold whose step lengthens the accumulator by at most a polynomial in the length of
-- the element is polynomial-time.
private theorem raw_foldl {f : β × α → β} (hf : PolyRaw f) (q : Polynomial ℕ)
    (hq : ∀ c a, (bitEncode (f (c, a))).length ≤
      (bitEncode c).length + q.eval (bitEncode a).length) :
    PolyRaw (fun p : β × List α => p.2.foldl (fun c a => f (c, a)) p.1) := by
  refine PolyRaw.foldl hf (Polynomial.X + Polynomial.X * q) fun c l => ?_
  have key : ∀ (l : List α) (c : β) (N : ℕ), (bitEncode l).length ≤ N →
      (bitEncode (l.foldl (fun c a => f (c, a)) c)).length ≤
        (bitEncode c).length + l.length * q.eval N := by
    intro l
    induction l with
    | nil => intro c N _; simp
    | cons a l ih =>
      intro c N hN
      rw [PolyRaw.encode_cons, List.length_append, length_delimit] at hN
      have h₁ := ih (f (c, a)) N (by omega)
      have h₂ := hq c a
      have h₃ : q.eval (bitEncode a).length ≤ q.eval N :=
        MetaMathlibExt.TM2Composition.eval_mono q (by omega)
      rw [List.foldl_cons, List.length_cons, Nat.succ_mul]
      omega
  have hl := PolyRaw.length_le_encode_list l
  have hN : (bitEncode (c, l)).length = 2 * (bitEncode c).length + 1 + (bitEncode l).length := by
    rw [PolyRaw.encode_pair, List.length_append, length_delimit]
  refine (key l c (bitEncode (c, l)).length (by omega)).trans ?_
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul]
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (by omega))

private theorem raw_getD {l : α → List β} {k : α → ℕ} (hl : PolyRaw l) (hk : PolyRaw k) (d : β) :
    PolyRaw (fun a => (l a).getD (k a) d) := by
  have h := raw_foldl (f := fun p : β × β => p.2) PolyRaw.snd Polynomial.X fun c a => by
    rw [Polynomial.eval_X]
    exact Nat.le_add_left _ _
  refine (((PolyRaw.const d).pair ((hl.pair hk).comp PolyRaw.dropTakeOne)).comp h).congr
    fun a => ?_
  dsimp only
  generalize k a = m
  induction l a generalizing m with
  | nil => simp
  | cons b l ih =>
    cases m with
    | zero => simp
    | succ m => simpa using ih m

private theorem raw_bound {g : α → β} (h : PolyRaw g) :
    ∃ q : Polynomial ℕ, ∀ a, (bitEncode (g a)).length ≤ q.eval (bitEncode a).length := by
  obtain ⟨F, hF, hFe⟩ := h
  obtain ⟨q, hq⟩ := hF.length_bound
  exact ⟨q, fun a => hFe a ▸ hq _⟩

private theorem encode_sublist {l m : List α} (h : l.Sublist m) :
    (bitEncode l).length ≤ (bitEncode m).length := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    rw [PolyRaw.encode_cons, List.length_append]
    omega
  | cons_cons a _ ih =>
    rw [PolyRaw.encode_cons, PolyRaw.encode_cons, List.length_append, List.length_append]
    omega

end Poly


/-! ### Membership in NP -/

section Mem

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

-- A certificate lists the moves, with the direction written as two bits.
private abbrev Cert := List ((ℕ × ℕ) × (Bool × Bool))

private def tag (d : Bool × Bool) : Fin 4 :=
  if d.1 then (if d.2 then 3 else 2) else (if d.2 then 1 else 0)

private def untag (d : Fin 4) : Bool × Bool := (decide (2 ≤ d.val), decide (d.val % 2 = 1))

private theorem tag_untag : ∀ d, tag (untag d) = d := by decide

-- The square at distance `s + 1` from `p` in the direction `d`, if it is on the board.
private def step (n : ℕ) (p : ℕ × ℕ) (d : Bool × Bool) (s : ℕ) : List (ℕ × ℕ) :=
  if d.1 then
    (if d.2 then (if decide (p.2 + s + 1 < n) then [(p.1, p.2 + s + 1)] else [])
    else (if decide (s < p.2) then [(p.1, p.2 - (s + 1))] else []))
  else
    (if d.2 then (if decide (p.1 + s + 1 < n) then [(p.1 + s + 1, p.2)] else [])
    else (if decide (s < p.1) then [(p.1 - (s + 1), p.2)] else []))

private def rayN (n : ℕ) (p : ℕ × ℕ) (d : Bool × Bool) : List (ℕ × ℕ) :=
  (List.range n).flatMap (step n p d)

private theorem sq_up {r c s : ℕ} (h : s < r) :
    sq (cell (r, c)) (dir 0) s = cell (r - (s + 1), c) := by
  rw [dir_zero]
  refine Prod.ext ?_ ?_ <;> simp only [sq, cell] <;> omega

private theorem step_eq {n : ℕ} {p : ℕ × ℕ} {d : Bool × Bool} {s : ℕ} (hr : p.1 < n)
    (hc : p.2 < n) : (if onBoard n (sq (cell p) (dir (tag d)) s) then
      [sq (cell p) (dir (tag d)) s] else []) = (step n p d s).map cell := by
  obtain ⟨r, c⟩ := p
  obtain ⟨b, b'⟩ := d
  dsimp only at hr hc
  cases b <;> cases b'
  · change (if onBoard n (sq (cell (r, c)) (dir 0) s) then [sq (cell (r, c)) (dir 0) s] else []) =
      (if decide (s < r) then [(r - (s + 1), c)] else []).map cell
    by_cases h : s < r
    · rw [sq_up h, onBoard_cell (by omega) hc]
      simp [h]
    · have hb : onBoard n (sq (cell (r, c)) (dir 0) s) = false := by
        rw [Bool.eq_false_iff]
        intro hb
        rw [onBoard_iff, dir_zero] at hb
        simp only [sq, cell] at hb
        omega
      simp [hb, h]
  · change (if onBoard n (sq (cell (r, c)) (dir 1) s) then [sq (cell (r, c)) (dir 1) s] else []) =
      (if decide (r + s + 1 < n) then [(r + s + 1, c)] else []).map cell
    rw [sq_down]
    by_cases h : r + s + 1 < n
    · rw [onBoard_cell h hc]
      simp [h]
    · have hb : onBoard n (cell (r + s + 1, c)) = false := by
        rw [Bool.eq_false_iff]
        intro hb
        rw [onBoard_iff] at hb
        simp only [cell] at hb
        omega
      simp [hb, h]
  · change (if onBoard n (sq (cell (r, c)) (dir 2) s) then [sq (cell (r, c)) (dir 2) s] else []) =
      (if decide (s < c) then [(r, c - (s + 1))] else []).map cell
    by_cases h : s < c
    · rw [sq_left h, onBoard_cell hr (by omega)]
      simp [h]
    · have hb : onBoard n (sq (cell (r, c)) (dir 2) s) = false := by
        rw [Bool.eq_false_iff]
        intro hb
        rw [onBoard_iff, dir_two] at hb
        simp only [sq, cell] at hb
        omega
      simp [hb, h]
  · change (if onBoard n (sq (cell (r, c)) (dir 3) s) then [sq (cell (r, c)) (dir 3) s] else []) =
      (if decide (c + s + 1 < n) then [(r, c + s + 1)] else []).map cell
    rw [sq_right]
    by_cases h : c + s + 1 < n
    · rw [onBoard_cell hr h]
      simp [h]
    · have hb : onBoard n (cell (r, c + s + 1)) = false := by
        rw [Bool.eq_false_iff]
        intro hb
        rw [onBoard_iff] at hb
        simp only [cell] at hb
        omega
      simp [hb, h]

private theorem filter_map_eq {α β : Type} (f : ℕ → α) (P : α → Bool) (g : ℕ → List β) (h : β → α)
    (H : ∀ s, (if P (f s) then [f s] else []) = (g s).map h) (l : List ℕ) :
    (l.map f).filter P = (l.flatMap g).map h := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [List.map_cons, List.filter_cons, List.flatMap_cons, List.map_append, ← H, ← ih]
    split <;> rfl

private theorem ray_eq {n : ℕ} {p : ℕ × ℕ} {d : Bool × Bool} (hr : p.1 < n) (hc : p.2 < n) :
    ray n (cell p) (dir (tag d)) = (rayN n p d).map cell :=
  filter_map_eq (sq (cell p) (dir (tag d))) (onBoard n) (step n p d) cell
    (fun _ => step_eq hr hc) (List.range n)

private abbrev CellPos := ℕ × ℕ

private def same (p q : CellPos) : Bool := decide (p.1 = q.1) && decide (p.2 = q.2)

private theorem same_iff {p q : CellPos} : same p q = true ↔ p = q := by
  simp [same, Prod.ext_iff]

private def moveN (n : ℕ) (F : List (ℕ × ℕ)) (p : ℕ × ℕ) (k : ℕ) (d : Bool × Bool) :
    List (ℕ × ℕ) :=
  F ++ ((rayN n p d).filter fun q => !F.any fun q' => same q' q).take k

private theorem move_eq {n k : ℕ} {p : ℕ × ℕ} {d : Bool × Bool} (hr : p.1 < n) (hc : p.2 < n)
    {F : List (ℤ × ℤ)} {F' : List (ℕ × ℕ)} (h : ∀ q, q ∈ F ↔ q ∈ F'.map cell) :
    ∀ q, q ∈ move n F (cell p) k (dir (tag d)) ↔ q ∈ (moveN n F' p k d).map cell := by
  intro q
  have e : ((fun q => decide (q ∉ F)) ∘ cell) = fun q => !F'.any fun q' => same q' q := by
    funext q'
    rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_eq, h,
      List.mem_map_of_injective fun _ _ => cell_inj, Bool.not_eq_true', ← Bool.not_eq_true,
      List.any_eq_true]
    exact not_congr ⟨fun hq => ⟨q', hq, same_iff.mpr rfl⟩, fun ⟨_, ha, hs⟩ => same_iff.mp hs ▸ ha⟩
  rw [move, moveN, List.map_append, List.mem_append, List.mem_append, h, ray_eq hr hc,
    List.filter_map, e, List.map_take]

-- One step of the verifier: a move from the filled squares `x.1`.
private def turn (x : List (ℕ × ℕ) × (ZhedInstance × ((ℕ × ℕ) × (Bool × Bool)))) :
    List (ℕ × ℕ) :=
  moveN x.2.1.1.length x.1 x.2.2.1 (entry x.2.1 x.2.2.1.1 x.2.2.1.2) x.2.2.2

private def initN (i : ZhedInstance) : List (ℕ × ℕ) :=
  (List.range i.1.length).flatMap fun r =>
    ((List.range i.1.length).filter fun c => decide (0 < entry i r c)).map fun c => (r, c)

private def playN (i : ZhedInstance) (c : Cert) : List (ℕ × ℕ) :=
  (c.map fun m => (i, m)).foldl (fun F a => turn (F, a)) (initN i)

private theorem init_iff {i : ZhedInstance} (q : ℤ × ℤ) :
    q ∈ initialFilled i ↔ q ∈ (initN i).map cell := by
  have hN : ∀ q', q' ∈ initN i ↔ q'.1 < size i ∧ q'.2 < size i ∧ 0 < entry i q'.1 q'.2 := by
    rintro ⟨r, c⟩
    simp only [initN, size, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨r', hr, c', ⟨hc, he⟩, rfl, rfl⟩
      exact ⟨hr, hc, he⟩
    · rintro ⟨hr, hc, he⟩
      exact ⟨r, hr, c, ⟨hc, he⟩, rfl, rfl⟩
  constructor
  · intro h
    obtain ⟨q', rfl⟩ : ∃ q', cell q' = q := by
      simp only [initialFilled, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
        List.mem_map, List.mem_filter, List.mem_range, List.mem_singleton] at h
      obtain ⟨r, _, _, ⟨c, _, rfl⟩, h⟩ := h
      exact ⟨(r, c), h⟩
    exact List.mem_map_of_mem ((hN q').mpr (mem_initialFilled.mp h))
  · intro h
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp h
    exact mem_initialFilled.mpr ((hN q').mp hq')

private theorem play_iff {i : ZhedInstance} {c : Cert}
    (hc : ∀ m ∈ c, m.1.1 < size i ∧ m.1.2 < size i) (q : ℤ × ℤ) :
    q ∈ play i (c.map fun m => (m.1, tag m.2)) ↔ q ∈ (playN i c).map cell := by
  have key : ∀ (c : Cert) (F : List (ℤ × ℤ)) (F' : List (ℕ × ℕ)),
      (∀ m ∈ c, m.1.1 < size i ∧ m.1.2 < size i) → (∀ q, q ∈ F ↔ q ∈ F'.map cell) →
      ∀ q, q ∈ run (size i) (fun p => entry i p.1 p.2) F (c.map fun m => (m.1, tag m.2)) ↔
        q ∈ ((c.map fun m => (i, m)).foldl (fun F a => turn (F, a)) F').map cell := by
    intro c
    induction c with
    | nil => exact fun F F' _ h => h
    | cons m c ih =>
      intro F F' hm h
      have hm₀ := hm m List.mem_cons_self
      exact ih _ _ (fun m' h' => hm m' (List.mem_cons_of_mem _ h')) (move_eq hm₀.1 hm₀.2 h)
  exact key c _ _ hc init_iff q

private def distinct (c : Cert) : Bool :=
  c.zipIdx.all fun x => c.zipIdx.all fun y => !same x.1.1 y.1.1 || decide (x.2 = y.2)

private theorem distinct_iff {c : Cert} : distinct c = true ↔ (c.map Prod.fst).Nodup := by
  simp only [distinct, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.mem_zipIdx_iff_getElem?]
  constructor
  · intro h
    rw [List.nodup_iff_getElem?_ne_getElem?]
    intro a b hab hb he
    rw [List.length_map] at hb
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hb,
      List.getElem?_eq_getElem (hab.trans hb)] at he
    rcases h (c[a], a) (List.getElem?_eq_getElem _) (c[b], b) (List.getElem?_eq_getElem _) with
      h | h
    · rw [same_iff.mpr (Option.some.inj he)] at h
      exact absurd h (by decide)
    · exact absurd h hab.ne
  · intro h x hx y hy
    by_cases hs : same x.1.1 y.1.1 = true
    · right
      have hx' := (List.getElem?_eq_some_iff.mp hx).1
      have hy' := (List.getElem?_eq_some_iff.mp hy).1
      refine (h.getElem_inj_iff (hi := by rwa [List.length_map])
        (hj := by rwa [List.length_map])).mp ?_
      rw [List.getElem_map, List.getElem_map, (List.getElem?_eq_some_iff.mp hx).2,
        (List.getElem?_eq_some_iff.mp hy).2]
      exact same_iff.mp hs
    · left
      simpa using hs

private def wfB (i : ZhedInstance) : Bool :=
  (i.1.all fun row => decide (row.length = i.1.length) &&
      row.all fun e => !decide (i.1.length - 1 < e)) &&
    (decide (i.2.1 < i.1.length) && (decide (i.2.2 < i.1.length) &&
      decide (entry i i.2.1 i.2.2 = 0)))

private theorem wfB_iff {i : ZhedInstance} : wfB i = true ↔ WellFormed i := by
  simp [wfB, WellFormed, size]

private theorem entry_pos {i : ZhedInstance} (hw : WellFormed i) {r c : ℕ} (h : 0 < entry i r c) :
    r < size i ∧ c < size i := by
  have hr : r < i.1.length := by
    by_contra hr
    simp [entry, List.getD_eq_getElem?_getD, hr] at h
  have hl := (hw.1 _ (List.getElem_mem hr)).1
  refine ⟨hr, ?_⟩
  by_contra hc
  rw [← hl] at hc
  simp [entry, List.getD_eq_getElem?_getD, hr, hc] at h

-- The test of a certificate.
private def check (x : ZhedInstance × Cert) : Bool :=
  wfB x.1 && (distinct x.2 && ((x.2.all fun m => decide (0 < entry x.1 m.1.1 m.1.2)) &&
    (playN x.1 x.2).any fun q => same q x.1.2))

private theorem check_iff {i : ZhedInstance} {c : Cert} : check (i, c) = true ↔
    WellFormed i ∧ (c.map Prod.fst).Nodup ∧ (∀ m ∈ c, 0 < entry i m.1.1 m.1.2) ∧
      cell i.2 ∈ play i (c.map fun m => (m.1, tag m.2)) := by
  simp only [check, Bool.and_eq_true, wfB_iff, distinct_iff, List.all_eq_true, decide_eq_true_eq]
  refine and_congr_right fun hw => and_congr_right fun _ => and_congr_right fun hp => ?_
  rw [play_iff (fun m hm => entry_pos hw (hp m hm)), List.mem_map_of_injective fun _ _ => cell_inj,
    List.any_eq_true]
  simp [same_iff]

private theorem check_sound {i : ZhedInstance} {c : Cert} (h : check (i, c) = true) :
    WellFormed i ∧ ZhedFeasible i := by
  obtain ⟨hw, hnd, hp, ht⟩ := check_iff.mp h
  refine ⟨hw, c.map fun m => (m.1, tag m.2), ?_, ?_, ht⟩
  · rw [List.map_map]
    exact hnd
  · intro m hm
    obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
    exact hp m' hm'

private theorem check_complete {i : ZhedInstance} (hw : WellFormed i) (h : ZhedFeasible i) :
    ∃ c : Cert, check (i, c) = true ∧
      (bitEncode c).length ≤ size i * size i * (2 * (6 * size i + 7) + 1) := by
  classical
  obtain ⟨ms, hnd, hp, ht⟩ := h
  have hid : ((ms.map fun m => (m.1, untag m.2)).map fun m => (m.1, tag m.2)) = ms := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id ms]
    exact List.map_congr_left fun m _ => Prod.ext rfl (tag_untag _)
  have hfst : ((ms.map fun m => (m.1, untag m.2)).map Prod.fst) = ms.map Prod.fst := by
    rw [List.map_map]
    rfl
  refine ⟨ms.map fun m => (m.1, untag m.2), check_iff.mpr ⟨hw, hfst ▸ hnd, ?_, hid.symm ▸ ht⟩, ?_⟩
  · intro m hm
    obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
    exact hp m' hm'
  have hlen : ms.length ≤ size i * size i := by
    have hsub : (ms.map Prod.fst).toFinset ⊆ Finset.range (size i) ×ˢ Finset.range (size i) := by
      intro p hp'
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp')
      have := entry_pos hw (hp m hm)
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr this.1, Finset.mem_range.mpr this.2⟩
    have := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hnd, List.length_map, Finset.card_product,
      Finset.card_range] at this
  refine (MinimumEquivalentDigraph.length_encode_list_le _ (6 * size i + 7) fun m hm => ?_).trans
    (Nat.mul_le_mul_right _ (by rwa [List.length_map]))
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
  have := entry_pos hw (hp m' hm')
  have h₁ : (bitEncode m'.1.1).length ≤ m'.1.1 := by
    rw [PolyRaw.encode_nat]; exact Cslib.Complexity.Karp.EmitSS.encodeNat_length_le _
  have h₂ : (bitEncode m'.1.2).length ≤ m'.1.2 := by
    rw [PolyRaw.encode_nat]; exact Cslib.Complexity.Karp.EmitSS.encodeNat_length_le _
  simp only [PolyRaw.encode_prod, PolyRaw.encode_bool, List.length_append, length_delimit,
    List.length_cons, List.length_nil]
  omega

variable {α : Type} [BitstringEncoding α]

private theorem raw_entry {i : α → ZhedInstance} {r c : α → ℕ} (hi : PolyRaw i) (hr : PolyRaw r)
    (hc : PolyRaw c) : PolyRaw fun a => entry (i a) (r a) (c a) :=
  raw_getD (raw_getD (hi.comp PolyRaw.fst) hr []) hc 0

private theorem raw_same {p q : α → CellPos} (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw fun a => same (p a) (q a) :=
  raw_and (raw_eq (hp.comp PolyRaw.fst) (hq.comp PolyRaw.fst))
    (raw_eq (hp.comp PolyRaw.snd) (hq.comp PolyRaw.snd))

private theorem raw_step {n s : α → ℕ} {p : α → ℕ × ℕ} {d : α → Bool × Bool} (hn : PolyRaw n)
    (hp : PolyRaw p) (hd : PolyRaw d) (hs : PolyRaw s) :
    PolyRaw fun a => step (n a) (p a) (d a) (s a) := by
  have hr := hp.comp PolyRaw.fst
  have hc := hp.comp PolyRaw.snd
  have h1 := PolyRaw.const (α := α) 1
  have hnil := PolyRaw.const (α := α) ([] : List (ℕ × ℕ))
  have hcs := PolyRaw.natAdd (PolyRaw.natAdd hc hs) h1
  have hrs := PolyRaw.natAdd (PolyRaw.natAdd hr hs) h1
  have hs1 := PolyRaw.natAdd hs h1
  exact (hd.comp PolyRaw.fst).ite
    ((hd.comp PolyRaw.snd).ite ((raw_lt hcs hn).ite (hr.pair hcs).singleton hnil)
      ((raw_lt hs hc).ite (hr.pair (PolyRaw.natSub hc hs1)).singleton hnil))
    ((hd.comp PolyRaw.snd).ite ((raw_lt hrs hn).ite (hrs.pair hc).singleton hnil)
      ((raw_lt hs hr).ite ((PolyRaw.natSub hr hs1).pair hc).singleton hnil))

private theorem raw_size : PolyRaw fun i : ZhedInstance => i.1.length :=
  PolyRaw.fst.comp PolyRaw.length

private theorem raw_side : PolyRaw fun i : ZhedInstance => List.range i.1.length :=
  PolyRaw.fst.comp PolyRaw.rangeLength

private theorem raw_ray : PolyRaw fun a : ZhedInstance × ((ℕ × ℕ) × (Bool × Bool)) =>
    rayN a.1.1.length a.2.1 a.2.2 :=
  PolyRaw.listFlatMap (h := fun a : ZhedInstance × ((ℕ × ℕ) × (Bool × Bool)) =>
      List.range a.1.1.length) (f := fun a s => step a.1.1.length a.2.1 a.2.2 s)
    (PolyRaw.fst.comp raw_side)
    (raw_step (PolyRaw.fst.comp (PolyRaw.fst.comp raw_size))
      (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst))
      (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd)) PolyRaw.snd)

private theorem raw_turn : PolyRaw turn := by
  have hm : PolyRaw fun x : List (ℕ × ℕ) × (ZhedInstance × ((ℕ × ℕ) × (Bool × Bool))) =>
      x.2.2.1 := PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)
  refine PolyRaw.append PolyRaw.fst (raw_take (raw_filter
    (p := fun (x : List (ℕ × ℕ) × (ZhedInstance × ((ℕ × ℕ) × (Bool × Bool)))) q =>
      !x.1.any fun q' => same q' q) (PolyRaw.snd.comp raw_ray) (raw_not ?_)) ?_)
  · exact raw_any (l := fun x : (List (ℕ × ℕ) × (ZhedInstance × ((ℕ × ℕ) × (Bool × Bool)))) ×
      (ℕ × ℕ) => x.1.1) (p := fun x q' => same q' x.2) (PolyRaw.fst.comp PolyRaw.fst)
      (raw_same PolyRaw.snd (PolyRaw.fst.comp PolyRaw.snd))
  · exact raw_entry (PolyRaw.snd.comp PolyRaw.fst) (hm.comp PolyRaw.fst) (hm.comp PolyRaw.snd)

private theorem raw_init : PolyRaw initN :=
  PolyRaw.listFlatMap (h := fun i : ZhedInstance => List.range i.1.length)
    (f := fun i r => ((List.range i.1.length).filter fun c => decide (0 < entry i r c)).map
      fun c => (r, c)) raw_side
    (PolyRaw.listMap (h := fun x : ZhedInstance × ℕ => (List.range x.1.1.length).filter
        fun c => decide (0 < entry x.1 x.2 c)) (f := fun x c => (x.2, c))
      (raw_filter (l := fun x : ZhedInstance × ℕ => List.range x.1.1.length)
        (p := fun x c => decide (0 < entry x.1 x.2 c)) (PolyRaw.fst.comp raw_side)
        (raw_lt (PolyRaw.const 0) (raw_entry (PolyRaw.fst.comp PolyRaw.fst)
          (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd)))
      ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd))

private theorem raw_play : PolyRaw fun x : ZhedInstance × Cert => playN x.1 x.2 := by
  obtain ⟨q, hq⟩ := raw_bound raw_ray
  have h := raw_foldl raw_turn q fun F a => by
    rw [turn, moveN, PolyRaw.encode_append, List.length_append]
    exact Nat.add_le_add_left ((encode_sublist ((List.take_sublist _ _).trans
      List.filter_sublist)).trans (hq a)) _
  exact ((PolyRaw.fst.comp raw_init).pair (PolyRaw.listMap (h := fun x : ZhedInstance × Cert => x.2)
    (f := fun x m => (x.1, m)) PolyRaw.snd
    ((PolyRaw.fst.comp PolyRaw.fst).pair PolyRaw.snd))).comp h

private theorem raw_wf : PolyRaw wfB := by
  have hn := raw_size
  refine raw_and (raw_all (l := fun i : ZhedInstance => i.1) (p := fun i row =>
    decide (row.length = i.1.length) && row.all fun e => !decide (i.1.length - 1 < e)) PolyRaw.fst
      (raw_and (raw_eq (PolyRaw.snd.comp PolyRaw.length) (PolyRaw.fst.comp hn))
        (raw_all (l := fun x : ZhedInstance × List ℕ => x.2)
          (p := fun x e => !decide (x.1.1.length - 1 < e)) PolyRaw.snd (raw_not (raw_lt
            (PolyRaw.natSub (PolyRaw.fst.comp (PolyRaw.fst.comp hn)) (PolyRaw.const 1))
            PolyRaw.snd))))) ?_
  have h₁ : PolyRaw fun i : ZhedInstance => i.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have h₂ : PolyRaw fun i : ZhedInstance => i.2.2 := PolyRaw.snd.comp PolyRaw.snd
  exact raw_and (raw_lt h₁ hn) (raw_and (raw_lt h₂ hn)
    (raw_eq (raw_entry PolyRaw.id h₁ h₂) (PolyRaw.const 0)))

private theorem zhed_check_polyraw : PolyRaw check := by
  have hdist : PolyRaw distinct := by
    have hz : PolyRaw fun c : Cert => c.zipIdx := PolyRaw.zipIdx
    refine raw_all (l := fun c : Cert => c.zipIdx) (p := fun c x => c.zipIdx.all fun y =>
      !same x.1.1 y.1.1 || decide (x.2 = y.2)) hz (raw_all (l := fun x : Cert ×
        (((ℕ × ℕ) × (Bool × Bool)) × ℕ) => x.1.zipIdx) (p := fun x y =>
          !same x.2.1.1 y.1.1 || decide (x.2.2 = y.2)) (PolyRaw.fst.comp hz) ?_)
    exact raw_or (raw_not (raw_same (PolyRaw.fst.comp (PolyRaw.snd.comp (PolyRaw.fst.comp
      PolyRaw.fst))) (PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.fst))))
      (raw_eq (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd)) (PolyRaw.snd.comp PolyRaw.snd))
  refine raw_and (PolyRaw.fst.comp raw_wf) (raw_and (PolyRaw.snd.comp hdist) (raw_and
    (raw_all (l := fun x : ZhedInstance × Cert => x.2)
      (p := fun x m => decide (0 < entry x.1 m.1.1 m.1.2)) PolyRaw.snd ?_)
    (raw_any (l := fun x : ZhedInstance × Cert => playN x.1 x.2) (p := fun x q => same q x.1.2)
      raw_play (raw_same PolyRaw.snd (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.snd))))))
  exact raw_lt (PolyRaw.const 0) (raw_entry (PolyRaw.fst.comp PolyRaw.fst)
    (PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.fst))
    (PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.snd)))

private theorem not_wellFormed_nil : ¬ WellFormed ([], (0, 0)) := fun h =>
  absurd h.2.1 (Nat.lt_irrefl 0)

private theorem zhedDec_iff (x : List Bool) : zhedDec x = true ↔
    WellFormed ((bitDecode (α := ZhedInstance) x).elim ([], (0, 0)) fun i => i) ∧
      ZhedFeasible ((bitDecode (α := ZhedInstance) x).elim ([], (0, 0)) fun i => i) := by
  unfold zhedDec
  cases bitDecode (α := ZhedInstance) x with
  | none => simp [not_wellFormed_nil]
  | some i => simp

private theorem canonical_zhed : PolyCanonical ZhedInstance :=
  polyCanonical_prod (polyCanonical_list (polyCanonical_list polyCanonical_nat))
    (polyCanonical_prod polyCanonical_nat polyCanonical_nat)

private theorem zhed_mem_NP : zhedDec ∈ ComplexityTheory.NP := by
  have hD := PolyRaw.decodeElim (g := fun i : ZhedInstance => i) canonical_zhed
    (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list
      (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat))
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))
    PolyRaw.id ([], (0, 0))
  have hC := PolyRaw.decodeElim (g := fun c : Cert => c)
    (polyCanonical_list (polyCanonical_prod (polyCanonical_prod polyCanonical_nat
      polyCanonical_nat) (polyCanonical_prod polyCanonical_bool polyCanonical_bool)))
    (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat)
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_bool FrameLoop.polyDecodable_bool)))
    PolyRaw.id []
  obtain ⟨q, hq⟩ := (hD.comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode).length_bound
  refine ⟨q * q * (2 * (6 * q + 7) + 1), fun x =>
    check ((bitDecode (α := ZhedInstance) x.1).elim ([], (0, 0)) fun i => i,
      (bitDecode (α := Cert) x.2).elim [] fun c => c),
    (((PolyRaw.fst.comp (PolyRaw.of_bits hD)).pair
      (PolyRaw.snd.comp (PolyRaw.of_bits hC))).comp zhed_check_polyraw).isPolyTime, fun x => ?_⟩
  refine (zhedDec_iff x).trans ⟨fun ⟨hw, hf⟩ => ?_, fun ⟨w, _, hw⟩ => check_sound hw⟩
  obtain ⟨c, hc, hlen⟩ := check_complete hw hf
  refine ⟨bitEncode c, hlen.trans ?_, by simpa [bitDecode_bitEncode] using hc⟩
  have hs : size ((bitDecode (α := ZhedInstance) x).elim ([], (0, 0)) fun i => i) ≤
      q.eval x.length := by
    refine le_trans ?_ (hq x)
    dsimp only [Function.comp_apply]
    rw [PolyRaw.encode_prod, List.length_append, length_delimit]
    have := PolyRaw.length_le_encode_list
      ((bitDecode (α := ZhedInstance) x).elim ([], (0, 0)) fun i => i).1
    unfold size
    omega
  have e : (q * q * (2 * (6 * q + 7) + 1)).eval x.length =
      q.eval x.length * q.eval x.length * (2 * (6 * q.eval x.length + 7) + 1) := by
    simp [Polynomial.eval_mul, Polynomial.eval_add]
  rw [e]
  exact Nat.mul_le_mul (Nat.mul_le_mul hs hs) (by omega)

end Mem


/-! ### The reduction from MONOTONE 3-SAT -/

section Reduction

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open MonotoneThreeSat (MonotoneThreeSatInstance MonotoneThreeSatFeasible monotoneThreeSatDec)

-- The literals of the formula: the wires of the board are the positions in this list.
private def lits (I : MonotoneThreeSatInstance) : List (ℕ × Bool) := I.2.flatten

-- Whether `i` is the first position of a variable of clause `j`.
private def occN (I : MonotoneThreeSatInstance) (i j : ℕ) : Bool :=
  I.2.zipIdx.any fun cl => decide (cl.2 = j) && (lits I).zipIdx.any fun s =>
    decide (s.2 = i) && (cl.1.any (fun l => decide (l.1 = s.1.1)) &&
      (lits I).zipIdx.all fun t => !decide (t.1.1 = s.1.1) || !decide (t.2 < i))

private def sgnN (I : MonotoneThreeSatInstance) (j : ℕ) : Bool :=
  I.2.zipIdx.any fun cl => decide (cl.2 = j) && cl.1.any fun l => l.2

private def wfI (I : MonotoneThreeSatInstance) : Bool :=
  I.2.all fun cl => decide (cl.length = 3) && ((cl.all fun l => decide (l.1 < I.1)) &&
    ((cl.all fun l => l.2) || cl.all fun l => !l.2))

private def toZhed (I : MonotoneThreeSatInstance) : ZhedInstance :=
  if wfI I then grid (lits I).length I.2.length (occN I) (sgnN I) else ([], (0, 0))

private theorem wfI_iff {I : MonotoneThreeSatInstance} :
    wfI I = true ↔ MonotoneThreeSat.WellFormed I := by
  simp [wfI, MonotoneThreeSat.WellFormed]

private def First (I : MonotoneThreeSatInstance) (i v : ℕ) : Prop :=
  (∃ b, (lits I)[i]? = some (v, b)) ∧ ∀ t b, (lits I)[t]? = some (v, b) → i ≤ t

private theorem occN_iff {I : MonotoneThreeSatInstance} {i j : ℕ} (hj : j < I.2.length) :
    occN I i j = true ↔ ∃ l ∈ I.2[j], First I i l.1 := by
  simp only [occN, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨cl, j'⟩, hcl, rfl, ⟨⟨v, b⟩, i'⟩, hs, rfl, ⟨l, hl, hlv⟩, hall⟩
    dsimp only at hcl hs hlv hall
    rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hcl
    refine ⟨l, hcl ▸ hl, ⟨b, hlv ▸ hs⟩, fun t b' ht => ?_⟩
    rcases hall ((l.1, b'), t) ht with h | h
    · exact absurd hlv h
    · exact Nat.le_of_not_lt h
  · rintro ⟨l, hl, ⟨b, hb⟩, hmin⟩
    refine ⟨(I.2[j], j), List.getElem?_eq_getElem hj, rfl, ((l.1, b), i), hb, rfl,
      ⟨l, hl, rfl⟩, fun t ht => ?_⟩
    by_cases h : t.1.1 = l.1
    · right
      have := hmin t.2 t.1.2 (by rw [ht, ← h])
      exact Nat.not_lt.mpr this
    · exact .inl h

private theorem First.unique {I : MonotoneThreeSatInstance} {i i' v : ℕ} (h : First I i v)
    (h' : First I i' v) : i = i' := by
  obtain ⟨⟨b, hb⟩, hm⟩ := h
  obtain ⟨⟨b', hb'⟩, hm'⟩ := h'
  exact le_antisymm (hm _ _ hb') (hm' _ _ hb)

private theorem exists_first {I : MonotoneThreeSatInstance} {l : ℕ × Bool} (hl : l ∈ lits I) :
    ∃ i < (lits I).length, First I i l.1 := by
  classical
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp hl
  have hex : ∃ i, ∃ b, (lits I)[i]? = some (l.1, b) := ⟨t, l.2, ht⟩
  obtain ⟨b, hb⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, (List.getElem?_eq_some_iff.mp hb).1, ⟨b, hb⟩,
    fun t b' ht => Nat.find_min' hex ⟨b', ht⟩⟩

-- The literals of a clause have the sign of the clause.
private theorem sgnN_eq {I : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed I) {j : ℕ}
    (hj : j < I.2.length) {l : ℕ × Bool} (hl : l ∈ I.2[j]) : sgnN I j = l.2 := by
  have h : sgnN I j = true ↔ ∃ l ∈ I.2[j], l.2 = true := by
    simp only [sgnN, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.mem_zipIdx_iff_getElem?]
    constructor
    · rintro ⟨⟨cl, j'⟩, hcl, rfl, l, hl, h⟩
      dsimp only at hcl hl
      rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hcl
      exact ⟨l, hcl ▸ hl, h⟩
    · rintro ⟨l, hl, h⟩
      exact ⟨(I.2[j], j), List.getElem?_eq_getElem hj, rfl, l, hl, h⟩
  rw [Bool.eq_iff_iff, h]
  rcases (hw _ (List.getElem_mem hj)).2.2 with hs | hs
  · exact ⟨fun _ => hs l hl, fun h => ⟨l, hl, h⟩⟩
  · refine ⟨fun ⟨l', hl', h'⟩ => ?_, fun h => ⟨l, hl, h⟩⟩
    rw [hs l' hl'] at h'
    exact absurd h' (by decide)

private theorem feasible_iff {I : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed I) :
    MonotoneThreeSatFeasible I ↔ ∃ a : ℕ → Bool, ∀ j < I.2.length,
      ∃ i < (lits I).length, occN I i j = true ∧ a i = sgnN I j := by
  classical
  constructor
  · rintro ⟨assign, _, hs⟩
    refine ⟨fun i => assign.getD (((lits I)[i]?.map Prod.fst).getD 0) false, fun j hj => ?_⟩
    obtain ⟨l, hl, hsat⟩ := hs _ (List.getElem_mem hj)
    obtain ⟨i, hi, hf⟩ := exists_first (I := I) (l := l)
      (List.mem_flatten.mpr ⟨_, List.getElem_mem hj, hl⟩)
    refine ⟨i, hi, (occN_iff hj).mpr ⟨l, hl, hf⟩, ?_⟩
    obtain ⟨⟨b, hb⟩, _⟩ := hf
    rw [sgnN_eq hw hj hl]
    dsimp only
    rw [hb]
    exact hsat
  · rintro ⟨a, ha⟩
    refine ⟨(List.range I.1).map fun v => decide (∃ i, First I i v ∧ a i = true), by simp,
      fun cl hcl => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hcl
    obtain ⟨i, _, ho, hi⟩ := ha j hj
    obtain ⟨l, hl, hf⟩ := (occN_iff hj).mp ho
    refine ⟨l, hl, ?_⟩
    have hlt : l.1 < I.1 := (hw _ hcl).2.1 l hl
    change ((List.range I.1).map fun v => decide (∃ i, First I i v ∧ a i = true)).getD l.1 false =
      l.2
    rw [← sgnN_eq hw hj hl, ← hi]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
      Option.map_some, Option.getD_some]
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact ⟨fun ⟨i', hf', h⟩ => hf.unique hf' ▸ h, fun h => ⟨i, hf, h⟩⟩

private theorem toZhed_correct (I : MonotoneThreeSatInstance) :
    (MonotoneThreeSat.WellFormed I ∧ MonotoneThreeSatFeasible I) ↔
      (WellFormed (toZhed I) ∧ ZhedFeasible (toZhed I)) := by
  by_cases h : wfI I = true
  · have hw := wfI_iff.mp h
    rw [toZhed, ite_eq_left h, feasible_iff hw]
    exact ⟨fun ⟨_, a, ha⟩ => ⟨wellFormed_grid, grid_complete ha⟩, fun hf => ⟨hw, grid_sound hf.2⟩⟩
  · rw [toZhed, ite_eq_right h]
    exact ⟨fun hf => absurd (wfI_iff.mpr hf.1) h, fun hf => absurd hf.1 not_wellFormed_nil⟩

/-! ### The reduction in polynomial time -/

variable {α : Type} [BitstringEncoding α]

private theorem raw_lits : PolyRaw lits := PolyRaw.snd.comp PolyRaw.flatten

private theorem raw_occ {I : α → MonotoneThreeSatInstance} {i j : α → ℕ} (hI : PolyRaw I)
    (hi : PolyRaw i) (hj : PolyRaw j) : PolyRaw fun a => occN (I a) (i a) (j a) := by
  have hz : PolyRaw fun a => (lits (I a)).zipIdx := (hI.comp raw_lits).comp PolyRaw.zipIdx
  refine raw_any (l := fun a => (I a).2.zipIdx) (p := fun a cl => decide (cl.2 = j a) &&
    (lits (I a)).zipIdx.any fun s => decide (s.2 = i a) &&
      (cl.1.any (fun l => decide (l.1 = s.1.1)) &&
        (lits (I a)).zipIdx.all fun t => !decide (t.1.1 = s.1.1) || !decide (t.2 < i a)))
    ((hI.comp PolyRaw.snd).comp PolyRaw.zipIdx)
    (raw_and (raw_eq (PolyRaw.snd.comp PolyRaw.snd) (PolyRaw.fst.comp hj)) ?_)
  refine raw_any (l := fun x : α × (List (ℕ × Bool) × ℕ) => (lits (I x.1)).zipIdx)
    (p := fun x s => decide (s.2 = i x.1) && (x.2.1.any (fun l => decide (l.1 = s.1.1)) &&
      (lits (I x.1)).zipIdx.all fun t => !decide (t.1.1 = s.1.1) || !decide (t.2 < i x.1)))
    (PolyRaw.fst.comp hz) (raw_and (raw_eq (PolyRaw.snd.comp PolyRaw.snd)
      (PolyRaw.fst.comp (PolyRaw.fst.comp hi))) (raw_and ?_ ?_))
  · exact raw_any (l := fun y : (α × (List (ℕ × Bool) × ℕ)) × ((ℕ × Bool) × ℕ) => y.1.2.1)
      (p := fun y l => decide (l.1 = y.2.1.1)) (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst))
      (raw_eq (PolyRaw.snd.comp PolyRaw.fst)
        (PolyRaw.fst.comp (PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.fst))))
  · exact raw_all (l := fun y : (α × (List (ℕ × Bool) × ℕ)) × ((ℕ × Bool) × ℕ) =>
        (lits (I y.1.1)).zipIdx)
      (p := fun y t => !decide (t.1.1 = y.2.1.1) || !decide (t.2 < i y.1.1))
      (PolyRaw.fst.comp (PolyRaw.fst.comp hz))
      (raw_or (raw_not (raw_eq (PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.fst))
        (PolyRaw.fst.comp (PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.fst)))))
        (raw_not (raw_lt (PolyRaw.snd.comp PolyRaw.snd)
          (PolyRaw.fst.comp (PolyRaw.fst.comp (PolyRaw.fst.comp hi))))))

private theorem raw_sgn {I : α → MonotoneThreeSatInstance} {j : α → ℕ} (hI : PolyRaw I)
    (hj : PolyRaw j) : PolyRaw fun a => sgnN (I a) (j a) :=
  raw_any (l := fun a => (I a).2.zipIdx) (p := fun a cl => decide (cl.2 = j a) &&
      cl.1.any fun l => l.2) ((hI.comp PolyRaw.snd).comp PolyRaw.zipIdx)
    (raw_and (raw_eq (PolyRaw.snd.comp PolyRaw.snd) (PolyRaw.fst.comp hj))
      (raw_any (l := fun x : α × (List (ℕ × Bool) × ℕ) => x.2.1) (p := fun _ l => l.2)
        (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.snd.comp PolyRaw.snd)))

private theorem raw_mid {M : α → ℕ} (hM : PolyRaw M) : PolyRaw fun a => mid (M a) :=
  PolyRaw.natMul (PolyRaw.natAdd hM (PolyRaw.const 1)) (PolyRaw.natAdd hM (PolyRaw.const 1))

private theorem raw_pad {K M : α → ℕ} (hK : PolyRaw K) (hM : PolyRaw M) :
    PolyRaw fun a => pad (K a) (M a) :=
  PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 2) (raw_mid hM)) hK

private theorem raw_last {K M : α → ℕ} (hK : PolyRaw K) (hM : PolyRaw M) :
    PolyRaw fun a => last (K a) (M a) :=
  PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 2) hK) (raw_pad hK hM))
    (PolyRaw.const 1)

private theorem raw_isCol {I : α → MonotoneThreeSatInstance} {c j : α → ℕ} (hI : PolyRaw I)
    (hc : PolyRaw c) (hj : PolyRaw j) :
    PolyRaw fun a => isCol (I a).2.length (sgnN (I a)) (c a) (j a) := by
  have hM : PolyRaw fun a => (I a).2.length := (hI.comp PolyRaw.snd).comp PolyRaw.length
  have hs := PolyRaw.natMul (PolyRaw.natAdd hj (PolyRaw.const 1))
    (PolyRaw.natAdd hM (PolyRaw.const 1))
  exact (raw_sgn hI hj).ite (raw_eq hc (PolyRaw.natAdd (raw_mid hM) hs))
    (raw_eq (PolyRaw.natAdd hc hs) (raw_mid hM))

private theorem raw_board {I : α → MonotoneThreeSatInstance} {r c : α → ℕ} (hI : PolyRaw I)
    (hr : PolyRaw r) (hc : PolyRaw c) :
    PolyRaw fun a => board (lits (I a)).length (I a).2.length (occN (I a)) (sgnN (I a))
      (r a) (c a) := by
  have hM : PolyRaw fun a => (I a).2.length := (hI.comp PolyRaw.snd).comp PolyRaw.length
  have hK : PolyRaw fun a => (lits (I a)).length := (hI.comp raw_lits).comp PolyRaw.length
  have hMs : PolyRaw fun a => List.range (I a).2.length :=
    (hI.comp PolyRaw.snd).comp PolyRaw.rangeLength
  have hKs : PolyRaw fun a => List.range (lits (I a)).length :=
    (hI.comp raw_lits).comp PolyRaw.rangeLength
  have h0 := PolyRaw.const (α := α) 0
  have hl := raw_last hK hM
  refine (raw_eq hr hl).ite ((raw_eq hc h0).ite (PolyRaw.natMul (PolyRaw.natAdd hM
    (PolyRaw.const 1)) (PolyRaw.natAdd (PolyRaw.natAdd hM (PolyRaw.const 1)) hM)) h0)
    ((raw_eq hc (raw_mid hM)).ite ((raw_or (raw_eq hr h0) ?_).ite hl h0)
      ((raw_eq hr h0).ite (PolyRaw.ite ?_ (raw_pad hK hM) h0)
        (PolyRaw.ite ?_ (PolyRaw.const 1) h0)))
  · exact raw_any (l := fun a => List.range (lits (I a)).length)
      (p := fun a i => decide (r a = 2 * i + 1)) hKs
      (raw_eq (PolyRaw.fst.comp hr) (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 2) PolyRaw.snd)
        (PolyRaw.const 1)))
  · exact raw_any (l := fun a => List.range (I a).2.length)
      (p := fun a j => isCol (I a).2.length (sgnN (I a)) (c a) j) hMs
      (raw_isCol (PolyRaw.fst.comp hI) (PolyRaw.fst.comp hc) PolyRaw.snd)
  · refine raw_any (l := fun a => List.range (I a).2.length)
      (p := fun a j => isCol (I a).2.length (sgnN (I a)) (c a) j &&
        (List.range (lits (I a)).length).any fun i =>
          decide (r a = 2 * i + 1 + if occN (I a) i j then 1 else 0)) hMs
      (raw_and (raw_isCol (PolyRaw.fst.comp hI) (PolyRaw.fst.comp hc) PolyRaw.snd) ?_)
    exact raw_any (l := fun x : α × ℕ => List.range (lits (I x.1)).length)
      (p := fun x i => decide (r x.1 = 2 * i + 1 + if occN (I x.1) i x.2 then 1 else 0))
      (PolyRaw.fst.comp hKs)
      (raw_eq (PolyRaw.fst.comp (PolyRaw.fst.comp hr)) (PolyRaw.natAdd (PolyRaw.natAdd
        (PolyRaw.natMul (PolyRaw.const 2) PolyRaw.snd) (PolyRaw.const 1))
          ((raw_occ (PolyRaw.fst.comp (PolyRaw.fst.comp hI)) PolyRaw.snd
            (PolyRaw.fst.comp PolyRaw.snd)).ite (PolyRaw.const 1) (PolyRaw.const 0))))

private theorem raw_wfI : PolyRaw wfI :=
  raw_all (l := fun I : MonotoneThreeSatInstance => I.2) (p := fun I cl =>
      decide (cl.length = 3) && ((cl.all fun l => decide (l.1 < I.1)) &&
        ((cl.all fun l => l.2) || cl.all fun l => !l.2))) PolyRaw.snd
    (raw_and (raw_eq (PolyRaw.snd.comp PolyRaw.length) (PolyRaw.const 3)) (raw_and
      (raw_all (l := fun x : MonotoneThreeSatInstance × List (ℕ × Bool) => x.2)
        (p := fun x l => decide (l.1 < x.1.1)) PolyRaw.snd
        (raw_lt (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst))))
      (raw_or (raw_all (l := fun x : MonotoneThreeSatInstance × List (ℕ × Bool) => x.2)
        (p := fun _ l => l.2) PolyRaw.snd (PolyRaw.snd.comp PolyRaw.snd))
        (raw_all (l := fun x : MonotoneThreeSatInstance × List (ℕ × Bool) => x.2)
          (p := fun _ l => !l.2) PolyRaw.snd (raw_not (PolyRaw.snd.comp PolyRaw.snd))))))

-- The rows of the board, as a list of numbers.
private def sideN (I : MonotoneThreeSatInstance) : List ℕ :=
  List.range (last (lits I).length I.2.length + 1)

private theorem raw_sideN : PolyRaw sideN := by
  obtain ⟨q, hq⟩ := raw_bound raw_lits
  refine PolyRaw.range (PolyRaw.natAdd (raw_last (raw_lits.comp PolyRaw.length)
    (PolyRaw.snd.comp PolyRaw.length)) (PolyRaw.const 1))
    (3 * q + 2 * ((Polynomial.X + 1) * (Polynomial.X + 1)) + 2) fun I => ?_
  have h₁ := (PolyRaw.length_le_encode_list (lits I)).trans (hq I)
  have h₂ : I.2.length ≤ (bitEncode I).length := by
    refine (PolyRaw.length_le_encode_list I.2).trans ?_
    rw [PolyRaw.encode_prod I, List.length_append]
    exact Nat.le_add_left _ _
  have h₃ := Nat.mul_le_mul (Nat.succ_le_succ h₂) (Nat.succ_le_succ h₂)
  have e : (3 * q + 2 * ((Polynomial.X + 1) * (Polynomial.X + 1)) + 2).eval (bitEncode I).length =
      3 * q.eval (bitEncode I).length +
        2 * (((bitEncode I).length + 1) * ((bitEncode I).length + 1)) + 2 := by
    simp [Polynomial.eval_mul, Polynomial.eval_add]
  rw [e]
  simp only [last, pad, mid]
  simp only [Nat.succ_eq_add_one] at h₃
  omega

private theorem raw_toZhed : PolyRaw toZhed := by
  refine raw_wfI.ite (PolyRaw.pair ?_ (PolyRaw.pair (raw_last (raw_lits.comp PolyRaw.length)
    (PolyRaw.snd.comp PolyRaw.length)) (PolyRaw.natMul (PolyRaw.const 2)
      (raw_mid (PolyRaw.snd.comp PolyRaw.length))))) (PolyRaw.const _)
  exact PolyRaw.listMap (h := sideN) (f := fun I r => (sideN I).map fun c =>
      board (lits I).length I.2.length (occN I) (sgnN I) r c) raw_sideN
    (PolyRaw.listMap (h := fun x : MonotoneThreeSatInstance × ℕ => sideN x.1)
      (f := fun x c => board (lits x.1).length x.1.2.length (occN x.1) (sgnN x.1) x.2 c)
      (PolyRaw.fst.comp raw_sideN)
      (raw_board (PolyRaw.fst.comp PolyRaw.fst) (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd))

private theorem monotone_reduces : Cslib.Complexity.PolyManyOneRed monotoneThreeSatDec zhedDec := by
  refine ⟨fun x => bitEncode ((bitDecode (α := MonotoneThreeSatInstance) x).elim
    ([], (0, 0)) toZhed), (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_list (polyCanonical_prod polyCanonical_nat
        polyCanonical_bool)))) (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
      (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod
        FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_bool)))) raw_toZhed ([], (0, 0))).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  classical
  rw [Bool.eq_iff_iff, zhedDec_iff, bitDecode_bitEncode, Option.elim_some]
  unfold monotoneThreeSatDec
  cases bitDecode (α := MonotoneThreeSatInstance) x with
  | none => simp [not_wellFormed_nil]
  | some I =>
    simp only [Option.elim_some, decide_eq_true_eq]
    exact toZhed_correct I

end Reduction

/-- **ZHED is NP-complete.** Source: Saha and Demaine (2021). -/
public theorem zhed_npComplete :
    zhedDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L zhedDec
    :=
  ⟨zhed_mem_NP, fun L hL =>
    (MonotoneThreeSat.monotoneThreeSat_npComplete.2 L hL).trans monotone_reduces⟩

end MetaMathlibExt.Complexity.NPComplete.Zhed
