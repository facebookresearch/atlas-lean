/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HerugolfDefs
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to Herugolf

`satDec_polyManyOneRed_herugolf` reduces SAT to dense SAT and writes a rectangular
board in polynomial time. Each entry of the padded clause matrix gets a ball and a hole.
The first shot encodes a truth value. A route can avoid both the left and right edges
only when that value satisfies the literal at this entry.

Opposing routes collide, so every row needs a true literal and each column can change
value only from false to true. With one more copy of the matrix than there are columns,
some copy has a fixed assignment throughout. Conversely, a satisfying assignment and
one true literal per clause determine disjoint routes to all the holes.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Herugolf

open Cslib.Complexity Cslib.Complexity.DenseSAT
open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense

private abbrev Matrix := ℕ → ℕ → Bool → Bool

private inductive Side | left | mid | right
  deriving DecidableEq

-- Each route starts at (20, 12) with length 12 and ends at the adjacent hole (19, 12).
-- Down encodes true. The side specifies whether it reaches the left or right edge.
private def route : Bool → Side → (List (Fin 4))
  | true, .left => [2, 1, 3, 1, 3, 0, 2, 0, 0, 0]
  | true, .mid => [2, 0, 3, 1, 3, 1, 2, 2, 0, 3, 3]
  | true, .right => [2, 0, 3, 0, 3, 1, 1, 1, 2, 1, 2]
  | false, .left => [3, 1, 2, 1, 2, 0, 3, 0, 0, 0]
  | false, .mid => [3, 0, 2, 1, 2, 1, 3, 3, 0, 2, 2]
  | false, .right => [3, 0, 2, 0, 2, 1, 1, 1, 3, 1, 3]

private def dry : List (ℕ × ℕ) :=
  [(0, 6), (0, 10), (0, 14), (0, 18), (1, 6), (1, 10), (1, 14), (1, 18), (7, 6), (7, 12), (7, 18),
   (9, 0), (9, 1), (9, 10), (9, 14), (12, 12), (15, 6), (15, 7), (15, 12), (15, 17), (15, 18),
   (16, 12), (19, 7), (19, 10), (19, 12), (19, 14), (19, 17), (20, 0), (20, 1), (20, 12),
   (22, 6), (22, 10), (22, 14), (22, 18), (27, 6), (27, 18), (31, 0), (31, 1), (31, 10),
   (31, 14), (33, 6), (33, 18)]

private def res (p : (ℤ × ℤ)) : (ℕ × ℕ) := ((p.1 % 39).toNat, (p.2 % 23).toNat)

private def home : (ℤ × ℤ) := (20, 12)
private def track (ds : (List (Fin 4))) := home :: path home 12 ds
private def rests (ds : (List (Fin 4))) := stops home 12 ds

-- Use every potentially dry stop, even if a particular clause will flood it.
-- This overestimates the legal paths, so the search need only inspect one periodic pattern.
private def explore : ℕ → (ℤ × ℤ) → List (List (Fin 4))
  | 0, _ => []
  | k + 1, p => [0, 1, 2, 3].flatMap fun d =>
    let q := step p (k + 1) d
    if res q ∈ dry then
      (if res q = (19, 12) then [[d]] else []) ++ (explore k q).map (d :: ·)
    else []

private def upDown (ds : (List (Fin 4))) := ds.headD 0 == 2

private def hand (ds : (List (Fin 4))) : Side :=
  if (7, 12) ∈ rests ds then .left
  else if (15, 6) ∈ rests ds ∨ (15, 18) ∈ rests ds then .mid else .right

private def switchCell (b : Bool) : Side → (ℤ × ℤ)
  | .left => (7, 12)
  | .mid => (15, if b then 6 else 18)
  | .right => (33, if b then 6 else 18)

-- Cells every path of the given kind covers. Adjacent paths can share these cells only
-- if they violate the rule forbidding intersections.
private def ports (b : Bool) (s : Side) : List (ℤ × ℤ) :=
  (show List (ℤ × ℤ) from if b then [(20, 23), (20, 24)] else [(20, 0), (20, 1)]) ++
    (show List (ℤ × ℤ) from match s with
    | .left => [(0, 10), (0, 14)]
    | .mid => []
    | .right => [(39, if b then 14 else 10)])

set_option maxHeartbeats 4000000 in
-- The kernel enumerates paths through all potentially dry stops for up to twelve shots.
set_option maxRecDepth 4096 in
private theorem explored :
    (explore 12 home).all (fun ds =>
      decide (switchCell (upDown ds) (hand ds) ∈ rests ds) &&
      (ports (upDown ds) (hand ds)).all (fun q => decide (q ∈ track ds))) = true := by
  decide +kernel

private def box (b : Bool) (s : Side) (p : (ℤ × ℤ)) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ 40 ∧ 0 ≤ p.2 ∧ p.2 ≤ 24 ∧
  (p.1 ≤ 1 → s = .left) ∧ (39 ≤ p.1 → s = .right) ∧
  (p.2 ≤ 1 → b = false) ∧ (23 ≤ p.2 → b = true) ∧
  (p.1 ≤ 1 ∨ 39 ≤ p.1 → 2 ≤ p.2 ∧ p.2 ≤ 22)

private def permitted (b : Bool) (s : Side) (p : (ℤ × ℤ)) : Prop :=
  res p ∈ dry ∧
    (res p ∈ ([(7, 12), (15, 6), (15, 18), (33, 6), (33, 18)] : List (ℕ × ℕ)) → p = switchCell b s)

private def good (b : Bool) (s : Side) : Prop :=
  let ds := route b s
  1 ≤ ds.length ∧ ds.length ≤ 12 ∧ (rests ds).getLast? = some (19, 12) ∧
    (track ds).Nodup ∧ (∀ p ∈ track ds, box b s p) ∧
    (∀ p ∈ rests ds, permitted b s p) ∧
    ∀ p ∈ (path home 12 ds).dropLast, res p ≠ (19, 12) ∧ res p ≠ (20, 12)

set_option maxHeartbeats 4000000 in
-- The kernel checks every covered cell and every pair of cells for each of six routes.
set_option maxRecDepth 4096 in
private theorem route_good (b : Bool) (s : Side) : good b s := by
  cases b <;> cases s <;> unfold good box permitted <;> decide +kernel

private theorem searched {ds : (List (Fin 4))} {p : (ℤ × ℤ)} {k : ℕ}
    (hlen : ds.length ≤ k) (hd : ∀ q ∈ stops p k ds, res q ∈ dry)
    (hl : ∃ q, (stops p k ds).getLast? = some q ∧ res q = (19, 12)) :
    ds ∈ explore k p := by
  induction ds generalizing p k with
  | nil => simp [stops] at hl
  | cons d ds ih =>
    cases k with
    | zero => simp at hlen
    | succ k =>
      simp only [stops, Nat.add_sub_cancel] at hd hl
      rw [explore]
      refine List.mem_flatMap.mpr ⟨d, by fin_cases d <;> decide, ?_⟩
      simp only [hd _ List.mem_cons_self, ite_true, List.mem_append]
      cases ds with
      | nil =>
        simp [stops] at hl
        simp [hl]
      | cons e es =>
        right
        apply List.mem_map.mpr
        refine ⟨_, ih (p := step p (k + 1) d) (k := k) (by simpa using hlen)
          (fun q h => hd q (List.mem_cons_of_mem _ h)) ?_, rfl⟩
        simpa [stops] using hl

private def shift (i j : ℕ) (p : (ℤ × ℤ)) : (ℤ × ℤ) := (39 * i + p.1, 23 * j + p.2)

private theorem shift_step (i j : ℕ) (p : (ℤ × ℤ)) (k : ℕ) (d : Fin 4) :
    step (shift i j p) k d = shift i j (step p k d) := by
  change ((39 * (i : ℤ), 23 * (j : ℤ)) + p) + _ = _
  exact add_assoc _ p _

private theorem shift_stops (i j : ℕ) (p : (ℤ × ℤ)) (k : ℕ) (ds : (List (Fin 4))) :
    stops (shift i j p) k ds = (stops p k ds).map (shift i j) := by
  induction ds generalizing p k with
  | nil => rfl
  | cons d ds ih => simp only [stops, shift_step, ih, List.map_cons]

private theorem shift_path (i j : ℕ) (p : (ℤ × ℤ)) (k : ℕ) (ds : (List (Fin 4))) :
    path (shift i j p) k ds = (path p k ds).map (shift i j) := by
  induction ds generalizing p k with
  | nil => rfl
  | cons d ds ih =>
    simp only [path, shift_step, ih, List.map_append, shot, List.map_map]
    congr 2
    funext t
    exact add_assoc ((39 * (i : ℤ), 23 * (j : ℤ)) : (ℤ × ℤ)) p _

private def base (i j : ℕ) : (ℕ × ℕ) := (39 * i + 20, 23 * j + 12)
private def goalCell (i j : ℕ) : (ℕ × ℕ) := (39 * i + 19, 23 * j + 12)

private theorem base_eq (i j : ℕ) : cell (base i j) = shift i j home := by
  simp [base, cell, shift, home]

private theorem goal_eq (i j : ℕ) : cell (goalCell i j) = shift i j (19, 12) := by
  simp [goalCell, cell, shift]

private theorem residue {i j : ℕ} {p : (ℤ × ℤ)} {c : (ℕ × ℕ)} (h : shift i j p = cell c) :
    res p = (c.1 % 39, c.2 % 23) := by
  simp only [shift, cell, Prod.mk.injEq] at h
  unfold res
  apply Prod.ext <;> simp only <;> omega

private def allowed (n : ℕ) (f : Matrix) (i j : ℕ) (b : Bool) : Side → Prop
  | .left => 0 < i
  | .mid => f i j b = true
  | .right => i + 1 < n

private def gate (n : ℕ) (f : Matrix) (i j : ℕ) (r : (ℕ × ℕ)) : Bool :=
  if r = (7, 12) then decide (0 < i)
  else if r = (15, 6) then f i j true
  else if r = (15, 18) then f i j false
  else if r = (33, 6) then decide (i + 1 < n)
  else if r = (33, 18) then decide (i + 1 < n)
  else true

private def tile (n : ℕ) (f : Matrix) (x y : ℕ) : ℕ :=
  let r := (x % 39, y % 23)
  if r = (20, 12) then 14
  else if r = (19, 12) then 1
  else if r ∈ dry then if gate n f (x / 39) (y / 23) r then 0 else 2
  else 2

private def board (n m : ℕ) (f : Matrix) : HerugolfInstance :=
  (List.range (23 * m + 2)).map fun y => (List.range (39 * n + 2)).map fun x => tile n f x y

variable {n m : ℕ} {f : Matrix}

private theorem dims : (board n m f).length = 23 * m + 2 ∧ width (board n m f) = 39 * n + 2 := by
  constructor
  · simp [board]
  · unfold width board
    rw [List.headD_eq_head?_getD, List.head?_map, List.head?_range]
    simp

private theorem formed : WellFormed (board n m f) := by
  have ⟨h, w⟩ := dims (n := n) (m := m) (f := f)
  refine ⟨by omega, by omega, ?_⟩
  rw [w]
  simp [board]

private theorem on_board {c : (ℕ × ℕ)} :
    c ∈ cells (board n m f) ↔ c.1 < 39 * n + 2 ∧ c.2 < 23 * m + 2 := by
  rcases c with ⟨x, y⟩
  simp [cells, dims.1, dims.2, and_comm]

private theorem at_cell {c : (ℕ × ℕ)} (hc : c ∈ cells (board n m f)) :
    code (board n m f) c = tile n f c.1 c.2 := by
  obtain ⟨hx, hy⟩ := on_board.mp hc
  simp [code, board, List.getD_eq_getElem?_getD, hy, hx]

private theorem ball_iff {c : (ℕ × ℕ)} :
    c ∈ balls (board n m f) ↔ ∃ i < n, ∃ j < m, c = base i j := by
  rw [balls, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hc, h⟩
    rw [at_cell hc] at h
    have hxy := on_board.mp hc
    have hr : (c.1 % 39, c.2 % 23) = (20, 12) := by
      simp only [tile] at h
      split_ifs at h <;> omega
    simp only [Prod.mk.injEq] at hr
    exact ⟨c.1 / 39, by omega, c.2 / 23, by omega, Prod.ext (by simp [base]; omega)
      (by simp [base]; omega)⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    have hc : base i j ∈ cells (board n m f) := on_board.mpr (by simp [base]; omega)
    refine ⟨hc, ?_⟩
    rw [at_cell hc]
    simp [base, tile]

private theorem hole_iff {c : (ℕ × ℕ)} :
    c ∈ holes (board n m f) ↔ ∃ i < n, ∃ j < m, c = goalCell i j := by
  rw [holes, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hc, h⟩
    rw [at_cell hc] at h
    have hxy := on_board.mp hc
    have hr : (c.1 % 39, c.2 % 23) = (19, 12) := by
      simp only [tile] at h
      split_ifs at h <;> omega
    simp only [Prod.mk.injEq] at hr
    exact ⟨c.1 / 39, by omega, c.2 / 23, by omega, Prod.ext (by simp [goalCell]; omega)
      (by simp [goalCell]; omega)⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    have hc : goalCell i j ∈ cells (board n m f) := on_board.mpr (by simp [goalCell]; omega)
    refine ⟨hc, ?_⟩
    rw [at_cell hc]
    simp [goalCell, tile]

private theorem ball_code {i j : ℕ} (hi : i < n) (hj : j < m) :
    code (board n m f) (base i j) = 14 := by
  rw [at_cell (on_board.mpr (by simp [base]; omega))]
  simp [tile, base]

private theorem switch_iff {i j : ℕ} {c : (ℕ × ℕ)} {s : Side} {b : Bool}
    (he : shift i j (switchCell b s) = cell c) :
    tile n f c.1 c.2 ≠ 2 ↔ allowed n f i j b s := by
  have hr := residue he
  have hxy : c.1 / 39 = i ∧ c.2 / 23 = j := by
    cases s <;> cases b <;> simp [shift, switchCell, cell] at he <;> omega
  simp only [tile, ← hr, hxy.1, hxy.2]
  cases s <;> cases b <;> simp [res, switchCell, gate, allowed, dry]

private theorem legal {i j : ℕ} {s : Side} {b : Bool} (hi : i < n) (hj : j < m)
    (ha : allowed n f i j b s) :
    LegalShots (board n m f) (base i j) (route b s) := by
  obtain ⟨h₁, h₂, hl, _, hb, hs, hp⟩ := route_good b s
  simp only [LegalShots, base_eq, ball_code hi hj, shift_path, shift_stops,
    show 14 - 2 = (12 : ℕ) by decide]
  refine ⟨h₁, h₂, ?_, ?_, ⟨goalCell i j, hole_iff.mpr ⟨i, hi, j, hj, rfl⟩, ?_⟩, ?_⟩
  · intro q hq
    obtain ⟨p, h, rfl⟩ := List.mem_map.mp hq
    have hbox := hb p (List.mem_cons_of_mem _ h)
    unfold box at hbox
    simp only [InGrid, dims.1, dims.2, shift]
    omega
  · intro q hq hw'
    obtain ⟨p, h, rfl⟩ := List.mem_map.mp hq
    obtain ⟨c, hc, he⟩ := List.mem_map.mp hw'
    obtain ⟨hc, hw⟩ := List.mem_filter.mp hc
    rw [decide_eq_true_eq, at_cell hc] at hw
    obtain ⟨hd, hg⟩ := hs p h
    by_cases hsw : p = switchCell b s
    · subst p
      exact (switch_iff he.symm).mpr ha hw
    have H := mt hg hsw
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at H
    simp only [tile, ← residue he.symm, hd, ite_true, gate, H.1, H.2.1, H.2.2.1,
      H.2.2.2.1, H.2.2.2.2, ite_false] at hw
    split_ifs at hw <;> contradiction
  · rw [List.getLast?_map, goal_eq]
    unfold rests at hl
    rw [hl]; rfl
  · rw [← List.map_dropLast]
    intro q hq
    obtain ⟨p, h, rfl⟩ := List.mem_map.mp hq
    constructor
    · intro hh
      obtain ⟨c, hc, he⟩ := List.mem_map.mp hh
      obtain ⟨a, _, d, _, rfl⟩ := hole_iff.mp hc
      apply (hp p h).1
      rw [residue he.symm]
      simp [goalCell]
    · intro hh
      obtain ⟨c, hc, he⟩ := List.mem_map.mp hh
      obtain ⟨a, _, d, _, rfl⟩ := ball_iff.mp hc
      apply (hp p h).2
      rw [residue he.symm]
      simp [base]

private theorem stop_sub {ds : (List (Fin 4))} {p : (ℤ × ℤ)} {k : ℕ} (h : ds.length ≤ k) :
    stops p k ds ⊆ path p k ds := by
  induction ds generalizing k p with
  | nil => simp [stops]
  | cons d ds ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      intro q hq
      rw [stops, List.mem_cons] at hq
      rw [path, List.mem_append]
      rcases hq with rfl | hq
      · left
        refine List.mem_map.mpr ⟨(k : ℤ), ?_, by simp [step]⟩
        exact List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_self k), by simp⟩
      · exact Or.inr (ih (by simpa using h) hq)

private theorem read_route {i j : ℕ} {ds : (List (Fin 4))} (hi : i < n) (hj : j < m)
    (hl : LegalShots (board n m f) (base i j) ds) :
    allowed n f i j (upDown ds) (hand ds) ∧
    ∀ q ∈ ports (upDown ds) (hand ds), q ∈ track ds := by
  simp only [LegalShots, base_eq, ball_code hi hj, shift_path, shift_stops,
    show 14 - 2 = (12 : ℕ) by decide] at hl
  obtain ⟨_, hlen, hg, hw, ⟨c, hc, hend⟩, _⟩ := hl
  have hstop (p : (ℤ × ℤ)) (hp : p ∈ rests ds) :
      ∃ a : (ℕ × ℕ), shift i j p = cell a ∧ tile n f a.1 a.2 ≠ 2 := by
    have h := hg _ (List.mem_map.mpr ⟨p, stop_sub hlen hp, rfl⟩)
    simp only [InGrid, dims.1, dims.2] at h
    let a := ((shift i j p).1.toNat, (shift i j p).2.toNat)
    have he : shift i j p = cell a := by
      apply Prod.ext <;> simp only [cell, a] <;> omega
    have ha : a ∈ cells (board n m f) := on_board.mpr (by dsimp [a]; omega)
    refine ⟨a, he, fun ht => hw _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, ?_⟩, he.symm⟩)⟩
    rw [decide_eq_true_eq, at_cell ha, ht]
  have hs : ds ∈ explore 12 home := by
    apply searched hlen
    · intro p hp
      obtain ⟨a, he, ht⟩ := hstop p hp
      rw [residue he]
      simp only [tile] at ht
      split_ifs at ht
      · rename_i e
        rw [e]; decide
      · rename_i e
        rw [e]; decide
      all_goals first | contradiction | assumption
    · rw [List.getLast?_map, Option.map_eq_some_iff] at hend
      obtain ⟨q, hq, he⟩ := hend
      obtain ⟨a, _, d, _, rfl⟩ := hole_iff.mp hc
      exact ⟨q, hq, by rw [residue he]; simp [goalCell]⟩
  have ht := List.all_eq_true.mp explored ds hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
  obtain ⟨a, he, ha⟩ := hstop _ ht.1
  exact ⟨(switch_iff he).mp ha, ht.2⟩

-- Choose a true literal in column k. All other paths point horizontally toward k.
private def wing (i k : ℕ) : Side :=
  if i < k then .right else if i = k then .mid else .left

private theorem separate {i j a d : ℕ} {v : ℕ → Bool} {k : ℕ → ℕ} {p q : (ℤ × ℤ)}
    (hp : box (v i) (wing i (k j)) p) (hq : box (v a) (wing a (k d)) q)
    (he : shift i j p = shift a d q) : i = a ∧ j = d := by
  simp only [shift, Prod.mk.injEq] at he
  obtain ⟨_, _, _, _, pl, pr, pu, pd, pm⟩ := hp
  obtain ⟨_, _, _, _, ql, qr, qu, qd, qm⟩ := hq
  rcases lt_trichotomy i a with h | rfl | h
  · have x : 39 ≤ p.1 := by omega
    have := pm (.inr x)
    have e : j = d := by omega
    subst d
    have h₁ := pr x
    have h₂ := ql (by omega)
    unfold wing at h₁ h₂
    split_ifs at h₁ h₂
    omega
  · refine ⟨rfl, ?_⟩
    rcases lt_trichotomy j d with h | h | h
    · exact absurd ((pd (by omega)).symm.trans (qu (by omega))) (by decide)
    · exact h
    · exact absurd ((qd (by omega)).symm.trans (pu (by omega))) (by decide)
  · have x : 39 ≤ q.1 := by omega
    have := qm (.inr x)
    have e : j = d := by omega
    subst d
    have h₁ := qr x
    have h₂ := pl (by omega)
    unfold wing at h₁ h₂
    split_ifs at h₁ h₂
    omega

private theorem balls_unique (g : HerugolfInstance) : (balls g).Nodup := by
  apply List.Nodup.filter
  rw [cells, List.nodup_flatMap]
  refine ⟨fun y _ => List.nodup_range.map (fun _ _ he => (Prod.mk.inj he).1), ?_⟩
  refine List.nodup_range.imp fun h => ?_
  simp only [Function.onFun, List.disjoint_left]
  intro p hp hq
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
  obtain ⟨z, _, he⟩ := List.mem_map.mp hq
  exact h (Prod.mk.inj he).2.symm

private theorem write_board (v : ℕ → Bool) (k : ℕ → ℕ)
    (hk : ∀ j < m, k j < n ∧ f (k j) j (v (k j)) = true) :
    HerugolfFeasible (board n m f) := by
  let plan := fun c : (ℕ × ℕ) => route (v (c.1 / 39)) (wing (c.1 / 39) (k (c.2 / 23)))
  have plan_eq (i j : ℕ) : plan (base i j) = route (v i) (wing i (k j)) := by
    simp only [plan, base, show (39 * i + 20) / 39 = i by omega,
      show (23 * j + 12) / 23 = j by omega]
  refine ⟨plan, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, hi, j, hj, rfl⟩ := ball_iff.mp hc
    rw [plan_eq]
    apply legal hi hj
    obtain ⟨hk, hf⟩ := hk j hj
    unfold wing
    split
    · change i + 1 < n
      omega
    split
    · subst i
      exact hf
    · change 0 < i
      omega
  · rw [List.nodup_flatMap]
    constructor
    · intro c hc
      obtain ⟨i, hi, j, hj, rfl⟩ := ball_iff.mp hc
      rw [ball_code hi hj, base_eq, plan_eq, shift_path, ← List.map_cons]
      apply List.Nodup.map _ (route_good (v i) (wing i (k j))).2.2.2.1
      intro x y h
      simpa [shift, Prod.ext_iff] using h
    · refine (balls_unique _).imp_of_mem fun hc hd₀ hne => ?_
      obtain ⟨i, hi, j, hj, rfl⟩ := ball_iff.mp hc
      obtain ⟨a, ha, d, hd, rfl⟩ := ball_iff.mp hd₀
      simp only [Function.onFun, List.disjoint_left, ball_code hi hj, ball_code ha hd,
        base_eq, plan_eq, shift_path, ← List.map_cons]
      intro p hp hq
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      obtain ⟨y, hy, he⟩ := List.mem_map.mp hq
      obtain ⟨rfl, rfl⟩ := separate (v := v) (k := k)
        ((route_good _ _).2.2.2.2.1 _ hx) ((route_good _ _).2.2.2.2.1 _ hy) he.symm
      exact hne rfl
  · intro c hc
    obtain ⟨i, hi, j, hj, rfl⟩ := hole_iff.mp hc
    refine ⟨base i j, ball_iff.mpr ⟨i, hi, j, hj, rfl⟩, ?_⟩
    rw [ball_code hi hj, base_eq, plan_eq, shift_stops, List.getLast?_map, goal_eq]
    have hl := (route_good (v i) (wing i (k j))).2.2.1
    unfold rests at hl
    rw [show 14 - 2 = (12 : ℕ) by decide, hl]; rfl

private theorem read_board (hn : 0 < n) (h : HerugolfFeasible (board n m f)) :
    ∃ v : ℕ → ℕ → Bool,
      (∀ i < n, ∀ j, j + 1 < m → v i j = true → v i (j + 1) = true) ∧
      ∀ j < m, ∃ i < n, f i j (v i j) = true := by
  obtain ⟨plan, hl, hd, _⟩ := h
  let v := fun i j => upDown (plan (base i j))
  let s := fun i j => hand (plan (base i j))
  have info (i j : ℕ) (hi : i < n) (hj : j < m) :=
    read_route hi hj (hl _ (ball_iff.mpr ⟨i, hi, j, hj, rfl⟩))
  have apart {i j a d : ℕ} (hi : i < n) (hj : j < m) (ha : a < n) (hd' : d < m)
      (hne : base i j ≠ base a d) {p q : (ℤ × ℤ)}
      (hp : p ∈ ports (v i j) (s i j)) (hq : q ∈ ports (v a d) (s a d)) :
      shift i j p ≠ shift a d q := by
    have hdis := @List.Pairwise.forall _ _ _ ⟨fun _ _ h => List.disjoint_comm.1 h⟩
      (List.nodup_flatMap.mp hd).2 _ (ball_iff.mpr ⟨i, hi, j, hj, rfl⟩)
        _ (ball_iff.mpr ⟨a, ha, d, hd', rfl⟩) hne
    simp only [ball_code hi hj, ball_code ha hd', base_eq, shift_path, ← List.map_cons] at hdis
    intro e
    exact hdis (List.mem_map.mpr ⟨p, (info i j hi hj).2 _ hp, e⟩)
      (List.mem_map.mpr ⟨q, (info a d ha hd').2 _ hq, rfl⟩)
  refine ⟨v, ?_, ?_⟩
  · intro i hi j hj hv
    by_contra! h
    apply apart hi (by omega : j < m) hi hj (by simp [base])
      (p := (20, 23)) (q := (20, 0)) (by simp [ports, hv]) (by simp [ports, h])
    simp [shift, mul_add]
  · intro j hj
    by_contra! h
    have force (i : ℕ) (hi : i < n) : s i j = .right := by
      induction i with
      | zero =>
        have ha : allowed n f 0 j (v 0 j) (s 0 j) := (info 0 j hn hj).1
        cases e : s 0 j <;> simp [e, allowed, h 0 hn] at ha ⊢
      | succ i ih =>
        have hi' : i < n := by omega
        have ha : allowed n f (i + 1) j (v (i + 1) j) (s (i + 1) j) := (info _ _ hi hj).1
        cases e : s (i + 1) j with
        | right => rfl
        | mid => simp [e, allowed, h _ hi] at ha
        | left =>
          exfalso
          apply apart hi' hj hi hj (by simp [base])
            (p := (39, if v i j then 14 else 10)) (q := (0, if v i j then 14 else 10))
          · simp [ports, ih hi']
          · cases v i j <;> simp [ports, e]
          · simp [shift, mul_add]
    have ha : allowed n f (n - 1) j (v (n - 1) j) (s (n - 1) j) := (info _ _ (by omega) hj).1
    rw [force _ (by omega)] at ha
    change n - 1 + 1 < n at ha
    omega

-- If every copy of the formula contained a change, each would need a different column.
private theorem stable (v : ℕ → ℕ → Bool)
    (hv : ∀ i < n, ∀ j, j + 1 < (n + 1) * m → v i j = true → v i (j + 1) = true) :
    ∃ r < n + 1, ∀ i < n, ∀ t < m, v i (r * m + t) = v i (r * m) := by
  classical
  have mono (i : ℕ) (hi : i < n) {j k : ℕ} (hj : j ≤ k) (hk : k < (n + 1) * m)
      (h : v i j = true) : v i k = true := by
    induction k, hj using Nat.le_induction with
    | base => exact h
    | succ k hle ih => exact hv i hi k hk (ih (by omega))
  by_contra! h
  have changed (r : Fin (n + 1)) :
      ∃ i : Fin n, v i (r.val * m) = false ∧ ∃ t < m, v i (r.val * m + t) = true := by
    obtain ⟨i, hi, t, ht, he⟩ := h r r.isLt
    have hlt : r.val * m + t < (n + 1) * m := by
      have := Nat.mul_le_mul_right m r.isLt
      rw [Nat.succ_mul] at this
      omega
    have hf : v i (r.val * m) = false := by
      by_contra hb
      have ht₀ : v i (r.val * m) = true := by simpa using hb
      exact he ((mono i hi (Nat.le_add_right _ t) hlt ht₀).trans ht₀.symm)
    exact ⟨⟨i, hi⟩, hf, t, ht, by simpa [hf] using he⟩
  choose g hg using changed
  have ne (r s : Fin (n + 1)) (h : r.val < s.val) : g r ≠ g s := by
    obtain ⟨_, t, ht, hv'⟩ := hg r
    have hs := (hg s).1
    have h₁ := Nat.mul_le_mul_right m h
    have h₂ := Nat.mul_le_mul_right m s.isLt
    rw [Nat.succ_mul] at h₁ h₂
    intro e
    rw [e] at hv'
    exact Bool.false_ne_true (hs.symm.trans (mono _ (g s).isLt (by omega) (by omega) hv'))
  have hinj : Function.Injective g := by
    intro r s he
    rcases lt_trichotomy r.val s.val with hl | he' | hg'
    · exact (ne r s hl he).elim
    · exact Fin.ext he'
    · exact (ne s r hg' he.symm).elim
  simpa using Fintype.card_le_of_injective g hinj


private def flags (n m : ℕ) (bits : (List Bool)) : Matrix :=
  fun i j b => bits.getD ((j % m) * (2 * n) + (2 * i + if b then 0 else 1)) false

private theorem flag_iff {φ : CNF} (hm : 0 < φ.length) (hφ : ∀ c ∈ φ, c.length ≤ n)
    {i : ℕ} (hi : i < n) (j : ℕ) (b : Bool) :
    flags n φ.length (paddedBits n φ) i j b = true ↔
      (φ[j % φ.length]'(Nat.mod_lt _ hm))[i]? = some (some b) := by
  unfold flags
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  all_goals
    rw [getD_paddedBits hφ (Nat.mod_lt j hm) (by omega)]
    simp [Nat.mul_add_div]

private theorem encode_iff {φ : CNF} (hm : 0 < φ.length) (hn : 0 < n)
    (hφ : ∀ c ∈ φ, c.length ≤ n) :
    (∃ a, cnfSat φ a) ↔ HerugolfFeasible
      (board n ((n + 1) * φ.length) (flags n φ.length (paddedBits n φ))) := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    let v := fun i => a.getD i false
    have row (j : ℕ) : ∃ i < n, flags n φ.length (paddedBits n φ) i j (v i) = true := by
      have hj := Nat.mod_lt j hm
      have hc := List.getElem_mem (l := φ) hj
      obtain ⟨i, b, hi, hb⟩ := ha _ hc
      have hin := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hi).choose (hφ _ hc)
      refine ⟨i, hin, (flag_iff hm hφ hin j _).mpr ?_⟩
      simpa [v, List.getD_eq_getElem?_getD, hb] using hi
    choose k hk using row
    exact write_board v k (fun j _ => hk j)
  · intro h
    obtain ⟨v, hv, hrow⟩ := read_board hn h
    obtain ⟨r, hr, hs⟩ := stable v hv
    refine ⟨(List.range n).map fun i => v i (r * φ.length), ?_⟩
    intro c hc
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hc
    have ht' : r * φ.length + t < (n + 1) * φ.length := by
      have := Nat.mul_le_mul_right φ.length hr
      rw [Nat.succ_mul] at this
      omega
    obtain ⟨i, hi, hb⟩ := hrow _ ht'
    have he := (flag_iff hm hφ hi _ _).mp hb
    have hmod : (r * φ.length + t) % φ.length = t := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    refine ⟨i, v i (r * φ.length), ?_, by simp [hi]⟩
    simpa only [hmod, hs i hi t ht] using he

open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)

private def lead : (List Bool) → (List Bool) :=
  scan (fun (q b : Bool) => (q && b, if q && b then [false] else [])) (fun _ => []) true

private def skip (w : (List Bool)) := w.drop ((lead w).length + 1)

private theorem lead_header (n : ℕ) (w : (List Bool)) :
    lead (List.replicate n true ++ false :: w) = List.replicate n false := by
  have aux (u : (List Bool)) :
      scan (fun (q b : Bool) => (q && b, if q && b then [false] else []))
        (fun _ => []) false u = [] := by
    induction u <;> simp_all [scan]
  unfold lead
  induction n <;> simp_all [List.replicate_succ, scan]

private theorem skip_header (n : ℕ) (w : (List Bool)) :
    skip (List.replicate n true ++ false :: w) = w := by
  simp [skip, lead_header, List.drop_append]

private def emit (w : (List Bool)) : (List Bool) :=
  let n := (lead w).length
  let m := (lead (skip w)).length
  bitEncode (board n ((n + 1) * m) (flags n m (skip (skip w))))

private theorem emit_correct (w : (List Bool)) :
    denseSatDec w = herugolfDec (emit (padDense w)) := by
  classical
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, herugolfDec, emit, bitDecode_bitEncode, decide_eq_true_eq, formed,
    true_and]
  change (∃ a, cnfSat (decodeCNF w) a) ↔ _
  by_cases he : decodeCNF w = []
  · have hnil : padDense w = [] := by simp [padDense, he]
    rw [hnil]
    constructor
    · intro _
      apply write_board (fun _ => true) (fun _ => 0)
      intro j hj
      change j < 0 at hj
      omega
    · exact fun _ => ⟨[], by simp [cnfSat, he]⟩
  · obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length (w := w) (by simp [he])
    simp only [padDense, List.isEmpty_iff, he, ite_false, skip_header, lead_header,
      List.length_replicate]
    exact encode_iff hm hn (decodeCNF_clause_length_le w)

private theorem polyDrop {a : (List Bool) → ℕ} {u : (List Bool) → (List Bool)} (ha : PolyCount a)
    (hu : IsPolyTime u) : IsPolyTime (fun w => (u w).drop (a w)) := by
  have ht := polyCountIterate polyTail (by simp) ha hu
  convert ht using 2 with w
  induction a w with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ← ih, List.tail_drop]

private theorem pull {a : (List Bool) → ℕ} (ha : PolyCount a) :
    PolyCount (fun w => a (afterFrame w)) := polyAfterFrame.comp ha

-- Count the positive multiples of the divisor that fit in the dividend.
-- A zero divisor contributes no bits, matching natural number division by zero.
private theorem polyDiv {a b : (List Bool) → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount (fun w => a w / b w) := by
  let piece (w : (List Bool)) (i : ℕ) :=
    if 1 ≤ b w then if (i + 1) * b w ≤ a w then [false] else [] else []
  have h := polyFlatMapRange (f := piece) ha (by
    have hidx := PolyCount.length polyFirstFrame
    have htest := ((hidx.add (.const 1)).mul (pull hb)).le (pull ha)
    simpa only [piece, decide_eq_true_eq] using
      polyIte ((PolyCount.const 1).le (pull hb))
        (polyIte htest (polyConst [false]) (polyConst [])) (polyConst []))
  unfold PolyCount
  convert h using 2 with w
  have aux (k : ℕ) : (List.range k).flatMap (piece w) =
      List.replicate (min k (a w / b w)) false := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton]
      unfold piece
      by_cases hp : 1 ≤ b w
      · simp only [hp, ite_true, ← Nat.le_div_iff_mul_le hp]
        split
        · rw [min_eq_left (by omega), min_eq_left (by omega), List.replicate_add]
          rfl
        · rw [min_eq_right (by omega), min_eq_right (by omega), List.append_nil]
      · simp [show b w = 0 by omega]
  rw [aux, min_eq_right (Nat.div_le_self _ _)]

private theorem polyMod {a b : (List Bool) → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount (fun w => a w % b w) := by
  have h := PolyCount.length (polyDrop (hb.mul (polyDiv ha hb)) ha)
  simpa only [List.length_drop, List.length_replicate, ← Nat.mod_eq_sub_mul_div] using h

private theorem polyFlags {a b i j : (List Bool) → ℕ} {u : (List Bool) → (List Bool)}
    (ha : PolyCount a) (hb : PolyCount b) (hi : PolyCount i) (hj : PolyCount j)
    (hu : IsPolyTime u) (v : Bool) :
    IsPolyTime (fun w => flags (a w) (b w) (u w) (i w) (j w) v) := by
  have h := ((polyMod hj hb).mul ((PolyCount.const 2).mul ha)).add
    (((PolyCount.const 2).mul hi).add (.const (if v then 0 else 1)))
  simpa only [flags, List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]
    using polyHead (polyDrop h hu)

private theorem polyCoord {x y : (List Bool) → ℕ}
    (hx : PolyCount x) (hy : PolyCount y) (r : (ℕ × ℕ)) :
    IsPolyTime (fun w => decide ((x w, y w) = r)) := by
  obtain ⟨a, b⟩ := r
  simpa only [Prod.mk.injEq, Bool.decide_and] using
    IsPolyTime.combine Bool.and (hx.eq (.const a)) (hy.eq (.const b))

private theorem polyMember {x y : (List Bool) → ℕ} (hx : PolyCount x) (hy : PolyCount y)
    (l : List (ℕ × ℕ)) : IsPolyTime (fun w => decide ((x w, y w) ∈ l)) := by
  induction l with
  | nil =>
    have h : IsPolyTime (fun _ : (List Bool) => false) := polyHead (polyConst [])
    simpa using h
  | cons r l ih =>
    simpa only [List.mem_cons, Bool.decide_or] using
      IsPolyTime.combine Bool.or (polyCoord hx hy r) ih

private theorem polyGate {n m i j x y : (List Bool) → ℕ} {u : (List Bool) → (List Bool)}
    (hn : PolyCount n) (hm : PolyCount m) (hi : PolyCount i) (hj : PolyCount j)
    (hx : PolyCount x) (hy : PolyCount y) (hu : IsPolyTime u) :
    IsPolyTime fun w => gate (n w) (flags (n w) (m w) (u w)) (i w) (j w) (x w, y w) := by
  have hr := ((hi.add (.const 1)).add (.const 1)).le hn
  have h₁ : IsPolyTime (fun _ : (List Bool) => true) := polyHead (polyConst [true])
  have h := polyIteB (polyCoord hx hy (7, 12)) ((PolyCount.const 1).le hi)
    (polyIteB (polyCoord hx hy (15, 6)) (polyFlags hn hm hi hj hu true)
      (polyIteB (polyCoord hx hy (15, 18)) (polyFlags hn hm hi hj hu false)
        (polyIteB (polyCoord hx hy (33, 6)) hr (polyIteB (polyCoord hx hy (33, 18)) hr h₁))))
  simpa only [gate, decide_eq_true_eq, Nat.succ_le_iff] using h

private theorem polyTile {n m x y : (List Bool) → ℕ} {u : (List Bool) → (List Bool)}
    (hn : PolyCount n) (hm : PolyCount m) (hx : PolyCount x) (hy : PolyCount y)
    (hu : IsPolyTime u) :
    IsPolyTime fun w => bitEncode (tile (n w) (flags (n w) (m w) (u w)) (x w) (y w)) := by
  have rx := polyMod hx (.const 39)
  have ry := polyMod hy (.const 23)
  have hg := polyGate hn hm (polyDiv hx (.const 39)) (polyDiv hy (.const 23)) rx ry hu
  have c (a : ℕ) := polyConst (bitEncode a)
  have h := polyIte (polyCoord rx ry (20, 12)) (c 14)
    (polyIte (polyCoord rx ry (19, 12)) (c 1)
      (polyIte (polyMember rx ry dry) (polyIte hg (c 0) (c 2)) (c 2)))
  convert h using 2 with w
  simp only [tile, decide_eq_true_eq, apply_ite bitEncode]

-- A row and a board both use the canonical list encoding, at different element types.
private theorem polyListRange {α : Type} [BitstringEncoding α] {n : (List Bool) → ℕ}
    (g : (List Bool) → ℕ → α) (hn : PolyCount n)
    (hg : IsPolyTime fun s => bitEncode (g (afterFrame s) (firstFrame s).length)) :
    IsPolyTime fun w => bitEncode ((List.range (n w)).map (g w)) := by
  have h := polyFlatMapRange (f := fun w i => delimit (bitEncode (g w i))) hn
    (hg.comp polyDelimit)
  convert h using 2 with w
  change ((((List.range (n w)).map (g w)).map bitEncode).map delimit).flatten = _
  simp only [List.map_map, Function.comp_def, List.flatMap_def]

private theorem polyRow {n m y : (List Bool) → ℕ} {u : (List Bool) → (List Bool)}
    (hn : PolyCount n) (hm : PolyCount m) (hy : PolyCount y) (hu : IsPolyTime u) :
    IsPolyTime fun w => bitEncode ((List.range (39 * n w + 2)).map
      fun x => tile (n w) (flags (n w) (m w) (u w)) x (y w)) :=
  polyListRange (fun w x => tile (n w) (flags (n w) (m w) (u w)) x (y w))
    (((PolyCount.const 39).mul hn).add (.const 2))
    (polyTile (pull hn) (pull hm) (PolyCount.length polyFirstFrame) (pull hy)
      (polyAfterFrame.comp hu))

private theorem polyEmit : IsPolyTime emit := by
  have hl : IsPolyTime lead := polyScan _ _ _
  have hs : IsPolyTime skip := polyDrop ((PolyCount.length hl).add (.const 1))
    (show IsPolyTime (fun w : (List Bool) => w) from polyDecode polyEncode)
  let n := fun w => (lead w).length
  let m := fun w => (lead (skip w)).length
  have hn : PolyCount n := PolyCount.length hl
  have hm : PolyCount m := PolyCount.length (hs.comp hl)
  exact polyListRange (fun w y => (List.range (39 * n w + 2)).map fun x =>
      tile (n w) (flags (n w) (m w) (skip (skip w))) x y)
    (((PolyCount.const 23).mul ((hn.add (.const 1)).mul hm)).add (.const 2))
    (polyRow (pull hn) (pull hm) (PolyCount.length polyFirstFrame)
      (polyAfterFrame.comp (hs.comp hs)))

/-- **SAT reduces to HERUGOLF.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Iwamoto, Haruishi and Ibusuki (2019). -/
public theorem satDec_polyManyOneRed_herugolf :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec herugolfDec
    := by
  have hd := Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard
    Cslib.CookLevin.satDec SatVerifier.Machine.satDec_mem_NP
  exact hd.trans ⟨emit ∘ padDense, isPolyTime_padDense.comp polyEmit, emit_correct⟩

end MetaMathlibExt.Complexity.NPComplete.Herugolf
