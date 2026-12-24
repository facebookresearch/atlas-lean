/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PlanarMatchingCut.Signals
public import CSLibExt.Complexity.NPComplete.PlanarMatchingCutDefs
import Mathlib.Data.List.Nodup

/-!
# Drawing a strip program as a graph

The main columns are six indices apart. A gate uses the first half of that space and
copy triangles use the second half. This separates consecutive gates even when they
act on the same lane. The two extra vertices per rail in each half have the colour
of the rail at the left; in a square they also serve as its two lateral corners.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut.Strips

open Mode MatchingCut

abbrev Dot := ℕ × ℕ

inductive Piece where
  | tri (a b d : Dot)
  | path (a b d : Dot)
  | quad (a b d e : Dot)
  deriving DecidableEq

open Piece

def edges : Piece → List (Dot × Dot)
  | tri a b d => [(a, b), (b, d), (d, a)]
  | path a b d => [(a, b), (b, d)]
  | quad a b d e => [(a, b), (b, d), (d, e), (e, a)]

def ends : Piece → List Dot
  | tri a b d | path a b d => [a, b, d]
  | quad a b d e => [a, b, d, e]

def Holds (c : Dot → Bool) : Piece → Prop
  | tri a b d => c a = c b ∧ c a = c d
  | path a b d => between (c a) (c b) (c d)
  | quad a b d e => square (c a) (c b) (c d) (c e)

def IsTie : Piece → Prop
  | tri .. => True
  | _ => False

def drawWire (x y : ℕ) (change : Bool) : List Piece :=
  if change then [tri (x, y) (x + 1, y) (x + 2, y)]
  else [tri (x, y) (x + 1, y) (x + 3, y), tri (x, y) (x + 2, y) (x + 3, y)]

def switchAt (x y : ℕ) (swap : Bool) : Piece :=
  if swap then quad (x + 2, y - 1) (x, y) (x + 1, y + 1) (x + 3, y)
  else path (x + 3, y - 1) (x + 3, y) (x + 3, y + 1)

def offset : Mode → ℕ
  | copy => 0
  | turn₁ | free₁ => 1
  | turn₂ => 2
  | turn₃ | free₃ => 3

def swaps : Mode → Bool
  | turn₁ | turn₂ | turn₃ => true
  | _ => false

def cell (x i : ℕ) (o : Mode) : List Piece :=
  drawWire x (4 * i + 1) (offset o == 1) ++ drawWire x (4 * i + 2) (offset o == 2) ++
    drawWire x (4 * i + 3) (offset o == 3) ++
    (if o == copy then [] else [switchAt x (4 * i + offset o) (swaps o)])

def contact (x i : ℕ) := path (x, 4 * i + 3) (x, 4 * i + 4) (x, 4 * i + 5)

def idle (m x : ℕ) := (List.range (4 * m + 1)).flatMap fun y => drawWire x y false

def stage (m k : ℕ) (g : Gate) : List Piece :=
  let x := 6 * k + 3
  (List.range (m + 1)).flatMap (fun i => drawWire x (4 * i) false) ++
    (List.range m).flatMap (fun i => cell x i (mode g i)) ++
    (if isTest g then (List.range (m - 1)).map (contact x) else []) ++ idle m (x + 3)

def width (n : ℕ) := 6 * n + 3

def capSide (n i : ℕ) := if i % 2 = 0 then 0 else width n

def cap (n i : ℕ) : List Piece :=
  let x := capSide n i
  let z := width n + 1
  [tri (x, 4 * i) (z, 2 * i) (z, 2 * i + 1), tri (x, 4 * i + 8) (z, 2 * i) (z, 2 * i + 1)]

def pins (n i : ℕ) : List Piece :=
  let x := width n
  let y := 4 * i
  [tri (0, y + 1) (2, y + 1) (0, y + 2), tri (0, y + 2) (2, y + 2) (0, y + 3),
   tri (0, y + 3) (2, y + 3) (0, y + 4), tri (x, y) (x - 1, y) (x, y + 1),
   tri (x, y + 1) (x - 1, y + 1) (x, y + 2), tri (x, y + 2) (x - 1, y + 2) (x, y + 3)]

def pieces (m : ℕ) (gs : List Gate) : List Piece :=
  idle m 0 ++ (List.range gs.length).flatMap (fun k => stage m k (gs.getD k (.exchange .test))) ++
    (List.range m).flatMap (pins gs.length) ++ (List.range (m - 1)).flatMap (cap gs.length)

theorem mem_pieces {m : ℕ} {gs : List Gate} {p : Piece} : p ∈ pieces m gs ↔
    p ∈ idle m 0 ∨ (∃ k, ∃ hk : k < gs.length, p ∈ stage m k gs[k]) ∨
    (∃ i < m, p ∈ pins gs.length i) ∨ (∃ i, i + 1 < m ∧ p ∈ cap gs.length i) := by
  simp only [pieces, List.mem_append, List.mem_flatMap, List.mem_range, or_assoc,
    List.getD_eq_getElem?_getD, show ∀ i, i < m - 1 ↔ i + 1 < m from fun i => by omega]
  apply or_congr_right
  apply or_congr_left
  constructor
  · rintro ⟨k, hk, hp⟩
    exact ⟨k, hk, by simpa [hk] using hp⟩
  · rintro ⟨k, hk, hp⟩
    exact ⟨k, hk, by simpa [hk] using hp⟩

theorem mem_stage {m k : ℕ} {g : Gate} {p : Piece} : p ∈ stage m k g ↔
    (∃ i ≤ m, p ∈ drawWire (6 * k + 3) (4 * i) false) ∨
    (∃ i < m, p ∈ cell (6 * k + 3) i (mode g i)) ∨
    (isTest g = true ∧ ∃ i, i + 1 < m ∧ contact (6 * k + 3) i = p) ∨ p ∈ idle m (6 * k + 6) := by
  cases h : isTest g <;> simp [stage, h, List.mem_flatMap,
    show ∀ i, i < m - 1 ↔ i + 1 < m from fun i => by omega]

theorem mem_idle {m x : ℕ} {p : Piece} : p ∈ idle m x ↔ ∃ y ≤ 4 * m, p ∈ drawWire x y false := by
  simp [idle, List.mem_flatMap]

def Inside (m n : ℕ) (d : Dot) : Prop :=
  (d.1 ≤ width n ∧ d.2 ≤ 4 * m) ∨ (d.1 = width n + 1 ∧ d.2 < 2 * (m - 1))

def number (m : ℕ) (d : Dot) := d.1 * (4 * m + 1) + d.2

def order (m n : ℕ) := (width n + 1) * (4 * m + 1) + 2 * (m - 1)

def point (m v : ℕ) : Dot := (v / (4 * m + 1), v % (4 * m + 1))

theorem point_number {m n : ℕ} {d : Dot} (h : Inside m n d) : point m (number m d) = d := by
  have hlt : d.2 < 4 * m + 1 := by unfold Inside at h; omega
  simp [point, number,
    Nat.add_comm (d.1 * _), Nat.add_mul_div_right _ _ (by omega : 0 < 4 * m + 1),
    Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]

theorem number_point (m v : ℕ) : number m (point m v) = v := Nat.div_add_mod' _ _

theorem point_inside {m n v : ℕ} (h : v < order m n) : Inside m n (point m v) := by
  let H := 4 * m + 1
  have hH : 0 < H := by unfold H; omega
  have hm := Nat.mod_lt v hH
  have hd := Nat.div_add_mod v H
  unfold order at h
  change v < (width n + 1) * H + 2 * (m - 1) at h
  have hh : 2 * (m - 1) < H := by unfold H; omega
  by_cases hc : v / H ≤ width n
  · exact Or.inl ⟨hc, Nat.le_of_lt_succ hm⟩
  have ho : v / H = width n + 1 := by
    by_contra he
    have := Nat.mul_le_mul_left H (by omega : width n + 1 + 1 ≤ v / H)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm H (width n + 1)] at this
    omega
  rw [ho, Nat.mul_comm] at hd
  exact Or.inr ⟨ho, by change v % H < _; omega⟩

theorem number_lt {m n : ℕ} {d : Dot} (h : Inside m n d) : number m d < order m n := by
  unfold number order
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have := Nat.mul_le_mul_right (4 * m + 1) hx
    rw [Nat.add_mul, one_mul]; omega
  · rw [hx]; omega

def raw (m : ℕ) (gs : List Gate) : List (ℕ × ℕ) :=
  ((pieces m gs).flatMap edges).map fun e => (number m e.1, number m e.2)

def canonical (N : ℕ) (es : List (ℕ × ℕ)) : MatchingCutInstance :=
  (N, ((List.range N).product (List.range N)).filter fun (u, v) =>
    decide (u < v) && (es.contains (u, v) || es.contains (v, u)))

def boardGraph (m : ℕ) (gs : List Gate) := canonical (order m gs.length) (raw m gs)

theorem canonical_wf (N : ℕ) (es : List (ℕ × ℕ)) :
    MatchingCut.WellFormed (canonical N es) := by
  refine ⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩
  rintro ⟨u, v⟩ he
  simp only [canonical, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at he ⊢
  have hb : u < N ∧ v < N := by simpa using he.1
  refine ⟨hb.1, hb.2, he.2.1.ne, ?_⟩
  exact fun h => (Nat.not_lt_of_ge he.2.1.le h.2.1).elim

theorem canonical_adj {N : ℕ} {es : List (ℕ × ℕ)} {u v : Fin N} :
    (Graph (canonical N es)).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) := by
  simp [Graph, canonical, Cslib.Complexity.Karp.edgeGraph, Fin.ext_iff]
  grind

end MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut.Strips
