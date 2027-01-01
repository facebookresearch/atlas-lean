/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.HortonCycleBasis
import Mathlib.Tactic.NormNum

open SimpleGraph SimpleGraph.Horton Finset
open scoped NNReal

-- K₄ with the edge {0,1} of weight three and the other five of weight two.
-- Every direct edge is cheaper than any walk with at least two steps. Thus every
-- shortest-path tree is a star, regardless of how it was obtained.
private abbrev V := Fin 4
private abbrev K : SimpleGraph V := ⊤
private def w (e : Sym2 V) : ℕ := if e = s(0, 1) then 3 else 2
private abbrev W (e : Sym2 V) : ℝ≥0 := w e
private def rows (r x : V) (e : Sym2 V) : ZMod 2 := if r ≠ x ∧ e = s(r, x) then 1 else 0
private def triangle (a b c : V) (e : Sym2 V) : ZMod 2 :=
  if e ∈ ({s(a, b), s(b, c), s(c, a)} : Finset (Sym2 V)) then 1 else 0
private def choices := [triangle 0 1 2, triangle 0 1 3, triangle 0 2 3, triangle 1 2 3]
private def fee (c : Sym2 V → ZMod 2) := ∑ e, if c e = 0 then 0 else w e
private lemma cover : choices.toFinset = tablePool K rows := by decide +kernel
private lemma sortedCosts : choices.Pairwise (fun a b => fee b ≤ fee a) := by decide +kernel
example : (tablePool K rows).card = 4 ∧ (select choices).length = 3 ∧
    (∑ c ∈ (select choices).toFinset, fee c) = 19 := by decide +kernel

private lemma rows_ok (P : Trees K W) (r x : V) (p : (P.tree r).Walk r x) (hp : p.IsPath) :
    rows r x = vector p := by
  have upper (e) : W e ≤ 3 := by unfold W w; split_ifs <;> norm_num
  have lower (e) : 2 ≤ W e := by unfold W w; split_ifs <;> norm_num
  have bound : p.weight W ≤ 3 := by
    by_cases same : r = x
    · subst x; exact (P.shortest _ _ p hp .nil).trans (by norm_num)
    · have edge : K.Adj r x := same
      exact (P.shortest _ _ p hp edge.toWalk).trans (by simpa [Walk.weight] using upper s(r, x))
  cases p with
  | nil => ext e; simp [rows, vector]
  | @cons u v z uv q =>
    cases q with
    | nil => ext e; simp [rows, vector, uv.ne]
    | @cons v k z vk tail =>
      change W s(r, v) + (W s(v, k) + tail.weight W) ≤ 3 at bound
      have low : 4 ≤ W s(r, v) + W s(v, k) := by
        convert add_le_add (lower s(r, v)) (lower s(v, k)) using 1; norm_num
      have tailpos : 0 ≤ tail.weight W := bot_le
      have impossible : (4 : ℝ≥0) ≤ 3 :=
        low.trans ((le_add_of_nonneg_right tailpos).trans (by rwa [add_assoc]))
      norm_num at impossible

-- A globally minimum basis has weight 19. A single star rooted at 0 instead contributes
-- weights 7,7,6, so merely optimizing among cycles of this one tree loses the optimum.
example : IsLeast {z | ∃ B, IsCycleBasis K B ∧ ∑ c ∈ B, weight W c = z} (19 : ℝ≥0) := by
  obtain ⟨P⟩ := trees_exist W (G := K) (by exact SimpleGraph.connected_top)
  have proof := (certificate w P rows (rows_ok P) choices cover sortedCosts).2
  have total : ∑ c ∈ (select choices).toFinset, fee c = 19 := by decide +kernel
  change IsLeast _ ((∑ c ∈ (select choices).toFinset, fee c : ℕ) : ℝ≥0) at proof
  simpa [total] using proof
-- Compute the three fundamental cycles of the actual root-0 star from its path table.
private def starPool := ((univ : Finset (V × V)).filter fun (x, y) =>
    x < y ∧ x ≠ 0 ∧ y ≠ 0).image fun (x, y) =>
      rows 0 x + (fun e => if e = s(x, y) then 1 else 0) + rows 0 y
example : starPool = ([triangle 0 1 2, triangle 0 1 3, triangle 0 2 3]).toFinset ∧
    (∑ c ∈ starPool, fee c) = 20 := by decide +kernel
-- Repeating a candidate or presenting the zero vector cannot increase the rank.
example : (select (0 :: choices ++ choices)).length = 3 := by decide +kernel

-- A triangle on 1,2,3 with a pendant edge 0--1. The rooted routes from 0 to 2 and 3
-- share the pendant edge: it cancels in the vector for chord 2--3. The graph costs below
-- make the triangle free; selection still distinguishes a nonzero vector from zero weight.
private abbrev joined (a b : V) := a ≠ b ∧ (a ≠ 0 ∧ b ≠ 0 ∨ a = 1 ∨ b = 1)
private abbrev leafTriangle : SimpleGraph V := fromRel joined
private instance : DecidableRel leafTriangle.Adj := inferInstanceAs
  (DecidableRel fun a b : V => a ≠ b ∧ (joined a b ∨ joined b a))
private def routes (a b : V) (e : Sym2 V) : ZMod 2 :=
  if a = b then 0 else if a = 0 then
    if e = s(0, 1) ∨ (b ≠ 1 ∧ e = s(1, b)) then 1 else 0
  else if b = 0 then
    if e = s(0, 1) ∨ (a ≠ 1 ∧ e = s(1, a)) then 1 else 0
  else if e = s(a, b) then 1 else 0
example : tablePool leafTriangle routes = {triangle 1 2 3} := by decide +kernel
example : (select [triangle 1 2 3]).length = 1 ∧
    (∑ e : Sym2 V, if triangle 1 2 3 e = 0 then 0 else if e = s(0, 1) then 17 else 0 : ℕ) =
      0 := by
  decide +kernel
