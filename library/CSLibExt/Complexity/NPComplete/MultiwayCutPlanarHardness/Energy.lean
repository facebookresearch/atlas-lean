/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiwayCutPlanarHardness.Cells

/-! # Local interactions of the eight bits of a tile -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar.ArrayCut

/-- Consecutive rim positions around the eight hubs, ordered north, west, south, east,
then the first parity and the three carries. -/
def rim (v : ℕ) : List ℕ :=
  [List.range' 8 6, List.range' 14 6, List.range' 20 4, List.range' 24 4,
   List.range' 28 7, List.range' 35 3, List.range' 38 3, List.range' 41 3].getD v []

/-- Endpoints at rim positions of the distinct pairs in the three four-bit gates. -/
def ports (k : ℕ) : ℕ × ℕ :=
  [(8, 19), (12, 25), (10, 32), (9, 37), (11, 43), (15, 23), (17, 34), (18, 35),
   (16, 40), (21, 29), (22, 38), (27, 30), (26, 42), (33, 36), (28, 39), (31, 41)].getD k (0, 0)

/-- The hub incident to rim position `p`, for `8 ≤ p < 44`. -/
def owner (p : ℕ) : ℕ := (List.range 8).findIdx fun v => (rim v).contains p

/-- Pair coefficients of the negative gate penalty, combining repeated interactions. -/
def coeff (a : Bool) (k : ℕ) : ℤ :=
  (if a then [-2, 2, -3, 4, 0, -2, -4, 4, 4, -2, 4, 2, 0, 4, 4, 0]
   else [-2, -2, -4, 4, 4, -2, -4, 4, 4, -2, 4, -2, 4, 4, 4, 4] : List ℤ).getD k 0

/-- Linear coefficients after compensating for positive links. -/
def bonus (a : Bool) (v : ℕ) : ℕ :=
  (if a then [4, 6, 3, 3, 7, 8, 8, 0] else [6, 6, 3, 3, 9, 8, 8, 8] : List ℕ).getD v 0

/-- For a link with coefficient of magnitude at most four and fixed endpoint bits, the cost
at the preferred center label (or the cost of the direct edge for a nonnegative coefficient). -/
def linkCost (c : ℤ) (x y : Bool) : ℕ :=
  if c < 0 then 512 + c.natAbs * (1 + (x && y).toNat)
  else c.toNat * (x || y).toNat

/-- Internal cost of a tile with uniform rims and optimally labelled link centers. -/
def energy (a : Bool) (x : ℕ → Bool) : ℕ :=
  36 * 640 + ((List.range 8).map fun v => if x v then 0 else bonus a v).sum +
    ((List.range 16).map fun k => linkCost (coeff a k)
      (x (owner (ports k).1)) (x (owner (ports k).2))).sum

/-- Minimum internal cost, according to the incidence flag. -/
def fee (a : Bool) : ℕ := if a then 25652 else 26693

private def octet (n w s e o u v z : Bool) (k : ℕ) : Bool :=
  [n, w, s, e, o, u, v, z].getD k false

-- The three gate penalties are the squares of n+w+o−2u, w+o+s−2v and n+o+e−2z.
-- A set flag replaces the last square with the OR penalty n+o+e+no−2ne−2oe.
-- Check their combined effect against the actual link and pin costs on all bit vectors.
set_option maxHeartbeats 4000000 in -- The kernel checks two tables of 256 entries each.
private theorem energy_table : ∀ a n w s e o u v z : Bool,
    fee a ≤ energy a (octet n w s e o u v z) ∧
    (energy a (octet n w s e o u v z) = fee a → s = n ∧ e = (w || (a && n))) := by
  decide +kernel

/-- For `k < 16`, the two ports of link `k` belong to distinct wheels with indices below eight. -/
theorem port_owners {k : ℕ} (hk : k < 16) :
    owner (ports k).1 < 8 ∧ owner (ports k).2 < 8 ∧ owner (ports k).1 ≠ owner (ports k).2 := by
  have h : (List.range 16).all (fun i => decide (owner (ports i).1 < 8 ∧
      owner (ports i).2 < 8 ∧ owner (ports i).1 ≠ owner (ports i).2)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_range.mpr hk))

/-- For every flag `a` and Boolean assignment `x`, the energy is at least `fee a`, and equality
implies `Gate a x`. -/
theorem energy_bound (a : Bool) (x : ℕ → Bool) :
    fee a ≤ energy a x ∧ (energy a x = fee a → Gate a x) := by
  let y := octet (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
  have he (i : ℕ) (hi : i < 8) : x i = y i := by
    rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have eq : energy a x = energy a y := by
    unfold energy
    refine congrArg₂ Nat.add (congrArg (36 * 640 + ·) (congrArg List.sum ?_))
      (congrArg List.sum ?_)
    · apply List.map_congr_left
      intro v hv
      rw [he _ (List.mem_range.mp hv)]
    · apply List.map_congr_left
      intro k hk
      obtain ⟨h₁, h₂, _⟩ := port_owners (List.mem_range.mp hk)
      rw [he _ h₁, he _ h₂]
  rw [eq]
  exact energy_table a (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)

private def fill (a n w : Bool) : ℕ → Bool :=
  let o := n ^^ w
  octet n w n (w || (a && n)) o (n || w) (w || o) (n || o)

/-- If `Gate a x` holds, some assignment agreeing with `x` on the first four bits has energy
`fee a`. -/
theorem energy_extend (a : Bool) (x : ℕ → Bool) (h : Gate a x) :
    ∃ y : ℕ → Bool, (∀ k < 4, y k = x k) ∧ energy a y = fee a := by
  have ht : ∀ f n w : Bool, energy f (fill f n w) = fee f := by decide +kernel
  refine ⟨fill a (x 0) (x 1), ?_, ht ..⟩
  intro k hk
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · exact h.1.symm
  · exact h.2.symm

end MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar.ArrayCut
