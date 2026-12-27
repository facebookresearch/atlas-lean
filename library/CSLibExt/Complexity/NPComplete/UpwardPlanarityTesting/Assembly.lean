/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.CellPatches
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.List.ProdSigma
import Mathlib.Tactic.Abel

/-!
# Assembling the square

Join each row along its vertical links and then join the rows. Cone the perimeter to
a new source. The opposite corner is the only vertex other than this source with no
marks. The two sides of each interior link contribute its template once between them.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid.Patch

open Finset

/-- The point at the lower left corner of a cell. -/
@[expose] def pt (i j : ℕ) : Site := (i, j, 0)

/-- The apex uses a slot not used by the mesh. -/
@[expose] def apex : Site := (0, 0, 17)

/-- Perimeter points, taking one endpoint of each side to avoid counting corners twice. -/
@[expose] def rim (n : ℕ) : List Site :=
  let l := List.range n
  l.map (fun i => pt i 0) ++ l.map (fun i => pt n i) ++
    l.map (fun i => pt (i + 1) n) ++ l.map (fun i => pt 0 (i + 1))

/-- The lattice points other than the upper right corner. -/
@[expose] def lattice (n : ℕ) : List Site :=
  let l := List.range n
  (l ×ˢ l).map (fun i => pt i.1 i.2) ++ l.map (fun i => pt n i) ++ l.map (fun i => pt i n)

/-- The active private sites. -/
@[expose] def extras (d : Grid) : List Site :=
  (links d.1.length).flatMap fun e => (slots (sizeAt d e)).map (site e)

/-- Arcs of the mesh together with the edges from the apex to the perimeter. -/
@[expose] def arcs (d : Grid) := mesh d ++ (rim d.1.length).map (apex, ·)

/-- The record of a paired arc list and a list of vertices with two marks each. -/
@[expose] def total (a : List (Site × Site)) (v : List Site) : Record :=
  (a.map arc).sum + (v.map both).sum

private def has (p : Record) (t : Site × Site × Bool) := t ∈ p.1

private theorem in_sum {p : ℕ → Record} {i n : ℕ} {t : Site × Site × Bool} (hi : i < n)
    (h : has (p i) t) : has (∑ k ∈ range n, p k) t := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ]
    apply Multiset.mem_add.mpr
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | r
    · exact .inr h
    · exact .inl (ih r)

private theorem strip {p : ℕ → Record} {n : ℕ} (pos : 0 < n)
    (tiles : ∀ i, Tiled (p i))
    (seams : ∀ i, ∃ x y b, has (p i) (x, y, b) ∧ has (p (i + 1)) (y, x, !b)) :
    Tiled (∑ i ∈ range n, p i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ]
    cases n with
    | zero => simpa using tiles 0
    | succ n =>
      obtain ⟨x, y, b, e, g⟩ := seams n
      exact (ih (by omega)).add (tiles _) (in_sum (Nat.lt_succ_self n) e) g

private def square (f : Link → ℤ) (n : ℕ) := ∑ y ∈ range n, ∑ x ∈ range n, cell f x y

private theorem sheet {f : Link → ℤ} {n : ℕ} (pos : 0 < n)
    (bd : ∀ e, (f e).natAbs ≤ 2) (zero : ∀ x y, curl f x y = 0) : Tiled (square f n) := by
  apply strip pos
  · intro y
    apply strip pos (fun x => cell_tile f x y bd (zero x y))
    intro x
    obtain ⟨v, h, k⟩ := flank_start f (x + 1, y, true)
    exact ⟨tail (x + 1, y, true), v, true, by simp [has, cell, h], by simp [has, cell, k]⟩
  · intro y
    obtain ⟨v, h, k⟩ := flank_start f (0, y + 1, false)
    -- The upper side belongs to the first row in the reverse direction.
    exact ⟨v, tail (0, y + 1, false), false, in_sum pos (by simp [has, cell, k]),
      in_sum pos (by simp [has, cell, h])⟩

private def cap (e : Link) (b : Bool) : Record :=
  if b then side apex (tail e) true + side (tail e) (tip e) true + side (tip e) apex false +
    mark (tail e)
  else side (tip e) (tail e) false + side (tail e) apex false + side apex (tip e) true +
    mark (tail e)

private theorem cap_tile (e : Link) (b : Bool) : Tiled (cap e b) := by
  cases b
  · exact .tri (tip e) (tail e) apex false
  · exact .tri apex (tail e) (tip e) true

private def border (n i : ℕ) :=
  cap (i, 0, false) false + cap (n, i, true) false +
    cap (i, n, false) true + cap (0, i, true) true

private theorem frame {f : Link → ℤ} {n : ℕ} (pos : 0 < n) (g : Tiled (square f n))
    (off : ∀ i, f (i, 0, false) = 0 ∧ f (n, i, true) = 0 ∧
      f (i, n, false) = 0 ∧ f (0, i, true) = 0) :
    Tiled (square f n + ∑ i ∈ range n, border n i) := by
  suffices ∀ k ≤ n, Tiled (square f n + ∑ i ∈ range k, border n i) from this n le_rfl
  intro k hk
  induction k with
  | zero => simpa using g
  | succ i ih =>
    have hi : i < n := hk
    have hl : n - 1 < n := by omega
    have inside (x y : ℕ) (hx : x < n) (hy : y < n) (t) (ht : has (cell f x y) t) :
        has (square f n) t := in_sum hy (in_sum hx ht)
    obtain ⟨s, e, t, w⟩ := off i
    have c₁ := (ih hi.le).add (cap_tile (i, 0, false) false)
      (x := pt i 0) (y := pt (i + 1) 0) (b := true)
      (Multiset.mem_add.mpr (.inl (inside i 0 hi pos _ (by
        simp [has, cell, (flank_zero s).1, side, pt, tail, tip]))))
      (by simp [cap, side, pt, tail, tip])
    have c₂ := c₁.add (cap_tile (n, i, true) false) (x := pt n i) (y := pt n (i + 1)) (b := true)
      (by
        have m := inside (n - 1) i hl hi (pt n i, pt n (i + 1), true) (by
          simp [has, cell, Nat.sub_add_cancel pos, (flank_zero e).1, side, pt, tail, tip])
        simp [has] at m; simp [m]) (by simp [cap, side, pt, tail, tip])
    have c₃ := c₂.add (cap_tile (i, n, false) true) (x := pt (i + 1) n) (y := pt i n) (b := false)
      (by
        have m := inside i (n - 1) hi hl (pt (i + 1) n, pt i n, false) (by
          simp [has, cell, Nat.sub_add_cancel pos, (flank_zero t).2, side, pt, tail, tip])
        simp [has] at m; simp [m]) (by simp [cap, side, pt, tail, tip])
    have c₄ := c₃.add (cap_tile (0, i, true) true) (x := pt 0 (i + 1)) (y := pt 0 i) (b := false)
      (by
        have m := inside 0 i pos hi (pt 0 (i + 1), pt 0 i, false) (by
          simp [has, cell, (flank_zero w).2, side, pt, tail, tip])
        simp [has] at m; simp [m]) (by simp [cap, side, pt, tail, tip])
    rw [sum_range_succ, border]
    simpa only [add_assoc] using c₄

private theorem links_sum (n : ℕ) (p : Link → Record) :
    ((links n).map p).sum = (∑ y ∈ range (n + 1), ∑ x ∈ range n, p (x, y, false)) +
      ∑ y ∈ range n, ∑ x ∈ range (n + 1), p (x, y, true) := by
  let q (b : Bool) (u : ℕ × ℕ) : Link := (u.2, u.1, b)
  have qi (b) : Function.Injective (q b) := by rintro ⟨x,y⟩ ⟨i,j⟩; simp [q, and_comm]
  let h := (range (n + 1) ×ˢ range n).image (q false)
  let v := (range n ×ˢ range (n + 1)).image (q true)
  have eq : (links n).toFinset = h ∪ v := by
    ext ⟨x, y, b⟩
    cases b <;> simp [h, v, mem_links, q, Nat.lt_succ_iff] <;> omega
  have d : Disjoint h v := by
    rw [Finset.disjoint_left]; rintro _ m k
    obtain ⟨_, _, rfl⟩ := mem_image.mp m
    obtain ⟨_, _, e⟩ := mem_image.mp k
    simp [q] at e
  have nd : (links n).Nodup :=
    List.Nodup.filter _ (List.nodup_range.product (List.nodup_range.product (by decide)))
  rw [← List.sum_toFinset p nd, eq, sum_union d, sum_image (qi false).injOn,
    sum_image (qi true).injOn, sum_product, sum_product]

private theorem flat_sum {α : Type} (l : List α) (p : α → List Record) :
    (l.flatMap p).sum = (l.map fun i => (p i).sum).sum := by
  induction l <;> simp_all

private theorem interior {d : Grid} {f : Link → ℤ} (mag : ∀ e, (f e).natAbs = sizeAt d e) :
    total (mesh d) (extras d) = ((links d.1.length).map
      (fun e => flank f e true + flank f e false)).sum := by
  simp only [total, mesh, extras, List.map_flatMap, List.map_map, Function.comp_def, flat_sum,
    flanks f _ _ (mag _), List.sum_map_add]

private def gaps (f : Link → ℤ) (n i : ℕ) :=
  flank f (i, 0, false) false + flank f (n, i, true) false +
    flank f (i, n, false) true + flank f (0, i, true) true

private theorem ledger (n : ℕ) (f : Link → ℤ) :
    ((links n).map (fun e => flank f e true + flank f e false)).sum =
      (∑ y ∈ range n, ∑ x ∈ range n,
        (flank f (x, y, false) true + flank f (x + 1, y, true) true +
          flank f (x, y + 1, false) false + flank f (x, y, true) false)) +
        ∑ i ∈ range n, gaps f n i := by
  rw [links_sum]
  simp only [sum_add_distrib, gaps]
  rw [sum_range_succ (fun y => ∑ x ∈ range n, flank f (x, y, false) true),
    sum_range_succ' (fun y => ∑ x ∈ range n, flank f (x, y, false) false)]
  simp_rw [sum_range_succ' (fun x => flank f (x, _, true) true) n,
    sum_range_succ (fun x => flank f (x, _, true) false) n, sum_add_distrib]
  abel

private def corners (n i : ℕ) := mark (pt i 0) + mark (pt n i) + mark (pt i n) + mark (pt 0 i)

private theorem lattice_sum (n : ℕ) : ((lattice n).map both).sum =
    (∑ y ∈ range n, ∑ x ∈ range n, (mark (pt (x + 1) y) + mark (pt x (y + 1)))) +
      ∑ i ∈ range n, corners n i := by
  have point (p : Site → Record) : (((List.range n ×ˢ List.range n).map
      (fun i => p (pt i.1 i.2)))).sum = ∑ y ∈ range n, ∑ x ∈ range n, p (pt x y) := by
    rw [← List.sum_toFinset _ (List.nodup_range.product List.nodup_range)]
    have e : (List.range n ×ˢ List.range n).toFinset = range n ×ˢ range n := by
      ext ⟨i, j⟩; simp
    rw [e, sum_product, sum_comm]
  have rng : (List.range n).toFinset = range n := by ext; simp
  have shift (f : ℕ → Record) : (∑ i ∈ range n, f (i + 1)) + f 0 =
      (∑ i ∈ range n, f i) + f n := (sum_range_succ' f n).symm.trans (sum_range_succ f n)
  have h := sum_congr (s₁ := range n) rfl (fun y _ => shift (fun x => mark (pt x y)))
  have v := shift (fun y => ∑ x ∈ range n, mark (pt x y))
  simp only [sum_add_distrib] at h
  simp only [lattice, List.map_append, List.map_map, Function.comp_def, List.sum_append,
    point both, ← List.sum_toFinset _ List.nodup_range, rng]
  simp only [both, corners, sum_add_distrib]
  calc
    _ = ((∑ y ∈ range n, ∑ x ∈ range n, mark (pt x y)) + ∑ i ∈ range n, mark (pt n i)) +
        ((∑ y ∈ range n, ∑ x ∈ range n, mark (pt x y)) + ∑ i ∈ range n, mark (pt i n)) +
        (∑ i ∈ range n, mark (pt n i)) + ∑ i ∈ range n, mark (pt i n) := by abel
    _ = _ := by rw [← h, ← v]; abel

private theorem rim_sum (n : ℕ) (p : Site → Record) :
    ((rim n).map p).sum = (∑ i ∈ range n, p (pt i 0)) + (∑ i ∈ range n, p (pt n i)) +
      (∑ i ∈ range n, p (pt (i + 1) n)) + ∑ i ∈ range n, p (pt 0 (i + 1)) := by
  have rng : (List.range n).toFinset = range n := by ext; simp
  simp only [rim, List.map_append, List.map_map, Function.comp_def, List.sum_append,
    ← List.sum_toFinset _ List.nodup_range, rng]

private def out (x : Site) := side apex x true
private def back (x : Site) := side x apex false

private theorem rim_shift (n : ℕ) : ((rim n).map out).sum =
    ∑ i ∈ range n, (out (pt (i + 1) 0) + out (pt n (i + 1)) + out (pt i n) + out (pt 0 i)) := by
  have shift (f : ℕ → Record) : (∑ i ∈ range n, f (i + 1)) + f 0 =
      (∑ i ∈ range n, f i) + f n := (sum_range_succ' f n).symm.trans (sum_range_succ f n)
  rw [rim_sum]
  simp only [sum_add_distrib]
  apply add_right_cancel (b := out (pt n 0) + out (pt n n) + out (pt 0 0) + out (pt 0 n))
  have h := shift (fun i => out (pt i 0))
  have v := shift (fun i => out (pt n i))
  have t := shift (fun i => out (pt i n))
  have l := shift (fun i => out (pt 0 i))
  convert congrArg₂ (· + ·) (congrArg₂ (· + ·) h.symm v.symm) (congrArg₂ (· + ·) t l) using 1 <;>
    abel

private theorem cone (n : ℕ) (f : Link → ℤ)
    (off : ∀ i, f (i, 0, false) = 0 ∧ f (n, i, true) = 0 ∧
      f (i, n, false) = 0 ∧ f (0, i, true) = 0) :
    (∑ i ∈ range n, border n i) = (∑ i ∈ range n, gaps f n i) +
      (∑ i ∈ range n, corners n i) + (((rim n).map (apex, ·)).map arc).sum := by
  have eq : (fun p => arc (apex, p)) = fun p => out p + back p := rfl
  rw [List.map_map, Function.comp_def, eq, List.sum_map_add, rim_shift, rim_sum]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨s, e, t, w⟩ := off i
  simp only [border, cap, gaps, (flank_zero s).2, (flank_zero e).2, (flank_zero t).1,
    (flank_zero w).1, corners, out, back, pt, tail, tip, Bool.false_eq_true, ↓reduceIte]
  abel

/-- On a valid balanced grid the paired mesh and perimeter arcs admit a connected
tiling, with both marks at every active vertex except the apex and the far corner. -/
theorem assembled {d : Grid} (h : Valid d) (b : Balanced d) :
    Tiled (total (arcs d) (extras d ++ lattice d.1.length)) := by
  obtain ⟨f, mag, zero⟩ := (balanced_iff h).mp b
  let n := d.1.length
  have pos : 0 < n := lt_of_lt_of_le (by decide : 0 < 8) h.1
  have off (i : ℕ) : f (i, 0, false) = 0 ∧ f (n, i, true) = 0 ∧
      f (i, n, false) = 0 ∧ f (0, i, true) = 0 := by
    simp only [← Int.natAbs_eq_zero, mag]
    have e := padded (e := (n, i, true)) h
    have t := padded (e := (i, n, false)) h
    dsimp only [n] at e t ⊢
    exact ⟨(axes d i i).1, by omega, by omega, (axes d i i).2⟩
  have a := frame pos (sheet pos (fun i => (mag i).trans_le (sizeAt_le _ _)) zero) off
  have eq : total (arcs d) (extras d ++ lattice n) = total (mesh d) (extras d) +
      ((lattice n).map both).sum + (((rim n).map (apex, ·)).map arc).sum := by
    simp only [total, arcs, List.map_append, List.sum_append, n]; abel
  rw [eq, interior mag, ledger, lattice_sum]
  rw [cone _ _ off] at a
  unfold square at a
  simp only [cell, sum_add_distrib] at a
  simp only [sum_add_distrib, pt, n] at a ⊢
  convert a using 1
  abel

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid.Patch
