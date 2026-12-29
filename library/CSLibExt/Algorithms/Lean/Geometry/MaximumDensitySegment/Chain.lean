/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.MaximumDensitySegment.Prefixes
public import CSLibExt.Algorithms.Lean.Geometry.ConvexHull
import MathlibExt.Geometry.SecantSlope.DominatedStart
import Mathlib.Tactic.Linarith

/-!
# Lower-chain pruning for prefix points

Given ordered labeled starts, discard a point when its two neighboring secants turn
clockwise or are collinear. The replacement preserves the best slope to *every* later
target. Never prune across the boundary of a query's legal starts: an otherwise dominated
point may be the only point whose width is legal.
-/

public section

namespace Cslib.Algorithms.Lean.MaximumDensitySegment

/-- **Slope between two labeled prefixes.** The index does not enter the arithmetic;
it travels with the point so a geometric optimum can yield original segment endpoints.

Source: K.-M. Chung and H.-I. Lu, *An Optimal Algorithm for the Maximum-Density Segment
Problem*, arXiv:cs/0311020v1 (2003), [§1, pp. 1–2](https://arxiv.org/pdf/cs/0311020v1#page=1),
on prefix sums and density. -/
@[expose] def slope (a b : Point) := (b.y-a.y)/(b.x-a.x)

private def popMiddle (a b c : Point) := a.x < b.x ∧ b.x < c.x ∧
  (c.y-b.y)*(b.x-a.x) ≤ (b.y-a.y)*(c.x-b.x)

private instance instDecidablePopMiddle (a b c : Point) : Decidable (popMiddle a b c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem bypass {a b c r : Point} (turn : popMiddle a b c) (late : c.x < r.x) :
    slope b r ≤ max (slope a r) (slope c r) := by
  obtain ⟨ab,bc,cross⟩ := turn
  have h := SecantSlope.middle_le_max (a := b.y-a.y) (b := c.y-b.y) (c := r.y-c.y)
    (sub_pos.mpr ab) (sub_pos.mpr bc) (sub_pos.mpr late) cross
  simpa only [slope,sub_add_sub_cancel'] using h

private def push (a : Point) : List Point → List Point
  | b::c::l => if popMiddle a b c then push a (c::l) else a::b::c::l
  | l => a::l

private def Represents (xs ys : List Point) := ys ⊆ xs ∧ ∀ r : Point,
  (∀ p ∈ xs, p.x < r.x) → ∀ p ∈ xs, ∃ q ∈ ys, slope p r ≤ slope q r

private theorem unchanged (l : List Point) : Represents l l :=
  ⟨fun _ h => h,fun _ _ p m => ⟨p,m,le_rfl⟩⟩

private theorem push_spec (a : Point) : ∀ l, Represents (a::l) (push a l)
  | [] => unchanged _
  | [b] => unchanged _
  | b::c::l => by
    rw [push]; split
    next h =>
      obtain ⟨sub,dom⟩ := push_spec a (c::l)
      have inc : a::c::l ⊆ a::b::c::l := List.Sublist.subset (.cons_cons _ (.cons _ (.refl _)))
      refine ⟨fun _ h => inc (sub h),?_⟩; intro r late p m
      have nextPt := dom r (fun k hk => late k (inc hk))
      by_cases same : p = b
      · subst p; have cmp := bypass h (late c (by simp))
        rcases le_max_iff.mp cmp with left | right
        · obtain ⟨q,qm,up⟩ := nextPt a (by simp); exact ⟨q,qm,left.trans up⟩
        · obtain ⟨q,qm,up⟩ := nextPt c (by simp); exact ⟨q,qm,right.trans up⟩
      · exact nextPt p (by simpa [List.mem_cons,same] using m)
    next => exact unchanged _

/-- **Reusable lower chain of start points.** On increasing cumulative widths, this
stack insertion removes non-increasing turns by cross multiplication, with no rounding
or division. Its retained points always belong to the input, even when there are ties.

Source: chain filter derived here for the prefix densities of K.-M. Chung and H.-I. Lu, *An
Optimal Algorithm for the Maximum-Density Segment Problem*, arXiv:cs/0311020v1 (2003), [§1,
equation (1)](https://arxiv.org/pdf/cs/0311020v1#page=2); this is not their linear-time
algorithm. -/
def chain : List Point → List Point
  | [] => []
  | a::l => push a (chain l)

/-- **A chain preserves the best slope to every point on its right.** Each original
start is dominated by a retained original start (not necessarily by the same one for
different targets). The target need not itself occur among the starts.

Source: uniform geometric pruning proved here using the adjacent-density comparison in K.-M.
Chung and H.-I. Lu, *An Optimal Algorithm for the Maximum-Density Segment Problem*,
arXiv:cs/0311020v1 (2003), [§1, equation (1), p. 2](https://arxiv.org/pdf/cs/0311020v1#page=2). -/
theorem chain_spec (l : List Point) : chain l ⊆ l ∧ ∀ r : Point, (∀ p ∈ l, p.x < r.x) →
    ∀ p ∈ l, ∃ q ∈ chain l, slope p r ≤ slope q r := by
  induction l with
  | nil => exact unchanged _
  | cons a l ih =>
    obtain ⟨sub,dom⟩ := push_spec a (chain l)
    have inc : a::chain l ⊆ a::l := List.cons_subset_cons _ ih.1
    refine ⟨fun _ h => inc (sub h),?_⟩; intro r late p m
    have nextPt := dom r (fun k hk => late k (inc hk)); rcases List.mem_cons.mp m with rfl | m
    · exact nextPt p (.head _)
    · obtain ⟨q,hq,le⟩ := ih.2 r (fun k hk => late k (.tail _ hk)) p m
      obtain ⟨z,hz,up⟩ := nextPt q (.tail _ hq); exact ⟨z,hz,le.trans up⟩


private theorem push_sub (a : Point) : ∀ l, (push a l).Sublist (a::l)
  | [] => .refl _
  | [b] => .refl _
  | b::c::l => by
    rw [push]; split
    · exact (push_sub a (c::l)).trans (.cons_cons _ (.cons _ (.refl _)))
    · exact .refl _

private theorem chain_sub : ∀ l : List Point, (chain l).Sublist l
  | [] => .refl _
  | a::l => (push_sub a (chain l)).trans (.cons_cons a (chain_sub l))

private def reflPoint (p : Point) : ℚ × ℚ := (-p.x,p.y)

open Cslib.Algorithms.Lean.Geometry in
private theorem push_projection (a : Point) : ∀ l, (a::l).Pairwise (fun p q => p.x < q.x) →
    (push a l).map reflPoint = reflPoint a :: (popNonLeft (reflPoint a) (l.map reflPoint)).ret
  | [],_ => rfl
  | [b],_ => rfl
  | b::c::l,sorted => by
    have hx := (List.pairwise_cons.mp sorted).1 b (.head _)
    have hy := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 c (.head _)
    have orient : cross (reflPoint b-reflPoint c) (reflPoint a-reflPoint c) ≤ 0 ↔
        popMiddle a b c := by
      simp only [popMiddle,hx,hy,true_and,cross_apply,reflPoint,Prod.fst_sub,Prod.snd_sub]
      constructor <;> intro h <;> linarith only [h]
    rw [push]; simp only [List.map_cons,popNonLeft,Cslib.Algorithms.Lean.TimeM.ret_bind]
    by_cases turn : popMiddle a b c
    · rw [ite_eq_left turn,ite_eq_left (orient.mpr turn)]
      exact push_projection a (c::l) (sorted.sublist (.cons_cons _ (.cons _ (.refl _))))
    · rw [ite_eq_right turn,ite_eq_right (fun h => turn (orient.mp h))]; rfl

open Cslib.Algorithms.Lean.Geometry in
private theorem scan_append (acc xs ys : List (ℚ × ℚ)) :
    (chainScan acc (xs ++ ys)).ret = (chainScan (chainScan acc xs).ret ys).ret := by
  induction xs generalizing acc with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.cons_append,chainScan,Cslib.Algorithms.Lean.TimeM.ret_bind]; apply ih

open Cslib.Algorithms.Lean.Geometry in
/-- **Agreement with Andrew's lower hull after forgetting the index labels.** Reflect
the horizontal coordinate to process strictly increasing prefixes from right to left.
The retained coordinates are precisely the reverse of the existing lower-hull output in
this reflected plane. The segment solver also keeps the original endpoint identities.

Source: the scan of Andrew (1979), as formalized by `Geometry.lowerHull`; its labeled
specialization here serves the maximum-density problem of K.-M. Chung and H.-I. Lu, *An Optimal
Algorithm for the Maximum-Density Segment Problem*, arXiv:cs/0311020v1 (2003),
[§1](https://arxiv.org/pdf/cs/0311020v1#page=1). -/
theorem chain_lowerHull (l : List Point) (sorted : l.Pairwise (fun p q => p.x < q.x)) :
    (chain l).map (fun p => (-p.x,p.y)) =
      (lowerHull (l.reverse.map fun p => (-p.x,p.y))).ret.reverse := by
  change (chain l).map reflPoint = (lowerHull (l.reverse.map reflPoint)).ret.reverse
  simp only [lowerHull,Cslib.Algorithms.Lean.TimeM.ret_bind,Cslib.Algorithms.Lean.TimeM.ret_pure,
    List.reverse_reverse]
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ss := sorted.sublist (List.Sublist.cons_cons a (chain_sub l))
    rw [chain,push_projection _ _ ss,List.reverse_cons,List.map_append,scan_append]
    change _ = reflPoint a ::
      (popNonLeft (reflPoint a) (chainScan [] (l.reverse.map reflPoint)).ret).ret
    rw [ih (List.pairwise_cons.mp sorted).2]

end Cslib.Algorithms.Lean.MaximumDensitySegment
