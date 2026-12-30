/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout
import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.LayoutPlan
import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.PlanSwitch
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith

/-!
# From a satisfying assignment to a network

If a well-formed MONOTONE 3-SAT instance is satisfiable, the instance built from it is well formed
and feasible (`Layout.build_feasible`). The network consists of the sides of the box, the lines of
the plan for the switches given by the assignment, short lists of segments inside the gadgets, and
connections of the white points to the grey points.
-/

/-!
## Local networks for the assignments of least cost

For every gadget and every assignment of its strips of least cost, `locNet` lists segments of total
length `localLength`. Together with the sides without a strip and the strip paths (`freeNet`) they
contain a shortest route from each grey point to each black point and between the two grey points.
These five routes are listed in `locPaths`, and `localCheck_of_cost` checks them and the total
length by `decide`. This is all that is said about `locNet` here. The other pairs of points of a
gadget follow later (`Plan.Switch.net`) from these routes, the lines of the plan, the segments
across the strips at their switches, and the connections of the white points to the grey points next
to them, which these checks do not cover. Coordinates are in units of the source.

In a CLAUSE with the assignment `(true, true, false)`, the paths of the strips on the right and on
the top both end at `b₂`. In `freeNet` the path of the top strip ends where it meets the path of the
right strip, and the two share the rest.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadget

open Set

/-! ### Checked routes in source units -/

-- Some segment of the network (going right or up) contains the points `p` and `q`.
def covers (net : List ((ℕ × ℕ) × (ℕ × ℕ))) (p q : ℕ × ℕ) : Bool :=
  net.any fun t =>
    decide ((t.1.2 = t.2.2 ∧ p.2 = t.1.2 ∧ q.2 = t.1.2 ∧ t.1.1 ≤ p.1 ∧ p.1 ≤ t.2.1 ∧ t.1.1 ≤ q.1 ∧
        q.1 ≤ t.2.1) ∨
      (t.1.1 = t.2.1 ∧ p.1 = t.1.1 ∧ q.1 = t.1.1 ∧ t.1.2 ≤ p.2 ∧ p.2 ≤ t.2.2 ∧ t.1.2 ≤ q.2 ∧
        q.2 ≤ t.2.2))

-- The point `r` lies in the rectangle of `p` and `q`.
def inRectN (p r q : ℕ × ℕ) : Bool :=
  decide ((p.1 ≤ r.1 ∧ r.1 ≤ q.1 ∨ q.1 ≤ r.1 ∧ r.1 ≤ p.1) ∧
    (p.2 ≤ r.2 ∧ r.2 ≤ q.2 ∨ q.2 ≤ r.2 ∧ r.2 ≤ p.2))

-- The path from `p` through the listed points to `q` runs in the network: both ends of each step
-- lie on one segment of the network, and each listed point lies in the rectangle of the point
-- before it and `q`.
def routeOK (net : List ((ℕ × ℕ) × (ℕ × ℕ))) (q : ℕ × ℕ) : ℕ × ℕ → List (ℕ × ℕ) → Bool
  | p, [] => decide (p = q) || covers net p q
  | p, r :: w => covers net p r && inRectN p r q && routeOK net q r w

theorem segment_of_covers {net : List ((ℕ × ℕ) × (ℕ × ℕ))} {x y σ : ℝ} (hσ : 0 ≤ σ)
    {U : Set (ℝ × ℝ)} (hU : ∀ t ∈ net, segment ℝ (place x y σ t.1) (place x y σ t.2) ⊆ U)
    {p q : ℕ × ℕ} (h : covers net p q = true) :
    ((place x y σ p).1 = (place x y σ q).1 ∨ (place x y σ p).2 = (place x y σ q).2) ∧
      segment ℝ (place x y σ p) (place x y σ q) ⊆ U := by
  obtain ⟨t, ht, hc⟩ := List.any_eq_true.mp h
  have le : ∀ {a b : ℕ}, a ≤ b → σ * (a : ℝ) ≤ σ * (b : ℝ) := fun h =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast h) hσ
  simp only [decide_eq_true_eq] at hc
  rcases hc with ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ | ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  · have hs : (place x y σ t.1).2 = (place x y σ t.2).2 := by simp [place, h₁]
    refine ⟨Or.inr (by simp [place, h₂, h₃]), ?_⟩
    refine ((convex_segment _ _).segment_subset ?_ ?_).trans (hU t ht)
    · rw [mem_segment_of_snd_eq hs]
      refine ⟨by simp [place, h₂], mem_uIcc.mpr (Or.inl ⟨?_, ?_⟩)⟩ <;> simp only [place]
      · linarith [le h₄]
      · linarith [le h₅]
    · rw [mem_segment_of_snd_eq hs]
      refine ⟨by simp [place, h₃], mem_uIcc.mpr (Or.inl ⟨?_, ?_⟩)⟩ <;> simp only [place]
      · linarith [le h₆]
      · linarith [le h₇]
  · have hs : (place x y σ t.1).1 = (place x y σ t.2).1 := by simp [place, h₁]
    refine ⟨Or.inl (by simp [place, h₂, h₃]), ?_⟩
    refine ((convex_segment _ _).segment_subset ?_ ?_).trans (hU t ht)
    · rw [mem_segment_of_fst_eq hs]
      refine ⟨by simp [place, h₂], mem_uIcc.mpr (Or.inl ⟨?_, ?_⟩)⟩ <;> simp only [place]
      · linarith [le h₄]
      · linarith [le h₅]
    · rw [mem_segment_of_fst_eq hs]
      refine ⟨by simp [place, h₃], mem_uIcc.mpr (Or.inl ⟨?_, ?_⟩)⟩ <;> simp only [place]
      · linarith [le h₆]
      · linarith [le h₇]

-- Soundness of the route check: if `U` contains the placed copies of the segments of the network
-- and the check accepts a path from `p` to `q`, then `U` contains a shortest route between the
-- placed copies of `p` and `q`.
theorem route_of_routeOK {net : List ((ℕ × ℕ) × (ℕ × ℕ))} {x y σ : ℝ} (hσ : 0 ≤ σ)
    {U : Set (ℝ × ℝ)} (hU : ∀ t ∈ net, segment ℝ (place x y σ t.1) (place x y σ t.2) ⊆ U)
    {q : ℕ × ℕ} : ∀ (w : List (ℕ × ℕ)) (p : ℕ × ℕ), routeOK net q p w = true →
      ShortestRoute U (place x y σ p) (place x y σ q)
  | [], p, h => by
    simp only [routeOK, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | h
    · exact ShortestRoute.refl U _
    · obtain ⟨hax, hs⟩ := segment_of_covers hσ hU h
      exact ShortestRoute.of_segment hax hs
  | r :: w, p, h => by
    simp only [routeOK, Bool.and_eq_true] at h
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
    obtain ⟨hax, hs⟩ := segment_of_covers hσ hU h₁
    have le : ∀ {a b : ℕ}, a ≤ b → σ * (a : ℝ) ≤ σ * (b : ℝ) := fun h =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast h) hσ
    simp only [inRectN, decide_eq_true_eq] at h₂
    refine (ShortestRoute.of_segment hax hs).trans (route_of_routeOK hσ hU w r h₃) ⟨?_, ?_⟩
    · rw [mem_uIcc]
      rcases h₂.1 with ⟨a, b⟩ | ⟨a, b⟩
      · left; simp only [place]; constructor <;> linarith [le a, le b]
      · right; simp only [place]; constructor <;> linarith [le a, le b]
    · rw [mem_uIcc]
      rcases h₂.2 with ⟨a, b⟩ | ⟨a, b⟩
      · left; simp only [place]; constructor <;> linarith [le a, le b]
      · right; simp only [place]; constructor <;> linarith [le a, le b]

/-! ### The local networks -/

-- The sides without a strip and the strip paths inside a gadget, with the exception described
-- above.
def freeNet (s : Shape) (v : List Bool) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  if s = clause ∧ v = [true, true, false] then
    sideSegs₀ s ++ [((0, 0), (0, 50)), ((60, 0), (60, 50)), ((60, 50), (70, 50)),
      ((0, 40), (60, 40))]
  else sideSegs₀ s ++ stripSegs₀ s v

-- The local network of a gadget for an assignment of least cost, and the empty list otherwise.
def locNet (s : Shape) (v : List Bool) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  if s = negator then
    match v with
    | [false, true] => [((40, 20), (80, 20)), ((40, 0), (40, 60))]
    | [true, false] => [((20, 40), (80, 40)), ((60, 0), (60, 40))]
    | _ => []
  else if s = splitter then
    match v with
    | [false, false, false] => [((20, 30), (35, 30)), ((20, 70), (35, 70)), ((35, 30), (35, 77))]
    | [true, true, true] => [((32, 30), (42, 30)), ((32, 20), (32, 77))]
    | _ => []
  else if s = turnA then
    match v with
    | [false, false] => [((20, 0), (20, 40))]
    | [true, true] => [((0, 20), (40, 20))]
    | _ => []
  else if s = turnB then
    match v with
    | [false, false] => [((20, 40), (60, 40))]
    | [true, true] => [((40, 20), (40, 60))]
    | _ => []
  else if s = clause then
    match v with
    | [false, false, false] => [((20, 30), (50, 30)), ((50, 0), (50, 40))]
    | [false, false, true] => [((20, 30), (70, 30)), ((50, 0), (50, 30))]
    | [false, true, true] => [((20, 30), (60, 30)), ((50, 0), (50, 30))]
    | [true, false, false] => [((30, 10), (70, 10)), ((30, 0), (30, 40))]
    | [true, false, true] => [((30, 10), (70, 10)), ((30, 0), (30, 50))]
    | [true, true, false] => [((30, 10), (60, 10)), ((30, 0), (30, 40))]
    | [true, true, true] => [((30, 10), (60, 10)), ((30, 0), (30, 50))]
    | _ => []
  else if s = adaptorA then
    match v with
    | [false, false] => [((10, 18), (25, 18)), ((10, 38), (25, 38)), ((25, 18), (25, 43))]
    | [true, true] => [((20, 18), (32, 18)), ((20, 0), (20, 43))]
    | _ => []
  else if s = adaptorB then
    match v with
    | [false, false] => [((0, 20), (43, 20)), ((18, 20), (18, 32))]
    | [true, true] => [((18, 25), (43, 25)), ((18, 10), (18, 25)), ((38, 10), (38, 25))]
    | _ => []
  else if s = dummy then
    match v with
    | [false] => [((20, 0), (20, 40))]
    | [true] => [((0, 20), (30, 20))]
    | _ => []
  else []

-- The points between the ends of the five routes, from `g₁` to `b₁`, from `g₁` to `b₂`, from `g₂`
-- to `b₁`, from `g₂` to `b₂` and from `g₁` to `g₂`.
def locPaths (s : Shape) (v : List Bool) : List (List (ℕ × ℕ)) :=
  if s = negator then
    match v with
    | [false, true] =>
      [[(40, 20), (40, 0), (20, 0)],
        [(40, 60), (60, 60), (80, 60)],
        [(40, 20), (40, 0), (20, 0)],
        [(80, 20), (80, 40), (80, 60)],
        [(40, 20)]]
    | [true, false] =>
      [[(20, 40), (20, 20), (20, 0)],
        [(60, 40), (80, 40), (80, 60)],
        [(60, 0), (40, 0), (20, 0)],
        [(60, 40), (80, 40), (80, 60)],
        [(60, 40)]]
    | _ => []
  else if s = splitter then
    match v with
    | [false, false, false] =>
      [[(20, 70), (20, 30), (20, 20), (20, 0)],
        [(35, 70), (35, 77), (42, 77)],
        [(32, 30), (20, 30), (20, 20), (20, 0)],
        [(35, 70), (35, 77), (42, 77)],
        [(35, 70)]]
    | [true, true, true] =>
      [[(32, 30), (32, 20), (20, 20), (0, 20)],
        [(32, 77), (35, 77), (42, 77)],
        [(32, 30), (32, 20), (20, 20), (0, 20)],
        [(42, 30), (42, 70), (42, 77)],
        [(32, 30)]]
    | _ => []
  else if s = turnA then
    match v with
    | [false, false] =>
      [[(20, 0)],
        [(20, 40), (40, 40), (60, 40)],
        [(20, 0)],
        [(20, 40), (40, 40), (60, 40)],
        []]
    | [true, true] =>
      [[(0, 20)],
        [(40, 20), (40, 40), (40, 60)],
        [(0, 20)],
        [(40, 20), (40, 40), (40, 60)],
        []]
    | _ => []
  else if s = turnB then
    match v with
    | [false, false] =>
      [[(20, 40), (20, 20), (20, 0)],
        [(60, 40)],
        [(20, 40), (20, 20), (20, 0)],
        [(60, 40)],
        []]
    | [true, true] =>
      [[(40, 20), (20, 20), (0, 20)],
        [(40, 60)],
        [(40, 20), (20, 20), (0, 20)],
        [(40, 60)],
        []]
    | _ => []
  else if s = clause then
    match v with
    | [false, false, false] =>
      [[(20, 30), (20, 10), (20, 0)],
        [(50, 30), (50, 40), (60, 40), (70, 40)],
        [(50, 0), (30, 0), (20, 0)],
        [(50, 30), (50, 40), (60, 40), (70, 40)],
        [(50, 30)]]
    | [false, false, true] =>
      [[(20, 30), (20, 10), (20, 0)],
        [(50, 30), (60, 30), (70, 30), (70, 40)],
        [(50, 0), (30, 0), (20, 0)],
        [(50, 30), (60, 30), (70, 30), (70, 40)],
        [(50, 30)]]
    | [false, true, true] =>
      [[(20, 30), (20, 10), (20, 0)],
        [(50, 30), (60, 30), (60, 40), (60, 50)],
        [(50, 0), (30, 0), (20, 0)],
        [(50, 30), (60, 30), (60, 40), (60, 50)],
        [(50, 30)]]
    | [true, false, false] =>
      [[(30, 10), (30, 0), (20, 0)],
        [(30, 40), (50, 40), (60, 40), (70, 40)],
        [(30, 10), (30, 0), (20, 0)],
        [(60, 10), (70, 10), (70, 30), (70, 40)],
        [(30, 10)]]
    | [true, false, true] =>
      [[(30, 10), (30, 0), (20, 0)],
        [(30, 40), (30, 50), (50, 50), (60, 50)],
        [(30, 10), (30, 0), (20, 0)],
        [(60, 10), (70, 10), (70, 30), (70, 40)],
        [(30, 10)]]
    | [true, true, false] =>
      [[(30, 10), (30, 0), (20, 0)],
        [(30, 40), (50, 40), (60, 40), (60, 50)],
        [(30, 10), (30, 0), (20, 0)],
        [(60, 10), (60, 30), (60, 40), (60, 50)],
        [(30, 10)]]
    | [true, true, true] =>
      [[(30, 10), (30, 0), (20, 0)],
        [(30, 40), (30, 50), (50, 50), (60, 50)],
        [(30, 10), (30, 0), (20, 0)],
        [(60, 10), (60, 30), (60, 40), (60, 50)],
        [(30, 10)]]
    | _ => []
  else if s = adaptorA then
    match v with
    | [false, false] =>
      [[(10, 38), (10, 18), (10, 0)],
        [(25, 38), (25, 43), (32, 43)],
        [(20, 18), (10, 18), (10, 0)],
        [(25, 38), (25, 43), (32, 43)],
        [(25, 38)]]
    | [true, true] =>
      [[(20, 18), (20, 0), (10, 0)],
        [(20, 43), (25, 43), (32, 43)],
        [(20, 18), (20, 0), (10, 0)],
        [(32, 18), (32, 38), (32, 43)],
        [(20, 18)]]
    | _ => []
  else if s = adaptorB then
    match v with
    | [false, false] =>
      [[(18, 20), (0, 20), (0, 10)],
        [(18, 32), (38, 32), (43, 32)],
        [(18, 20), (0, 20), (0, 10)],
        [(43, 20), (43, 25), (43, 32)],
        [(18, 20)]]
    | [true, true] =>
      [[(18, 20), (18, 10), (0, 10)],
        [(38, 25), (43, 25), (43, 32)],
        [(38, 10), (18, 10), (0, 10)],
        [(38, 25), (43, 25), (43, 32)],
        [(38, 25)]]
    | _ => []
  else if s = dummy then
    match v with
    | [false] =>
      [[(20, 0)],
        [(20, 40), (30, 40)],
        [(20, 0)],
        [(20, 40), (30, 40)],
        []]
    | [true] =>
      [[(0, 20)],
        [(30, 20), (30, 40)],
        [(0, 20)],
        [(30, 20), (30, 40)],
        []]
    | _ => []
  else []

-- The check of a local network: the five routes, its total length, and that its segments go right
-- or up.
def localCheck (s : Shape) (v : List Bool) : Bool :=
  let net := freeNet s v ++ locNet s v
  let w := locPaths s v
  routeOK net (0, 0) s.g₁ (w.getD 0 []) && routeOK net (s.W, s.H) s.g₁ (w.getD 1 []) &&
    routeOK net (0, 0) s.g₂ (w.getD 2 []) && routeOK net (s.W, s.H) s.g₂ (w.getD 3 []) &&
    routeOK net s.g₂ s.g₁ (w.getD 4 []) &&
    decide (((locNet s v).map fun t => (t.2.1 - t.1.1) + (t.2.2 - t.1.2)).sum = localLength s v) &&
    (locNet s v).all fun t => decide ((t.1.1 = t.2.1 ∧ t.1.2 ≤ t.2.2) ∨
      (t.1.2 = t.2.2 ∧ t.1.1 ≤ t.2.1))

-- For every gadget and every assignment of least cost, the local network passes the check.
theorem localCheck_of_cost {s : Shape} (hs : s ∈ shapes) {v : List Bool}
    (hv : v.length = s.strips.length) (hc : cost s v = Layout.costMin s) :
    localCheck s v = true := by
  simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, v⟩⟩⟩ <;> simp [negator] at hv
    cases a <;> cases b <;> first | decide | exact absurd hc (by decide)
  · rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, v⟩⟩⟩⟩ <;> simp [splitter] at hv
    cases a <;> cases b <;> cases c <;> first | decide | exact absurd hc (by decide)
  · rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, v⟩⟩⟩ <;> simp [turnA] at hv
    cases a <;> cases b <;> first | decide | exact absurd hc (by decide)
  · rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, v⟩⟩⟩ <;> simp [turnB] at hv
    cases a <;> cases b <;> first | decide | exact absurd hc (by decide)
  · rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, v⟩⟩⟩⟩ <;> simp [clause] at hv
    cases a <;> cases b <;> cases c <;> first | decide | exact absurd hc (by decide)
  · rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, v⟩⟩⟩ <;> simp [adaptorA] at hv
    cases a <;> cases b <;> first | decide | exact absurd hc (by decide)
  · rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, v⟩⟩⟩ <;> simp [adaptorB] at hv
    cases a <;> cases b <;> first | decide | exact absurd hc (by decide)
  · rcases v with _ | ⟨a, _ | ⟨b, v⟩⟩ <;> simp [dummy] at hv
    cases a <;> decide

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadget

/-!
## A network from a satisfying assignment

Let `ν` be an assignment of the lines for which every gadget has its least cost. By `cost_assign`,
these include the assignments that give opposite values to each pair of lines `2 v` and `2 v + 1`,
unused pairs included, and make one of the three lines of every clause true. The network `yesNet`
for `ν` consists of the sides of the box, the lines of the plan for the switches given by `ν`, the
segments of `locNet` in every gadget, and the connections of the white points to the grey points
next to them. It satisfies `Plan.Net` (`yesNet_net`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout

open Gadget Plan

section Forward

variable {m : ℕ} {lit : ℕ → ℕ} (hlit : ∀ p < 3 * m, lit p < 6 * m) (ν : ℕ → Bool)

/-! ### The switches of an assignment -/

-- The switch of the strip at the bottom of a gadget: its left end for the value `true`, and its
-- right end, moved to the left by `dent`, for `false`.
noncomputable def kSw (α : Gadgets m) : ℝ :=
  match rt α.1 with
  | some β => if val lit ν α.1 .bottom then (plan m lit hlit).x₀ α
      else scale m * ((X m lit β + (shape β).W : ℕ) : ℝ) - scale m * (dent lit ν β : ℝ)
  | none => 0

-- The switch of the strip on the left of a gadget: its upper end for the value `true` and its lower
-- end for `false`.
noncomputable def hSw (α : Gadgets m) : ℝ :=
  match up m lit α.1 with
  | some β => if val lit ν α.1 .left then scale m * ((Y m β + (shape β).H : ℕ) : ℝ)
      else (plan m lit hlit).y₀ α
  | none => 0

theorem kSw_eq {α β : Gadgets m} (h : (plan m lit hlit).Hs α β) :
    kSw hlit ν α = if val lit ν α.1 .bottom then (plan m lit hlit).x₀ α
      else (plan m lit hlit).x₁ β - scale m * (dent lit ν β.1 : ℝ) := by
  have h' : rt α.1 = some β.1 := h
  unfold kSw; rw [h']; rfl

theorem hSw_eq {α β : Gadgets m} (h : (plan m lit hlit).V α β) :
    hSw hlit ν α = if val lit ν α.1 .left then (plan m lit hlit).y₁ β
      else (plan m lit hlit).y₀ α := by
  have h' : up m lit α.1 = some β.1 := h
  unfold hSw; rw [h']; rfl

-- If `dent` is not `0` for the gadget `β`, then `β` has a strip of the value `true` on its right,
-- and the left border of this strip is `dent` units of the source to the left of the right side of
-- `β`.
theorem dent_spec (β : Gadgets m) : dent lit ν β.1 = 0 ∨ ∃ α, (plan m lit hlit).V α β ∧
    (plan m lit hlit).x₀ α = (plan m lit hlit).x₁ β - scale m * (dent lit ν β.1 : ℝ) ∧
      val lit ν β.1 .right = true := by
  by_cases h : dent lit ν β.1 = 0
  · exact Or.inl h
  obtain ⟨α, hα, h₁, h₂, h₃⟩ := exists_right_of_dent (m := m) h β.2
  refine Or.inr ⟨⟨α, hα⟩, h₁, ?_, h₃⟩
  have e := X_up h₁
  rw [h₂] at e
  have e' : (X m lit α : ℝ) + dent lit ν β.1 = ((X m lit β.1 + (shape β.1).W : ℕ) : ℝ) := by
    exact_mod_cast e
  simp only [plan]
  rw [← e']; ring

theorem dent_lt (β : Gadgets m) : (plan m lit hlit).u₂ β <
    (plan m lit hlit).x₁ β - scale m * (dent lit ν β.1 : ℝ) := by
  rcases dent_spec hlit ν β with h | ⟨α, h₁, h₂, -⟩
  · rw [h, Nat.cast_zero, mul_zero, sub_zero]
    exact ((plan m lit hlit).bounds_x β).2.2.2.1
  · rw [← h₂]
    exact ((plan m lit hlit).V_spec h₁).2.2.1

theorem dent_nonneg (β : Addr) : (0 : ℝ) ≤ scale m * (dent lit ν β : ℝ) := by positivity

theorem kSw_mem {α β : Gadgets m} (h : (plan m lit hlit).Hs α β) :
    (plan m lit hlit).x₀ α ≤ kSw hlit ν α ∧ kSw hlit ν α ≤ (plan m lit hlit).x₁ β := by
  obtain ⟨k₁, k₂, k₃, k₄⟩ := (plan m lit hlit).Hs_spec h
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := (plan m lit hlit).bounds_x α
  obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := (plan m lit hlit).bounds_x β
  have d₁ := dent_lt hlit ν β
  have d₂ := dent_nonneg (m := m) (lit := lit) ν β.1
  rw [kSw_eq hlit ν h]
  split_ifs <;> constructor <;> linarith

theorem hSw_mem {α β : Gadgets m} (h : (plan m lit hlit).V α β) :
    (plan m lit hlit).y₀ α ≤ hSw hlit ν α ∧ hSw hlit ν α ≤ (plan m lit hlit).y₁ β := by
  obtain ⟨k₁, k₂, k₃, k₄⟩ := (plan m lit hlit).V_spec h
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := (plan m lit hlit).bounds_y α
  obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := (plan m lit hlit).bounds_y β
  rw [hSw_eq hlit ν h]
  split_ifs <;> constructor <;> linarith

-- The switches of an assignment of the lines.
noncomputable def yesSwitch : (plan m lit hlit).Switch :=
  Switch.ofLower (plan m lit hlit) (kSw hlit ν) (hSw hlit ν) (kSw_mem hlit ν) (hSw_mem hlit ν)

theorem yes_kB {α β : Gadgets m} (h : (plan m lit hlit).Hs α β) : (yesSwitch hlit ν).kB α =
    if val lit ν α.1 .bottom then (plan m lit hlit).x₀ α
      else (plan m lit hlit).x₁ β - scale m * (dent lit ν β.1 : ℝ) := by
  rw [← kSw_eq hlit ν h]; exact Switch.ofLower_kB (kSw_mem hlit ν) (hSw_mem hlit ν) h

theorem yes_hL {α β : Gadgets m} (h : (plan m lit hlit).V α β) : (yesSwitch hlit ν).hL α =
    if val lit ν α.1 .left then (plan m lit hlit).y₁ β else (plan m lit hlit).y₀ α := by
  rw [← hSw_eq hlit ν h]; exact Switch.ofLower_hL (kSw_mem hlit ν) (hSw_mem hlit ν) h

section Lines

variable {U : Set (ℝ × ℝ)}
  (hH : ∀ α, ∀ l ∈ (yesSwitch hlit ν).hLines α, HLine U l.1 l.2.1 l.2.2)
  (hV : ∀ α, ∀ l ∈ (yesSwitch hlit ν).vLines α, VLine U l.1 l.2.1 l.2.2)

include hH in
-- The segment across a vertical strip at its switch lies on a horizontal line of one of its two
-- gadgets.
theorem yes_crossV {α β : Gadgets m} (h : (plan m lit hlit).V α β) :
    HLine U ((yesSwitch hlit ν).hL α) ((plan m lit hlit).x₀ α) ((plan m lit hlit).x₁ β) := by
  obtain ⟨k₁, k₂, k₃, k₄⟩ := (plan m lit hlit).V_spec h
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := (plan m lit hlit).bounds_x α
  obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := (plan m lit hlit).bounds_x β
  have hv : val lit ν α.1 .left = val lit ν β.1 .right := val_up h
  rw [yes_hL hlit ν h]
  by_cases hl : val lit ν α.1 .left = true
  · rw [ite_eq_left hl]
    have hline : HLine U _ _ _ := hH β _ ((yesSwitch hlit ν).mem_y₁ β)
    have hk : (yesSwitch hlit ν).kT β ≤ (plan m lit hlit).x₀ α := by
      by_cases hγ : ∃ γ, (plan m lit hlit).Hs γ β
      · obtain ⟨γ, hγ⟩ := hγ
        obtain ⟨e₁, e₂, e₃, e₄⟩ := (plan m lit hlit).Hs_spec hγ
        obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := (plan m lit hlit).bounds_x γ
        rw [← (yesSwitch hlit ν).kB_eq hγ, yes_kB hlit ν hγ]
        split_ifs with hb
        · linarith
        · have ht : val lit ν γ.1 .bottom = val lit ν β.1 .top := val_rt hγ
          rcases val_right_top (ν := ν) h hγ with ⟨r₁, -⟩ | ⟨r₁, r₂⟩
          · rw [ht, ← r₁, ← hv] at hb; exact absurd hl hb
          · rw [← hv, ite_eq_left hl] at r₂
            have e := X_up h
            rw [r₁] at e
            have e' : (X m lit α.1 : ℝ) + 10 = ((X m lit β.1 + (shape β.1).W : ℕ) : ℝ) := by
              exact_mod_cast e
            rw [r₂]
            simp only [plan]
            rw [← e']; push_cast; linarith
      · rw [(yesSwitch hlit ν).kT_none (not_exists.mp hγ)]; exact a₀.le
    exact fun x h₁ h₂ => hline x (hk.trans h₁) (h₂.trans b₄.le)
  · rw [ite_eq_right hl]
    have hline : HLine U _ _ _ := hH α _ ((yesSwitch hlit ν).mem_y₀ α)
    have hk : (plan m lit hlit).x₁ β ≤ (yesSwitch hlit ν).kB α := by
      by_cases hγ : ∃ γ, (plan m lit hlit).Hs α γ
      · obtain ⟨γ, hγ⟩ := hγ
        obtain ⟨e₁, e₂, e₃, e₄⟩ := (plan m lit hlit).Hs_spec hγ
        obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := (plan m lit hlit).bounds_x γ
        have d₁ := dent_lt hlit ν γ
        have hb : val lit ν α.1 .left = val lit ν α.1 .bottom := val_left_eq_bottom h hγ
        rw [yes_kB hlit ν hγ, ite_eq_right (by rw [← hb]; exact hl)]
        linarith
      · rw [(yesSwitch hlit ν).kB_none (not_exists.mp hγ)]; exact b₄.le
    exact fun x h₁ h₂ => hline x (a₀.le.trans h₁) (h₂.trans hk)

include hV in
-- The segment across a horizontal strip at its switch lies on a vertical line: of one of its two
-- gadgets, or, if `dent` is not `0`, of the gadget below the strip on the right of the second one.
theorem yes_crossH {α β : Gadgets m} (h : (plan m lit hlit).Hs α β) :
    VLine U ((yesSwitch hlit ν).kB α) ((plan m lit hlit).y₀ α) ((plan m lit hlit).y₁ β) := by
  obtain ⟨k₁, k₂, k₃, k₄⟩ := (plan m lit hlit).Hs_spec h
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := (plan m lit hlit).bounds_y α
  obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := (plan m lit hlit).bounds_y β
  have hv : val lit ν α.1 .bottom = val lit ν β.1 .top := val_rt h
  rw [yes_kB hlit ν h]
  by_cases hl : val lit ν α.1 .bottom = true
  · rw [ite_eq_left hl]
    have hline : VLine U _ _ _ := hV α _ ((yesSwitch hlit ν).mem_x₀ α)
    have hk : (plan m lit hlit).y₁ β ≤ (yesSwitch hlit ν).hL α := by
      by_cases hγ : ∃ γ, (plan m lit hlit).V α γ
      · obtain ⟨γ, hγ⟩ := hγ
        obtain ⟨e₁, e₂, e₃, e₄⟩ := (plan m lit hlit).V_spec hγ
        obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := (plan m lit hlit).bounds_y γ
        have hb : val lit ν α.1 .left = val lit ν α.1 .bottom := val_left_eq_bottom hγ h
        rw [yes_hL hlit ν hγ, ite_eq_left (hb.trans hl)]
        linarith
      · rw [(yesSwitch hlit ν).hL_none (not_exists.mp hγ)]; exact b₄.le
    exact fun y h₁ h₂ => hline y (a₀.le.trans h₁) (h₂.trans hk)
  · rw [ite_eq_right hl]
    rcases dent_spec hlit ν β with hd | ⟨γ, hγ, hx, hr⟩
    · rw [hd, Nat.cast_zero, mul_zero, sub_zero]
      have hline : VLine U _ _ _ := hV β _ ((yesSwitch hlit ν).mem_x₁ β)
      have hk : (yesSwitch hlit ν).hR β ≤ (plan m lit hlit).y₀ α := by
        by_cases hγ : ∃ γ, (plan m lit hlit).V γ β
        · obtain ⟨γ, hγ⟩ := hγ
          obtain ⟨e₁, e₂, e₃, e₄⟩ := (plan m lit hlit).V_spec hγ
          obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := (plan m lit hlit).bounds_y γ
          have hr : ¬ val lit ν γ.1 .left = true := by
            rw [show val lit ν γ.1 .left = val lit ν β.1 .right from val_up hγ]
            rcases val_right_top (ν := ν) hγ h with ⟨r₁, -⟩ | ⟨-, r₂⟩
            · rw [r₁, ← hv]; exact hl
            · rw [hd] at r₂
              intro hr
              rw [ite_eq_left hr] at r₂
              exact absurd r₂ (by decide)
          rw [← (yesSwitch hlit ν).hL_eq hγ, yes_hL hlit ν hγ, ite_eq_right hr]
          linarith
        · rw [(yesSwitch hlit ν).hR_none (not_exists.mp hγ)]; exact a₀.le
      exact fun y h₁ h₂ => hline y (hk.trans h₁) (h₂.trans b₄.le)
    · rw [← hx]
      have hline : VLine U _ _ _ := hV γ _ ((yesSwitch hlit ν).mem_x₀ γ)
      have hr' : val lit ν γ.1 .left = true := by
        rw [show val lit ν γ.1 .left = val lit ν β.1 .right from val_up hγ]; exact hr
      rw [yes_hL hlit ν hγ, ite_eq_left hr'] at hline
      exact fun y h₁ h₂ => hline y (a₀.le.trans h₁) h₂

end Lines

/-! ### The free segments of a gadget -/

theorem hseg_sub {U : Set (ℝ × ℝ)} {y a b : ℝ} (h : HLine U y a b) {z w : ℝ × ℝ} (hz : z.2 = y)
    (hw : w.2 = y) (h₁ : a ≤ z.1 ∧ z.1 ≤ b) (h₂ : a ≤ w.1 ∧ w.1 ≤ b) : segment ℝ z w ⊆ U := by
  obtain ⟨z₁, z₂⟩ := z
  obtain ⟨w₁, w₂⟩ := w
  dsimp only at hz hw h₁ h₂
  subst hz hw
  exact h.segment h₁ h₂

theorem vseg_sub {U : Set (ℝ × ℝ)} {x c d : ℝ} (h : VLine U x c d) {z w : ℝ × ℝ} (hz : z.1 = x)
    (hw : w.1 = x) (h₁ : c ≤ z.2 ∧ z.2 ≤ d) (h₂ : c ≤ w.2 ∧ w.2 ≤ d) : segment ℝ z w ⊆ U := by
  obtain ⟨z₁, z₂⟩ := z
  obtain ⟨w₁, w₂⟩ := w
  dsimp only at hz hw h₁ h₂
  subst hz hw
  exact h.segment h₁ h₂

theorem mem_zip_map {α β : Type} (f : α → β) (l : List α) (p : α × β) (h : p ∈ l.zip (l.map f)) :
    p.1 ∈ l ∧ p.2 = f p.1 := by
  rw [← List.map_prod_left_eq_zip] at h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  exact ⟨ha, rfl⟩

theorem has_of_mem {s : Shape} {d : Side} {a : ℕ} (h : (d, a) ∈ s.strips) : has s d = true :=
  List.any_eq_true.mpr ⟨(d, a), h, by simp⟩

-- For an assignment of least cost and the value `false` on the top, `dent` is `0` except in the
-- special case of `freeNet`.
theorem dent_eq_zero {α : Addr}
    (hmin : cost (shape α) (assign (shape α) (val lit ν α)) = costMin (shape α))
    (hsp : ¬ (shape α = clause ∧ assign (shape α) (val lit ν α) = [true, true, false]))
    (ht : val lit ν α .top = false) : dent lit ν α = 0 := by
  cases α with
  | cls j =>
    by_contra h
    have hr : ν (lit (3 * j + 2)) = false := by
      by_contra hr
      rw [Bool.not_eq_false] at hr
      simp [dent, hr] at h
    have ht' : ν (lit (3 * j + 1)) = false := ht
    have e : assign (shape (.cls j)) (val lit ν (.cls j)) =
        [ν (lit (3 * j)), !ν (lit (3 * j + 2)), ν (lit (3 * j + 1))] := rfl
    rw [e, hr, ht'] at hsp hmin
    cases hl : ν (lit (3 * j)) with
    | true => rw [hl] at hsp; exact hsp ⟨rfl, rfl⟩
    | false =>
      rw [hl] at hmin
      change cost clause [false, !false, false] = costMin clause at hmin
      exact absurd hmin (by decide)
  | _ => rfl

section Free

variable {U : Set (ℝ × ℝ)}
  (hH : ∀ α, ∀ l ∈ (yesSwitch hlit ν).hLines α, HLine U l.1 l.2.1 l.2.2)
  (hV : ∀ α, ∀ l ∈ (yesSwitch hlit ν).vLines α, VLine U l.1 l.2.1 l.2.2)

include hH hV

-- The sides without a strip of a gadget lie on the lines.
theorem side_sub (α : Gadgets m) : ∀ t ∈ sideSegs₀ (shape α.1),
    segment ℝ (place ((plan m lit hlit).x₀ α) ((plan m lit hlit).y₀ α) (scale m) t.1)
      (place ((plan m lit hlit).x₀ α) ((plan m lit hlit).y₀ α) (scale m) t.2) ⊆ U := by
  intro t ht
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := (plan m lit hlit).bounds_x α
  obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := (plan m lit hlit).bounds_y α
  have ex := x₁_eq hlit α
  have ey := y₁_eq hlit α
  have hB : has (shape α.1) .bottom = ((shape α.1).strips.any fun t => t.1 == Side.bottom) := rfl
  have hT : has (shape α.1) .top = ((shape α.1).strips.any fun t => t.1 == Side.top) := rfl
  have hL : has (shape α.1) .left = ((shape α.1).strips.any fun t => t.1 == Side.left) := rfl
  have hR : has (shape α.1) .right = ((shape α.1).strips.any fun t => t.1 == Side.right) := rfl
  unfold sideSegs₀ at ht
  simp only [← hB, ← hT, ← hL, ← hR, List.mem_append] at ht
  rcases ht with ((ht | ht) | ht) | ht
  · split_ifs at ht with h
    · exact absurd ht List.not_mem_nil
    · rw [List.mem_singleton.mp ht]
      have hl := hH α _ ((yesSwitch hlit ν).mem_y₀ α)
      rw [(yesSwitch hlit ν).kB_none (not_exists.mp (mt (has_bottom_eq hlit α).mpr h))] at hl
      refine hseg_sub hl ?_ ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> simp only [place, Nat.cast_zero, mul_zero,
        add_zero] <;> linarith
  · split_ifs at ht with h
    · exact absurd ht List.not_mem_nil
    · rw [List.mem_singleton.mp ht]
      have hl := hV α _ ((yesSwitch hlit ν).mem_x₀ α)
      rw [(yesSwitch hlit ν).hL_none (not_exists.mp (mt (has_left_eq hlit α).mpr h))] at hl
      refine vseg_sub hl ?_ ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> simp only [place, Nat.cast_zero, mul_zero,
        add_zero] <;> linarith
  · split_ifs at ht with h
    · exact absurd ht List.not_mem_nil
    · rw [List.mem_singleton.mp ht]
      have hl := hH α _ ((yesSwitch hlit ν).mem_y₁ α)
      rw [(yesSwitch hlit ν).kT_none (not_exists.mp (mt (has_top_eq hlit α).mpr h))] at hl
      refine hseg_sub hl ?_ ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> simp only [place, Nat.cast_zero, mul_zero,
        add_zero] <;> linarith
  · split_ifs at ht with h
    · exact absurd ht List.not_mem_nil
    · rw [List.mem_singleton.mp ht]
      have hl := hV α _ ((yesSwitch hlit ν).mem_x₁ α)
      rw [(yesSwitch hlit ν).hR_none (not_exists.mp (mt (has_right_eq hlit α).mpr h))] at hl
      refine vseg_sub hl ?_ ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> simp only [place, Nat.cast_zero, mul_zero,
        add_zero] <;> linarith

-- The strip paths inside a gadget lie on the lines if `dent` is `0` or the value on the top is
-- `true`.
theorem strip_sub (α : Gadgets m) (hd : val lit ν α.1 .top = false → dent lit ν α.1 = 0) :
    ∀ t ∈ stripSegs₀ (shape α.1) (assign (shape α.1) (val lit ν α.1)),
    segment ℝ (place ((plan m lit hlit).x₀ α) ((plan m lit hlit).y₀ α) (scale m) t.1)
      (place ((plan m lit hlit).x₀ α) ((plan m lit hlit).y₀ α) (scale m) t.2) ⊆ U := by
  intro t ht
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := (plan m lit hlit).bounds_x α
  obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := (plan m lit hlit).bounds_y α
  have ex := x₁_eq hlit α
  have ey := y₁_eq hlit α
  obtain ⟨⟨⟨d, a⟩, b⟩, hp, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨hmem, hb⟩ := mem_zip_map (fun t : Side × ℕ => val lit ν α.1 t.1) _ _ hp
  dsimp only at hmem hb
  subst hb
  have hhas := has_of_mem hmem
  cases d with
  | left =>
    obtain ⟨β, hβ⟩ := (has_left_eq hlit α).mp hhas
    have ea := width_left hmem
    have e := x₁_eq_of_V hlit hβ
    rw [← ea] at e
    have hc := yes_crossV hlit ν hH hβ
    have hl := yes_hL hlit ν hβ
    obtain ⟨k₁, k₂, k₃, k₄⟩ := (plan m lit hlit).V_spec hβ
    obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := (plan m lit hlit).bounds_y β
    cases hv : val lit ν α.1 .left with
    | true =>
      rw [hv] at ht hl
      rw [List.mem_singleton.mp ht]
      have h := hV α _ ((yesSwitch hlit ν).mem_x₀ α)
      rw [hl, ite_eq_left rfl] at h
      refine vseg_sub h ?_ ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> simp only [place, Nat.cast_zero, mul_zero,
        add_zero] <;> linarith
    | false =>
      rw [hv] at ht hl
      simp only [Bool.false_eq_true, ↓reduceIte] at hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rw [hl] at hc
        refine hseg_sub hc ?_ ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> simp only [place, Nat.cast_zero, mul_zero,
          add_zero] <;> linarith
      · have h := hV β _ ((yesSwitch hlit ν).mem_x₁ β)
        rw [← (yesSwitch hlit ν).hL_eq hβ, hl] at h
        refine vseg_sub h ?_ ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> simp only [place, Nat.cast_zero, mul_zero,
          add_zero] <;> linarith
  | right =>
    obtain ⟨γ, hγ⟩ := (has_right_eq hlit α).mp hhas
    have ea := width_right hγ hmem
    have e := x₁_eq_of_V hlit hγ
    rw [← ea] at e
    have hc := yes_crossV hlit ν hH hγ
    have hl := yes_hL hlit ν hγ
    rw [show val lit ν γ.1 .left = val lit ν α.1 .right from val_up hγ] at hl
    obtain ⟨k₁, k₂, k₃, k₄⟩ := (plan m lit hlit).V_spec hγ
    obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := (plan m lit hlit).bounds_y γ
    have haW : a ≤ (shape α.1).W := by
      have := (up_width_lt hγ).2; omega
    have ca : (((shape α.1).W - a : ℕ) : ℝ) = (shape α.1).W - a := Nat.cast_sub haW
    cases hv : val lit ν α.1 .right with
    | true =>
      rw [hv] at ht hl
      rw [ite_eq_left rfl] at hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · have h := hV γ _ ((yesSwitch hlit ν).mem_x₀ γ)
        rw [hl] at h
        refine vseg_sub h ?_ ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> simp only [place, Nat.cast_zero, mul_zero,
          add_zero, ca] <;> linarith
      · rw [hl] at hc
        refine hseg_sub hc ?_ ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> simp only [place, ca] <;> linarith
    | false =>
      rw [hv] at ht hl
      simp only [Bool.false_eq_true, ↓reduceIte] at hl
      rw [List.mem_singleton.mp ht]
      have h := hV α _ ((yesSwitch hlit ν).mem_x₁ α)
      rw [← (yesSwitch hlit ν).hL_eq hγ, hl] at h
      refine vseg_sub h ?_ ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> simp only [place, Nat.cast_zero, mul_zero,
        add_zero] <;> linarith
  | top =>
    obtain ⟨γ, hγ⟩ := (has_top_eq hlit α).mp hhas
    have ea := width_top hγ hmem
    have e := y₁_eq_of_Hs hlit hγ
    rw [← ea] at e
    have hc := yes_crossH hlit ν hV hγ
    have hl := yes_kB hlit ν hγ
    rw [show val lit ν γ.1 .bottom = val lit ν α.1 .top from val_rt hγ] at hl
    obtain ⟨k₁, k₂, k₃, k₄⟩ := (plan m lit hlit).Hs_spec hγ
    obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := (plan m lit hlit).bounds_x γ
    have haH : a ≤ (shape α.1).H := by
      have := (rt_width_lt hγ).2; omega
    have ca : (((shape α.1).H - a : ℕ) : ℝ) = (shape α.1).H - a := Nat.cast_sub haH
    cases hv : val lit ν α.1 .top with
    | true =>
      rw [hv] at ht hl
      rw [ite_eq_left rfl] at hl
      rw [List.mem_singleton.mp ht]
      have h := hH α _ ((yesSwitch hlit ν).mem_y₁ α)
      rw [← (yesSwitch hlit ν).kB_eq hγ, hl] at h
      refine hseg_sub h ?_ ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> simp only [place, Nat.cast_zero, mul_zero,
        add_zero] <;> linarith
    | false =>
      rw [hv] at ht hl
      simp only [Bool.false_eq_true, ↓reduceIte, hd hv, Nat.cast_zero, mul_zero, sub_zero] at hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · have h := hH γ _ ((yesSwitch hlit ν).mem_y₀ γ)
        rw [hl] at h
        refine hseg_sub h ?_ ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> simp only [place, Nat.cast_zero, mul_zero,
          add_zero, ca] <;> linarith
      · rw [hl] at hc
        refine vseg_sub hc ?_ ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> simp only [place, ca] <;> linarith
  | bottom =>
    obtain ⟨β, hβ⟩ := (has_bottom_eq hlit α).mp hhas
    have ea := width_bottom hmem
    have e := y₁_eq_of_Hs hlit hβ
    rw [← ea] at e
    have hc := yes_crossH hlit ν hV hβ
    have hl := yes_kB hlit ν hβ
    obtain ⟨k₁, k₂, k₃, k₄⟩ := (plan m lit hlit).Hs_spec hβ
    obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := (plan m lit hlit).bounds_x β
    have hdt := dent_lt hlit ν β
    cases hv : val lit ν α.1 .bottom with
    | true =>
      rw [hv] at ht hl
      rw [ite_eq_left rfl] at hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rw [hl] at hc
        refine vseg_sub hc ?_ ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> simp only [place, Nat.cast_zero, mul_zero,
          add_zero] <;> linarith
      · have h := hH β _ ((yesSwitch hlit ν).mem_y₁ β)
        rw [← (yesSwitch hlit ν).kB_eq hβ, hl] at h
        refine hseg_sub h ?_ ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> simp only [place, Nat.cast_zero, mul_zero,
          add_zero] <;> linarith
    | false =>
      rw [hv] at ht hl
      simp only [Bool.false_eq_true, ↓reduceIte] at hl
      rw [List.mem_singleton.mp ht]
      have h := hH α _ ((yesSwitch hlit ν).mem_y₀ α)
      rw [hl] at h
      refine hseg_sub h ?_ ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> simp only [place, Nat.cast_zero, mul_zero,
        add_zero] <;> linarith

-- The four segments of the special case of `freeNet` lie on the lines.
theorem special_sub (α : Gadgets m) (hs : shape α.1 = clause)
    (hv : assign (shape α.1) (val lit ν α.1) = [true, true, false]) :
    ∀ t ∈ [((0, 0), (0, 50)), ((60, 0), (60, 50)), ((60, 50), (70, 50)), ((0, 40), (60, 40))],
    segment ℝ (place ((plan m lit hlit).x₀ α) ((plan m lit hlit).y₀ α) (scale m) t.1)
      (place ((plan m lit hlit).x₀ α) ((plan m lit hlit).y₀ α) (scale m) t.2) ⊆ U := by
  intro t ht
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := (plan m lit hlit).bounds_x α
  obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := (plan m lit hlit).bounds_y α
  have ex := x₁_eq hlit α
  have ey := y₁_eq hlit α
  have hσ : (0 : ℝ) ≤ scale m := by positivity
  rw [hs] at hv ex ey
  have hv' : [val lit ν α.1 .left, val lit ν α.1 .right, val lit ν α.1 .top] =
      [true, true, false] := hv
  simp only [List.cons.injEq, and_true] at hv'
  obtain ⟨vl, vr, vt⟩ := hv'
  obtain ⟨β, hβ⟩ := (has_left_eq hlit α).mp (by rw [hs]; rfl)
  obtain ⟨γ, hγ⟩ := (has_right_eq hlit α).mp (by rw [hs]; rfl)
  obtain ⟨δ, hδ⟩ := (has_top_eq hlit α).mp (by rw [hs]; rfl)
  have wγ : 10 = upWidth γ.1 := width_right hγ (by rw [hs]; decide)
  have wδ : 10 = rtWidth δ.1 := width_top hδ (by rw [hs]; decide)
  have eγ := x₁_eq_of_V hlit hγ
  have eδ := y₁_eq_of_Hs hlit hδ
  rw [← wγ] at eγ
  rw [← wδ] at eδ
  have hβl := yes_hL hlit ν hβ
  rw [ite_eq_left vl] at hβl
  have hγl := yes_hL hlit ν hγ
  rw [show val lit ν γ.1 .left = val lit ν α.1 .right from val_up hγ, ite_eq_left vr] at hγl
  have hδl := yes_kB hlit ν hδ
  have hd : dent lit ν α.1 = 10 := by
    rcases val_right_top (ν := ν) hγ hδ with ⟨r₁, -⟩ | ⟨-, r₂⟩
    · rw [vr, vt] at r₁; exact absurd r₁ (by decide)
    · rw [r₂, ite_eq_left vr]
  rw [show val lit ν δ.1 .bottom = val lit ν α.1 .top from val_rt hδ, vt, hd] at hδl
  simp only [Bool.false_eq_true, ↓reduceIte] at hδl
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := (plan m lit hlit).bounds_y β
  obtain ⟨d₀, d₁, d₂, d₃, d₄⟩ := (plan m lit hlit).bounds_y γ
  obtain ⟨e₀, e₁, e₂, e₃, e₄⟩ := (plan m lit hlit).bounds_x δ
  obtain ⟨k₁, k₂, k₃, k₄⟩ := (plan m lit hlit).V_spec hβ
  obtain ⟨m₁, m₂, m₃, m₄⟩ := (plan m lit hlit).V_spec hγ
  obtain ⟨n₁, n₂, n₃, n₄⟩ := (plan m lit hlit).Hs_spec hδ
  simp only [clause] at ex ey
  push_cast at ex ey eγ eδ hδl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · have h := hV α _ ((yesSwitch hlit ν).mem_x₀ α)
    rw [hβl] at h
    refine vseg_sub h ?_ ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> simp only [place] <;> push_cast <;> linarith
  · have h := hV γ _ ((yesSwitch hlit ν).mem_x₀ γ)
    rw [hγl] at h
    refine vseg_sub h ?_ ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> simp only [place] <;> push_cast <;> linarith
  · have h := yes_crossV hlit ν hH hγ
    rw [hγl] at h
    refine hseg_sub h ?_ ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> simp only [place] <;> push_cast <;> linarith
  · have h := hH δ _ ((yesSwitch hlit ν).mem_y₀ δ)
    rw [hδl] at h
    refine hseg_sub h ?_ ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> simp only [place] <;> push_cast <;> linarith

-- If a gadget has its least cost, the segments of `freeNet` lie on the lines.
theorem free_sub (α : Gadgets m) (hmin : cost (shape α.1) (assign (shape α.1) (val lit ν α.1)) =
      costMin (shape α.1)) :
    ∀ t ∈ freeNet (shape α.1) (assign (shape α.1) (val lit ν α.1)),
    segment ℝ (place ((plan m lit hlit).x₀ α) ((plan m lit hlit).y₀ α) (scale m) t.1)
      (place ((plan m lit hlit).x₀ α) ((plan m lit hlit).y₀ α) (scale m) t.2) ⊆ U := by
  intro t ht
  unfold freeNet at ht
  by_cases hsp : shape α.1 = clause ∧ assign (shape α.1) (val lit ν α.1) = [true, true, false]
  · rw [ite_eq_left hsp] at ht
    rcases List.mem_append.mp ht with h | h
    · exact side_sub hlit ν hH hV α t h
    · exact special_sub hlit ν hH hV α hsp.1 hsp.2 t h
  · rw [ite_eq_right hsp] at ht
    rcases List.mem_append.mp ht with h | h
    · exact side_sub hlit ν hH hV α t h
    · exact strip_sub hlit ν hH hV α (dent_eq_zero ν hmin hsp) t h

end Free

/-! ### The network -/

-- The connections of the white points of a gadget to their grey neighbours.
noncomputable def conn (α : Gadgets m) : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  [(((plan m lit hlit).u₁ α, (plan m lit hlit).v₁ α),
      ((greyPt₁ (lit := lit) α).1, (plan m lit hlit).v₁ α)),
    (((greyPt₁ (lit := lit) α).1, (plan m lit hlit).v₁ α), greyPt₁ (lit := lit) α),
    (((plan m lit hlit).u₂ α, (plan m lit hlit).v₂ α),
      ((greyPt₂ (lit := lit) α).1, (plan m lit hlit).v₂ α)),
    (((greyPt₂ (lit := lit) α).1, (plan m lit hlit).v₂ α), greyPt₂ (lit := lit) α)]

-- The part of the network that belongs to one gadget.
noncomputable def gadNet (α : Gadgets m) : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  ((yesSwitch hlit ν).hLines α).map hSeg ++ (((yesSwitch hlit ν).vLines α).map vSeg ++
    (placeNet ((plan m lit hlit).x₀ α) ((plan m lit hlit).y₀ α) (scale m)
      (locNet (shape α.1) (assign (shape α.1) (val lit ν α.1))) ++ conn hlit α))

-- The network of an assignment.
noncomputable def yesNet : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  [((0, 0), ((plan m lit hlit).R, 0)), ((0, (plan m lit hlit).T), ((plan m lit hlit).R,
    (plan m lit hlit).T)), ((0, 0), (0, (plan m lit hlit).T)),
    (((plan m lit hlit).R, 0), ((plan m lit hlit).R, (plan m lit hlit).T))] ++
  (Finset.univ : Finset (Gadgets m)).toList.flatMap (gadNet hlit ν)

theorem gadNet_subset (α : Gadgets m) {t : (ℝ × ℝ) × (ℝ × ℝ)} (h : t ∈ gadNet hlit ν α) :
    t ∈ yesNet hlit ν :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨α, Finset.mem_toList.mpr (Finset.mem_univ _), h⟩)

theorem yes_hH : ∀ α, ∀ l ∈ (yesSwitch hlit ν).hLines α,
    HLine (netUnion (yesNet hlit ν)) l.1 l.2.1 l.2.2 := fun α _ hl =>
  hline_of_mem (gadNet_subset hlit ν α (List.mem_append_left _ (List.mem_map_of_mem hl)))

theorem yes_hV : ∀ α, ∀ l ∈ (yesSwitch hlit ν).vLines α,
    VLine (netUnion (yesNet hlit ν)) l.1 l.2.1 l.2.2 := fun α _ hl =>
  vline_of_mem (gadNet_subset hlit ν α (List.mem_append_right _
    (List.mem_append_left _ (List.mem_map_of_mem hl))))

-- If every gadget has its least cost, the network satisfies `Plan.Net`.
theorem yesNet_net (hmin : ∀ α : Gadgets m, cost (shape α.1)
      (assign (shape α.1) (val lit ν α.1)) = costMin (shape α.1)) :
    (plan m lit hlit).Net (netUnion (yesNet hlit ν)) := by
  have hH := yes_hH hlit ν
  have hV := yes_hV hlit ν
  have hσ : (0 : ℝ) ≤ scale m := by positivity
  -- The five checked routes.
  have hU : ∀ α : Gadgets m, ∀ t ∈ freeNet (shape α.1) (assign (shape α.1) (val lit ν α.1)) ++
      locNet (shape α.1) (assign (shape α.1) (val lit ν α.1)),
      segment ℝ (place ((plan m lit hlit).x₀ α) ((plan m lit hlit).y₀ α) (scale m) t.1)
        (place ((plan m lit hlit).x₀ α) ((plan m lit hlit).y₀ α) (scale m) t.2) ⊆
          netUnion (yesNet hlit ν) := by
    intro α t ht
    rcases List.mem_append.mp ht with h | h
    · exact free_sub hlit ν hH hV α (hmin α) t h
    · exact segment_subset_netUnion (s := (place _ _ _ t.1, place _ _ _ t.2))
        (gadNet_subset hlit ν α (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ (List.mem_map_of_mem h)))))
  have chk : ∀ α : Gadgets m, _ := fun α =>
    localCheck_of_cost (shape_mem α.1) (length_assign _ (val lit ν α.1)) (hmin α)
  simp only [localCheck, Bool.and_eq_true] at chk
  have p₀ : ∀ α : Gadgets m, place ((plan m lit hlit).x₀ α) ((plan m lit hlit).y₀ α) (scale m)
      (0, 0) = ((plan m lit hlit).x₀ α, (plan m lit hlit).y₀ α) := fun α => by simp [place]
  have p₁ : ∀ α : Gadgets m, place ((plan m lit hlit).x₀ α) ((plan m lit hlit).y₀ α) (scale m)
      ((shape α.1).W, (shape α.1).H) = ((plan m lit hlit).x₁ α, (plan m lit hlit).y₁ α) :=
    fun α => by rw [x₁_eq hlit α, y₁_eq hlit α]; rfl
  have q₁ : ∀ α : Gadgets m, place ((plan m lit hlit).x₀ α) ((plan m lit hlit).y₀ α) (scale m)
      (shape α.1).g₁ = greyPt₁ (lit := lit) α := fun α => by
    simp only [place, greyPt₁, plan]; push_cast; ext <;> simp <;> ring
  have q₂ : ∀ α : Gadgets m, place ((plan m lit hlit).x₀ α) ((plan m lit hlit).y₀ α) (scale m)
      (shape α.1).g₂ = greyPt₂ (lit := lit) α := fun α => by
    simp only [place, greyPt₂, plan]; push_cast; ext <;> simp <;> ring
  have con : ∀ α : Gadgets m, ∀ t ∈ conn hlit α, segment ℝ t.1 t.2 ⊆ netUnion (yesNet hlit ν) :=
    fun α t ht => segment_subset_netUnion (gadNet_subset hlit ν α (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ ht))))
  refine Switch.net (yesSwitch hlit ν)
    (hline_of_mem (l := (0, 0, (plan m lit hlit).R)) (by simp [yesNet, hSeg]))
    (hline_of_mem (l := ((plan m lit hlit).T, 0, (plan m lit hlit).R)) (by simp [yesNet, hSeg]))
    (vline_of_mem (l := (0, 0, (plan m lit hlit).T)) (by simp [yesNet, vSeg]))
    (vline_of_mem (l := ((plan m lit hlit).R, 0, (plan m lit hlit).T)) (by simp [yesNet, vSeg]))
    hH hV ?_ ?_ (yes_crossV hlit ν hH) (yes_crossH hlit ν hV) (greyPt₁ (lit := lit))
    (greyPt₂ (lit := lit)) (fun α => rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro α β h
    rw [yes_hL hlit ν h]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro α β h
    rw [yes_kB hlit ν h]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (dent_lt hlit ν β).le
  · intro α
    obtain ⟨-, g₂, -, -, g₅, -⟩ := shape_grey α.1
    have hσ2 := two_lt_scale α.2.pos
    exact ⟨scaled_le hσ2 (by omega), scaled_le hσ2 (by omega)⟩
  · intro α
    have h := route_of_routeOK hσ (hU α) _ _ (chk α).1.1.1.1.1.1
    rwa [p₀, q₁] at h
  · intro α
    have h := route_of_routeOK hσ (hU α) _ _ (chk α).1.1.1.1.1.2
    rwa [p₁, q₁] at h
  · intro α
    have h := route_of_routeOK hσ (hU α) _ _ (chk α).1.1.1.1.2
    rwa [p₀, q₂] at h
  · intro α
    have h := route_of_routeOK hσ (hU α) _ _ (chk α).1.1.1.2
    rwa [p₁, q₂] at h
  · intro α
    have h := route_of_routeOK hσ (hU α) _ _ (chk α).1.1.2
    rwa [q₁, q₂] at h
  · intro α
    exact ShortestRoute.of_hv (con α _ List.mem_cons_self)
      (con α _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · intro α
    exact ShortestRoute.of_hv
      (con α _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (con α _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))))

end Forward

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout

/-!
## A satisfiable formula gives a yes-instance

If every gadget has its least cost, the network is no longer than the bound of the instance
(`netLength_yesNet_le`): the lines of the plan have the length counted by the bound, the local
networks add up to the net costs of the gadgets because the two gadgets joined by a strip have the
same value for it, and the connections of the white points fit into the slack. By `yesNet_net`, two
terminals whose rectangle contains no third terminal are joined, and as there are finitely many
terminals, all pairs are (`shortestRoute_of_emptyRect`). So the instance built from a satisfiable
well-formed MONOTONE 3-SAT instance is feasible (`build_feasible`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout

open Gadget Plan MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat

/-! ### Lengths of lists of segments -/

theorem netLength_flatMap {α : Type} (f : α → List ((ℝ × ℝ) × (ℝ × ℝ))) : ∀ L : List α,
    netLength (L.flatMap f) = (L.map fun a => netLength (f a)).sum
  | [] => rfl
  | a :: L => by
    rw [List.flatMap_cons, netLength_append, netLength_flatMap f L, List.map_cons, List.sum_cons]

@[simp] theorem netLength_nil : netLength [] = 0 := rfl

theorem netLength_cons (s : (ℝ × ℝ) × (ℝ × ℝ)) (N : List ((ℝ × ℝ) × (ℝ × ℝ))) :
    netLength (s :: N) = l1Dist s.1 s.2 + netLength N := by
  simp [netLength]

theorem netLength_nonneg (N : List ((ℝ × ℝ) × (ℝ × ℝ))) : 0 ≤ netLength N :=
  List.sum_nonneg fun x hx => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hx
    exact l1Dist_nonneg _ _

theorem netLength_hSeg : ∀ L : List (ℝ × ℝ × ℝ), (∀ l ∈ L, l.2.1 ≤ l.2.2) →
    netLength (L.map hSeg) = (L.map fun l => l.2.2 - l.2.1).sum
  | [], _ => rfl
  | l :: L, h => by
    have h₁ := h l List.mem_cons_self
    rw [List.map_cons, netLength_cons, List.map_cons, List.sum_cons,
      netLength_hSeg L fun k hk => h k (List.mem_cons_of_mem _ hk)]
    simp only [hSeg, l1Dist, sub_self, abs_zero, add_zero]
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]

theorem netLength_vSeg : ∀ L : List (ℝ × ℝ × ℝ), (∀ l ∈ L, l.2.1 ≤ l.2.2) →
    netLength (L.map vSeg) = (L.map fun l => l.2.2 - l.2.1).sum
  | [], _ => rfl
  | l :: L, h => by
    have h₁ := h l List.mem_cons_self
    rw [List.map_cons, netLength_cons, List.map_cons, List.sum_cons,
      netLength_vSeg L fun k hk => h k (List.mem_cons_of_mem _ hk)]
    simp only [vSeg, l1Dist, sub_self, abs_zero, zero_add]
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]

theorem netLength_placeNet {x y σ : ℝ} (hσ : 0 ≤ σ) : ∀ F : List ((ℕ × ℕ) × (ℕ × ℕ)),
    (∀ t ∈ F, (t.1.1 = t.2.1 ∧ t.1.2 ≤ t.2.2) ∨ (t.1.2 = t.2.2 ∧ t.1.1 ≤ t.2.1)) →
    netLength (placeNet x y σ F) =
      σ * (((F.map fun t => (t.2.1 - t.1.1) + (t.2.2 - t.1.2)).sum : ℕ) : ℝ)
  | [], _ => by simp [placeNet]
  | t :: F, h => by
    have ih := netLength_placeNet (x := x) (y := y) hσ F fun k hk => h k (List.mem_cons_of_mem _ hk)
    unfold placeNet at ih ⊢
    rw [List.map_cons, netLength_cons, ih, List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    congr 1
    simp only [l1Dist, place]
    rcases h t List.mem_cons_self with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have h₃ : (t.1.2 : ℝ) ≤ t.2.2 := by exact_mod_cast h₂
      rw [h₁, Nat.sub_self, zero_add, Nat.cast_sub h₂, sub_self, abs_zero, zero_add, abs_sub_comm,
        abs_of_nonneg (by nlinarith)]
      ring
    · have h₃ : (t.1.1 : ℝ) ≤ t.2.1 := by exact_mod_cast h₂
      rw [h₁, Nat.sub_self, add_zero, Nat.cast_sub h₂, sub_self, abs_zero, add_zero, abs_sub_comm,
        abs_of_nonneg (by nlinarith)]
      ring

/-! ### Net costs -/

section Length

variable {m : ℕ} {lit : ℕ → ℕ} (hlit : ∀ p < 3 * m, lit p < 6 * m) (ν : ℕ → Bool)

include hlit in
-- If every gadget has its least cost, the local lengths of all gadgets add up to their net costs.
theorem sum_localLength (hmin : ∀ α : Gadgets m, cost (shape α.1)
      (assign (shape α.1) (val lit ν α.1)) = costMin (shape α.1)) :
    ∑ α : Gadgets m, (localLength (shape α.1) (assign (shape α.1) (val lit ν α.1)) : ℝ) =
      ∑ α : Gadgets m, (netCost (shape α.1) : ℝ) := by
  have h₁ : ∑ α, pick (∃ β, (plan m lit hlit).V α β) (b2r (val lit ν α.1 .left)) 0 =
      ∑ β, pick (∃ α, (plan m lit hlit).V α β) (b2r (val lit ν β.1 .right)) 0 :=
    sum_reindex (r := (plan m lit hlit).V) (plan m lit hlit).V_inj (plan m lit hlit).V_fun
      fun h => by rw [show val lit ν _ .left = val lit ν _ .right from val_up h]
  have h₂ : ∑ α, pick (∃ β, (plan m lit hlit).Hs α β) (1 - b2r (val lit ν α.1 .bottom)) 0 =
      ∑ β, pick (∃ α, (plan m lit hlit).Hs α β) (1 - b2r (val lit ν β.1 .top)) 0 :=
    sum_reindex (r := (plan m lit hlit).Hs) (plan m lit hlit).Hs_inj (plan m lit hlit).Hs_fun
      fun h => by rw [show val lit ν _ .bottom = val lit ν _ .top from val_rt h]
  rw [Finset.sum_congr rfl fun α _ => localLength_eq hlit α (val lit ν α.1)]
  simp only [hmin, sub_self, zero_add]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, h₁, h₂]
  ring

-- The length of the part of the network of one gadget, if the gadget has its least cost.
theorem netLength_gadNet (α : Gadgets m) (hmin : cost (shape α.1)
      (assign (shape α.1) (val lit ν α.1)) = costMin (shape α.1)) :
    netLength (gadNet hlit ν α) = (yesSwitch hlit ν).len α +
      scale m * (localLength (shape α.1) (assign (shape α.1) (val lit ν α.1)) : ℝ) + 4 := by
  have hσ : (0 : ℝ) ≤ scale m := by positivity
  have chk := localCheck_of_cost (shape_mem α.1) (length_assign _ (val lit ν α.1)) hmin
  simp only [localCheck, Bool.and_eq_true, decide_eq_true_eq] at chk
  obtain ⟨⟨-, hlen⟩, hax⟩ := chk
  have hc : netLength (conn hlit α) = 4 := by
    simp only [conn, netLength_cons, netLength_nil, l1Dist, plan, greyPt₁, greyPt₂]
    norm_num
  rw [gadNet, netLength_append, netLength_append, netLength_append,
    netLength_hSeg _ (yesSwitch hlit ν).hLines_le, netLength_vSeg _ (yesSwitch hlit ν).vLines_le,
    netLength_placeNet hσ _ fun t ht => by simpa using List.all_eq_true.mp hax t ht, hlen, hc,
    Switch.len]
  ring

-- If every gadget has its least cost, the network is no longer than the bound.
theorem netLength_yesNet_le (hmin : ∀ α : Gadgets m, cost (shape α.1)
      (assign (shape α.1) (val lit ν α.1)) = costMin (shape α.1)) :
    netLength (yesNet hlit ν) ≤ bound m lit := by
  have hR : (0 : ℝ) ≤ (plan m lit hlit).R := by simp only [plan]; positivity
  have hT : (0 : ℝ) ≤ (plan m lit hlit).T := by simp only [plan]; positivity
  have hsum : netLength (yesNet hlit ν) = 2 * (plan m lit hlit).R + 2 * (plan m lit hlit).T +
      ∑ α, netLength (gadNet hlit ν α) := by
    rw [yesNet, netLength_append, netLength_flatMap, Finset.sum_map_toList]
    congr 1
    simp only [netLength_cons, netLength_nil, l1Dist, sub_self, abs_zero, zero_sub, abs_neg,
      abs_of_nonneg hR, abs_of_nonneg hT]
    ring
  rw [hsum, Finset.sum_congr rfl fun α _ => netLength_gadNet hlit ν α (hmin α),
    Finset.sum_add_distrib, Finset.sum_add_distrib, (yesSwitch hlit ν).sum_len, ← Finset.mul_sum,
    sum_localLength hlit ν hmin, bound_eq hlit, Finset.sum_const, Finset.card_univ, card_gadgets,
    nsmul_eq_mul]
  push_cast
  have : (0 : ℝ) ≤ m := by positivity
  linarith

-- If every gadget has its least cost, the network consists of axis-parallel segments.
theorem yesNet_axis (hmin : ∀ α : Gadgets m, cost (shape α.1)
      (assign (shape α.1) (val lit ν α.1)) = costMin (shape α.1)) :
    ∀ t ∈ yesNet hlit ν, t.1.1 = t.2.1 ∨ t.1.2 = t.2.2 := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp
  · obtain ⟨α, -, ht⟩ := List.mem_flatMap.mp ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨l, -, rfl⟩ := List.mem_map.mp ht; exact Or.inr rfl
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨l, -, rfl⟩ := List.mem_map.mp ht; exact Or.inl rfl
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have chk := localCheck_of_cost (shape_mem α.1) (length_assign _ (val lit ν α.1)) (hmin α)
      simp only [localCheck, Bool.and_eq_true] at chk
      have := List.all_eq_true.mp chk.2 s hs
      simp only [decide_eq_true_eq] at this
      rcases this with ⟨h, -⟩ | ⟨h, -⟩
      · left; simp [place, h]
      · right; simp [place, h]
    · simp only [conn, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> simp

end Length

/-- If a well-formed MONOTONE 3-SAT instance is satisfiable, the MINIMUM MANHATTAN NETWORK instance
built from it is well formed and feasible. -/
public theorem build_feasible {i : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed i)
    (h : MonotoneThreeSatFeasible i) : MinimumManhattanNetwork.WellFormed (build i) ∧
      MinimumManhattanNetworkFeasible (build i) := by
  classical
  obtain ⟨τ, hτ⟩ := (feasible_iff_sat hw).mp h
  have hlit := litOf_lt fun c hc => (hw c hc).1
  generalize hL : litOf i.2 = lit at hτ hlit
  generalize hm : i.2.length = m at hτ hlit
  have hneg : ∀ t, t % 2 = 0 → lineVal τ (t + 1) = !lineVal τ t := by
    intro t ht
    have h₁ : ¬ (t + 1) % 2 = 0 := by omega
    have h₂ : (t + 1) / 2 = t / 2 := by omega
    simp [lineVal, ht, h₁, h₂]
  have hmin : ∀ α : Gadgets m, cost (shape α.1) (assign (shape α.1) (val lit (lineVal τ) α.1)) =
      costMin (shape α.1) := fun α => cost_assign hneg hτ α.2
  have hN := yesNet_net hlit (lineVal τ) hmin
  have hlen := netLength_yesNet_le hlit (lineVal τ) hmin
  have hR : (0 : ℝ) < (plan m lit hlit).R := by
    have : 0 < scale m * boxW m := Nat.mul_pos (by unfold scale; omega) (by unfold boxW; omega)
    simp only [plan]; exact_mod_cast this
  have hT : (0 : ℝ) ≤ (plan m lit hlit).T := by simp only [plan]; positivity
  have hb : build i = ((terminals m lit).map fun q => ((q.1, 0), (q.2, 0)), bound m lit) := by
    rw [build, hL, hm]
  constructor
  · -- The bound is positive.
    rw [hb]
    have hpos : (0 : ℝ) < bound m lit := by
      refine lt_of_lt_of_le ?_ hlen
      rw [yesNet, netLength_append]
      have h₁ := netLength_nonneg ((Finset.univ : Finset (Gadgets m)).toList.flatMap
        (gadNet hlit (lineVal τ)))
      have h₂ : 0 < netLength [((0, 0), ((plan m lit hlit).R, 0)),
          ((0, (plan m lit hlit).T), ((plan m lit hlit).R, (plan m lit hlit).T)),
          ((0, 0), ((0 : ℝ), (plan m lit hlit).T)),
          (((plan m lit hlit).R, 0), ((plan m lit hlit).R, (plan m lit hlit).T))] := by
        simp only [netLength_cons, netLength_nil, l1Dist, sub_self, abs_zero, zero_sub, abs_neg,
          abs_of_pos hR, abs_of_nonneg hT]
        linarith
      linarith
    exact_mod_cast hpos
  · rw [minimumManhattanNetworkFeasible_iff, hb]
    refine ⟨yesNet hlit (lineVal τ), yesNet_axis hlit (lineVal τ) hmin, hlen, ?_⟩
    -- The points of the instance are the terminals of the plan.
    have hpts : ∀ p, p ∈ points (((terminals m lit).map fun q => ((q.1, 0), (q.2, 0)),
        bound m lit) : MinimumManhattanNetworkInstance) ↔
        ∃ q ∈ terminals m lit, p = ((q.1 : ℝ), (q.2 : ℝ)) := by
      intro p
      simp only [points, List.map_map, List.mem_map, Function.comp_def]
      constructor
      · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, by simp⟩
      · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, by simp⟩
    obtain ⟨T, hTm⟩ : ∃ T : Finset (ℝ × ℝ), ∀ p, p ∈ T ↔
        ∃ q ∈ terminals m lit, p = ((q.1 : ℝ), (q.2 : ℝ)) :=
      ⟨((terminals m lit).map fun q => ((q.1 : ℝ), (q.2 : ℝ))).toFinset, fun p => by
        simp only [List.mem_toFinset, List.mem_map]
        exact exists_congr fun q => and_congr Iff.rfl ⟨Eq.symm, Eq.symm⟩⟩
    intro p hp q hq
    refine shortestRoute_of_emptyRect T ?_ p ((hTm p).mpr ((hpts p).mp hp)) q
      ((hTm q).mpr ((hpts q).mp hq))
    intro p hp q hq he
    obtain ⟨p', hp', rfl⟩ := (hTm p).mp hp
    obtain ⟨q', hq', rfl⟩ := (hTm q).mp hq
    refine hN.route (show (plan m lit hlit).L ≤ (plan m lit hlit).R from hR.le) hT
      (terminal_of_mem hlit hp') (terminal_of_mem hlit hq') ?_
    intro x y hxy hx hy
    obtain ⟨r, hr, rfl, rfl⟩ := mem_of_terminal hlit hxy
    rcases he _ ((hTm _).mpr ⟨r, hr, rfl⟩) ⟨Set.mem_uIcc.mpr hx, Set.mem_uIcc.mpr hy⟩ with h | h
    · exact Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · exact Or.inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout
