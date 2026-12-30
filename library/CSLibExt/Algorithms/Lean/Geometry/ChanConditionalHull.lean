/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.ConvexPolygonTangents
public import CSLibExt.Algorithms.Lean.Geometry.ConvexHullPolygon
public import CSLibExt.Algorithms.Lean.Geometry.JarvisMarch
public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CSLibExt.Algorithms.Lean.Geometry.ConvexHullCorrectness
import MathlibExt.Data.List.ToChunks
import Mathlib.Algebra.Order.Module.Equiv
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Chan's conditional hull step

Let `P` be a set of `n ≥ 3` points of the plane, no three on a line, and let `h` be the number of
vertices of its convex hull. For a guess `m` with `3 ≤ m ≤ n`, the conditional hull step
(`conditionalHull`) splits `P` into groups of at most `m` points, computes the hull of each group
with the monotone chain algorithm (`groupHull`), and then runs at most `m` steps of Jarvis's march
over the group hulls (`wrapGroupHulls`). In each step every group other than the one consisting
of the current vertex alone offers one candidate (`groupCandidate`). For a group without the
current vertex whose hull has at least three vertices, the candidate comes from two binary searches
(`leftTangent`). The searches are an argument of the algorithm. `conditionalHull_correct` provides a
family of them with which the step costs `O(n log m)`, returns the hull vertices in counterclockwise
order when `h ≤ m` and reports failure otherwise, and with which the guesses `min (2 ^ 2 ^ i) n` for
`i = 1, 2, …` succeed by `i = ⌈log₂ log₂ h⌉` at a total cost of `O(n log h)`.

## Cost model

One unit for each orientation test (an evaluation of `direction` or `cross`) and one for each
lexicographic comparison of two points. Splitting the input, list and array access, index
arithmetic, comparisons of positions and control flow are free. A vertex of a group hull is
addressed by its position (`HullPosition`), so finding the group of the current vertex and the next
vertex of that group's hull needs no search.

## Proof outline

* *Candidates.* The searches are those of `TangentSearch.tangents_logarithmic_orientation_tests`.
  With them, a group other than `{p}` offers to a hull vertex `p` of `P` one of its points other
  than `p`, with the whole group on or to the left of the ray from `p` through it. For the group of
  `p` it is the next vertex of the group hull. For any other group `p` lies outside the group hull,
  and if that hull has at least three vertices, the searches find two supporting lines through `p`,
  one of which has the hull on its left.
* *One step.* All other points of `P` lie strictly on one side of some line through `p`, so lying
  on or to the left of a ray from `p` is a transitive relation on them. The candidate with the least
  turn is therefore the head of the hull edge that leaves `p`.
* *The march.* Each hull vertex has one outgoing hull edge, so the march follows the cycle of hull
  vertices that Jarvis's march returns (`jarvisMarch_correct`), from the lexicographically least
  point on, and closes after exactly `h` steps.
* *Cost.* There are `⌈n / m⌉` groups. Their hulls cost `O(m log m)` each, and each of the at most
  `m` steps costs `O(log m)` per group. For the guess `min (2 ^ 2 ^ i) n` this is `O(n 2 ^ i)`, and
  the powers of two up to `2 ^ ⌈log₂ log₂ h⌉ ≤ 2 log₂ h` add up to `O(log h)`.

## References

* [T. M. Chan, *Optimal output-sensitive convex hull algorithms in two and three dimensions*
  (§2)][chan1996optimal] (not read; unverified)
* [D. M. Mount, *CMSC 754: Computational Geometry* (Lecture 3)][mount2020cmsc754]
  (not read; unverified)
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry

open Cslib.Algorithms.Lean TimeM TangentSearch

/-! ## The algorithm -/

/-- **Scan for the best candidate.** Go through the list `l` and keep the best candidate offered so
far. The offer of `i` is `offer i`: a candidate or `none`, at its own cost. An offered candidate `c`
replaces the current best `b` when `better c b`, and each such comparison costs one unit. The
result is `none` when nothing is offered. -/
def scanBest {ι α : Type*} (offer : ι → TimeM ℕ (Option α)) (better : α → α → Prop)
    [DecidableRel better] (l : List ι) : TimeM ℕ (Option α) :=
  l.foldlM (fun best i => do
    let c ← offer i
    match best, c with
    | none, c => pure c
    | some b, none => pure (some b)
    | some b, some c => do
      ✓
      pure (some (if better c b then c else b))) none

/-- **Hull of one group.** Sort the points of `G` in lexicographic $(x, y)$ order with merge sort,
run the monotone chain algorithm on the sorted list, and store the result in an array. For distinct
points, no three on a line, these are the hull vertices of `G` in counterclockwise order, starting
at the lexicographically least point; one or two points are all listed. Each comparison of the sort
and each orientation test of the monotone chain algorithm costs one unit. -/
noncomputable def groupHull (G : List (ℝ × ℝ)) : TimeM ℕ (Array (ℝ × ℝ)) := do
  let sorted ← mergeSort (G.map toLex)
  let hull ← convexHull (sorted.map ofLex)
  pure hull.toArray

/-- **Position of a hull vertex.** For vertex arrays `H 0, …, H (k - 1)`, one for each group, a
position is the number `g` of a group with an index into the array `H g`. -/
abbrev HullPosition {k : ℕ} (H : Fin k → Array (ℝ × ℝ)) : Type := (g : Fin k) × Fin (H g).size

/-- The vertex at a position. -/
def HullPosition.point {k : ℕ} {H : Fin k → Array (ℝ × ℝ)} (c : HullPosition H) : ℝ × ℝ :=
  (H c.1)[c.2]

/-- **A family of pairs of searches.** For each number `m ≥ 3`, two binary searches over the indices
of an array of `m` points. A search depends on `m` only and sees the points through orientation
tests. Any such searches are allowed. `conditionalHull_correct` provides a family with which
`leftTangent` finds a supporting line of a convex polygon, under the conditions stated there. -/
abbrev TangentSearches : Type := (m : ℕ) → 3 ≤ m → Search m 0 m × Search m 0 m

/-- **The choice between two searched vertices.** Run the two binary searches of `S` for an array
`v` of at least three points from the point `p`, and let `a` and `b` be the entries of `v` that they
find. The result is `a` if `b` lies on or to the left of the ray from `p` through `a`, and `b`
otherwise. The cost is the number of orientation tests of both searches, plus one for the choice.

For arbitrary searches `S` the result need not be on a supporting line. For the family `S` that
`conditionalHull_correct` provides, if `v` lists the vertices of a convex polygon in cyclic order,
`p` lies outside the polygon and no two distinct vertices are on a line with `p`, then the whole
polygon lies on or to the left of the ray from `p` through the result. -/
noncomputable def leftTangent (S : TangentSearches) (v : Array (ℝ × ℝ)) (hv : 3 ≤ v.size)
    (p : ℝ × ℝ) : TimeM ℕ (Fin v.size) := do
  let first := run (answer v p) (S v.size hv).1
  let second := run (answer v p) (S v.size hv).2
  ✓[first.2 + second.2 + 1]
  pure (if direction p v[first.1] v[second.1] ≤ 0 then first.1 else second.1)

/-- **The candidate that a group offers.** The march over the arrays `H`, one for each group, is at
the position `cur`, with vertex $p$. Group `g` offers

* if `cur` belongs to `g`: the entry of `H g` cyclically after the current one, at no cost, or
  nothing when `H g` has only one entry;
* if `H g` has at least three entries: the one that `leftTangent` returns for `H g` and $p$, found
  with the two binary searches of `S`;
* if `H g` has two entries: the first if the second lies on or to the left of the ray from $p$
  through the first, and the second otherwise, found with one orientation test;
* if `H g` has one entry: this entry, at no cost.

An empty array offers nothing.

For arbitrary searches `S` the entry offered in the second case need not be on a supporting line.
For the family `S` that `conditionalHull_correct` provides, if `H g` lists the vertices of a convex
polygon in cyclic order, $p$ lies outside the polygon and no two distinct vertices are on a line
with $p$, then it is where the supporting line from $p$ with the polygon on its left touches the
polygon. -/
noncomputable def groupCandidate (S : TangentSearches) {k : ℕ} (H : Fin k → Array (ℝ × ℝ))
    (cur : HullPosition H) (g : Fin k) : TimeM ℕ (Option (HullPosition H)) :=
  if g = cur.1 then
    pure (if (H cur.1).size = 1 then none else some ⟨cur.1, cyclicNext cur.2⟩)
  else if h₃ : 3 ≤ (H g).size then do
    let i ← leftTangent S (H g) h₃ cur.point
    pure (some ⟨g, i⟩)
  else if h₂ : 2 ≤ (H g).size then do
    ✓
    pure (some ⟨g, if direction cur.point (H g)[0] (H g)[1] ≤ 0 then ⟨0, by omega⟩
      else ⟨1, by omega⟩⟩)
  else if h₁ : 0 < (H g).size then
    pure (some ⟨g, ⟨0, h₁⟩⟩)
  else pure none

/-- **One wrapping step over the group hulls.** Scan the candidates that the groups offer to the
current vertex $p$: a candidate $c$ replaces the current best $b$ when $c$ lies strictly to the
right of the ray from $p$ through $b$, that is when `direction p c b < 0`. Each such orientation
test costs one unit, on top of the cost of the candidates.

If some candidate is offered, no candidate is $p$, and $p$ is a vertex of the convex hull of a
finite set that contains all candidates, then the result is a candidate with the least turn: every
candidate lies on or to the left of the ray from $p$ through it. -/
noncomputable def nextHullVertex (S : TangentSearches) {k : ℕ} (H : Fin k → Array (ℝ × ℝ))
    (cur : HullPosition H) : TimeM ℕ (Option (HullPosition H)) :=
  scanBest (groupCandidate S H cur) (fun c b => direction cur.point c.point b.point < 0)
    (List.finRange k)

/-- **The start of the march.** The lexicographically least point in $(x, y)$ order among the first
vertices of the nonempty group hulls, found with one comparison for each of them after the first.
When each hull starts at the least point of its group, this is the least point of all groups. -/
noncomputable def firstHullVertex {k : ℕ} (H : Fin k → Array (ℝ × ℝ)) :
    TimeM ℕ (Option (HullPosition H)) :=
  scanBest (fun g => pure (if h : 0 < (H g).size then some ⟨g, ⟨0, h⟩⟩ else none))
    (fun c b => toLex c.point < toLex b.point) (List.finRange k)

/-- **The march over the group hulls.** From the current position, with the vertices found so far in
the accumulator, take the wrapping step `nextHullVertex`. If it leads to the start, return the
accumulated vertices; otherwise append the vertex at the new position and go on from there. The
march takes at most as many steps as the last argument says. It returns `none`, for failure, when it
has not come back to the start by then or when a step finds no candidate. -/
noncomputable def wrapGroupHulls (S : TangentSearches) {k : ℕ} (H : Fin k → Array (ℝ × ℝ))
    (start : HullPosition H) :
    HullPosition H → List (ℝ × ℝ) → ℕ → TimeM ℕ (Option (List (ℝ × ℝ)))
  | _, _, 0 => pure none
  | cur, acc, steps + 1 => do
    match ← nextHullVertex S H cur with
    | none => pure none
    | some next =>
      if next = start then pure (some acc)
      else wrapGroupHulls S H start next (acc ++ [next.point]) steps

/-- **The conditional hull step.** For `m ≥ 1`, split the points into consecutive groups of `m`
points, the last one possibly smaller, run `groupHull` on each group, and run at most `m` steps of
the march `wrapGroupHulls` over the resulting arrays, from the position that `firstHullVertex`
returns. The result is the list of vertices found when the march closes within `m` steps, and `none`
otherwise. The march uses the binary searches `S` through `leftTangent`. The cost counts orientation
tests and lexicographic comparisons of points.

What the result means depends on `S`. `conditionalHull_correct` provides a family `S` for which, on
`n ≥ 3` distinct points, no three on a line, and for `3 ≤ m ≤ n`, the result lists the vertices of
the convex hull in counterclockwise order if there are at most `m` of them, and is `none`
otherwise. -/
noncomputable def conditionalHull (S : TangentSearches) (pts : List (ℝ × ℝ)) (m : ℕ) :
    TimeM ℕ (Option (List (ℝ × ℝ))) := do
  let hulls ← (pts.toChunks m).mapM groupHull
  match ← firstHullVertex hulls.get with
  | none => pure none
  | some start => wrapGroupHulls S hulls.get start start [start.point] m

/-! ## Orientation and hull vertices -/

private theorem planarTurn_eq (a b c : ℝ × ℝ) :
    planarTurn a b c = (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) :=
  Matrix.det_fin_two_of _ _ _ _

private theorem direction_eq (a b c : ℝ × ℝ) : direction a b c = -planarTurn a b c := by
  simp only [direction, cross, Prod.fst_sub, Prod.snd_sub, planarTurn_eq]
  ring

private theorem cross_eq (a b c : ℝ × ℝ) : cross (b - a) (c - a) = planarTurn a b c := by
  simp only [cross, Prod.fst_sub, Prod.snd_sub, planarTurn_eq]
  ring

private theorem planarTurn_comm (a b c : ℝ × ℝ) : planarTurn a c b = -planarTurn a b c := by
  simp only [planarTurn_eq]
  ring

private theorem planarTurn_right (a b : ℝ × ℝ) : planarTurn a b b = 0 := by
  simp only [planarTurn_eq]
  ring

private theorem planarTurn_left (a b : ℝ × ℝ) : planarTurn a b a = 0 := by
  simp only [planarTurn_eq]
  ring

private theorem mem_planarHullVertices {P : Finset (ℝ × ℝ)} {p : ℝ × ℝ} :
    p ∈ planarHullVertices P ↔ p ∈ P ∧ p ∉ _root_.convexHull ℝ (↑(P.erase p) : Set (ℝ × ℝ)) := by
  classical
  unfold planarHullVertices
  rw [Finset.mem_filter]

/-- Let `c` be a hull vertex of `P`, and let `q`, `r`, `s` be points of `P` with `r ≠ c`. If `r`
lies on or to the left of the ray from `c` through `q`, and `s` on or to the left of the ray from
`c` through `r`, then `s` lies on or to the left of the ray from `c` through `q`. The reason is that
some line through `c` has every other point of `P` strictly on one side. -/
private theorem planarTurn_trans {P : Finset (ℝ × ℝ)} {c q r s : ℝ × ℝ}
    (hc : c ∈ planarHullVertices P) (hq : q ∈ P) (hr : r ∈ P) (hs : s ∈ P) (hrc : r ≠ c)
    (h₁ : 0 ≤ planarTurn c q r) (h₂ : 0 ≤ planarTurn c r s) : 0 ≤ planarTurn c q s := by
  obtain ⟨f, u, hfc, hfu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((P.erase c).finite_toSet.isClosed_convexHull ℝ) (mem_planarHullVertices.1 hc).2
  have hpos : ∀ x ∈ P, x ≠ c → 0 < f x - f c := fun x hx hxc => by
    have := hfu x (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hxc, hx⟩)))
    linarith
  have hnn : ∀ x ∈ P, 0 ≤ f x - f c := fun x hx => by
    rcases eq_or_ne x c with rfl | hxc
    · simp
    · exact (hpos x hx hxc).le
  have hf : ∀ x : ℝ × ℝ, f x - f c = (x.1 - c.1) * f (1, 0) + (x.2 - c.2) * f (0, 1) := fun x => by
    have e : x - c = (x.1 - c.1) • ((1, 0) : ℝ × ℝ) + (x.2 - c.2) • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [← map_sub, e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have key : planarTurn c q s * (f r - f c) =
      planarTurn c r s * (f q - f c) + planarTurn c q r * (f s - f c) := by
    simp only [planarTurn_eq, hf]
    ring
  refine nonneg_of_mul_nonneg_left (b := f r - f c) ?_ (hpos r hr hrc)
  rw [key]
  exact add_nonneg (mul_nonneg h₂ (hnn q hq)) (mul_nonneg h₁ (hnn s hs))

/-! ## Scanning for the best candidate -/

/-- One step of `scanBest`: compare the best candidate so far with the offer of one more index. -/
private def scanStep {ι α : Type*} (offer : ι → TimeM ℕ (Option α))
    (better : α → α → Prop) [DecidableRel better] (best : Option α) (i : ι) :
    TimeM ℕ (Option α) := do
  let c ← offer i
  match best, c with
  | none, c => pure c
  | some b, none => pure (some b)
  | some b, some c => do
    ✓
    pure (some (if better c b then c else b))

private theorem scanBest_concat {ι α : Type*} (offer : ι → TimeM ℕ (Option α))
    (better : α → α → Prop) [DecidableRel better] (l : List ι) (i : ι) :
    scanBest offer better (l ++ [i]) =
      scanBest offer better l >>= fun b => scanStep offer better b i := by
  change List.foldlM (scanStep offer better) none (l ++ [i]) =
    List.foldlM (scanStep offer better) none l >>= _
  rw [List.foldlM_append]
  simp

/-- Suppose that `better c b` implies `N c b`, that `¬ better c b` implies `N b c`, that `N` is
transitive on candidates satisfying `S`, and that every candidate offered by an index in `l`
satisfies `S`. Then either nothing is offered and the scan of `l` returns `none`, or it returns an
offered candidate that is `N`-related to every offered candidate. -/
private theorem scanBest_spec {ι α : Type*} {offer : ι → TimeM ℕ (Option α)}
    {better : α → α → Prop} [DecidableRel better] {S : α → Prop} {N : α → α → Prop}
    (hb : ∀ b c, better c b → N c b) (hnb : ∀ b c, ¬ better c b → N b c)
    (htrans : ∀ a b c, S a → S b → S c → N a b → N b c → N a c) (l : List ι)
    (hS : ∀ i ∈ l, ∀ c, (offer i).ret = some c → S c) :
    ((scanBest offer better l).ret = none ∧ ∀ i ∈ l, (offer i).ret = none) ∨
      ∃ b, (scanBest offer better l).ret = some b ∧ (∃ i ∈ l, (offer i).ret = some b) ∧
        ∀ i ∈ l, ∀ c, (offer i).ret = some c → N b c := by
  have hrefl : ∀ c, N c c := fun c => by
    by_cases h : better c c
    · exact hb c c h
    · exact hnb c c h
  induction l using List.reverseRecOn with
  | nil => exact Or.inl ⟨rfl, by simp⟩
  | append_singleton l i ih =>
    have hSl : ∀ j ∈ l, ∀ c, (offer j).ret = some c → S c := fun j hj =>
      hS j (List.mem_append_left _ hj)
    have hSi : ∀ c, (offer i).ret = some c → S c := hS i (by simp)
    simp only [scanBest_concat, ret_bind, List.mem_append, List.mem_singleton]
    rcases ih hSl with ⟨h0, hl⟩ | ⟨b, hbr, ⟨j, hj, hjb⟩, hmin⟩
    · rw [h0]
      cases hc : (offer i).ret with
      | none =>
        refine Or.inl ⟨by simp [scanStep, hc], ?_⟩
        rintro j (hj | rfl)
        exacts [hl j hj, hc]
      | some c =>
        refine Or.inr ⟨c, by simp [scanStep, hc], ⟨i, Or.inr rfl, hc⟩, ?_⟩
        rintro j (hj | rfl) d hd
        · rw [hl j hj] at hd
          exact absurd hd (by simp)
        · rw [hc, Option.some_inj] at hd
          exact hd ▸ hrefl c
    · rw [hbr]
      refine Or.inr ?_
      cases hc : (offer i).ret with
      | none =>
        refine ⟨b, by simp [scanStep, hc], ⟨j, Or.inl hj, hjb⟩, ?_⟩
        rintro j' (hj' | rfl) d hd
        · exact hmin j' hj' d hd
        · rw [hc] at hd
          exact absurd hd (by simp)
      | some c =>
        by_cases hcb : better c b
        · refine ⟨c, by simp [scanStep, hc, hcb], ⟨i, Or.inr rfl, hc⟩, ?_⟩
          rintro j' (hj' | rfl) d hd
          · exact htrans c b d (hSi c hc) (hSl j hj b hjb) (hSl j' hj' d hd) (hb b c hcb)
              (hmin j' hj' d hd)
          · rw [hc, Option.some_inj] at hd
            exact hd ▸ hrefl c
        · refine ⟨b, by simp [scanStep, hc, hcb], ⟨j, Or.inl hj, hjb⟩, ?_⟩
          rintro j' (hj' | rfl) d hd
          · exact hmin j' hj' d hd
          · rw [hc, Option.some_inj] at hd
            exact hd ▸ hnb b c hcb

/-- If the offer of every index in `l` costs at most `B`, the scan of `l` costs at most
`l.length * (B + 1)`. -/
private theorem scanBest_time_le {ι α : Type*} {offer : ι → TimeM ℕ (Option α)}
    {better : α → α → Prop} [DecidableRel better] {B : ℕ} (l : List ι)
    (hB : ∀ i ∈ l, (offer i).time ≤ B) :
    (scanBest offer better l).time ≤ l.length * (B + 1) := by
  induction l using List.reverseRecOn with
  | nil => simp [scanBest]
  | append_singleton l i ih =>
    have h₁ := ih fun j hj => hB j (List.mem_append_left _ hj)
    have h₂ := hB i (by simp)
    have h₃ : ∀ b, (scanStep offer better b i).time ≤ (offer i).time + 1 := by
      intro b
      cases b <;> cases hc : (offer i).ret <;> simp [scanStep, hc]
    have h₄ := h₃ (scanBest offer better l).ret
    rw [scanBest_concat, time_bind, List.length_append, List.length_singleton, add_mul, one_mul]
    omega

/-! ## Tangents -/

/-- For every array `v` of at least three points that lists the vertices of a convex polygon in
cyclic order, and every point `p` outside the polygon, the two searches of `S` return contact
vertices of two distinct supporting lines through `p` and ask at most `C * (1 + v.size.log2)`
orientation tests together. -/
private def IsTangentSearch (C : ℕ) (S : TangentSearches) : Prop :=
  ∀ (v : Array (ℝ × ℝ)) (hv : 3 ≤ v.size) (p : ℝ × ℝ), CyclicConvex v → p ∉ carrier v →
    let first := run (answer v p) (S v.size hv).1
    let second := run (answer v p) (S v.size hv).2
    Supports v p first.1 ∧ Supports v p second.1 ∧
      contactLine v p first.1 ≠ contactLine v p second.1 ∧
      first.2 + second.2 ≤ C * (1 + v.size.log2)

/-- Some constant `C` and family `S` satisfy `IsTangentSearch C S`, by
`tangents_logarithmic_orientation_tests`. -/
private theorem exists_isTangentSearch : ∃ C S, IsTangentSearch C S := by
  obtain ⟨C, S, h⟩ := tangents_logarithmic_orientation_tests
  exact ⟨C, S, fun v hv p hc hp => ⟨(h v hv p hc hp).1, (h v hv p hc hp).2.1,
    (h v hv p hc hp).2.2.1, (h v hv p hc hp).2.2.2.2⟩⟩

/-- Let `S` satisfy `IsTangentSearch C S`, let `v` be an array of at least three points that lists
the vertices of a convex polygon in cyclic order, and let `p` be a point outside the polygon such
that no two distinct vertices are collinear with `p`. Then `leftTangent` returns a vertex with the
whole polygon on or to the left of the ray from `p` through it, and costs at most
`C * (1 + v.size.log2) + 1`. -/
private theorem leftTangent_spec {C : ℕ} {S : TangentSearches} (hS : IsTangentSearch C S)
    {v : Array (ℝ × ℝ)} (hv : 3 ≤ v.size) {p : ℝ × ℝ} (hc : CyclicConvex v) (hp : p ∉ carrier v)
    (hgp : ∀ i j : Fin v.size, v[i] ≠ v[j] → direction p v[i] v[j] ≠ 0) :
    (∀ x ∈ carrier v, 0 ≤ planarTurn p v[(leftTangent S v hv p).ret] x) ∧
      (leftTangent S v hv p).time ≤ C * (1 + v.size.log2) + 1 := by
  obtain ⟨h₁, h₂, hne, ht⟩ := hS v hv p hc hp
  have hmem : ∀ i : Fin v.size, v[i] ∈ carrier v := fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
  have key : ∀ a b : Fin v.size, Supports v p a → Supports v p b →
      contactLine v p a ≠ contactLine v p b → ∀ x ∈ carrier v,
        0 ≤ planarTurn p v[if direction p v[a] v[b] ≤ 0 then a else b] x := by
    intro a b ha hb hab x hx
    have hne' := hgp a b fun e => hab (by simp only [contactLine, e])
    have hswap : direction p v[b] v[a] = -direction p v[a] v[b] := by
      rw [direction_eq, direction_eq, planarTurn_comm]
    by_cases h : direction p v[a] v[b] ≤ 0
    · simp only [ite_eq_left h]
      rcases ha.2 with h' | h'
      · exact absurd (le_antisymm h (h' _ (hmem b))) hne'
      · have := h' x hx
        rw [direction_eq] at this
        linarith
    · simp only [ite_eq_right h]
      rcases hb.2 with h' | h'
      · have := h' _ (hmem a)
        rw [hswap] at this
        exact absurd (by linarith) h
      · have := h' x hx
        rw [direction_eq] at this
        linarith
  exact ⟨key _ _ h₁ h₂ hne, Nat.add_le_add_right ht 1⟩

/-! ## Group hulls -/

/-- What the march uses about the hull `W` of a group `G`. The array is not empty, and its entries
are distinct hull vertices of `G`. The first one is the lexicographically least point of `G`. All of
`G` lies on or to the left of every edge of `W`, the closing edge included, and in the polygon of
`W`. If `W` has at least three vertices, it lists the vertices of a convex polygon in cyclic order;
otherwise it lists all of `G`. -/
private structure IsGroupHull (G : List (ℝ × ℝ)) (W : Array (ℝ × ℝ)) : Prop where
  inj : Function.Injective fun i : Fin W.size => W[i]
  vertex : ∀ i : Fin W.size, W[i] ∈ planarHullVertices G.toFinset
  pos : 0 < W.size
  first : ∀ x ∈ G, toLex W[0] ≤ toLex x
  left : ∀ i : Fin W.size, ∀ x ∈ G, 0 ≤ planarTurn W[i] W[cyclicNext i] x
  convex : 3 ≤ W.size → CyclicConvex W
  subset : ∀ x ∈ G, x ∈ carrier W
  small : W.size ≤ 2 → ∀ x ∈ G, ∃ i : Fin W.size, W[i] = x

private theorem IsGroupHull.mem {G : List (ℝ × ℝ)} {W : Array (ℝ × ℝ)} (h : IsGroupHull G W)
    (i : Fin W.size) : W[i] ∈ G :=
  List.mem_toFinset.1 (mem_planarHullVertices.1 (h.vertex i)).1

/-- The hull of a group has at most as many vertices as the group has points. -/
private theorem IsGroupHull.size_le {G : List (ℝ × ℝ)} {W : Array (ℝ × ℝ)} (h : IsGroupHull G W) :
    W.size ≤ G.length := by
  classical
  have h₁ : (Finset.univ.image fun i : Fin W.size => W[i]) ⊆ G.toFinset := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact List.mem_toFinset.2 (h.mem i)
  have h₂ := (Finset.card_le_card h₁).trans G.toFinset_card_le
  rwa [Finset.card_image_of_injective _ h.inj, Finset.card_univ, Fintype.card_fin] at h₂

/-- If `W` is the hull of the group `G`, its entries are exactly the hull vertices of `G`. -/
private theorem IsGroupHull.toFinset_eq {G : List (ℝ × ℝ)} {W : Array (ℝ × ℝ)}
    (h : IsGroupHull G W) : W.toList.toFinset = planarHullVertices G.toFinset := by
  ext x
  rw [List.mem_toFinset]
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    exact h.vertex ⟨i, hi⟩
  · intro hx
    obtain ⟨hxG, hx⟩ := mem_planarHullVertices.1 hx
    by_contra hxW
    refine hx (convexHull_mono ?_ (h.subset x (List.mem_toFinset.1 hxG)))
    rintro _ ⟨i, rfl⟩
    refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e => hxW (e ▸ ?_), ?_⟩)
    · exact Array.mem_toList_iff.2 (Array.getElem_mem i.isLt)
    · exact List.mem_toFinset.2 (h.mem i)

/-- If `R` relates all consecutive entries of the list `l` followed by its first entry, then in the
array of `l` it relates each entry to the cyclically next one. -/
private theorem rel_cyclicNext_of_isChain {R : ℝ × ℝ → ℝ × ℝ → Prop} {l : List (ℝ × ℝ)}
    (h : (l ++ l.take 1).IsChain R) (i : Fin l.toArray.size) :
    R l.toArray[i] l.toArray[cyclicNext i] := by
  have hi : i.val < l.length := i.isLt
  rw [List.isChain_iff_getElem] at h
  have h' := h i.val (by simp only [List.length_append, List.length_take]; omega)
  rw [List.getElem_append_left hi] at h'
  have e : l.toArray[cyclicNext i] = l[(i.val + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
    simp [cyclicNext]
  change R l[i.val] _
  rw [e]
  by_cases hlast : i.val + 1 < l.length
  · rw [List.getElem_append_left hlast] at h'
    simpa only [Nat.mod_eq_of_lt hlast] using h'
  · rw [List.getElem_append_right (by omega)] at h'
    have e' : i.val + 1 = l.length := by omega
    simpa only [e', Nat.mod_self, Nat.sub_self, List.getElem_take] using h'

private theorem groupHull_ret (G : List (ℝ × ℝ)) : (groupHull G).ret =
    (convexHull ((mergeSort (G.map toLex)).ret.map ofLex)).ret.toArray := rfl

/-- For a nonempty list `G` without repetition, no three distinct points of which are on a line,
`groupHull G` returns the hull of `G`. -/
private theorem isGroupHull_groupHull {G : List (ℝ × ℝ)} (hne : G ≠ []) (hnd : G.Nodup)
    (hgp : ∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, a ≠ b → b ≠ c → a ≠ c → planarTurn a b c ≠ 0) :
    IsGroupHull G (groupHull G).ret := by
  rw [groupHull_ret]
  have hperm : ((mergeSort (G.map toLex)).ret.map ofLex).Perm G := by
    have := (mergeSort_perm (G.map toLex)).map ofLex
    rwa [List.map_map, show (ofLex ∘ toLex : ℝ × ℝ → ℝ × ℝ) = id from rfl, List.map_id] at this
  have hs : ((mergeSort (G.map toLex)).ret.map ofLex).Pairwise fun a b => toLex a < toLex b := by
    have h₁ := mergeSort_sorted (G.map toLex)
    have h₂ : (mergeSort (G.map toLex)).ret.Nodup :=
      (mergeSort_perm (G.map toLex)).nodup_iff.2 (hnd.map toLex.injective)
    rw [List.pairwise_map]
    exact (h₁.and h₂).imp fun h => lt_of_le_of_ne h.1 h.2
  generalize (mergeSort (G.map toLex)).ret.map ofLex = S at hperm hs ⊢
  have hmem : ∀ x, x ∈ S ↔ x ∈ G := fun x => hperm.mem_iff
  have hndS : S.Nodup := hperm.nodup_iff.2 hnd
  match S, hs, hmem, hndS with
  | [], _, hmem, _ =>
    exact absurd (List.eq_nil_iff_forall_not_mem.2 fun x hx => by
      simpa using (hmem x).2 hx) hne
  | [a], _, hmem, _ =>
    have e : (convexHull [a]).ret.toArray = #[a] := rfl
    rw [e]
    have hG : ∀ x ∈ G, x = a := fun x hx => by simpa using (hmem x).2 hx
    have hall : ∀ x ∈ G, ∃ i : Fin (#[a] : Array (ℝ × ℝ)).size, (#[a] : Array (ℝ × ℝ))[i] = x :=
      fun x hx => ⟨⟨0, by simp⟩, by simp [hG x hx]⟩
    refine ⟨fun i j _ => Subsingleton.elim (α := Fin 1) i j, fun i => ?_, by simp, fun x hx => ?_,
      fun i x hx => ?_, fun h => absurd h (by simp),
      fun x hx => subset_convexHull ℝ _ (hall x hx), fun _ => hall⟩
    · have haG : a ∈ G := (hmem a).1 (by simp)
      have hsub : (↑(G.toFinset.erase a) : Set (ℝ × ℝ)) = ∅ := by
        ext x
        simpa using hG x
      simpa [mem_planarHullVertices, hsub, -Finset.coe_erase] using haG
    · simp [hG x hx]
    · rw [hG x hx]
      simp [planarTurn_left]
  | [a, b], hs, hmem, hndS =>
    have e : (convexHull [a, b]).ret.toArray = #[a, b] := rfl
    rw [e]
    have hab : a ≠ b := by simpa using hndS
    have hG : ∀ x ∈ G, x = a ∨ x = b := fun x hx => by simpa using (hmem x).2 hx
    have hall : ∀ x ∈ G, ∃ i : Fin (#[a, b] : Array (ℝ × ℝ)).size,
        (#[a, b] : Array (ℝ × ℝ))[i] = x := fun x hx => by
      rcases hG x hx with rfl | rfl
      · exact ⟨⟨0, by simp⟩, by simp⟩
      · exact ⟨⟨1, by simp⟩, by simp⟩
    have haG : a ∈ G := (hmem a).1 (by simp)
    have hbG : b ∈ G := (hmem b).1 (by simp)
    refine ⟨fun i j => ?_, fun i => ?_, by simp, fun x hx => ?_, fun i x hx => ?_,
      fun h => absurd h (by simp), fun x hx => subset_convexHull ℝ _ (hall x hx), fun _ => hall⟩
    · fin_cases i <;> fin_cases j <;> simp [hab, hab.symm]
    · have hsub : ∀ u v : ℝ × ℝ, u ≠ v → (∀ x ∈ G, x = u ∨ x = v) → u ∈ G →
          u ∈ planarHullVertices G.toFinset := fun u v huv hG' hu => by
        refine mem_planarHullVertices.2 ⟨List.mem_toFinset.2 hu, fun hu' => huv ?_⟩
        have h₁ : (↑(G.toFinset.erase u) : Set (ℝ × ℝ)) ⊆ {v} := fun x hx => by
          obtain ⟨hxu, hx⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hx)
          exact (hG' x (List.mem_toFinset.1 hx)).resolve_left hxu
        simpa using convexHull_mono h₁ hu'
      fin_cases i
      · exact hsub a b hab hG haG
      · exact hsub b a hab.symm (fun x hx => (hG x hx).symm) hbG
    · rcases hG x hx with rfl | rfl
      · simp
      · simpa using (List.pairwise_pair.1 hs).le
    · rcases hG x hx with rfl | rfl <;> fin_cases i <;>
        simp [cyclicNext, planarTurn_left, planarTurn_right]
  | a :: b :: c :: S, hs, hmem, hndS =>
    generalize hT : a :: b :: c :: S = T at hs hmem hndS
    have ha : a ∈ T := by simp [← hT]
    have hb : b ∈ T := by simp [← hT]
    have hc : c ∈ T := by simp [← hT]
    have hlen : 2 ≤ T.length := by simp [← hT]
    have hhead : T.head? = some a := by simp [← hT]
    have hne' : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
      rw [← hT] at hndS
      simp only [List.nodup_cons, List.mem_cons, not_or] at hndS
      exact ⟨hndS.1.1, hndS.2.1.1, hndS.1.2.1⟩
    have hncol : ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, cross (b - a) (c - a) ≠ 0 :=
      ⟨a, ha, b, hb, c, hc, by
        rw [cross_eq]
        exact hgp a ((hmem a).1 ha) b ((hmem b).1 hb) c ((hmem c).1 hc) hne'.1 hne'.2.1 hne'.2.2⟩
    obtain ⟨h₃, hnd', hext, -⟩ := convexHull_correct T hs hncol
    have hleft : ∀ i : Fin (convexHull T).ret.toArray.size, ∀ x ∈ G,
        0 ≤ planarTurn (convexHull T).ret.toArray[i]
          (convexHull T).ret.toArray[cyclicNext i] x := fun i x hx => by
      have := rel_cyclicNext_of_isChain (convexHull_left_of_edges T hs hlen ((hmem x).2 hx)) i
      rwa [cross_eq] at this
    have hsub : ∀ i : Fin (convexHull T).ret.toArray.size, (convexHull T).ret.toArray[i] ∈ G :=
      fun i => (hmem _).1 (convexHull_subset T hs _ (by simp))
    have hinj : Function.Injective
        fun i : Fin (convexHull T).ret.toArray.size => (convexHull T).ret.toArray[i] :=
      List.nodup_iff_injective_get.1 hnd'
    refine ⟨hinj, fun i => ?_, by simp only [List.size_toArray]; omega, fun x hx => ?_, hleft,
      fun _ => ⟨?_, -1, Or.inr rfl, fun i j => ?_⟩, fun x hx => ?_, fun h => ?_⟩
    · refine mem_planarHullVertices.2 ⟨List.mem_toFinset.2 (hsub i), fun hmem' => ?_⟩
      have h₁ : (convexHull T).ret.toArray[i] ∈ {x | x ∈ (convexHull T).ret} := by simp
      rw [hext, (convex_convexHull ℝ _).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff] at h₁
      refine h₁.2 (convexHull_mono (fun x hx => ?_) hmem')
      obtain ⟨hxi, hx⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hx)
      exact ⟨subset_convexHull ℝ _ ((hmem x).2 (List.mem_toFinset.1 hx)), hxi⟩
    · have h₀ : (convexHull T).ret.head? = some a := by
        have := lowerHull_head? T hs
        rw [hhead] at this
        change ((lowerHull T).ret ++ _).head? = some a
        rw [List.head?_append, this]
        rfl
      have e : (convexHull T).ret.toArray[0]'(by simp only [List.size_toArray]; omega) = a := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h₀
        simpa using h₀
      rw [e]
      have hx' := (hmem x).2 hx
      rw [← hT] at hx' hs
      rcases List.mem_cons.1 hx' with rfl | hx'
      · exact le_rfl
      · exact (List.rel_of_pairwise_cons hs hx').le
    · have h₁ := (convex_convexHull ℝ {x | x ∈ T}).convexIndependent_extremePoints
      rw [← hext] at h₁
      exact h₁.comp_embedding ⟨fun i : Fin (convexHull T).ret.toArray.size =>
        (⟨(convexHull T).ret.toArray[i], by simp⟩ : {x | x ∈ (convexHull T).ret}),
        fun i j hij => hinj (congrArg Subtype.val hij)⟩
    · have := hleft i _ (hsub j)
      rw [direction_eq]
      linarith
    · have hfin : {x | x ∈ T}.Finite := List.finite_toSet T
      have hfin' : {x | x ∈ (convexHull T).ret}.Finite := List.finite_toSet _
      have h₁ := closure_convexHull_extremePoints (hfin.isCompact_convexHull ℝ)
        (convex_convexHull ℝ {x | x ∈ T})
      rw [← hext, (hfin'.isClosed_convexHull ℝ).closure_eq] at h₁
      have h₂ : x ∈ _root_.convexHull ℝ {x | x ∈ T} := subset_convexHull ℝ _ ((hmem x).2 hx)
      rw [← h₁] at h₂
      refine convexHull_mono (fun y hy => ?_) h₂
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
      exact ⟨⟨i, by simpa using hi⟩, by simp⟩
    · simp only [List.size_toArray] at h
      omega

/-! ## Wrapping steps on a partition into groups -/

/-- The groups `G` partition the point set `P`, no three distinct points of which are on a line, and
`H g` is the hull of the group `G g`. -/
private structure IsGrouping (P : Finset (ℝ × ℝ)) {k : ℕ} (G : Fin k → List (ℝ × ℝ))
    (H : Fin k → Array (ℝ × ℝ)) : Prop where
  gp : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → b ≠ c → a ≠ c → planarTurn a b c ≠ 0
  sub : ∀ g, ∀ x ∈ G g, x ∈ P
  cover : ∀ x ∈ P, ∃ g, x ∈ G g
  disj : ∀ g g' x, x ∈ G g → x ∈ G g' → g = g'
  hull : ∀ g, IsGroupHull (G g) (H g)

section Grouping

variable {P : Finset (ℝ × ℝ)} {k : ℕ} {G : Fin k → List (ℝ × ℝ)} {H : Fin k → Array (ℝ × ℝ)}

private theorem IsGrouping.point_mem (h : IsGrouping P G H) (c : HullPosition H) :
    c.point ∈ G c.1 :=
  (h.hull c.1).mem c.2

private theorem IsGrouping.point_injective (h : IsGrouping P G H) :
    Function.Injective (HullPosition.point (H := H)) := by
  rintro ⟨g, i⟩ ⟨g', i'⟩ e
  obtain rfl : g = g' := h.disj g g' _ (h.point_mem ⟨g, i⟩) (by rw [e]; exact h.point_mem ⟨g', i'⟩)
  obtain rfl : i = i' := (h.hull g).inj e
  rfl

/-- If every point of `G` is `v[i]` or `v[j]`, then all of `G` lies on or to the left of the ray
from `p` through the one of them that one orientation test selects. -/
private theorem planarTurn_ite_nonneg {v : Array (ℝ × ℝ)} {p : ℝ × ℝ} (i j : Fin v.size)
    {G : List (ℝ × ℝ)} (hG : ∀ x ∈ G, x = v[i] ∨ x = v[j]) :
    ∀ x ∈ G, 0 ≤ planarTurn p v[if direction p v[i] v[j] ≤ 0 then i else j] x := by
  intro x hx
  by_cases h : direction p v[i] v[j] ≤ 0
  · simp only [ite_eq_left h]
    rw [direction_eq] at h
    rcases hG x hx with rfl | rfl
    · exact (planarTurn_right _ _).ge
    · exact neg_nonpos.1 h
  · simp only [ite_eq_right h]
    rw [direction_eq] at h
    rcases hG x hx with rfl | rfl
    · rw [planarTurn_comm]
      exact (not_le.1 h).le
    · exact (planarTurn_right _ _).ge

/-- **The candidate of a group.** Let `S` satisfy `IsTangentSearch C S`, let `H` be the hulls of the
groups `G` of a partition of `P`, no three distinct points of which are on a line, and let the
current vertex `p` be a hull vertex of `P`. A group consisting of `p` alone offers nothing. Every
other group offers one of its points other than `p`, with the whole group on or to the left of the
ray from `p` through it. The cost is at most `C * (1 + (H g).size.log2) + 1`. -/
private theorem groupCandidate_spec {C : ℕ} {S : TangentSearches} (hS : IsTangentSearch C S)
    (h : IsGrouping P G H) {cur : HullPosition H} (hcur : cur.point ∈ planarHullVertices P)
    (g : Fin k) :
    ((groupCandidate S H cur g).ret = none ∧ (∀ x ∈ G g, x = cur.point) ∨
      ∃ d, (groupCandidate S H cur g).ret = some d ∧ d.point ∈ G g ∧ d.point ≠ cur.point ∧
        ∀ x ∈ G g, 0 ≤ planarTurn cur.point d.point x) ∧
      (groupCandidate S H cur g).time ≤ C * (1 + (H g).size.log2) + 1 := by
  have hG := h.hull g
  unfold groupCandidate
  by_cases hg : g = cur.1
  · obtain ⟨g', i⟩ := cur
    obtain rfl : g = g' := hg
    simp only [↓reduceIte]
    refine ⟨?_, by simp⟩
    by_cases h₁ : (H g).size = 1
    · refine Or.inl ⟨by simp [h₁], fun x hx => ?_⟩
      obtain ⟨j, rfl⟩ := hG.small (by omega) x hx
      have : j = i := Fin.ext (by omega)
      rw [this]
      rfl
    · refine Or.inr ⟨⟨g, cyclicNext i⟩, by simp [h₁], hG.mem _, fun e => ?_, hG.left i⟩
      have e' := congrArg Fin.val (hG.inj e)
      have hi := i.isLt
      change (i.val + 1) % (H g).size = i.val at e'
      by_cases hi' : i.val + 1 < (H g).size
      · rw [Nat.mod_eq_of_lt hi'] at e'
        omega
      · rw [show i.val + 1 = (H g).size by omega, Nat.mod_self] at e'
        omega
  · rw [ite_eq_right hg]
    have hcP := (mem_planarHullVertices.1 hcur).1
    have hcG : cur.point ∉ G g := fun hc => hg (h.disj _ _ _ hc (h.point_mem cur))
    have hne : ∀ i : Fin (H g).size, (H g)[i] ≠ cur.point := fun i e => hcG (e ▸ hG.mem i)
    by_cases h₃ : 3 ≤ (H g).size
    · rw [dite_eq_left h₃]
      have hext : cur.point ∉ carrier (H g) := fun hc => by
        refine (mem_planarHullVertices.1 hcur).2 (convexHull_mono ?_ hc)
        rintro _ ⟨i, rfl⟩
        exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne i, h.sub g _ (hG.mem i)⟩)
      obtain ⟨hl, ht⟩ := leftTangent_spec hS h₃ (hG.convex h₃) hext fun i j hij => by
        rw [direction_eq, neg_ne_zero]
        exact h.gp _ hcP _ (h.sub g _ (hG.mem i)) _ (h.sub g _ (hG.mem j)) (hne i).symm hij
          (hne j).symm
      exact ⟨Or.inr ⟨⟨g, _⟩, rfl, hG.mem _, hne _, fun x hx => hl x (hG.subset x hx)⟩, ht⟩
    rw [dite_eq_right h₃]
    by_cases h₂ : 2 ≤ (H g).size
    · rw [dite_eq_left h₂]
      have hl := planarTurn_ite_nonneg (v := H g) (p := cur.point) (G := G g) ⟨0, by omega⟩
        ⟨1, by omega⟩ fun x hx => by
          obtain ⟨⟨j, hj⟩, rfl⟩ := hG.small (by omega) x hx
          obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
          · exact Or.inl rfl
          · exact Or.inr rfl
      exact ⟨Or.inr ⟨⟨g, _⟩, rfl, hG.mem _, hne _, hl⟩, Nat.le_add_left _ _⟩
    rw [dite_eq_right h₂, dite_eq_left hG.pos]
    refine ⟨Or.inr ⟨⟨g, ⟨0, hG.pos⟩⟩, rfl, hG.mem _, hne _, fun x hx => ?_⟩, by simp⟩
    obtain ⟨⟨j, hj⟩, rfl⟩ := hG.small (by omega) x hx
    obtain rfl : j = 0 := by omega
    exact (planarTurn_right _ _).ge

/-- **One wrapping step.** Let `S` satisfy `IsTangentSearch C S`, let `H` be the hulls of the groups
`G` of a partition of `P`, no three distinct points of which are on a line, let the current vertex
`p` be a hull vertex of `P`, and let `P` have a point other than `p`. Then `nextHullVertex` returns
a point of `P` other than `p` with all of `P` on or to the left of the ray from `p` through it. -/
private theorem nextHullVertex_spec {C : ℕ} {S : TangentSearches} (hS : IsTangentSearch C S)
    (h : IsGrouping P G H) {cur : HullPosition H} (hcur : cur.point ∈ planarHullVertices P)
    (hP : ∃ x ∈ P, x ≠ cur.point) :
    ∃ d, (nextHullVertex S H cur).ret = some d ∧ d.point ∈ P ∧ d.point ≠ cur.point ∧
      ∀ x ∈ P, 0 ≤ planarTurn cur.point d.point x := by
  have hcand := fun g => (groupCandidate_spec hS h hcur g).1
  have hoffer : ∀ g d, (groupCandidate S H cur g).ret = some d → d.point ∈ G g ∧
      d.point ≠ cur.point ∧ ∀ x ∈ G g, 0 ≤ planarTurn cur.point d.point x := by
    intro g d hd
    rcases hcand g with ⟨h₀, -⟩ | ⟨d', hd', hd''⟩
    · rw [h₀] at hd
      exact absurd hd (by simp)
    · rw [hd', Option.some_inj] at hd
      exact hd ▸ hd''
  have hsome : ∀ g, ∀ x ∈ G g, x ≠ cur.point → ∃ d, (groupCandidate S H cur g).ret = some d := by
    intro g x hx hxc
    rcases hcand g with ⟨-, h₀⟩ | ⟨d, hd, -⟩
    · exact absurd (h₀ x hx) hxc
    · exact ⟨d, hd⟩
  obtain ⟨h₀, hnone⟩ | ⟨b, hb, ⟨g, -, hgb⟩, hmin⟩ := scanBest_spec
    (offer := groupCandidate S H cur)
    (better := fun c b => direction cur.point c.point b.point < 0)
    (S := fun d => d.point ∈ P ∧ d.point ≠ cur.point)
    (N := fun b c => 0 ≤ planarTurn cur.point b.point c.point)
    (fun b c hbc => by rw [direction_eq] at hbc; linarith)
    (fun b c hbc => by rw [direction_eq] at hbc; rw [planarTurn_comm]; linarith)
    (fun a b c ha hb hc hab hbc => planarTurn_trans hcur ha.1 hb.1 hc.1 hb.2 hab hbc)
    (List.finRange k)
    (fun g _ d hd => ⟨h.sub g _ (hoffer g d hd).1, (hoffer g d hd).2.1⟩)
  · obtain ⟨x, hx, hxc⟩ := hP
    obtain ⟨g, hg⟩ := h.cover x hx
    obtain ⟨d, hd⟩ := hsome g x hg hxc
    rw [hnone g (List.mem_finRange g)] at hd
    exact absurd hd (by simp)
  · obtain ⟨hbG, hbc, -⟩ := hoffer g b hgb
    have hbP := h.sub g _ hbG
    refine ⟨b, hb, hbP, hbc, fun x hx => ?_⟩
    by_cases hxc : x = cur.point
    · rw [hxc, planarTurn_left]
    · obtain ⟨g', hg'⟩ := h.cover x hx
      obtain ⟨d, hd⟩ := hsome g' x hg' hxc
      obtain ⟨hdG, hdc, hdl⟩ := hoffer g' d hd
      exact planarTurn_trans hcur hbP (h.sub g' _ hdG) hx hdc (hmin g' (List.mem_finRange g') d hd)
        (hdl x hg')

/-- A point of `P` that is lexicographically least in `P` is a hull vertex of `P`. -/
private theorem mem_planarHullVertices_of_forall_toLex_le {a : ℝ × ℝ} (ha : a ∈ P)
    (hmin : ∀ x ∈ P, toLex a ≤ toLex x) : a ∈ planarHullVertices P := by
  have : PosSMulStrictMono ℝ (ℝ ×ₗ ℝ) := ⟨fun s hs x y hxy => by
    rw [Prod.Lex.lt_iff] at hxy ⊢
    rcases hxy with h | ⟨h, h'⟩
    · exact Or.inl (mul_lt_mul_of_pos_left h hs)
    · exact Or.inr ⟨congrArg (s * ·) h, mul_lt_mul_of_pos_left h' hs⟩⟩
  have hconv := (convex_Ioi (𝕜 := ℝ) (toLex a)).linear_preimage
    (toLexLinearEquiv ℝ (ℝ × ℝ)).toLinearMap
  refine mem_planarHullVertices.2 ⟨ha, fun hmem => ?_⟩
  refine lt_irrefl (toLex a) (convexHull_min (fun x hx => ?_) hconv hmem)
  obtain ⟨hxa, hx⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hx)
  exact lt_of_le_of_ne (hmin x hx) fun e => hxa (toLex.injective e).symm

/-- Let `H` be the hulls of the groups of a partition of `P` into `k > 0` groups, no three distinct
points of `P` on a line. Then the start of the march is a hull vertex of `P`. -/
private theorem firstHullVertex_spec (h : IsGrouping P G H) (hk : 0 < k) :
    ∃ d, (firstHullVertex H).ret = some d ∧ d.point ∈ planarHullVertices P := by
  have hoffer : ∀ g, (pure (if h : 0 < (H g).size then some ⟨g, ⟨0, h⟩⟩ else none) :
      TimeM ℕ (Option (HullPosition H))).ret = some ⟨g, ⟨0, (h.hull g).pos⟩⟩ := fun g => by
    simp [(h.hull g).pos]
  obtain ⟨-, hnone⟩ | ⟨b, hb, -, hmin⟩ := scanBest_spec
    (offer := fun g => pure (if h : 0 < (H g).size then some ⟨g, ⟨0, h⟩⟩ else none))
    (better := fun c b : HullPosition H => toLex c.point < toLex b.point)
    (S := fun _ => True) (N := fun b c => toLex b.point ≤ toLex c.point)
    (fun b c hbc => hbc.le) (fun b c hbc => not_lt.1 hbc) (fun a b c _ _ _ => le_trans)
    (List.finRange k) (fun _ _ _ _ => trivial)
  · have := hnone ⟨0, hk⟩ (List.mem_finRange _)
    rw [hoffer] at this
    exact absurd this (by simp)
  · refine ⟨b, hb, mem_planarHullVertices_of_forall_toLex_le (h.sub _ _ (h.point_mem b))
      fun x hx => ?_⟩
    obtain ⟨g, hg⟩ := h.cover x hx
    exact (hmin g (List.mem_finRange g) _ (hoffer g)).trans ((h.hull g).first x hg)

/-- **The march.** Let `H` be the hulls of the groups of a partition of `P`, no three distinct
points of which are on a line. Let `R` be a nonempty list of points without repetition that begins
with the start vertex, such that from every position with point `R[j]` the wrapping step returns a
position with the cyclically next point of `R` and costs at most `B`. Then from a position with
point `R[j]`, having recorded `R[0], …, R[j]`, the march with `steps` steps left returns `R` if
`R.length ≤ j + steps` and `none` otherwise, and costs at most `steps * B`. -/
private theorem wrapGroupHulls_spec {S : TangentSearches} (h : IsGrouping P G H)
    {R : List (ℝ × ℝ)} (hnd : R.Nodup) {B : ℕ}
    (hstep : ∀ (cur : HullPosition H) (j : ℕ) (hj : j < R.length), cur.point = R[j] →
      (∃ d, (nextHullVertex S H cur).ret = some d ∧
        d.point = R[(j + 1) % R.length]'(Nat.mod_lt _ (by omega))) ∧
      (nextHullVertex S H cur).time ≤ B)
    {start : HullPosition H} (h₀ : 0 < R.length) (hstart : start.point = R[0]) :
    ∀ (steps j : ℕ) (hj : j < R.length) (cur : HullPosition H), cur.point = R[j] →
      (wrapGroupHulls S H start cur (R.take (j + 1)) steps).ret =
          (if R.length ≤ j + steps then some R else none) ∧
        (wrapGroupHulls S H start cur (R.take (j + 1)) steps).time ≤ steps * B := by
  intro steps
  induction steps with
  | zero =>
    intro j hj cur _
    rw [ite_eq_right (by omega)]
    exact ⟨rfl, by simp [wrapGroupHulls]⟩
  | succ steps ih =>
    intro j hj cur hcur
    obtain ⟨⟨d, hd, hdR⟩, ht⟩ := hstep cur j hj hcur
    rw [wrapGroupHulls, ret_bind, time_bind, hd, add_mul, one_mul]
    dsimp only
    by_cases hlast : j + 1 = R.length
    · have e : d = start := h.point_injective (by
        rw [hdR, hstart]
        simp only [hlast, Nat.mod_self])
      rw [ite_eq_left e, ite_eq_left (by omega), hlast, List.take_length]
      exact ⟨rfl, by simp only [time_pure]; omega⟩
    · have hj' : j + 1 < R.length := by omega
      simp only [Nat.mod_eq_of_lt hj'] at hdR
      have e : d ≠ start := fun e => by
        rw [e, hstart, hnd.getElem_inj_iff] at hdR
        omega
      obtain ⟨h₁, h₂⟩ := ih (j + 1) hj' d hdR
      rw [ite_eq_right e, hdR, ← List.take_succ_eq_append_getElem hj', h₁,
        show j + 1 + steps = j + (steps + 1) by omega]
      exact ⟨rfl, by omega⟩

end Grouping

/-! ## The hull cycle -/

private theorem mem_zip_rotate_iff {l : List (ℝ × ℝ)} {u v : ℝ × ℝ} :
    (u, v) ∈ l.zip (l.rotate 1) ↔ ∃ (i : ℕ) (hi : i < l.length), u = l[i] ∧
      v = l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, e⟩
    simp only [List.getElem_zip, List.getElem_rotate, Prod.mk.injEq] at e
    exact ⟨i, by simpa using hi, e.1.symm, e.2.symm⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    exact ⟨i, by simpa using hi, by simp only [List.getElem_zip, List.getElem_rotate]⟩

private theorem exists_of_mem_cyclicTriples {l : List (ℝ × ℝ)} {t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)}
    (ht : t ∈ cyclicTriples l) : ∃ (i : ℕ) (hi : i < l.length),
      t = (l[i], l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)),
        l[(i + 2) % l.length]'(Nat.mod_lt _ (by omega))) := by
  unfold cyclicTriples at ht
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 ht
  simp only [List.getElem_map, List.getElem_zip, List.getElem_rotate] at e
  exact ⟨i, by simpa using hi, e.symm⟩

/-- Let `pts` list without repetition at least three points, no three distinct ones on a line, and
let `a` be a hull vertex. Then the hull vertices can be listed without repetition, starting with
`a`, so that there are at least three of them and all points lie on or to the left of every edge,
the closing edge included. The list is a rotation of the output of Jarvis's march. -/
private theorem exists_hullCycle {pts : List (ℝ × ℝ)} (h₃ : 3 ≤ pts.toFinset.card)
    (hnd : pts.Nodup)
    (hgp : ∀ a ∈ pts.toFinset, ∀ b ∈ pts.toFinset, ∀ c ∈ pts.toFinset,
      a ≠ b → b ≠ c → a ≠ c → planarTurn a b c ≠ 0) {a : ℝ × ℝ}
    (ha : a ∈ planarHullVertices pts.toFinset) :
    ∃ (R : List (ℝ × ℝ)) (h₀ : 0 < R.length), R[0] = a ∧ 3 ≤ R.length ∧ R.Nodup ∧
      R.toFinset = planarHullVertices pts.toFinset ∧
      ∀ (j : ℕ) (hj : j < R.length), ∀ p ∈ pts.toFinset,
        0 ≤ planarTurn R[j] (R[(j + 1) % R.length]'(Nat.mod_lt _ (by omega))) p := by
  obtain ⟨-, -, hV, hnd', -, hturn, hleft, -, -⟩ := jarvisMarch_correct pts _ rfl h₃ hnd
    fun a ha b hb c hc hab hbc hac => by
      rw [direction_eq, neg_ne_zero]
      exact hgp a ha b hb c hc hab hbc hac
  generalize (jarvisMarch pts pts.toFinset.card).ret = out at hV hnd' hturn hleft
  have hlen : 3 ≤ out.length := by
    rw [← hV, List.mem_toFinset] at ha
    match out, ha, hturn with
    | [x], _, hturn =>
      have : 0 < planarTurn x x x := hturn (x, x, x) (by simp [cyclicTriples])
      rw [planarTurn_right] at this
      exact absurd this (lt_irrefl 0)
    | [x, y], _, hturn =>
      have : 0 < planarTurn x y x := hturn (x, y, x) (by simp [cyclicTriples, List.rotate])
      rw [planarTurn_left] at this
      exact absurd this (lt_irrefl 0)
    | _ :: _ :: _ :: _, _, _ => simp
  rw [← hV, List.mem_toFinset] at ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  refine ⟨out.rotate i, by rw [List.length_rotate]; omega, ?_, by rwa [List.length_rotate],
    List.nodup_rotate.2 hnd', ?_, fun j hj p hp => ?_⟩
  · simp only [List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hi]
  · rw [← hV]
    ext x
    simp
  · simp only [List.length_rotate] at hj
    have hji : (j + i) % out.length < out.length := Nat.mod_lt _ (by omega)
    have := hleft _ _ (mem_zip_rotate_iff.2 ⟨(j + i) % out.length, hji, rfl, rfl⟩) p hp
    simp only [List.getElem_rotate, List.length_rotate, Nat.mod_add_mod] at this ⊢
    simpa only [show j + 1 + i = j + i + 1 by omega] using this

/-- Let no three distinct points of `P` be on a line, and let `R` list at least three points of `P`
without repetition, with all of `P` on or to the left of every edge, the closing edge included. Then
every cyclically consecutive triple of `R` turns strictly left. -/
private theorem cyclicTriples_pos {P : Finset (ℝ × ℝ)} {R : List (ℝ × ℝ)}
    (hgp : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → b ≠ c → a ≠ c → planarTurn a b c ≠ 0)
    (h₃ : 3 ≤ R.length) (hnd : R.Nodup) (hRP : ∀ x ∈ R, x ∈ P)
    (hleft : ∀ (j : ℕ) (hj : j < R.length), ∀ p ∈ P,
      0 ≤ planarTurn R[j] (R[(j + 1) % R.length]'(Nat.mod_lt _ (by omega))) p) :
    ∀ t ∈ cyclicTriples R, 0 < planarTurn t.1 t.2.1 t.2.2 := by
  intro t ht
  obtain ⟨i, hi, rfl⟩ := exists_of_mem_cyclicTriples ht
  have e₁ : (i + 1) % R.length = if i + 1 < R.length then i + 1 else i + 1 - R.length := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have e₂ : (i + 2) % R.length = if i + 2 < R.length then i + 2 else i + 2 - R.length := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  refine lt_of_le_of_ne (hleft i hi _ (hRP _ (List.getElem_mem _))) (Ne.symm (hgp _
    (hRP _ (List.getElem_mem _)) _ (hRP _ (List.getElem_mem _)) _ (hRP _ (List.getElem_mem _))
    ?_ ?_ ?_))
  all_goals
    rw [Ne, hnd.getElem_inj_iff]
    split_ifs at e₁ e₂ <;> omega

/-! ## The groups of the input -/

/-- The values returned by a timed map over a list. -/
private theorem ret_mapM {α β : Type} (f : α → TimeM ℕ β) (l : List α) :
    (l.mapM f).ret = l.map fun a => (f a).ret := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, ret_bind, ret_pure, ih, List.map_cons]

/-- A timed map over `l` costs at most `l.length * B` if each entry of `l` costs at most `B`. -/
private theorem time_mapM_le {α β : Type} {f : α → TimeM ℕ β} {B : ℕ} {l : List α}
    (h : ∀ a ∈ l, (f a).time ≤ B) : (l.mapM f).time ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h₁ := h a List.mem_cons_self
    have h₂ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [List.mapM_cons, time_bind, time_pure, List.length_cons, add_mul, one_mul]
    omega

/-- Let `pts` list points without repetition, no three distinct ones on a line, and let `hulls` list
the hulls of its chunks of size `m`. Then these chunks partition the points into groups with these
hulls. -/
private theorem isGrouping_toChunks {pts : List (ℝ × ℝ)} (hnd : pts.Nodup)
    (hgp : ∀ a ∈ pts.toFinset, ∀ b ∈ pts.toFinset, ∀ c ∈ pts.toFinset,
      a ≠ b → b ≠ c → a ≠ c → planarTurn a b c ≠ 0) (m : ℕ) {hulls : List (Array (ℝ × ℝ))}
    (hhulls : hulls = (pts.toChunks m).map fun G => (groupHull G).ret) :
    IsGrouping pts.toFinset (fun g : Fin hulls.length =>
      (pts.toChunks m)[g.val]'(g.isLt.trans_eq (by rw [hhulls, List.length_map])))
      hulls.get := by
  subst hhulls
  have hlt : ∀ g : Fin ((pts.toChunks m).map fun G => (groupHull G).ret).length,
      g.val < (pts.toChunks m).length := fun g => g.isLt.trans_eq (List.length_map _)
  have hflat := pts.flatten_toChunks m
  have hnd' := hnd
  rw [← hflat, List.nodup_flatten] at hnd'
  have hsub : ∀ G ∈ pts.toChunks m, ∀ x ∈ G, x ∈ pts.toFinset := fun G hG x hx =>
    List.mem_toFinset.2 (List.mem_of_mem_toChunks hG hx)
  refine ⟨hgp, fun g x hx => hsub _ (List.getElem_mem _) x hx, fun x hx => ?_,
    fun g g' x hx hx' => ?_, fun g => ?_⟩
  · rw [List.mem_toFinset, ← hflat, List.mem_flatten] at hx
    obtain ⟨G, hG, hx⟩ := hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hG
    exact ⟨⟨i, by rwa [List.length_map]⟩, hx⟩
  · by_contra hne
    have hp := List.pairwise_iff_getElem.1 hnd'.2
    rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with h | h
    · exact hp g.val g'.val (hlt g) (hlt g') h hx hx'
    · exact hp g'.val g.val (hlt g') (hlt g) h hx' hx
  · have hg := hlt g
    have hG : (pts.toChunks m)[g.val] ∈ pts.toChunks m := List.getElem_mem hg
    have := isGroupHull_groupHull (List.ne_nil_of_mem_toChunks m pts _ hG) (hnd'.1 _ hG)
      fun a ha b hb c hc => hgp a (hsub _ hG a ha) b (hsub _ hG b hb) c (hsub _ hG c hc)
    simpa only [List.get_eq_getElem, List.getElem_map] using this

private theorem clog_le_two_mul_log {m : ℕ} (hm : 2 ≤ m) : Nat.clog 2 m ≤ 2 * Nat.log 2 m := by
  have h₁ : 1 ≤ Nat.log 2 m := Nat.log_pos (by omega) hm
  have h₂ : Nat.clog 2 m ≤ Nat.log 2 m + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by omega) m).le
  omega

/-- For a group of at most `m` points with `m ≥ 2`, `groupHull` costs at most
`6 * (m * Nat.log 2 m)`. -/
private theorem groupHull_time_le {G : List (ℝ × ℝ)} {m : ℕ} (hG : G.length ≤ m) (hm : 2 ≤ m) :
    (groupHull G).time ≤ 6 * (m * Nat.log 2 m) := by
  have h₁ : 1 ≤ Nat.log 2 m := Nat.log_pos (by omega) hm
  have h₂ := mergeSort_time (G.map toLex)
  have h₃ := convexHull_time_le ((mergeSort (G.map toLex)).ret.map ofLex)
  have h₄ : (groupHull G).time = (mergeSort (G.map toLex)).time +
    ((convexHull ((mergeSort (G.map toLex)).ret.map ofLex)).time + 0) := rfl
  rw [List.length_map, mergeSort_same_length, List.length_map] at h₃
  simp only [List.length_map] at h₂
  have h₅ : G.length * Nat.clog 2 G.length ≤ m * (2 * Nat.log 2 m) :=
    Nat.mul_le_mul hG ((Nat.clog_mono_right 2 hG).trans (clog_le_two_mul_log hm))
  have h₆ : G.length ≤ m * Nat.log 2 m := hG.trans (Nat.le_mul_of_pos_right m h₁)
  have h₇ : m * (2 * Nat.log 2 m) = 2 * (m * Nat.log 2 m) := by ring
  omega

/-- Let `S` satisfy `IsTangentSearch C S`, let `pts` list without repetition a set `P` of at least
three points, no three distinct ones on a line, and let `2 ≤ m ≤ P.card`. Then for some list `R` of
at least three points that lists the hull vertices of `P` without repetition, with all of `P` on or
to the left of every edge, the closing edge included, `conditionalHull S pts m` returns `R` if
`R.length ≤ m` and `none` otherwise. It costs at most
`(4 * C + 18) * (P.card * Nat.log 2 m)`. -/
private theorem conditionalHull_spec {C : ℕ} {S : TangentSearches} (hS : IsTangentSearch C S)
    {pts : List (ℝ × ℝ)} (h₃ : 3 ≤ pts.toFinset.card) (hnd : pts.Nodup)
    (hgp : ∀ a ∈ pts.toFinset, ∀ b ∈ pts.toFinset, ∀ c ∈ pts.toFinset,
      a ≠ b → b ≠ c → a ≠ c → planarTurn a b c ≠ 0) {m : ℕ} (hm : 2 ≤ m)
    (hmn : m ≤ pts.toFinset.card) :
    (∃ R : List (ℝ × ℝ), 3 ≤ R.length ∧ R.Nodup ∧
      R.toFinset = planarHullVertices pts.toFinset ∧
      (∀ (j : ℕ) (hj : j < R.length), ∀ p ∈ pts.toFinset,
        0 ≤ planarTurn R[j] (R[(j + 1) % R.length]'(Nat.mod_lt _ (by omega))) p) ∧
      (conditionalHull S pts m).ret = if R.length ≤ m then some R else none) ∧
    (conditionalHull S pts m).time ≤
      (4 * C + 18) * (pts.toFinset.card * Nat.log 2 m) := by
  have hlog : 1 ≤ Nat.log 2 m := Nat.log_pos (by omega) hm
  have hcard : pts.toFinset.card = pts.length := List.toFinset_card_of_nodup hnd
  have hlen : ∀ G ∈ pts.toChunks m, G.length ≤ m := fun G hG =>
    List.length_le_of_mem_toChunks m pts (by omega) G hG
  have hk : (pts.toChunks m).length * m ≤ 2 * pts.length := by
    rw [List.length_toChunks m pts (by omega)]
    have := Nat.div_mul_le_self (pts.length + m - 1) m
    omega
  have hne : pts ≠ [] := by
    rintro rfl
    simp at h₃
  have hk₀ : 0 < (pts.toChunks m).length := by
    rw [List.length_pos_iff]
    intro e
    have := pts.flatten_toChunks m
    rw [e, List.flatten_nil] at this
    exact hne this.symm
  have hunf : conditionalHull S pts m = ((pts.toChunks m).mapM groupHull >>= fun hulls =>
      firstHullVertex hulls.get >>= fun
        | none => pure none
        | some start => wrapGroupHulls S hulls.get start start [start.point] m) := rfl
  have hT₁ := time_mapM_le (f := groupHull) fun G hG => groupHull_time_le (hlen G hG) hm
  have hhulls := ret_mapM groupHull (pts.toChunks m)
  rw [hunf, ret_bind, time_bind]
  generalize ((pts.toChunks m).mapM groupHull).ret = hulls at hhulls ⊢
  have hgr := isGrouping_toChunks hnd hgp m hhulls
  have hkl : hulls.length = (pts.toChunks m).length := by rw [hhulls, List.length_map]
  have hsize : ∀ g : Fin hulls.length, (hulls.get g).size ≤ m := fun g =>
    (hgr.hull g).size_le.trans (hlen _ (List.getElem_mem _))
  obtain ⟨start, hstart, hsV⟩ := firstHullVertex_spec hgr (hkl ▸ hk₀)
  have hT₂ : (firstHullVertex hulls.get).time ≤ hulls.length * (0 + 1) := by
    have := scanBest_time_le (offer := fun g : Fin hulls.length =>
        (pure (if h : 0 < (hulls.get g).size then some ⟨g, ⟨0, h⟩⟩ else none) :
          TimeM ℕ (Option (HullPosition hulls.get))))
      (better := fun c b => toLex c.point < toLex b.point) (B := 0)
      (List.finRange hulls.length) fun _ _ => by simp
    rwa [List.length_finRange] at this
  obtain ⟨R, hR₀, hRs, hR₃, hRnd, hRV, hRl⟩ := exists_hullCycle h₃ hnd hgp hsV
  have hRmem : ∀ x ∈ R, x ∈ planarHullVertices pts.toFinset := fun x hx => by
    rw [← hRV]
    exact List.mem_toFinset.2 hx
  have hstep : ∀ (cur : HullPosition hulls.get) (j : ℕ) (hj : j < R.length), cur.point = R[j] →
      (∃ d, (nextHullVertex S hulls.get cur).ret = some d ∧
        d.point = R[(j + 1) % R.length]'(Nat.mod_lt _ (by omega))) ∧
      (nextHullVertex S hulls.get cur).time ≤
        hulls.length * (C * (1 + Nat.log 2 m) + 1 + 1) := by
    intro cur j hj hcur
    have hcV : cur.point ∈ planarHullVertices pts.toFinset := by
      rw [hcur]
      exact hRmem _ (List.getElem_mem _)
    constructor
    · have hj' : (j + 1) % R.length < R.length := Nat.mod_lt _ (by omega)
      have hvP := (mem_planarHullVertices.1 (hRmem _ (List.getElem_mem hj'))).1
      have hvc : R[(j + 1) % R.length] ≠ cur.point := by
        rw [hcur, Ne, hRnd.getElem_inj_iff]
        intro e
        by_cases hlast : j + 1 < R.length
        · rw [Nat.mod_eq_of_lt hlast] at e
          omega
        · rw [show j + 1 = R.length by omega, Nat.mod_self] at e
          omega
      obtain ⟨d, hd, hdP, hdc, hdl⟩ := nextHullVertex_spec hS hgr hcV ⟨_, hvP, hvc⟩
      refine ⟨d, hd, ?_⟩
      by_contra hne
      have h₁ := hdl _ hvP
      have h₂ := hRl j hj _ hdP
      rw [← hcur, planarTurn_comm] at h₂
      exact hgp _ (mem_planarHullVertices.1 hcV).1 _ hdP _ hvP hdc.symm hne hvc.symm
        (le_antisymm (by linarith) h₁)
    · have := scanBest_time_le (offer := groupCandidate S hulls.get cur)
        (better := fun c b => direction cur.point c.point b.point < 0)
        (B := C * (1 + Nat.log 2 m) + 1) (List.finRange hulls.length) fun g _ => by
          refine (groupCandidate_spec hS hgr hcV g).2.trans ?_
          rw [Nat.log2_eq_log_two]
          have := Nat.mul_le_mul_left C (Nat.add_le_add_left
            (Nat.log_mono_right (b := 2) (hsize g)) 1)
          omega
      rwa [List.length_finRange] at this
  obtain ⟨hret, hT₃⟩ := wrapGroupHulls_spec hgr hRnd hstep hR₀ hRs.symm m 0 hR₀ start hRs.symm
  have hR₁ : R.take (0 + 1) = [start.point] := by
    rw [List.take_succ_eq_append_getElem hR₀, hRs]
    rfl
  rw [hR₁] at hret hT₃
  rw [ret_bind, time_bind, hstart]
  refine ⟨⟨R, hR₃, hRnd, hRV, hRl, by simpa only [Nat.zero_add] using hret⟩, ?_⟩
  dsimp only
  replace hT₂ := hT₂.trans_eq (congrArg (· * (0 + 1)) hkl)
  replace hT₃ := hT₃.trans_eq
    (congrArg (fun k => m * (k * (C * (1 + Nat.log 2 m) + 1 + 1))) hkl)
  rw [hcard]
  generalize (firstHullVertex hulls.get).time = t₂ at hT₂ ⊢
  generalize (wrapGroupHulls S hulls.get start start [start.point] m).time = t₃ at hT₃ ⊢
  generalize ((pts.toChunks m).mapM groupHull).time = t₁ at hT₁ ⊢
  generalize (pts.toChunks m).length = k at hk hT₁ hT₂ hT₃
  generalize Nat.log 2 m = L at hlog hT₁ hT₃ ⊢
  have e₁ : k * (6 * (m * L)) = 6 * (k * m) * L := by ring
  have e₂ : m * (k * (C * (1 + L) + 1 + 1)) = (k * m) * (C * (1 + L) + 2) := by ring
  have i₁ : 6 * (k * m) * L ≤ 6 * (2 * pts.length) * L := by gcongr
  have i₂ : k * m * (C * (1 + L) + 2) ≤ 2 * pts.length * (C * (L + L) + 2 * L) := by
    gcongr
    omega
  have i₃ : k * (0 + 1) ≤ 2 * pts.length * L := by
    calc k * (0 + 1) ≤ k * m := Nat.mul_le_mul_left k (by omega)
      _ ≤ 2 * pts.length := hk
      _ ≤ 2 * pts.length * L := Nat.le_mul_of_pos_right _ hlog
  have e₃ : (4 * C + 18) * (pts.length * L) = 6 * (2 * pts.length) * L +
    (2 * pts.length * L + 2 * pts.length * (C * (L + L) + 2 * L)) := by ring
  rw [e₃]
  rw [e₁] at hT₁
  rw [e₂] at hT₃
  exact Nat.add_le_add (hT₁.trans i₁) (Nat.add_le_add (hT₂.trans i₃) (hT₃.trans i₂))

/-! ## Squaring the guess -/

/-- For `h ≥ 3`, the number `K = ⌈log₂ log₂ h⌉` satisfies `K ≥ 1`, `h ≤ 2 ^ 2 ^ K` and
`2 ^ K ≤ 2 * log₂ h`. -/
private theorem ceil_logb_logb {h : ℕ} (hh : 3 ≤ h) :
    1 ≤ ⌈Real.logb 2 (Real.logb 2 h)⌉₊ ∧ h ≤ 2 ^ 2 ^ ⌈Real.logb 2 (Real.logb 2 h)⌉₊ ∧
      (2 : ℝ) ^ ⌈Real.logb 2 (Real.logb 2 h)⌉₊ ≤ 2 * Real.logb 2 h := by
  have hh' : (2 : ℝ) < h := by exact_mod_cast hh
  have h₁ : 1 < Real.logb 2 h := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith), Real.rpow_one]
    exact hh'
  have h₂ : 0 < Real.logb 2 (Real.logb 2 h) := Real.logb_pos (by norm_num) h₁
  have h₃ : (2 : ℝ) ^ Real.logb 2 (Real.logb 2 h) = Real.logb 2 h :=
    Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  have h₄ : (2 : ℝ) ^ Real.logb 2 h = h :=
    Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  refine ⟨Nat.one_le_ceil_iff.2 h₂, ?_, ?_⟩
  · have h₅ : Real.logb 2 h ≤ ((2 ^ ⌈Real.logb 2 (Real.logb 2 h)⌉₊ : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      calc Real.logb 2 h = (2 : ℝ) ^ Real.logb 2 (Real.logb 2 h) := h₃.symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    have h₆ : (h : ℝ) ≤ ((2 ^ 2 ^ ⌈Real.logb 2 (Real.logb 2 h)⌉₊ : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      calc (h : ℝ) = (2 : ℝ) ^ Real.logb 2 h := h₄.symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) h₅
    exact_mod_cast h₆
  · rw [← Real.rpow_natCast]
    calc (2 : ℝ) ^ ((⌈Real.logb 2 (Real.logb 2 h)⌉₊ : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ (Real.logb 2 (Real.logb 2 h) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.ceil_lt_add_one h₂.le).le
      _ = 2 * Real.logb 2 h := by
          rw [Real.rpow_add (by norm_num), h₃, Real.rpow_one, mul_comm]

/-- **Chan's conditional hull step.** There are a constant $C$ and a family $S$ of pairs of binary
searches, the same for all inputs, such that `leftTangent` and `conditionalHull` run with the
searches $S$ have the following properties. A unit of cost is an orientation test or a lexicographic
comparison of two points.

*Tangents.* Let $v$ be an array of at least three points that lists the vertices of a convex polygon
in cyclic order, and let $p$ be a point outside the polygon such that no two distinct vertices are
on a line with $p$. Then `leftTangent` returns a vertex $a$ of $v$ with the whole polygon on or to
the left of the ray from $p$ through $a$, at a cost of at most
$C (1 + \lfloor \log_2 |v| \rfloor)$.

For the other properties, let `pts` list without repetition a set $P$ of $n \ge 3$ points of
$\mathbb{R}^2$, no three distinct ones on a line. Let $V$ be the set of vertices of
$\operatorname{conv}(P)$, the points of $P$ outside the convex hull of the other points, and let $h$
be their number.

*One guess.* Let $m$ be an integer with $3 \le m \le n$.

* The groups `pts.toChunks m` make up `pts` when put one after the other, there are
  $\lceil n / m \rceil$ of them, and each has at most $m$ points. For each group, `groupHull` lists
  exactly the vertices of the convex hull of the group, at a cost of at most
  $C m \lfloor \log_2 m \rfloor$. A point of $V$ that is not in the group lies outside the convex
  hull of the group.
* `conditionalHull` with the guess $m$ costs at most $C n \lfloor \log_2 m \rfloor$.
* If $h \le m$, it returns the $h$ points of $V$, once each, in counterclockwise order: every
  cyclically consecutive triple turns strictly left, and all of $P$ lies on or to the left of every
  directed edge, the closing edge included.
* If $h > m$, it returns `none`, for failure.

*Squaring the guess.* For $i \ge 1$ let $m_i = \min(2^{2^i}, n)$, and let
$K = \lceil \log_2 \log_2 h \rceil$. Every $m_i$ is at least $3$, and `conditionalHull` with the
guess $m_i$ costs at most $C n 2^i$. The first guess that succeeds is $m_i$ for some $i$ with
$1 \le i \le K$, and the guesses $m_j$ with $1 \le j < i$ fail. The runs with the guesses
$m_1, \dots, m_K$ cost at most $C n \log_2 h$ together.

The groups, the candidate that each group offers to the current vertex, and the choice of the
candidate with the least turn are those of `conditionalHull`, `groupCandidate` and `nextHullVertex`.

Source: [T. M. Chan, *Optimal output-sensitive convex hull algorithms in two and three dimensions*
(§2, Algorithm Hull2D)][chan1996optimal] (not read; unverified).

Source: [D. M. Mount, *CMSC 754: Computational Geometry* (Lecture 3, "The Conditional
Algorithm")][mount2020cmsc754] (not read; unverified). -/
theorem conditionalHull_correct :
    ∃ (C : ℕ) (S : TangentSearches),
      (∀ (v : Array (ℝ × ℝ)) (hv : 3 ≤ v.size) (p : ℝ × ℝ), CyclicConvex v → p ∉ carrier v →
        (∀ i j : Fin v.size, v[i] ≠ v[j] → direction p v[i] v[j] ≠ 0) →
        (∀ x ∈ carrier v, 0 ≤ planarTurn p v[(leftTangent S v hv p).ret] x) ∧
          (leftTangent S v hv p).time ≤ C * (1 + Nat.log 2 v.size)) ∧
      ∀ (pts : List (ℝ × ℝ)) (n : ℕ), pts.toFinset.card = n → 3 ≤ n → pts.Nodup →
        (∀ a ∈ pts.toFinset, ∀ b ∈ pts.toFinset, ∀ c ∈ pts.toFinset,
          a ≠ b → b ≠ c → a ≠ c → direction a b c ≠ 0) →
        let P := pts.toFinset
        let V := planarHullVertices P
        let h := V.card
        let guess := fun i : ℕ => min (2 ^ 2 ^ i) n
        let K := ⌈Real.logb 2 (Real.logb 2 h)⌉₊
        (∀ m : ℕ, 3 ≤ m → m ≤ n →
          (pts.toChunks m).flatten = pts ∧ (pts.toChunks m).length = n ⌈/⌉ m ∧
          (∀ G ∈ pts.toChunks m, G.length ≤ m ∧
            (groupHull G).ret.toList.toFinset = planarHullVertices G.toFinset ∧
            (groupHull G).time ≤ C * (m * Nat.log 2 m) ∧
            ∀ p ∈ V, p ∉ G → p ∉ _root_.convexHull ℝ (↑G.toFinset : Set (ℝ × ℝ))) ∧
          (conditionalHull S pts m).time ≤ C * (n * Nat.log 2 m) ∧
          (h ≤ m → ∃ out, (conditionalHull S pts m).ret = some out ∧
            out.toFinset = V ∧ out.Nodup ∧ out.length = h ∧
            (∀ t ∈ cyclicTriples out, 0 < planarTurn t.1 t.2.1 t.2.2) ∧
            ∀ u v, (u, v) ∈ out.zip (out.rotate 1) → ∀ p ∈ P, 0 ≤ planarTurn u v p) ∧
          (m < h → (conditionalHull S pts m).ret = none)) ∧
        (∀ i, 1 ≤ i → 3 ≤ guess i ∧ (conditionalHull S pts (guess i)).time ≤ C * (n * 2 ^ i)) ∧
        (∃ i, 1 ≤ i ∧ i ≤ K ∧ (conditionalHull S pts (guess i)).ret.isSome ∧
          ∀ j, 1 ≤ j → j < i → (conditionalHull S pts (guess j)).ret = none) ∧
        ((∑ i ∈ Finset.Icc 1 K, (conditionalHull S pts (guess i)).time : ℕ) : ℝ) ≤
          C * (n * Real.logb 2 h) := by
  obtain ⟨C₀, S, hS⟩ := exists_isTangentSearch
  refine ⟨4 * (4 * C₀ + 18), S, fun v hv p hc hp hgp => ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := leftTangent_spec hS hv hc hp hgp
    refine ⟨h₁, h₂.trans ?_⟩
    rw [Nat.log2_eq_log_two]
    nlinarith [Nat.zero_le (Nat.log 2 v.size), Nat.zero_le (C₀ * Nat.log 2 v.size)]
  intro pts n hcard hn hnd hdir P V h guess K
  subst hcard
  have hgp : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → b ≠ c → a ≠ c → planarTurn a b c ≠ 0 :=
    fun a ha b hb c hc hab hbc hac h₀ => hdir a ha b hb c hc hab hbc hac (by
      rw [direction_eq, h₀, neg_zero])
  have hspec : ∀ m, 3 ≤ m → m ≤ P.card →
      (conditionalHull S pts m).time ≤ (4 * C₀ + 18) * (P.card * Nat.log 2 m) ∧ 3 ≤ h ∧
      (h ≤ m → ∃ out, (conditionalHull S pts m).ret = some out ∧
        out.toFinset = V ∧ out.Nodup ∧ out.length = h ∧
        (∀ t ∈ cyclicTriples out, 0 < planarTurn t.1 t.2.1 t.2.2) ∧
        ∀ u v, (u, v) ∈ out.zip (out.rotate 1) → ∀ p ∈ P, 0 ≤ planarTurn u v p) ∧
      (m < h → (conditionalHull S pts m).ret = none) := by
    intro m hm hmn
    obtain ⟨⟨R, hR₃, hRnd, hRV, hRl, hret⟩, ht⟩ :=
      conditionalHull_spec hS hn hnd hgp (by omega) hmn
    have hRh : R.length = h := by rw [← List.toFinset_card_of_nodup hRnd, hRV]
    refine ⟨ht, hRh ▸ hR₃, fun hhm => ⟨R, ?_, hRV, hRnd, hRh, ?_, ?_⟩, fun hmh => ?_⟩
    · rw [hret, ite_eq_left (hRh.trans_le hhm)]
    · refine cyclicTriples_pos hgp hR₃ hRnd (fun x hx => ?_) hRl
      exact (mem_planarHullVertices.1 (hRV ▸ List.mem_toFinset.2 hx)).1
    · intro u v huv p hp
      obtain ⟨i, hi, rfl, rfl⟩ := mem_zip_rotate_iff.1 huv
      exact hRl i hi p hp
    · rw [hret, ite_eq_right (by omega)]
  have hh : 3 ≤ h := (hspec P.card hn le_rfl).2.1
  have hguess : ∀ i, 1 ≤ i → 3 ≤ guess i := fun i hi => by
    refine le_min ?_ hn
    calc 3 ≤ 2 ^ 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hi)
  have htime : ∀ i, 1 ≤ i →
      (conditionalHull S pts (guess i)).time ≤ (4 * C₀ + 18) * (P.card * 2 ^ i) := fun i hi => by
    refine (hspec _ (hguess i hi) (min_le_right _ _)).1.trans ?_
    have : Nat.log 2 (guess i) ≤ 2 ^ i := by
      refine (Nat.log_mono_right (min_le_left _ _)).trans ?_
      rw [Nat.log_pow (by norm_num)]
    gcongr
  obtain ⟨hK₁, hK₂, hK₃⟩ := ceil_logb_logb hh
  refine ⟨fun m hm hmn => ?_, fun i hi => ⟨hguess i hi, (htime i hi).trans ?_⟩, ?_, ?_⟩
  · obtain ⟨ht, -, hsucc, hfail⟩ := hspec m hm hmn
    have hflat := pts.flatten_toChunks m
    have hnd' := hnd
    rw [← hflat, List.nodup_flatten] at hnd'
    refine ⟨hflat, ?_, fun G hG => ?_, ht.trans ?_, hsucc, hfail⟩
    · rw [List.length_toChunks m pts (by omega), Nat.ceilDiv_eq_add_pred_div,
        List.toFinset_card_of_nodup hnd]
    · have hGm := List.length_le_of_mem_toChunks m pts (by omega) G hG
      have hGP : ∀ x ∈ G, x ∈ P := fun x hx => List.mem_toFinset.2 (List.mem_of_mem_toChunks hG hx)
      refine ⟨hGm, (isGroupHull_groupHull (List.ne_nil_of_mem_toChunks m pts G hG) (hnd'.1 G hG)
        fun a ha b hb c hc => hgp a (hGP a ha) b (hGP b hb) c (hGP c hc)).toFinset_eq,
        (groupHull_time_le hGm (by omega)).trans ?_, fun p hp hpG hpc => ?_⟩
      · gcongr
        omega
      · refine (mem_planarHullVertices.1 hp).2 (convexHull_mono (fun x hx => ?_) hpc)
        have hxG := List.mem_toFinset.1 (Finset.mem_coe.1 hx)
        exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e => hpG (e ▸ hxG), hGP x hxG⟩)
    · gcongr
      omega
  · gcongr
    omega
  · have hex : ∃ i, 1 ≤ i ∧ h ≤ guess i :=
      ⟨K, hK₁, le_min hK₂ (Finset.card_le_card fun x hx => (mem_planarHullVertices.1 hx).1)⟩
    classical
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, Nat.find_min' hex ⟨hK₁, le_min hK₂
      (Finset.card_le_card fun x hx => (mem_planarHullVertices.1 hx).1)⟩, ?_, fun j hj hji => ?_⟩
    · obtain ⟨hi, hle⟩ := Nat.find_spec hex
      obtain ⟨out, hout, -⟩ := (hspec _ (hguess _ hi) (min_le_right _ _)).2.2.1 hle
      rw [hout, Option.isSome_some]
    refine (hspec _ (hguess j hj) (min_le_right _ _)).2.2.2 (not_le.1 fun hle => ?_)
    exact Nat.find_min hex hji ⟨hj, hle⟩
  · have h₁ : ∑ i ∈ Finset.Icc 1 K, (conditionalHull S pts (guess i)).time ≤
        (4 * C₀ + 18) * (P.card * 2 ^ (K + 1)) := by
      calc _ ≤ ∑ i ∈ Finset.Icc 1 K, (4 * C₀ + 18) * (P.card * 2 ^ i) :=
            Finset.sum_le_sum fun i hi => htime i (Finset.mem_Icc.1 hi).1
        _ = (4 * C₀ + 18) * (P.card * ∑ i ∈ Finset.Icc 1 K, 2 ^ i) := by
            rw [Finset.mul_sum, Finset.mul_sum]
        _ ≤ _ := by
            gcongr
            exact (Nat.geomSum_lt le_rfl fun i hi => by
              have := (Finset.mem_Icc.1 hi).2
              omega).le
    have h₂ : (2 : ℝ) ^ (K + 1) ≤ 4 * Real.logb 2 h := by
      rw [pow_succ]
      linarith
    calc ((∑ i ∈ Finset.Icc 1 K, (conditionalHull S pts (guess i)).time : ℕ) : ℝ)
        ≤ (((4 * C₀ + 18) * (P.card * 2 ^ (K + 1)) : ℕ) : ℝ) := by exact_mod_cast h₁
      _ = (4 * C₀ + 18) * (P.card * 2 ^ (K + 1)) := by push_cast; ring
      _ ≤ (4 * C₀ + 18) * (P.card * (4 * Real.logb 2 h)) := by gcongr
      _ = ((4 * (4 * C₀ + 18) : ℕ) : ℝ) * (P.card * Real.logb 2 h) := by push_cast; ring

end Cslib.Algorithms.Lean.Geometry
