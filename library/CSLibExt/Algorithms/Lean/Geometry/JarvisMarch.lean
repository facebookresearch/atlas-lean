/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersection
public import CSLibExt.Algorithms.Lean.Geometry.PlanarConvexHullShared
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.LinearCombination

/-!
# Jarvis's march

Jarvis's march (gift wrapping), run with fuel `n` on a list of `n ≥ 3` distinct planar points with
no three collinear, returns exactly the vertices of the convex hull, once each and in
counterclockwise order. It costs at most `n` orientation tests per wrapping step and at most
`n * h` in total, where `h` is the number of hull vertices.

A wrapping step from `curr` keeps the candidate that is most clockwise as seen from `curr`. When
all candidates lie strictly left of the edge that entered `curr`, or, at the start, above the
lowest point or to its right on its horizontal line, orientation around `curr` orders them
transitively. The step then returns the head `b` of a hull edge `curr → b`: every input point lies
on or to the left of it. A point has at most one incoming hull edge, so the march visits distinct
points until it returns to the start, and its output is a closed chain of hull edges.

A point with an incoming and an outgoing hull edge is a hull vertex: the sum of the two
orientations is affine, vanishes at the point and is positive at every other input point.
Conversely, a hull vertex missing from the chain is separated from the other input points by a
linear functional. The maximum of the functional over the chain is attained at a corner whose two
edges confine every input point to a cone on which the functional does not increase.

## References

* T. M. Chan, *Optimal output-sensitive convex hull algorithms in two and three dimensions*,
  Discrete & Computational Geometry 16 (1996), 361–368, Section 2,
  <https://doi.org/10.1007/BF02712873>.
* R. Seidel, *Convex hull computations*, Chapter 26 of *Handbook of Discrete and Computational
  Geometry*, 3rd ed. (2017), Section 26.4, <https://doi.org/10.1201/9781315119601>.
* D. M. Mount, [*CMSC 754: Computational Geometry*][mount2020], University of Maryland,
  Spring 2020, Lecture 3, pp. 15–16, "Gift-Wrapping and Jarvis's March".

[mount2020]: https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

open Cslib.Algorithms.Lean TimeM

/-- **Start of Jarvis's march.** On an empty list, return `(0, 0)`. Otherwise scan for the
point of least y-coordinate, breaking ties by least x-coordinate; this is $p_1$, the lowest
point, which is a vertex of the convex hull. The scan uses comparisons only. -/
noncomputable def jarvisStart : List (ℝ × ℝ) → ℝ × ℝ
  | [] => (0, 0)
  | p :: ps => ps.foldl (fun b q =>
      if q.2 < b.2 ∨ (q.2 = b.2 ∧ q.1 < b.1) then q else b) p

/-- **One wrapping step of Jarvis's march.** Given the previous point `prev` (`none` when there
is no previous point) and the current point `curr`, discard `curr` and, when present, `prev`
from the input. If no candidates remain, return `curr`. Otherwise start with the first
candidate and replace the current best `b` by each challenger `r` for which
`direction curr r b < 0`, charging one orientation test per challenger. The cost model charges
one unit per orientation test. -/
noncomputable def jarvisNext (prev : Option (ℝ × ℝ)) (curr : ℝ × ℝ)
    (pts : List (ℝ × ℝ)) : TimeM ℕ (ℝ × ℝ) := do
  let cands := pts.filter fun q => match prev with
    | none => decide (q ≠ curr)
    | some p => decide (q ≠ curr ∧ p ≠ q)
  match cands with
  | [] => pure curr
  | best :: rest =>
    rest.foldlM (fun b r => do
      ✓
      pure (if direction curr r b < 0 then r else b)) best

/-- **The gift-wrapping loop.** Starting from $p_1$ with no previous point, each iteration
appends the next vertex selected by `jarvisNext`; the loop stops, returning the accumulated
vertices, as soon as the march returns to $p_1$. At most `fuel` wrapping steps run. -/
noncomputable def jarvisLoop (pts : List (ℝ × ℝ)) (p₁ : ℝ × ℝ) :
    Option (ℝ × ℝ) → ℝ × ℝ → List (ℝ × ℝ) → ℕ → TimeM ℕ (List (ℝ × ℝ))
  | _, _, acc, 0 => pure acc
  | prev, curr, acc, fuel + 1 => do
      let next ← jarvisNext prev curr pts
      if next = p₁ then pure acc
      else jarvisLoop pts p₁ curr next (acc ++ [next]) fuel

/-- **Jarvis's march (gift wrapping).** Set `p₁ := jarvisStart pts`. Run `jarvisLoop` with no
previous point, current point `p₁`, and accumulator `[p₁]`, stopping on return to `p₁` or when
fuel runs out. -/
noncomputable def jarvisMarch (pts : List (ℝ × ℝ)) (fuel : ℕ) :
    TimeM ℕ (List (ℝ × ℝ)) :=
  let p₁ := jarvisStart pts
  jarvisLoop pts p₁ none p₁ [p₁] fuel

/-- **Consecutive triples of a cyclic vertex list.** The triples of cyclically consecutive
entries of `l`, used to say that a closed polygonal chain turns strictly left everywhere. -/
def cyclicTriples (l : List (ℝ × ℝ)) : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
  ((l.zip (l.rotate 1)).zip (l.rotate 2)).map fun ((a, b), c) => (a, b, c)

private theorem planarTurn_apply (a b c : ℝ × ℝ) :
    planarTurn a b c = (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) := by
  rw [planarTurn, Matrix.det_fin_two_of]

private theorem direction_eq_neg_planarTurn (a b c : ℝ × ℝ) :
    direction a b c = -planarTurn a b c := by
  simp only [direction, cross, Prod.fst_sub, Prod.snd_sub, planarTurn_apply]
  ring

private theorem planarTurn_swap (a b c : ℝ × ℝ) : planarTurn a c b = -planarTurn a b c := by
  simp only [planarTurn_apply]
  ring

private theorem planarTurn_swap_left (a b c : ℝ × ℝ) : planarTurn b a c = -planarTurn a b c := by
  simp only [planarTurn_apply]
  ring

private theorem planarTurn_cycle (a b c : ℝ × ℝ) : planarTurn b c a = planarTurn a b c := by
  simp only [planarTurn_apply]
  ring

private theorem planarTurn_self_right (a b : ℝ × ℝ) : planarTurn a b b = 0 := by
  simp only [planarTurn_apply]
  ring

private theorem planarTurn_self_left (a b : ℝ × ℝ) : planarTurn a b a = 0 := by
  simp only [planarTurn_apply]
  ring

private theorem ret_foldlM {α β : Type*} (f : β → α → TimeM ℕ β) (l : List α) (b : β) :
    (l.foldlM f b).ret = l.foldl (fun b a => (f b a).ret) b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp only [List.foldlM_cons, ret_bind, List.foldl_cons, ih]

private theorem time_foldlM {α β : Type*} (f : β → α → TimeM ℕ β)
    (hf : ∀ b a, (f b a).time = 1) (l : List α) (b : β) :
    (l.foldlM f b).time = l.length := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldlM_cons, time_bind, ih, hf, List.length_cons]
    omega

/-- The candidates of a wrapping step, the value it returns and its cost. -/
private theorem jarvisNext_cases (prev : Option (ℝ × ℝ)) (curr : ℝ × ℝ)
    (pts : List (ℝ × ℝ)) :
    ∃ C : List (ℝ × ℝ), (∀ q, q ∈ C ↔ q ∈ pts ∧ q ≠ curr ∧ prev ≠ some q) ∧
      C.length ≤ pts.length ∧
      ((C = [] ∧ (jarvisNext prev curr pts).ret = curr ∧ (jarvisNext prev curr pts).time = 0) ∨
        ∃ best rest, C = best :: rest ∧
          (jarvisNext prev curr pts).ret =
            rest.foldl (fun b r => if direction curr r b < 0 then r else b) best ∧
          (jarvisNext prev curr pts).time = rest.length) := by
  unfold jarvisNext
  dsimp only
  split
  next h =>
    refine ⟨_, ?_, List.length_filter_le _ _, Or.inl ⟨h, rfl, rfl⟩⟩
    intro q
    cases prev <;> simp [List.mem_filter]
  next best rest h =>
    refine ⟨_, ?_, List.length_filter_le _ _, Or.inr ⟨best, rest, h, ?_, ?_⟩⟩
    · intro q
      cases prev <;> simp [List.mem_filter]
    · rw [ret_foldlM]
      rfl
    · exact time_foldlM _ (fun _ _ => rfl) _ _

/-- No three distinct points of `P` are collinear. -/
private def NoThreeCollinear (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → b ≠ c → a ≠ c → planarTurn a b c ≠ 0

/-- `a → b` joins distinct points of `P`, and every point of `P` lies on or to its left. -/
private def IsHullEdge (P : Finset (ℝ × ℝ)) (a b : ℝ × ℝ) : Prop :=
  a ∈ P ∧ b ∈ P ∧ a ≠ b ∧ ∀ p ∈ P, 0 ≤ planarTurn a b p

private theorem IsHullEdge.pos {P : Finset (ℝ × ℝ)} (hgp : NoThreeCollinear P) {a b p : ℝ × ℝ}
    (h : IsHullEdge P a b) (hp : p ∈ P) (hpa : p ≠ a) (hpb : p ≠ b) : 0 < planarTurn a b p :=
  lt_of_le_of_ne (h.2.2.2 p hp)
    (hgp a h.1 b h.2.1 p hp h.2.2.1 (Ne.symm hpb) (Ne.symm hpa)).symm

private theorem exists_mem_ne_ne {P : Finset (ℝ × ℝ)} (h3 : 3 ≤ P.card) (a b : ℝ × ℝ) :
    ∃ p ∈ P, p ≠ a ∧ p ≠ b := by
  by_contra hcon
  push Not at hcon
  have hsub : P ⊆ {a, b} := by
    intro p hp
    by_cases hpa : p = a
    · simp [hpa]
    · simp [hcon p hp hpa]
  have h1 := Finset.card_le_card hsub
  have h2 : ({a, b} : Finset (ℝ × ℝ)).card ≤ 2 := Finset.card_le_two
  omega

/-- A point of `P` has at most one incoming edge. -/
private theorem IsHullEdge.pred_unique {P : Finset (ℝ × ℝ)} (hgp : NoThreeCollinear P)
    {a b c : ℝ × ℝ} (ha : IsHullEdge P a c) (hb : IsHullEdge P b c) : a = b := by
  by_contra hab
  have h1 := ha.pos hgp hb.1 (Ne.symm hab) hb.2.2.1
  have h2 := hb.pos hgp ha.1 hab ha.2.2.1
  rw [planarTurn_cycle, planarTurn_swap a c b] at h2
  linarith

/-- With a third point available, an edge cannot be traversed in both directions. -/
private theorem IsHullEdge.not_symm {P : Finset (ℝ × ℝ)} (hgp : NoThreeCollinear P)
    (h3 : 3 ≤ P.card) {a b : ℝ × ℝ} (hab : IsHullEdge P a b) (hba : IsHullEdge P b a) :
    False := by
  obtain ⟨p, hp, hpa, hpb⟩ := exists_mem_ne_ne h3 a b
  have h1 := hab.pos hgp hp hpa hpb
  have h2 := hba.pos hgp hp hpb hpa
  rw [planarTurn_swap_left] at h2
  linarith

private theorem planarTurn_nonneg_trans {c : ℝ × ℝ} {S : ℝ × ℝ → Prop}
    (hgp : ∀ q r, S q → S r → q ≠ r → planarTurn c q r ≠ 0)
    (htrans : ∀ q r s, S q → S r → S s → 0 < planarTurn c q r → 0 < planarTurn c r s →
      0 < planarTurn c q s) :
    ∀ q r s, S q → S r → S s → 0 ≤ planarTurn c q r → 0 ≤ planarTurn c r s →
      0 ≤ planarTurn c q s := by
  intro q r s hq hr hs h1 h2
  rcases eq_or_ne q r with rfl | hqr
  · exact h2
  rcases eq_or_ne r s with rfl | hrs
  · exact h1
  rcases eq_or_ne q s with rfl | hqs
  · exact (planarTurn_self_right c q).ge
  exact (htrans q r s hq hr hs (lt_of_le_of_ne h1 (hgp q r hq hr hqr).symm)
    (lt_of_le_of_ne h2 (hgp r s hr hs hrs).symm)).le

/-- For a decidable relation `R`, folding the step `fun b r => if R r b then r else b` over `l`
from `b` returns an element of `b :: l` that is `N`-related to every element of `b :: l`, provided
`R r b` implies `N r b`, `¬ R r b` implies `N b r`, `N` is transitive on points satisfying `S`,
and `b` and every element of `l` satisfy `S`. -/
private theorem foldl_select_spec {α : Type*} {R N : α → α → Prop} [DecidableRel R]
    {S : α → Prop} (hR : ∀ b r, R r b → N r b) (hnR : ∀ b r, ¬ R r b → N b r)
    (htrans : ∀ q r s, S q → S r → S s → N q r → N r s → N q s) :
    ∀ (l : List α) (b : α), (∀ r ∈ l, S r) → S b →
      l.foldl (fun b r => if R r b then r else b) b ∈ b :: l ∧
      ∀ q ∈ b :: l, N (l.foldl (fun b r => if R r b then r else b) b) q := by
  intro l
  induction l with
  | nil =>
    intro b _ _
    by_cases h : R b b <;> simp [h, hR b b, hnR b b]
  | cons r l ih =>
    intro b hl hb
    have hS : ∀ x ∈ b :: r :: l, S x := List.forall_mem_cons.mpr ⟨hb, hl⟩
    simp only [List.forall_mem_cons] at hl
    simp only [List.foldl_cons, List.forall_mem_cons] at ih ⊢
    by_cases h : R r b
    · rw [ite_eq_left h]
      obtain ⟨h1, h2, h3⟩ := ih r hl.2 hl.1
      have h1' := List.mem_cons_of_mem b h1
      exact ⟨h1', htrans _ r b (hS _ h1') hl.1 hb h2 (hR b r h), h2, h3⟩
    · rw [ite_eq_right h]
      obtain ⟨h1, h2, h3⟩ := ih b hl.2 hb
      have h1' := List.cons_subset_cons b (List.subset_cons_self r l) h1
      exact ⟨h1', h2, htrans _ b r (hS _ h1') hb hl.1 h2 (hnR b r h), h3⟩

/-- The selection fold of a wrapping step returns a candidate `b` such that every scanned
candidate lies on or to the left of the ray from `c` through `b`, provided orientation around `c`
is transitive on the candidates. -/
private theorem selectFold_spec {c : ℝ × ℝ} {S : ℝ × ℝ → Prop}
    (hwt : ∀ q r s, S q → S r → S s → 0 ≤ planarTurn c q r → 0 ≤ planarTurn c r s →
      0 ≤ planarTurn c q s) :
    ∀ (l : List (ℝ × ℝ)) (b : ℝ × ℝ), (∀ r ∈ l, S r) → S b →
      S (l.foldl (fun b r => if direction c r b < 0 then r else b) b) ∧
      0 ≤ planarTurn c (l.foldl (fun b r => if direction c r b < 0 then r else b) b) b ∧
      ∀ r ∈ l,
        0 ≤ planarTurn c (l.foldl (fun b r => if direction c r b < 0 then r else b) b) r := by
  intro l b hl hb
  obtain ⟨hmem, hle⟩ := foldl_select_spec (R := fun r b => direction c r b < 0)
    (N := fun b r => 0 ≤ planarTurn c b r)
    (fun b r h => by rw [direction_eq_neg_planarTurn] at h; linarith)
    (fun b r h => by rw [direction_eq_neg_planarTurn] at h; rw [planarTurn_swap]; linarith)
    hwt l b hl hb
  exact ⟨List.forall_mem_cons.mpr ⟨hb, hl⟩ _ hmem, hle b List.mem_cons_self,
    fun r hr => hle r (List.mem_cons_of_mem _ hr)⟩

/-- Let `ℓ x = α * (x.1 - c.1) + β * (x.2 - c.2)` for every `x`, with `ℓ q ≥ 0`, `ℓ r > 0` and
`ℓ s > 0`. Then positive turns from `q` to `r` and from `r` to `s` around `c` imply a positive turn
from `q` to `s` around `c`. -/
private theorem planarTurn_pos_trans_of_functional {c q r s : ℝ × ℝ} {ℓ : ℝ × ℝ → ℝ} (α β : ℝ)
    (hℓ : ∀ x, ℓ x = α * (x.1 - c.1) + β * (x.2 - c.2)) (hq : 0 ≤ ℓ q) (hr : 0 < ℓ r)
    (hs : 0 < ℓ s) (h1 : 0 < planarTurn c q r) (h2 : 0 < planarTurn c r s) :
    0 < planarTurn c q s := by
  have key : planarTurn c q s * ℓ r = planarTurn c r s * ℓ q + planarTurn c q r * ℓ s := by
    simp only [planarTurn_apply, hℓ]
    ring
  have hpos : 0 < planarTurn c q s * ℓ r := by
    rw [key]
    exact add_pos_of_nonneg_of_pos (mul_nonneg h2.le hq) (mul_pos h1 hs)
  exact (pos_iff_pos_of_mul_pos hpos).mpr hr

/-- Orientation around `c` is transitive on points strictly left of the edge `p → c`. -/
private theorem planarTurn_pos_trans_of_edge {p c q r s : ℝ × ℝ} (hq : 0 < planarTurn p c q)
    (hr : 0 < planarTurn p c r) (hs : 0 < planarTurn p c s) (h1 : 0 < planarTurn c q r)
    (h2 : 0 < planarTurn c r s) : 0 < planarTurn c q s :=
  planarTurn_pos_trans_of_functional (ℓ := planarTurn p c) (-(c.2 - p.2)) (c.1 - p.1)
    (fun x => by simp only [planarTurn_apply]; ring) hq.le hr hs h1 h2

/-- Orientation around `c` is transitive on points above `c` or to its right on its
horizontal line. -/
private theorem planarTurn_pos_trans_of_lowest {c q r s : ℝ × ℝ}
    (hq : c.2 < q.2 ∨ c.2 = q.2 ∧ c.1 < q.1) (hr : c.2 < r.2 ∨ c.2 = r.2 ∧ c.1 < r.1)
    (hs : c.2 < s.2 ∨ c.2 = s.2 ∧ c.1 < s.1)
    (h1 : 0 < planarTurn c q r) (h2 : 0 < planarTurn c r s) : 0 < planarTurn c q s := by
  have hq2 : 0 ≤ q.2 - c.2 := by
    rcases hq with h | ⟨h, _⟩ <;> linarith
  rcases hr with hr | ⟨hr, hr1⟩
  · rcases hs with hs | ⟨hs, hs1⟩
    · exact planarTurn_pos_trans_of_functional (ℓ := fun x => x.2 - c.2) 0 1 (fun x => by ring)
        hq2 (sub_pos.mpr hr) (sub_pos.mpr hs) h1 h2
    · rw [planarTurn_apply, ← hs] at h2
      nlinarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hs1)]
  · rw [planarTurn_apply, ← hr] at h1
    nlinarith [mul_nonneg hq2 (sub_pos.mpr hr1).le]

private theorem startFold_spec (l : List (ℝ × ℝ)) (b : ℝ × ℝ) :
    (l.foldl (fun b q => if q.2 < b.2 ∨ (q.2 = b.2 ∧ q.1 < b.1) then q else b) b = b ∨
      l.foldl (fun b q => if q.2 < b.2 ∨ (q.2 = b.2 ∧ q.1 < b.1) then q else b) b ∈ l) ∧
    ∀ q ∈ b :: l,
      toLex ((l.foldl (fun b q => if q.2 < b.2 ∨ (q.2 = b.2 ∧ q.1 < b.1) then q else b) b).2,
        (l.foldl (fun b q => if q.2 < b.2 ∨ (q.2 = b.2 ∧ q.1 < b.1) then q else b) b).1) ≤
      toLex (q.2, q.1) := by
  obtain ⟨hmem, hle⟩ := foldl_select_spec (S := fun _ => True)
    (R := fun q b => q.2 < b.2 ∨ (q.2 = b.2 ∧ q.1 < b.1))
    (N := fun b q => toLex (b.2, b.1) ≤ toLex (q.2, q.1))
    (fun b q h => (Prod.Lex.toLex_lt_toLex.mpr h).le)
    (fun b q h => not_lt.mp (fun h' => h (Prod.Lex.toLex_lt_toLex.mp h')))
    (fun _ _ _ _ _ _ => le_trans) l b (fun _ _ => trivial) trivial
  exact ⟨List.mem_cons.mp hmem, hle⟩

/-- The start point is an input point, and every other input point lies above it, or on its
horizontal line to its right. -/
private theorem jarvisStart_spec {pts : List (ℝ × ℝ)} (hne : pts ≠ []) :
    jarvisStart pts ∈ pts ∧ ∀ q ∈ pts, q ≠ jarvisStart pts →
      (jarvisStart pts).2 < q.2 ∨ (jarvisStart pts).2 = q.2 ∧ (jarvisStart pts).1 < q.1 := by
  obtain ⟨p, ps, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨h1, h2⟩ := startFold_spec ps p
  change ps.foldl _ p ∈ p :: ps ∧ ∀ q ∈ p :: ps, q ≠ ps.foldl _ p → _
  refine ⟨?_, ?_⟩
  · rcases h1 with h1 | h1
    · rw [h1]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ h1
  · intro q hq hne'
    have hlt := lt_of_le_of_ne (h2 q hq) (fun e => hne' (by
      have e' := toLex_inj.mp e
      exact Prod.ext (congrArg Prod.snd e').symm (congrArg Prod.fst e').symm))
    rw [Prod.Lex.toLex_lt_toLex] at hlt
    exact hlt

private theorem jarvisNext_time_le (prev : Option (ℝ × ℝ)) (curr : ℝ × ℝ)
    (pts : List (ℝ × ℝ)) : (jarvisNext prev curr pts).time ≤ pts.length := by
  obtain ⟨C, -, hlen, hcases⟩ := jarvisNext_cases prev curr pts
  rcases hcases with ⟨-, -, ht⟩ | ⟨best, rest, rfl, -, ht⟩
  · omega
  · simp only [List.length_cons] at hlen
    omega

/-- From the start point, or from the head of an edge entered from `p`, a wrapping step returns
the head of the next edge. -/
private theorem jarvisNext_isHullEdge {pts : List (ℝ × ℝ)} (hgp : NoThreeCollinear pts.toFinset)
    (h3 : 3 ≤ pts.toFinset.card) {prev : Option (ℝ × ℝ)} {curr : ℝ × ℝ}
    (hprev : (prev = none ∧ curr = jarvisStart pts) ∨
      ∃ p, prev = some p ∧ IsHullEdge pts.toFinset p curr) :
    IsHullEdge pts.toFinset curr (jarvisNext prev curr pts).ret := by
  have hne : pts ≠ [] := by
    rintro rfl
    simp at h3
  obtain ⟨hstart, hlow⟩ := jarvisStart_spec hne
  have hcurr : curr ∈ pts.toFinset := by
    rcases hprev with ⟨_, rfl⟩ | ⟨p, _, hp⟩
    · exact List.mem_toFinset.mpr hstart
    · exact hp.2.1
  obtain ⟨C, hC, -, hcases⟩ := jarvisNext_cases prev curr pts
  have hCne : C ≠ [] := by
    obtain ⟨q, hq, hqc, hqp⟩ : ∃ q ∈ pts.toFinset, q ≠ curr ∧ prev ≠ some q := by
      rcases hprev with ⟨rfl, _⟩ | ⟨p, rfl, _⟩
      · obtain ⟨q, hq, hqc, -⟩ := exists_mem_ne_ne h3 curr curr
        exact ⟨q, hq, hqc, by simp⟩
      · obtain ⟨q, hq, hqc, hqp⟩ := exists_mem_ne_ne h3 curr p
        exact ⟨q, hq, hqc, fun h => hqp (Option.some_inj.mp h).symm⟩
    intro hC0
    have hmem := (hC q).mpr ⟨List.mem_toFinset.mp hq, hqc, hqp⟩
    rw [hC0] at hmem
    simp at hmem
  rcases hcases with ⟨hC0, -, -⟩ | ⟨best, rest, hCeq, hret, -⟩
  · exact absurd hC0 hCne
  let S : ℝ × ℝ → Prop := fun q => q ∈ pts.toFinset ∧ q ≠ curr ∧ prev ≠ some q
  have hSC : ∀ q, q ∈ C ↔ S q := fun q => by
    rw [hC q]
    simp only [S, List.mem_toFinset]
  have hgpS : ∀ q r, S q → S r → q ≠ r → planarTurn curr q r ≠ 0 :=
    fun q r hq hr hqr => hgp curr hcurr q hq.1 r hr.1 (Ne.symm hq.2.1) hqr (Ne.symm hr.2.1)
  have htrans : ∀ q r s, S q → S r → S s → 0 < planarTurn curr q r →
      0 < planarTurn curr r s → 0 < planarTurn curr q s := by
    rcases hprev with ⟨-, rfl⟩ | ⟨p, rfl, hp⟩
    · intro q r s hq hr hs h1 h2
      exact planarTurn_pos_trans_of_lowest (hlow q (List.mem_toFinset.mp hq.1) hq.2.1)
        (hlow r (List.mem_toFinset.mp hr.1) hr.2.1) (hlow s (List.mem_toFinset.mp hs.1) hs.2.1)
        h1 h2
    · have hpos : ∀ x, S x → 0 < planarTurn p curr x := fun x hx =>
        hp.pos hgp hx.1 (fun h => hx.2.2 (by rw [h])) hx.2.1
      intro q r s hq hr hs h1 h2
      exact planarTurn_pos_trans_of_edge (hpos q hq) (hpos r hr) (hpos s hs) h1 h2
  obtain ⟨hbS, hbbest, hbrest⟩ := selectFold_spec (planarTurn_nonneg_trans hgpS htrans) rest best
    (fun r hr => (hSC r).mp (by rw [hCeq]; exact List.mem_cons_of_mem _ hr))
    ((hSC best).mp (by rw [hCeq]; exact List.mem_cons_self))
  rw [hret]
  refine ⟨hcurr, hbS.1, Ne.symm hbS.2.1, ?_⟩
  intro x hx
  by_cases hxc : x = curr
  · rw [hxc]
    exact (planarTurn_self_left _ _).ge
  by_cases hxp : prev = some x
  · rcases hprev with ⟨rfl, -⟩ | ⟨p, rfl, hp⟩
    · simp at hxp
    · rw [Option.some_inj] at hxp
      subst hxp
      rw [planarTurn_cycle]
      exact hp.2.2.2 _ hbS.1
  · have hxC := (hSC x).mpr ⟨hx, hxc, hxp⟩
    rw [hCeq] at hxC
    rcases List.mem_cons.mp hxC with rfl | hxr
    · exact hbbest
    · exact hbrest x hxr

/-- The wrapping loop, run from a chain of edges that starts at `p₁` and has no repeated point,
returns such a chain that also closes up with an edge back to `p₁`. When `P` has `n` points and
each wrapping step costs at most `n`, the loop costs at most `n` per point it appends, plus `n`
for the step that returns to `p₁`. -/
private theorem jarvisLoop_spec (pts : List (ℝ × ℝ)) (P : Finset (ℝ × ℝ)) (n : ℕ) (hP : P.card = n)
    (p₁ : ℝ × ℝ)
    (hstep : ∀ prev curr, (prev = none ∧ curr = p₁) ∨ (∃ p, prev = some p ∧ IsHullEdge P p curr) →
      IsHullEdge P curr (jarvisNext prev curr pts).ret)
    (hpred : ∀ a b c, IsHullEdge P a c → IsHullEdge P b c → a = b)
    (htime : ∀ prev curr, (jarvisNext prev curr pts).time ≤ n) :
    ∀ (fuel : ℕ) (prev : Option (ℝ × ℝ)) (curr : ℝ × ℝ) (acc : List (ℝ × ℝ)),
      acc.Nodup → (∀ x ∈ acc, x ∈ P) → acc.head? = some p₁ → acc.getLast? = some curr →
      acc.IsChain (IsHullEdge P) →
      (∀ y ∈ acc, y ≠ p₁ → ∃ x ∈ acc, x ≠ curr ∧ IsHullEdge P x y) →
      ((prev = none ∧ curr = p₁) ∨ ∃ p, prev = some p ∧ IsHullEdge P p curr) →
      n + 1 ≤ fuel + acc.length →
      (jarvisLoop pts p₁ prev curr acc fuel).ret.Nodup ∧
      (∀ x ∈ (jarvisLoop pts p₁ prev curr acc fuel).ret, x ∈ P) ∧
      (jarvisLoop pts p₁ prev curr acc fuel).ret.head? = some p₁ ∧
      (jarvisLoop pts p₁ prev curr acc fuel).ret.IsChain (IsHullEdge P) ∧
      (∃ l, (jarvisLoop pts p₁ prev curr acc fuel).ret.getLast? = some l ∧ IsHullEdge P l p₁) ∧
      (jarvisLoop pts p₁ prev curr acc fuel).time + n * acc.length ≤
        n * (jarvisLoop pts p₁ prev curr acc fuel).ret.length + n := by
  intro fuel
  induction fuel with
  | zero =>
    intro prev curr acc hnd hsub _ _ _ _ _ hfuel
    exfalso
    have hle : acc.length ≤ n := by
      rw [← hP, ← List.toFinset_card_of_nodup hnd]
      exact Finset.card_le_card (fun x hx => hsub x (List.mem_toFinset.mp hx))
    omega
  | succ f ih =>
    intro prev curr acc hnd hsub hhead hlast hchain hpacc hprev hfuel
    have hedge := hstep prev curr hprev
    have ht := htime prev curr
    have hunfold : jarvisLoop pts p₁ prev curr acc (f + 1) =
        (jarvisNext prev curr pts >>= fun next =>
          if next = p₁ then pure acc
          else jarvisLoop pts p₁ (some curr) next (acc ++ [next]) f) := rfl
    rw [hunfold, ret_bind, time_bind]
    by_cases hp : (jarvisNext prev curr pts).ret = p₁
    · rw [ite_eq_left hp, ret_pure, time_pure]
      refine ⟨hnd, hsub, hhead, hchain, ⟨curr, hlast, hp ▸ hedge⟩, ?_⟩
      omega
    · rw [ite_eq_right hp]
      set next := (jarvisNext prev curr pts).ret
      have hnotin : next ∉ acc := by
        intro hmem
        obtain ⟨x, hx, hxc, hxe⟩ := hpacc next hmem hp
        exact hxc (hpred x curr next hxe hedge)
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (some curr) next (acc ++ [next])
        (List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun a ha b hb => by
          rw [List.mem_singleton] at hb
          rintro rfl
          exact hnotin (hb ▸ ha)⟩)
        (fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · exact hsub x hx
          · rw [List.mem_singleton.mp hx]
            exact hedge.2.1)
        (by rw [List.head?_append, hhead]; rfl)
        List.getLast?_concat
        (List.isChain_append.mpr ⟨hchain, List.isChain_singleton _, fun x hx y hy => by
          rw [hlast, Option.mem_some_iff] at hx
          simp only [List.head?_cons, Option.mem_some_iff] at hy
          rw [← hx, ← hy]
          exact hedge⟩)
        (fun y hy hy₁ => by
          rcases List.mem_append.mp hy with hy | hy
          · obtain ⟨x, hx, -, hxe⟩ := hpacc y hy hy₁
            exact ⟨x, List.mem_append_left _ hx, fun h => hnotin (h ▸ hx), hxe⟩
          · rw [List.mem_singleton.mp hy]
            exact ⟨curr, List.mem_append_left _ (List.mem_of_getLast? hlast), hedge.2.2.1, hedge⟩)
        (Or.inr ⟨curr, rfl, hedge⟩)
        (by rw [List.length_append, List.length_singleton]; omega)
      refine ⟨h1, h2, h3, h4, h5, ?_⟩
      rw [List.length_append, List.length_singleton, Nat.mul_succ] at h6
      omega

/-- Each cyclically consecutive pair of `L` is an edge of `P`. -/
private def CyclicEdges (P : Finset (ℝ × ℝ)) (L : List (ℝ × ℝ)) : Prop :=
  ∀ i (hi : i < L.length), IsHullEdge P L[i] (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)))

private theorem cyclicEdges_of_isChain {P : Finset (ℝ × ℝ)} {L : List (ℝ × ℝ)} {p₁ l : ℝ × ℝ}
    (hhead : L.head? = some p₁) (hchain : L.IsChain (IsHullEdge P))
    (hlast : L.getLast? = some l) (hclose : IsHullEdge P l p₁) : CyclicEdges P L := by
  intro i hi
  rcases Nat.lt_or_ge (i + 1) L.length with h | h
  · simp only [Nat.mod_eq_of_lt h]
    exact List.isChain_iff_getElem.mp hchain i h
  · have hi' : i + 1 = L.length := by omega
    simp only [hi', Nat.mod_self]
    have hl : L[i] = l := by
      have e : L[i]? = some l := by
        rw [show i = L.length - 1 by omega, ← List.getLast?_eq_getElem?]
        exact hlast
      rw [List.getElem?_eq_getElem hi] at e
      exact Option.some_inj.mp e
    have h0 : L[0] = p₁ := by
      have e : L[0]? = some p₁ := by
        rw [← List.head?_eq_getElem?]
        exact hhead
      rw [List.getElem?_eq_getElem (by omega)] at e
      exact Option.some_inj.mp e
    rw [hl, h0]
    exact hclose

private theorem CyclicEdges.rotate {P : Finset (ℝ × ℝ)} {L : List (ℝ × ℝ)} (h : CyclicEdges P L) :
    CyclicEdges P (L.rotate 1) := by
  intro i hi
  simp only [List.getElem_rotate, List.length_rotate]
  exact h _ _

private theorem CyclicEdges.edge {P : Finset (ℝ × ℝ)} {L : List (ℝ × ℝ)} (h : CyclicEdges P L)
    {u v : ℝ × ℝ} (huv : (u, v) ∈ L.zip (L.rotate 1)) : IsHullEdge P u v := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem huv
  simp only [List.getElem_zip, List.getElem_rotate, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact h i (by simpa using hi)

private theorem mem_zip_rotate (L : List (ℝ × ℝ)) (i : ℕ) (hi : i < L.length) :
    (L[i], (L.rotate 1)[i]'(by simpa using hi)) ∈ L.zip (L.rotate 1) := by
  have e : (L.zip (L.rotate 1))[i]'(by simpa using hi) =
      (L[i], (L.rotate 1)[i]'(by simpa using hi)) := List.getElem_zip
  rw [← e]
  exact List.getElem_mem _

/-- Each point of a closed chain of edges has an incoming and an outgoing edge in the chain. -/
private theorem CyclicEdges.neighbors {P : Finset (ℝ × ℝ)} (hgp : NoThreeCollinear P)
    (h3 : 3 ≤ P.card) {L : List (ℝ × ℝ)} (h : CyclicEdges P L) {b : ℝ × ℝ} (hb : b ∈ L) :
    ∃ a ∈ L, ∃ c ∈ L, IsHullEdge P a b ∧ IsHullEdge P b c ∧ a ≠ c := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem (List.mem_rotate.mpr hb : L[i] ∈ L.rotate 1)
  have hjL : j < L.length := by simpa using hj
  have hab : IsHullEdge P L[j] L[i] := e ▸ h.edge (mem_zip_rotate L j hjL)
  have hbc := h.edge (mem_zip_rotate L i hi)
  refine ⟨L[j], List.getElem_mem _, _, List.mem_rotate.mp (List.getElem_mem _), hab, hbc, ?_⟩
  intro hac
  rw [hac] at hab
  exact hab.not_symm hgp h3 hbc

private theorem CyclicEdges.triple {P : Finset (ℝ × ℝ)} {L : List (ℝ × ℝ)} (h : CyclicEdges P L)
    {a b c : ℝ × ℝ} (ht : (a, b, c) ∈ cyclicTriples L) : IsHullEdge P a b ∧ IsHullEdge P b c := by
  unfold cyclicTriples at ht
  rw [show L.rotate 2 = (L.rotate 1).rotate 1 by rw [List.rotate_rotate]] at ht
  obtain ⟨⟨⟨a', b'⟩, c'⟩, hx, e⟩ := List.mem_map.mp ht
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hx
  simp only [List.getElem_zip, Prod.mk.injEq] at e
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
  simp only [List.length_zip, List.length_rotate] at hi
  exact ⟨h.edge (mem_zip_rotate L i (by omega)),
    h.rotate.edge (mem_zip_rotate (L.rotate 1) i (by rw [List.length_rotate]; omega))⟩

private theorem planarTurn_affineCombo (a b x y : ℝ × ℝ) {s t : ℝ} (h : s + t = 1) :
    planarTurn a b (s • x + t • y) = s * planarTurn a b x + t * planarTurn a b y := by
  simp only [planarTurn_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  linear_combination ((b.1 - a.1) * a.2 - (b.2 - a.2) * a.1) * h

/-- The head of an edge that is also the tail of an edge with a different head is a hull
vertex: the two supporting half-planes leave it outside the hull of the other points. -/
private theorem mem_planarHullVertices_of_isHullEdge {P : Finset (ℝ × ℝ)} (hgp : NoThreeCollinear P)
    {w u v : ℝ × ℝ} (h₁ : IsHullEdge P w u) (h₂ : IsHullEdge P u v) (hwv : w ≠ v) :
    u ∈ planarHullVertices P := by
  classical
  have hconv : Convex ℝ {x : ℝ × ℝ | 0 < planarTurn w u x + planarTurn u v x} := by
    intro x hx y hy s t hs ht hst
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [planarTurn_affineCombo _ _ _ _ hst, planarTurn_affineCombo _ _ _ _ hst]
    rcases hs.eq_or_lt with rfl | hs'
    · rw [zero_add] at hst
      subst hst
      linarith
    · nlinarith [mul_pos hs' hx, mul_nonneg ht hy.le]
  have hsub : (↑(P.erase u) : Set (ℝ × ℝ)) ⊆
      {x | 0 < planarTurn w u x + planarTurn u v x} := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_erase] at hp
    obtain ⟨hpu, hpP⟩ := hp
    simp only [Set.mem_ofPred_eq]
    by_cases hpw : p = w
    · subst hpw
      have := h₂.pos hgp hpP h₁.2.2.1 hwv
      rw [planarTurn_self_left]
      linarith
    · have := h₁.pos hgp hpP hpw hpu
      linarith [h₂.2.2.2 p hpP]
  unfold planarHullVertices
  rw [Finset.mem_filter]
  refine ⟨h₁.2.1, fun hu => ?_⟩
  have := convexHull_min hsub hconv hu
  simp only [Set.mem_ofPred_eq, planarTurn_self_right, planarTurn_self_left] at this
  linarith

/-- Coordinates of `x - b` in the basis of the two edge directions at a strict left corner. -/
private theorem corner_coordinates {a b c : ℝ × ℝ} (h : 0 < planarTurn a b c) (x : ℝ × ℝ) :
    x - b = (planarTurn b c x / planarTurn a b c) • (a - b) +
      (planarTurn a b x / planarTurn a b c) • (c - b) := by
  apply Prod.ext <;>
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] <;>
    field_simp [h.ne'] <;>
    simp only [planarTurn_apply] <;>
    ring

/-- A hull vertex lies on every nonempty closed chain of edges: otherwise a separating
functional is maximized over the chain at a corner whose two edges bound the vertex. -/
private theorem mem_of_mem_planarHullVertices {P : Finset (ℝ × ℝ)} (hgp : NoThreeCollinear P)
    {L : List (ℝ × ℝ)} (hne : L ≠ []) (hL : ∀ x ∈ L, x ∈ P)
    (hnb : ∀ b ∈ L, ∃ a ∈ L, ∃ c ∈ L, IsHullEdge P a b ∧ IsHullEdge P b c ∧ a ≠ c)
    {x : ℝ × ℝ} (hx : x ∈ planarHullVertices P) : x ∈ L := by
  classical
  unfold planarHullVertices at hx
  rw [Finset.mem_filter] at hx
  obtain ⟨hxP, hxhull⟩ := hx
  by_contra hxL
  obtain ⟨f, u, hlt, hux⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((P.erase x).finite_toSet.isClosed_convexHull ℝ) hxhull
  obtain ⟨b, hb, hbmax⟩ := Finset.exists_max_image L.toFinset f
    ((List.toFinset_nonempty_iff L).mpr hne)
  have hbL := List.mem_toFinset.mp hb
  obtain ⟨a, ha, c, hc, hab, hbc, hac⟩ := hnb b hbL
  have hturn : 0 < planarTurn a b c := hab.pos hgp hbc.2.1 (Ne.symm hac) (Ne.symm hbc.2.2.1)
  have hfx : f x - f b = (planarTurn b c x / planarTurn a b c) * (f a - f b) +
      (planarTurn a b x / planarTurn a b c) * (f c - f b) := by
    simpa only [map_sub, map_add, map_smul, smul_eq_mul] using
      congrArg f (corner_coordinates hturn x)
  have hle : f x - f b ≤ 0 := by
    rw [hfx]
    exact add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hbc.2.2.2 x hxP) hturn.le)
        (sub_nonpos.mpr (hbmax a (List.mem_toFinset.mpr ha))))
      (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hab.2.2.2 x hxP) hturn.le)
        (sub_nonpos.mpr (hbmax c (List.mem_toFinset.mpr hc))))
  have hbu : f b < u := hlt b (subset_convexHull ℝ _
    (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun e => hxL (e ▸ hbL), hL b hbL⟩)))
  linarith

/--
**Jarvis's march (gift wrapping) is correct and runs in $O(nh)$ time.** Let `pts` list without
repetition a set of `n ≥ 3` planar points with no three collinear, and let `h` be the number of
hull vertices. With fuel `n`, Jarvis's march starts at the least point in `(y,x)` order, a hull
vertex. Its output lists exactly the `h` hull vertices once each: every cyclic triple turns
strictly left, and every input point lies on or to the left of each directed cyclic edge.
Counting orientation tests, each call to `jarvisNext` costs at most `n`, and the march costs at
most `n*h` (derived here: the sources give $O(n)$ per step and $O(nh)$ in total).

Here $p_1$ is `jarvisStart pts` (ties broken by least $x$), the output is
`(jarvisMarch pts n).ret`, vertices are `planarHullVertices P`, counterclockwise order means
the output starts at $p_1$ and every cyclically consecutive pair is a hull edge with every
point of $P$ on or to its left (`0 ≤ planarTurn`), with every cyclically consecutive triple
turning strictly left (`0 < planarTurn`), and time counts orientation tests
(`direction` evaluations), one unit each.

Sources: T. M. Chan, "Optimal output-sensitive convex hull algorithms in two and three
dimensions", Discrete & Computational Geometry 16 (1996), 361–368,
https://doi.org/10.1007/BF02712873, Section 2; R. Seidel, "Convex hull computations",
Handbook of Discrete and Computational Geometry, 3rd ed. (2017), Section 26.4,
https://doi.org/10.1201/9781315119601; D. M. Mount, CMSC 754: Computational Geometry,
Spring 2020, Lecture 3,
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf. -/
theorem jarvisMarch_correct (pts : List (ℝ × ℝ)) (n : ℕ)
    (hcard : pts.toFinset.card = n) (hn : 3 ≤ n) (hnd : pts.Nodup)
    (hgen : ∀ a ∈ pts.toFinset, ∀ b ∈ pts.toFinset, ∀ c ∈ pts.toFinset,
      a ≠ b → b ≠ c → a ≠ c → direction a b c ≠ 0) :
    let P := pts.toFinset
    let V := planarHullVertices P
    let h := V.card
    let out := (jarvisMarch pts n).ret
    jarvisStart pts ∈ V ∧
    out.head? = some (jarvisStart pts) ∧
    out.toFinset = V ∧
    out.Nodup ∧
    out.length = h ∧
    (∀ t ∈ cyclicTriples out, 0 < planarTurn t.1 t.2.1 t.2.2) ∧
    (∀ u v, (u, v) ∈ out.zip (out.rotate 1) → ∀ p ∈ P, 0 ≤ planarTurn u v p) ∧
    (∀ prev curr, (jarvisNext prev curr pts).time ≤ n) ∧
    (jarvisMarch pts n).time ≤ n * h := by
  intro P V h out
  have hgp : NoThreeCollinear P := fun a ha b hb c hc hab hbc hac => by
    have hd := hgen a ha b hb c hc hab hbc hac
    rwa [direction_eq_neg_planarTurn, neg_ne_zero] at hd
  have h3 : 3 ≤ P.card := hcard ▸ hn
  have hlen : pts.length = n := by
    rw [← hcard, List.toFinset_card_of_nodup hnd]
  have htime : ∀ prev curr, (jarvisNext prev curr pts).time ≤ n := fun prev curr =>
    hlen ▸ jarvisNext_time_le prev curr pts
  have hne : pts ≠ [] := by
    rintro rfl
    simp [P] at h3
  have hp₁ : jarvisStart pts ∈ P := List.mem_toFinset.mpr (jarvisStart_spec hne).1
  obtain ⟨hnd', hsub, hhead, hchain, ⟨l, hlast, hclose⟩, htime'⟩ :=
    jarvisLoop_spec pts P n hcard (jarvisStart pts)
      (fun prev curr hprev => jarvisNext_isHullEdge hgp h3 hprev)
      (fun a b c ha hb => ha.pred_unique hgp hb) htime n none (jarvisStart pts)
      [jarvisStart pts] (List.nodup_singleton _)
      (fun x hx => by
        rw [List.mem_singleton.mp hx]
        exact hp₁)
      rfl rfl (List.isChain_singleton _)
      (fun y hy hy₁ => absurd (List.mem_singleton.mp hy) hy₁) (Or.inl ⟨rfl, rfl⟩) (by simp)
  change out.Nodup at hnd'
  change ∀ x ∈ out, x ∈ P at hsub
  change out.head? = some (jarvisStart pts) at hhead
  change out.IsChain (IsHullEdge P) at hchain
  change out.getLast? = some l at hlast
  change (jarvisMarch pts n).time + n * 1 ≤ n * out.length + n at htime'
  have hcyc : CyclicEdges P out := cyclicEdges_of_isChain hhead hchain hlast hclose
  have hout : out ≠ [] := by
    rintro hnil
    rw [hnil] at hhead
    simp at hhead
  have hV : ∀ b ∈ out, b ∈ V := fun b hb => by
    obtain ⟨a, -, c, -, hab, hbc, hac⟩ := hcyc.neighbors hgp h3 hb
    exact mem_planarHullVertices_of_isHullEdge hgp hab hbc hac
  have hset : out.toFinset = V := by
    ext x
    rw [List.mem_toFinset]
    exact ⟨hV x, mem_of_mem_planarHullVertices hgp hout hsub (fun b hb => hcyc.neighbors hgp h3 hb)⟩
  have hlenV : out.length = h := by
    rw [← List.toFinset_card_of_nodup hnd', hset]
  refine ⟨hV _ (List.mem_of_mem_head? hhead), hhead, hset, hnd', hlenV, ?_, ?_, htime, ?_⟩
  · rintro ⟨a, b, c⟩ ht
    obtain ⟨hab, hbc⟩ := hcyc.triple ht
    change 0 < planarTurn a b c
    refine hab.pos hgp hbc.2.1 (fun hca => ?_) (Ne.symm hbc.2.2.1)
    rw [hca] at hbc
    exact hab.not_symm hgp h3 hbc
  · intro u v huv
    exact (hcyc.edge huv).2.2.2
  · rw [← hlenV]
    omega

end Cslib.Algorithms.Lean.Geometry
