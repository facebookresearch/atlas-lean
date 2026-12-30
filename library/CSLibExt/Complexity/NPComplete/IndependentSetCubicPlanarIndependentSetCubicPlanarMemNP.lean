/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IndependentSetCubicPlanarDefs
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# INDEPENDENT SET on cubic planar graphs belongs to NP

INDEPENDENT SET restricted to cubic planar graphs asks whether a cubic planar graph has an
independent set of at least `K` vertices, where `0 < K ≤ |V|`. This module proves that it belongs
to NP.

## Main results

* `MetaMathlibExt.Complexity.NPComplete.IndependentSetCubicPlanar.independentSetCubicPlanar_mem_NP`:
  INDEPENDENT SET on cubic planar graphs belongs to NP.

## Proof

The certificate lists, for each vertex, one bit for membership in the independent set and three
natural numbers, its ranks. The bits are checked directly, and cubicity by counting the listed edges
at each vertex. The ranks certify planarity: they must *separate* the graph, that is, for every edge
`x y` and every other vertex `z`, one of the three ranks is larger at `z` than at both `x` and `y`.

* Ranks that separate a graph give a drawing (`isPlanar_of_separates`), provided that for any two
  vertices each has some rank larger than the other; this holds when all degrees are `3`. The vertex
  `v` is placed at the point with barycentric coordinates proportional to `3 ^ t₀ v`, `3 ^ t₁ v`,
  `3 ^ t₂ v`, where `tⱼ v` are its ranks.
* A planar graph on `n` vertices has separating ranks with values at most `n` (`exists_separates`).
  The signed vertical ray counts of a drawing with distinct horizontal coordinates satisfy a
  reciprocity law for edges without a common end (`RayCount`, `rayCount_turn`). They order the
  vertices reached from outside while the graph is taken apart one vertex at a time (`Front`,
  `Front.next`). Some reached vertex has all its reached neighbors next to it in that order
  (`Front.exists_free`), and ranks for the graph without that vertex extend to it (`Fits.extend`).

Each vertex of a cubic graph is an end of a listed edge, so there are at most twice as many vertices
as edges, and the certificate has polynomial size although the number of vertices is written in
binary. The check `check` runs in polynomial time (`polyCheck`).

Source: membership in NP is derived here for the problem defined in
`CSLibExt.Complexity.NPComplete.IndependentSetCubicPlanarDefs`
([M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness* (problem [GT20])][garey1979computers] (not read; unverified); see also
B. Mohar, "Face covers and the genus problem for apex graphs", Journal of Combinatorial
Theory, Series B 82(1) (2001), 102-117, doi:10.1006/jctb.2000.2026, Theorem 4.1(a)
(not read; unverified), credited in `IndependentSetCubicPlanarDefs`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetCubicPlanar

open MetaMathlibExt.FiveColor (Drawing Span tick rayEdge cut edge_diff rayEdge_rev shared_of_equal
  drawing_of_planar)

/-! ### Three ranks that separate every edge from every other vertex -/

/-- Three vertex ranks **separate** a graph when, for every edge `x y` and every other vertex `z`,
one of the ranks is larger at `z` than at both `x` and `y`. -/
private def Separates {V : Type*} (G : SimpleGraph V) (t : Fin 3 → V → ℕ) : Prop :=
  ∀ ⦃x y z⦄, G.Adj x y → z ≠ x → z ≠ y → ∃ j, t j x < t j z ∧ t j y < t j z

section Placement

variable {V : Type*} {G : SimpleGraph V} {t : Fin 3 → V → ℕ}

/-- The sum of the three powers of `3` given by the ranks of `v`. -/
private noncomputable def weight (t : Fin 3 → V → ℕ) (v : V) : ℝ := ∑ j, (3 : ℝ) ^ t j v

private theorem weight_pos (t : Fin 3 → V → ℕ) (v : V) : 0 < weight t v :=
  Finset.sum_pos (fun _ _ => by positivity) Finset.univ_nonempty

/-- The point of `v`: the first two barycentric coordinates of its three powers of `3`. -/
private noncomputable def spot (t : Fin 3 → V → ℕ) (v : V) : ℝ × ℝ :=
  (3 ^ t 0 v / weight t v, 3 ^ t 1 v / weight t v)

/-- The barycentric coordinates of a point of the plane. -/
private def bary (p : ℝ × ℝ) : Fin 3 → ℝ := ![p.1, p.2, 1 - p.1 - p.2]

private theorem bary_spot (t : Fin 3 → V → ℕ) (v : V) (j : Fin 3) :
    bary (spot t v) j = 3 ^ t j v / weight t v := by
  have hw := (weight_pos t v).ne'
  have hs : weight t v = 3 ^ t 0 v + 3 ^ t 1 v + 3 ^ t 2 v := by simp [weight, Fin.sum_univ_three]
  fin_cases j
  · simp [bary, spot]
  · simp [bary, spot]
  · simp only [bary, spot, Fin.reduceFinMk, Matrix.cons_val]
    field_simp
    linarith

/-- A point of the segment between the points of `v` and `w` is a nonnegative combination of their
powers of `3`, and a zero coefficient means that the point is the other end. -/
private theorem exists_combination {v w : V} {p : ℝ × ℝ}
    (hp : p ∈ SimpleGraph.Segment (spot t v) (spot t w)) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ (∀ j, α * 3 ^ t j v + β * 3 ^ t j w = bary p j) ∧
      (α = 0 → p = spot t w) ∧ (β = 0 → p = spot t v) := by
  obtain ⟨s, h0, h1, hx, hy⟩ := hp
  have hv := weight_pos t v
  have hw := weight_pos t w
  refine ⟨(1 - s) / weight t v, s / weight t w, div_nonneg (by linarith) hv.le,
    div_nonneg h0 hw.le, fun j => ?_, fun h => ?_, fun h => ?_⟩
  · have e : bary p j = (1 - s) * bary (spot t v) j + s * bary (spot t w) j := by
      fin_cases j <;> simp only [bary, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
        hx, hy] <;> ring
    rw [e, bary_spot, bary_spot]
    ring
  · have hs : s = 1 := by
      rcases div_eq_zero_iff.mp h with h | h
      · linarith
      · exact absurd h hv.ne'
    subst hs
    exact Prod.ext (by rw [hx]; ring) (by rw [hy]; ring)
  · have hs : s = 0 := (div_eq_zero_iff.mp h).resolve_right hw.ne'
    subst hs
    exact Prod.ext (by rw [hx]; ring) (by rw [hy]; ring)

/-- A power of `3` with a larger exponent takes three times less weight. -/
private theorem three_mul_le {a b c : ℕ} {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (ha : a < c)
    (hb : b < c) (h : γ * 3 ^ c ≤ α * 3 ^ a + β * 3 ^ b) : 3 * γ ≤ α + β := by
  have pow {k : ℕ} (hk : k < c) : 3 * (3 : ℝ) ^ k ≤ 3 ^ c := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) hk
  have h₁ := mul_le_mul_of_nonneg_left (pow ha) hα
  have h₂ := mul_le_mul_of_nonneg_left (pow hb) hβ
  exact le_of_mul_le_mul_right (by linarith) (by positivity : (0 : ℝ) < 3 ^ c)

/-- Segments of two edges without a common end do not meet. -/
private theorem no_meet (ht : Separates G t) {v w x y : V} (hvw : G.Adj v w) (hxy : G.Adj x y)
    (h₁ : v ≠ x) (h₂ : v ≠ y) (h₃ : w ≠ x) (h₄ : w ≠ y) {p : ℝ × ℝ}
    (hp : p ∈ SimpleGraph.Segment (spot t v) (spot t w))
    (hq : p ∈ SimpleGraph.Segment (spot t x) (spot t y)) : False := by
  obtain ⟨α, β, hα, hβ, hc, -, -⟩ := exists_combination hp
  obtain ⟨γ, δ, hγ, hδ, hd, -, -⟩ := exists_combination hq
  have nn (c : ℝ) (hc : 0 ≤ c) (n : ℕ) : 0 ≤ c * 3 ^ n := by positivity
  have e (j) : α * 3 ^ t j v + β * 3 ^ t j w = γ * 3 ^ t j x + δ * 3 ^ t j y :=
    (hc j).trans (hd j).symm
  obtain ⟨i, hi₁, hi₂⟩ := ht hvw h₁.symm h₃.symm
  obtain ⟨j, hj₁, hj₂⟩ := ht hvw h₂.symm h₄.symm
  obtain ⟨k, hk₁, hk₂⟩ := ht hxy h₁ h₂
  obtain ⟨l, hl₁, hl₂⟩ := ht hxy h₃ h₄
  have a₁ := three_mul_le (γ := γ) hα hβ hi₁ hi₂ (by linarith [e i, nn δ hδ (t i y)])
  have a₂ := three_mul_le (γ := δ) hα hβ hj₁ hj₂ (by linarith [e j, nn γ hγ (t j x)])
  have a₃ := three_mul_le (γ := α) hγ hδ hk₁ hk₂ (by linarith [e k, nn β hβ (t k w)])
  have a₄ := three_mul_le (γ := β) hγ hδ hl₁ hl₂ (by linarith [e l, nn α hα (t l v)])
  have hz : α = 0 ∧ β = 0 := ⟨by linarith, by linarith⟩
  have hs : bary p 0 + bary p 1 + bary p 2 = 1 := by simp [bary]
  rw [← hc, ← hc, ← hc, hz.1, hz.2] at hs
  norm_num at hs

/-- Segments of two edges with one common end `w` meet only at the point of `w`. -/
private theorem meet_eq (ht : Separates G t) (hinc : ∀ u v, u ≠ v → ∃ j, t j u < t j v)
    {v w x : V} (hvw : G.Adj v w) (hxw : G.Adj x w) (hne : v ≠ x) {p : ℝ × ℝ}
    (hp : p ∈ SimpleGraph.Segment (spot t v) (spot t w))
    (hq : p ∈ SimpleGraph.Segment (spot t x) (spot t w)) : p = spot t w := by
  obtain ⟨α, β, hα, hβ, hc, hα0, -⟩ := exists_combination hp
  obtain ⟨γ, δ, hγ, hδ, hd, hγ0, -⟩ := exists_combination hq
  have key {v x : V} {α β γ δ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hvw : G.Adj v w) (hxw : G.Adj x w)
      (hne : v ≠ x) (hle : δ ≤ β)
      (e : ∀ j, α * 3 ^ t j v + β * 3 ^ t j w = γ * 3 ^ t j x + δ * 3 ^ t j w) : γ = 0 := by
    have hβ : 0 ≤ β - δ := sub_nonneg.mpr hle
    have nn (c : ℝ) (hc : 0 ≤ c) (n : ℕ) : 0 ≤ c * 3 ^ n := by positivity
    obtain ⟨i, hi₁, hi₂⟩ := ht hvw hne.symm hxw.ne
    obtain ⟨j, hj⟩ := hinc x w hxw.ne
    obtain ⟨k, hk⟩ := hinc x v hne.symm
    have a₁ := three_mul_le (γ := γ) hα hβ hi₁ hi₂ (by linarith [e i])
    have a₂ := three_mul_le (γ := β - δ) hγ le_rfl hj hj (by linarith [e j, nn α hα (t j v)])
    have a₃ := three_mul_le (γ := α) hγ le_rfl hk hk (by linarith [e k, nn _ hβ (t k w)])
    linarith
  have e (j) := (hc j).trans (hd j).symm
  rcases le_total δ β with h | h
  · exact hγ0 (key hα hγ hvw hxw hne h e)
  · exact hα0 (key hγ hα hxw hvw hne.symm h fun j => (e j).symm)

/-- **Soundness of the ranks.** A graph separated by three ranks, in which every two vertices
compare both ways, is planar: placing `v` at the barycentric coordinates `3 ^ t j v` gives a
straight-line drawing. -/
private theorem isPlanar_of_separates (ht : Separates G t)
    (hinc : ∀ u v, u ≠ v → ∃ j, t j u < t j v) : G.IsPlanar := by
  have swap (a b p : ℝ × ℝ) (hp : p ∈ SimpleGraph.Segment a b) : p ∈ SimpleGraph.Segment b a := by
    obtain ⟨s, h0, h1, hx, hy⟩ := hp
    exact ⟨1 - s, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩
  have lighter {u v : V} (h : spot t u = spot t v) {j : Fin 3} (hj : t j u < t j v) :
      weight t u < weight t v := by
    have e : (3 : ℝ) ^ t j u / weight t u = 3 ^ t j v / weight t v := by
      rw [← bary_spot, ← bary_spot, h]
    have hp : (3 : ℝ) ^ t j u < 3 ^ t j v := pow_lt_pow_right₀ (by norm_num) hj
    rw [div_eq_div_iff (weight_pos t u).ne' (weight_pos t v).ne'] at e
    have h3 : (0 : ℝ) < 3 ^ t j u := by positivity
    have := weight_pos t u
    by_contra hle
    nlinarith
  have hinj : Function.Injective (spot t) := by
    intro u v h
    by_contra hne
    obtain ⟨i, hi⟩ := hinc u v hne
    obtain ⟨j, hj⟩ := hinc v u (Ne.symm hne)
    exact lt_asymm (lighter h hi) (lighter h.symm hj)
  refine Or.inr ⟨spot t, hinj, fun v w h => hinj.ne h.ne, ?_⟩
  rintro v w x y hvw hxy hne p ⟨hp, hq⟩
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases h₁ : v = x
  · subst h₁
    have hwy : w ≠ y := fun h => hne (by rw [h])
    have := meet_eq ht hinc hvw.symm hxy.symm hwy (swap _ _ _ hp) (swap _ _ _ hq)
    exact ⟨Or.inl this, Or.inl this⟩
  by_cases h₂ : v = y
  · subst h₂
    have hwx : w ≠ x := fun h => hne (by rw [h, Set.pair_comm])
    have := meet_eq ht hinc hvw.symm hxy hwx (swap _ _ _ hp) hq
    exact ⟨Or.inl this, Or.inr this⟩
  by_cases h₃ : w = x
  · subst h₃
    have := meet_eq ht hinc hvw hxy.symm h₂ hp (swap _ _ _ hq)
    exact ⟨Or.inr this, Or.inl this⟩
  by_cases h₄ : w = y
  · subst h₄
    have := meet_eq ht hinc hvw hxy h₁ hp hq
    exact ⟨Or.inr this, Or.inr this⟩
  exact (no_meet ht hvw hxy h₁ h₂ h₃ h₄ hp hq).elim

end Placement

/-! ### Signed ray counts of a drawing -/

/-- The properties of the signed vertical ray counts `R a b z` of the edges `a b` of a straight-line
drawing, seen from the vertices `z`, that the construction of the ranks uses. -/
private structure RayCount {V : Type*} (G : SimpleGraph V) (R : V → V → V → ℤ) : Prop where
  /-- Reversing an edge changes the sign. -/
  rev : ∀ ⦃a b⦄, G.Adj a b → ∀ z, R b a z = -R a b z
  /-- Edges without a common end see each other alike. -/
  recip : ∀ ⦃a b c d⦄, G.Adj a b → G.Adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    R a b c - R a b d = R c d a - R c d b
  /-- Three neighbors of a vertex are in clockwise or in counterclockwise order. -/
  star : ∀ ⦃y a b c⦄, G.Adj y a → G.Adj y b → G.Adj y c → a ≠ b → b ≠ c → a ≠ c →
    (R y a b - R y b a) + (R y b c - R y c b) + (R y c a - R y a c) = 1 ∨
      (R y a b - R y b a) + (R y b c - R y c b) + (R y c a - R y a c) = -1
  /-- Every nonempty set of vertices has a vertex that sees no edge of the set, and whose
  neighbors in the set are in linear order. -/
  outer : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S,
    (∀ a ∈ S, ∀ b ∈ S, a ≠ v → b ≠ v → R a b v = 0) ∧
      ∃ s : V → ℝ, ∀ a ∈ S, ∀ b ∈ S, G.Adj v a → G.Adj v b → a ≠ b →
        s b < s a ∧ R v a b - R v b a = 1 ∨ s a < s b ∧ R v a b - R v b a = -1

section Rays

variable {V : Type*} {G : SimpleGraph V} (D : Drawing G)

/-- Twice the ray count `rayEdge` of the edge `a b` at the point of `z`, minus the change of side
of `z` between `a` and `b`: `±1` when `z` is horizontally between `a` and `b`, and `0` otherwise. -/
private noncomputable def turn (a b z : V) : ℤ :=
  2 * rayEdge D a b (D.x z) (D.y z) - (tick (D.x a ≤ D.x z) - tick (D.x b ≤ D.x z))

private theorem tick_true {P : Prop} (h : P) : tick P = 1 := by simp [tick, h]

private theorem tick_false {P : Prop} (h : ¬P) : tick P = 0 := by simp [tick, h]

private theorem tick_swap {a b : V} (h : a ≠ b) :
    tick (D.x a ≤ D.x b) = 1 - tick (D.x b ≤ D.x a) := by
  rcases lt_or_gt_of_ne (D.xinj.ne h) with hl | hl
  · rw [tick_true (le_of_lt hl), tick_false (not_le_of_gt hl), sub_zero]
  · rw [tick_true (le_of_lt hl), tick_false (not_le_of_gt hl), sub_self]

private theorem turn_rev {a b : V} (h : a ≠ b) (z : V) : turn D b a z = -turn D a b z := by
  rw [turn, turn, rayEdge_rev D h]
  ring

/-- A vertex that is not on the edge `p q` is above it or below it. -/
private theorem cut_eq {p q a : V} (hpq : D.x p < D.x q) (hp : a ≠ p) (hq : a ≠ q)
    (hoff : Span D p q (D.x a) → D.height p q (D.x a) ≠ D.y a) :
    cut D p q (D.x p) (D.x q) a = tick (D.x p ≤ D.x a) - tick (D.x q ≤ D.x a) -
      rayEdge D p q (D.x a) (D.y a) := by
  have hpa := D.xinj.ne hp
  have hqa := D.xinj.ne hq
  rcases lt_or_gt_of_ne hpa with h₁ | h₁
  · have h₂ : ¬D.x q ≤ D.x a := not_le_of_gt (h₁.trans hpq)
    rw [cut, rayEdge, tick_false (fun h => lt_asymm h₁ h.1), tick_false (not_le_of_gt h₁),
      tick_false h₂]
    ring
  rcases lt_or_gt_of_ne hqa with h₂ | h₂
  · have hs : Span D p q (D.x a) := by
      rw [Span, min_eq_left hpq.le, max_eq_right hpq.le]
      exact ⟨le_of_lt h₁, le_of_lt h₂⟩
    rw [cut, rayEdge, tick_true (le_of_lt h₁ : D.x p ≤ D.x a), tick_false (not_le_of_gt h₂)]
    rcases lt_or_gt_of_ne (hoff hs) with h | h
    · rw [tick_true ⟨h₁, le_of_lt h₂, h⟩, tick_false (not_lt_of_gt h)]
      ring
    · rw [tick_false (fun h' => lt_asymm h h'.2.2), tick_true h]
      ring
  · rw [cut, rayEdge, tick_false (fun h => not_le_of_gt h₂ h.2.1),
      tick_true (le_of_lt h₁ : D.x p ≤ D.x a), tick_true (le_of_lt h₂ : D.x q ≤ D.x a)]
    ring

private theorem turn_recip {a b p q : V} (hab : G.Adj a b) (hpq : G.Adj p q) (h₁ : a ≠ p)
    (h₂ : a ≠ q) (h₃ : b ≠ p) (h₄ : b ≠ q) :
    turn D a b p - turn D a b q = turn D p q a - turn D p q b := by
  have hlt {p q : V} (hpq : G.Adj p q) (h₁ : a ≠ p) (h₂ : a ≠ q) (h₃ : b ≠ p) (h₄ : b ≠ q)
      (hx : D.x p < D.x q) : turn D a b p - turn D a b q = turn D p q a - turn D p q b := by
    have hd : ({p, q} : Set V) ≠ {a, b} := by
      intro h
      have := h.le (Set.mem_insert p _)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      exact this.elim h₁.symm h₃.symm
    have off {z : ℝ} (hp : Span D p q z) (ha : Span D a b z) :
        D.height p q z ≠ D.height a b z := by
      intro he
      obtain ⟨w, hw, hw', -⟩ := shared_of_equal D hpq hab hd hp ha he
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hw'
      rcases hw with rfl | rfl <;> rcases hw' with h | h
      exacts [h₁ h.symm, h₃ h.symm, h₂ h.symm, h₄ h.symm]
    have he := edge_diff D hab.ne hx.le (p := p) (q := q) fun z hs ht hz =>
      off (by rw [Span, min_eq_left hx.le, max_eq_right hx.le]; exact ⟨hs, ht⟩) hz
    have ha := cut_eq D hx h₁ h₂ fun hs => by
      simpa using off hs ⟨min_le_left _ _, le_max_left _ _⟩
    have hb := cut_eq D hx h₃ h₄ fun hs => by
      simpa [D.height_right hab.ne] using off hs ⟨min_le_right _ _, le_max_right _ _⟩
    rw [D.height_left, D.height_right hpq.ne, ha, hb] at he
    simp only [turn]
    rw [tick_swap D h₁, tick_swap D h₂, tick_swap D h₃, tick_swap D h₄]
    linarith
  rcases lt_or_gt_of_ne (D.xinj.ne hpq.ne) with hx | hx
  · exact hlt hpq h₁ h₂ h₃ h₄ hx
  · have := hlt hpq.symm h₂ h₁ h₄ h₃ hx
    rw [turn_rev D hpq.ne, turn_rev D hpq.ne] at this
    linarith

/-- Two neighbors on the same side of `y` are ordered by the slopes of their edges. -/
private theorem turn_side {y a b : V} (ha : G.Adj y a) (hb : G.Adj y b) (hab : a ≠ b)
    (hside : D.x y < D.x a ↔ D.x y < D.x b) :
    D.slope y b < D.slope y a ∧ turn D y a b - turn D y b a = 1 ∨
      D.slope y a < D.slope y b ∧ turn D y a b - turn D y b a = -1 := by
  -- It is enough to treat the case where `b` is horizontally between `y` and `a`.
  have key {a b : V} (ha : G.Adj y a) (hb : G.Adj y b) (hab : a ≠ b)
      (h : D.x y < D.x b ∧ D.x b < D.x a ∨ D.x a < D.x b ∧ D.x b < D.x y) :
      D.slope y b < D.slope y a ∧ turn D y a b - turn D y b a = 1 ∨
        D.slope y a < D.slope y b ∧ turn D y a b - turn D y b a = -1 := by
    have hs : Span D y a (D.x b) := by
      rcases h with h | h
      · exact ⟨min_le_of_left_le h.1.le, le_max_of_le_right h.2.le⟩
      · exact ⟨min_le_of_right_le h.1.le, le_max_of_le_left h.2.le⟩
    have hne : D.height y a (D.x b) ≠ D.y b := by
      intro he
      have hd : ({y, a} : Set V) ≠ {y, b} := by
        intro hd
        have := hd.symm.le (Set.mem_insert_of_mem y (Set.mem_singleton b))
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
        exact this.elim hb.ne' hab.symm
      obtain ⟨w, hw, -, hx⟩ := shared_of_equal D ha hb hd hs
        ⟨min_le_right _ _, le_max_right _ _⟩ (he.trans (D.height_right hb.ne).symm)
      obtain rfl := D.xinj hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      exact hw.elim hb.ne' hab.symm
    have ey := D.height_right hb.ne
    simp only [Drawing.height] at ey hne
    have hg : D.height y a (D.x b) - D.y b =
        (D.x b - D.x y) * (D.slope y a - D.slope y b) := by
      rw [← D.height_right hb.ne]
      simp only [Drawing.height]
      ring
    have hsl : D.slope y b ≠ D.slope y a := by
      intro he
      rw [he] at ey
      exact hne ey
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have t₁ : turn D y b a = 0 := by
        simp only [turn, rayEdge, tick_true (h₁.trans h₂).le, tick_true h₂.le]
        ring
      rcases lt_or_gt_of_ne hsl with h | h
      · refine Or.inl ⟨h, ?_⟩
        have hu : D.y b < D.height y a (D.x b) := by nlinarith
        rw [t₁]
        simp only [turn, rayEdge, tick_true h₁.le, tick_false (not_le_of_gt h₂), tick_true hu]
        norm_num
      · refine Or.inr ⟨h, ?_⟩
        have hu : ¬D.y b < D.height y a (D.x b) := by nlinarith
        rw [t₁]
        simp only [turn, rayEdge, tick_true h₁.le, tick_false (not_le_of_gt h₂), tick_false hu]
        norm_num
    · have t₁ : turn D y b a = 0 := by
        simp only [turn, rayEdge, tick_false (not_le_of_gt (h₁.trans h₂)),
          tick_false (not_le_of_gt h₁)]
        ring
      rcases lt_or_gt_of_ne hsl with h | h
      · refine Or.inl ⟨h, ?_⟩
        have hu : ¬D.y b < D.height y a (D.x b) := by nlinarith
        rw [t₁]
        simp only [turn, rayEdge, tick_true h₁.le, tick_false (not_le_of_gt h₂), tick_false hu]
        norm_num
      · refine Or.inr ⟨h, ?_⟩
        have hu : D.y b < D.height y a (D.x b) := by nlinarith
        rw [t₁]
        simp only [turn, rayEdge, tick_true h₁.le, tick_false (not_le_of_gt h₂), tick_true hu]
        norm_num
  have flip (h : D.slope y a < D.slope y b ∧ turn D y b a - turn D y a b = 1 ∨
      D.slope y b < D.slope y a ∧ turn D y b a - turn D y a b = -1) :
      D.slope y b < D.slope y a ∧ turn D y a b - turn D y b a = 1 ∨
        D.slope y a < D.slope y b ∧ turn D y a b - turn D y b a = -1 := by
    rcases h with ⟨h, e⟩ | ⟨h, e⟩
    · exact Or.inr ⟨h, by omega⟩
    · exact Or.inl ⟨h, by omega⟩
  have hya := D.xinj.ne ha.ne
  have hyb := D.xinj.ne hb.ne
  rcases lt_or_gt_of_ne (D.xinj.ne hab) with h | h <;> rcases lt_or_gt_of_ne hya with h' | h'
  · exact flip (key hb ha hab.symm (Or.inl ⟨h', h⟩))
  · have : D.x b < D.x y := (lt_or_gt_of_ne hyb).resolve_left fun h => lt_asymm h' (hside.mpr h)
    exact key ha hb hab (Or.inr ⟨h, this⟩)
  · exact key ha hb hab (Or.inl ⟨hside.mp h', h⟩)
  · exact flip (key hb ha hab.symm (Or.inr ⟨h, h'⟩))

/-- Two neighbors on different sides of `y` do not see each other's edge. -/
private theorem turn_opposite {y a b : V} (ha : G.Adj y a) (hb : G.Adj y b)
    (hside : ¬(D.x y < D.x a ↔ D.x y < D.x b)) : turn D y a b - turn D y b a = 0 := by
  have hya := D.xinj.ne ha.ne
  have hyb := D.xinj.ne hb.ne
  have key {a b : V} (h₁ : D.x a < D.x y) (h₂ : D.x y < D.x b) :
      turn D y a b - turn D y b a = 0 := by
    simp only [turn, rayEdge, tick_true h₂.le, tick_true (h₁.trans h₂).le,
      tick_false (not_le_of_gt h₁), tick_false (not_le_of_gt (h₁.trans h₂))]
    ring
  rcases lt_or_gt_of_ne hya with h | h <;> rcases lt_or_gt_of_ne hyb with h' | h'
  · exact absurd (iff_of_true h h') hside
  · have := key h' h
    omega
  · exact key h h'
  · exact absurd (iff_of_false (lt_asymm h) (lt_asymm h')) hside

/-- The ray counts of a drawing have the properties of `RayCount`. -/
private theorem rayCount_turn : RayCount G (turn D) where
  rev _ _ h z := turn_rev D h.ne z
  recip _ _ _ _ hab hcd h₁ h₂ h₃ h₄ := turn_recip D hab hcd h₁ h₂ h₃ h₄
  star y a b c ha hb hc hab hbc hac := by
    have h₁ := turn_side D ha hb hab
    have h₂ := turn_side D hb hc hbc
    have h₃ := turn_side D hc ha hac.symm
    have o₁ := turn_opposite D ha hb
    have o₂ := turn_opposite D hb hc
    have o₃ := turn_opposite D hc ha
    by_cases s₁ : D.x y < D.x a <;> by_cases s₂ : D.x y < D.x b <;>
      by_cases s₃ : D.x y < D.x c <;>
      simp only [s₁, s₂, s₃, true_iff, iff_true, not_true, not_false_iff, forall_const,
        IsEmpty.forall_iff] at h₁ h₂ h₃ o₁ o₂ o₃ <;>
      first
        | omega
        | (rcases h₁ with ⟨l₁, h₁⟩ | ⟨l₁, h₁⟩ <;> rcases h₂ with ⟨l₂, h₂⟩ | ⟨l₂, h₂⟩ <;>
            rcases h₃ with ⟨l₃, h₃⟩ | ⟨l₃, h₃⟩ <;>
            first
              | exact absurd (l₁.trans (l₂.trans l₃)) (lt_irrefl _)
              | exact absurd (l₃.trans (l₂.trans l₁)) (lt_irrefl _)
              | omega)
  outer S hS := by
    obtain ⟨v, hv, hmin⟩ := S.exists_min_image D.x hS
    have hlt {a : V} (ha : a ∈ S) (hne : a ≠ v) : D.x v < D.x a :=
      lt_of_le_of_ne (hmin a ha) (D.xinj.ne hne.symm)
    refine ⟨v, hv, fun a ha b hb hav hbv => ?_, D.slope v, fun a ha b hb hva hvb hab =>
      turn_side D hva hvb hab (iff_of_true (hlt ha hva.ne') (hlt hb hvb.ne'))⟩
    simp only [turn, rayEdge, tick_false (not_le_of_gt (hlt ha hav)),
      tick_false (not_le_of_gt (hlt hb hbv))]
    ring

end Rays

/-! ### Peeling a graph with ray counts -/

section Peeling

variable {V : Type*} {G : SimpleGraph V} {R : V → V → V → ℤ} {S : Finset V} {W : Set V}
  {p : V → V → ℤ} {y : V}

/-- The marked vertex `u` comes before the marked vertex `w` on the boundary, read off from their
potentials `p u` and `p w`. -/
private def Before (p : V → V → ℤ) (u w : V) : Prop := p u w - p w u = 1

/-- The neighbor `a` of the marked vertex `y` comes before the neighbor `b` around `y`. -/
private def Fan (R : V → V → V → ℤ) (p : V → V → ℤ) (y a b : V) : Prop :=
  p y b - p y a + (R y a b - R y b a) = 1

/-- The state of the peeling: the remaining vertices `S`, the marked ones `W` among them, which are
reached from the outside, and a potential `p w` for each marked vertex `w`, which stands for the
ray count of a path from the outside to `w`. The marked vertices are linearly ordered by `Before`,
and the remaining neighbors of each of them by `Fan`. -/
private structure Front (G : SimpleGraph V) (R : V → V → V → ℤ) (S : Finset V) (W : Set V)
    (p : V → V → ℤ) : Prop where
  sub : ∀ w ∈ W, w ∈ S
  pot : ∀ w ∈ W, ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → a ≠ w → b ≠ w → p w a - p w b = R b a w
  tot : ∀ u ∈ W, ∀ w ∈ W, u ≠ w → Before p u w ∨ Before p w u
  trans : ∀ u ∈ W, ∀ v ∈ W, ∀ w ∈ W, Before p u v → Before p v w → Before p u w
  fan : ∀ y ∈ W, ∀ a ∈ S, ∀ b ∈ S, G.Adj y a → G.Adj y b → a ≠ b → Fan R p y a b ∨ Fan R p y b a
  fanTrans : ∀ y ∈ W, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj y a → G.Adj y b → G.Adj y c →
    Fan R p y a b → Fan R p y b c → Fan R p y a c

/-- The marked vertices after the marked vertex `y` is removed: its neighbors become marked. -/
private def markNext (G : SimpleGraph V) (S : Finset V) (W : Set V) (y : V) : Set V :=
  {x | x ∈ S ∧ x ≠ y ∧ (x ∈ W ∨ G.Adj y x)}

open scoped Classical in
/-- The potentials after `y` is removed: a new marked vertex is reached through `y`. -/
private noncomputable def potNext (R : V → V → V → ℤ) (W : Set V) (p : V → V → ℤ) (y : V) :
    V → V → ℤ := fun x z => if x ∈ W then p x z else p y z + R y x z

private theorem potNext_old {x : V} (hx : x ∈ W) (z : V) : potNext R W p y x z = p x z := by
  simp [potNext, hx]

private theorem potNext_new {x : V} (hx : x ∉ W) (z : V) :
    potNext R W p y x z = p y z + R y x z := by
  simp [potNext, hx]

/-- A new marked vertex takes the place of `y` among the old ones. -/
private theorem Front.replace (hR : RayCount G R) (h : Front G R S W p) (hy : y ∈ W) {x w : V}
    (hx : x ∈ S) (hxW : x ∉ W) (hyx : G.Adj y x) (hw : w ∈ W) (hwy : w ≠ y) :
    potNext R W p y x w - potNext R W p y w x = p y w - p w y := by
  have h₁ := h.pot w hw y (h.sub y hy) x hx hyx hwy.symm fun e => hxW (e ▸ hw)
  have h₂ := hR.rev hyx w
  rw [potNext_new hxW, potNext_old hw]
  linarith

/-- Removing a marked vertex and marking its neighbors gives a state again. -/
private theorem Front.next [DecidableEq V] (hR : RayCount G R) (h : Front G R S W p) (hy : y ∈ W) :
    Front G R (S.erase y) (markNext G S W y) (potNext R W p y) := by
  classical
  have adj {x : V} (hx : x ∈ markNext G S W y) (hxW : x ∉ W) : G.Adj y x := hx.2.2.resolve_left hxW
  have both {x x' : V} (hx : x ∉ W) (hx' : x' ∉ W) :
      potNext R W p y x x' - potNext R W p y x' x =
        p y x' - p y x + (R y x x' - R y x' x) := by
    rw [potNext_new hx, potNext_new hx']
    ring
  refine ⟨fun w hw => Finset.mem_erase.mpr ⟨hw.2.1, hw.1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx a ha b hb hab hax hbx
    obtain ⟨hay, ha⟩ := Finset.mem_erase.mp ha
    obtain ⟨hby, hb⟩ := Finset.mem_erase.mp hb
    by_cases hxW : x ∈ W
    · rw [potNext_old hxW, potNext_old hxW]
      exact h.pot x hxW a ha b hb hab hax hbx
    · have h₁ := h.pot y hy a ha b hb hab hay hby
      have h₂ := hR.recip (adj hx hxW) hab hay.symm hby.symm hax.symm hbx.symm
      have h₃ := hR.rev hab y
      have h₄ := hR.rev hab x
      rw [potNext_new hxW, potNext_new hxW]
      linarith
  · intro u hu w hw huw
    by_cases huW : u ∈ W <;> by_cases hwW : w ∈ W
    · simpa only [Before, potNext_old huW, potNext_old hwW] using h.tot u huW w hwW huw
    · have h₁ := h.replace hR hy hw.1 hwW (adj hw hwW) huW hu.2.1
      have h₂ := h.tot u huW y hy hu.2.1
      simp only [Before] at h₂ ⊢
      omega
    · have h₁ := h.replace hR hy hu.1 huW (adj hu huW) hwW hw.2.1
      have h₂ := h.tot w hwW y hy hw.2.1
      simp only [Before] at h₂ ⊢
      omega
    · have h₁ := both huW hwW
      have h₂ := h.fan y hy u hu.1 w hw.1 (adj hu huW) (adj hw hwW) huw
      simp only [Before, Fan] at h₂ ⊢
      omega
  · intro u hu v hv w hw huv hvw
    -- An old marked vertex stands for itself, and a new one for `y`.
    have rel {a b : V} (ha : a ∈ markNext G S W y) (hb : b ∈ markNext G S W y)
        (hab : a ∈ W ∨ b ∈ W) : Before (potNext R W p y) a b ↔
          Before p (if a ∈ W then a else y) (if b ∈ W then b else y) := by
      by_cases haW : a ∈ W <;> by_cases hbW : b ∈ W
      · simp only [Before, potNext_old haW, potNext_old hbW, haW, hbW, ite_true]
      · have := h.replace hR hy hb.1 hbW (adj hb hbW) haW ha.2.1
        simp only [Before, haW, hbW, ite_true, ite_false]
        omega
      · have := h.replace hR hy ha.1 haW (adj ha haW) hbW hb.2.1
        simp only [Before, haW, hbW, ite_true, ite_false]
        omega
      · exact (hab.elim haW hbW).elim
    have mem (a : V) : (if a ∈ W then a else y) ∈ W := by split_ifs <;> assumption
    have ht := h.trans _ (mem u) _ (mem v) _ (mem w)
    by_cases huW : u ∈ W <;> by_cases hvW : v ∈ W <;> by_cases hwW : w ∈ W
    · exact (rel hu hw (.inl huW)).mpr
        (ht ((rel hu hv (.inl huW)).mp huv) ((rel hv hw (.inl hvW)).mp hvw))
    · exact (rel hu hw (.inl huW)).mpr
        (ht ((rel hu hv (.inl huW)).mp huv) ((rel hv hw (.inl hvW)).mp hvw))
    · exact (rel hu hw (.inl huW)).mpr
        (ht ((rel hu hv (.inl huW)).mp huv) ((rel hv hw (.inr hwW)).mp hvw))
    · have h₁ := (rel hu hv (.inl huW)).mp huv
      refine (rel hu hw (.inl huW)).mpr ?_
      simpa only [hvW, hwW, ite_false] using h₁
    · exact (rel hu hw (.inr hwW)).mpr
        (ht ((rel hu hv (.inr hvW)).mp huv) ((rel hv hw (.inl hvW)).mp hvw))
    · have h₁ := (rel hu hv (.inr hvW)).mp huv
      have h₂ := (rel hv hw (.inl hvW)).mp hvw
      simp only [Before, huW, hvW, hwW, ite_true, ite_false] at h₁ h₂
      omega
    · have h₂ := (rel hv hw (.inr hwW)).mp hvw
      refine (rel hu hw (.inr hwW)).mpr ?_
      simpa only [huW, hvW, ite_false] using h₂
    · have h₁ := both huW hvW
      have h₂ := both hvW hwW
      have h₃ := both huW hwW
      have h₄ := h.fanTrans y hy u hu.1 v hv.1 w hw.1 (adj hu huW) (adj hv hvW) (adj hw hwW)
      simp only [Before, Fan] at huv hvw h₄ ⊢
      omega
  · intro x hx a ha b hb hxa hxb hab
    obtain ⟨hay, ha⟩ := Finset.mem_erase.mp ha
    obtain ⟨hby, hb⟩ := Finset.mem_erase.mp hb
    by_cases hxW : x ∈ W
    · simpa only [Fan, potNext_old hxW] using h.fan x hxW a ha b hb hxa hxb hab
    · have hyx := adj hx hxW
      have h₁ := h.pot y hy a ha x hx.1 hxa.symm hay hx.2.1
      have h₂ := h.pot y hy b hb x hx.1 hxb.symm hby hx.2.1
      have h₃ := hR.rev hyx a
      have h₄ := hR.rev hyx b
      have h₅ := hR.star hyx.symm hxa hxb hay.symm hab hby.symm
      simp only [Fan, potNext_new hxW]
      omega
  · intro x hx a ha b hb c hc hxa hxb hxc hab hbc
    obtain ⟨hay, ha⟩ := Finset.mem_erase.mp ha
    obtain ⟨hby, hb⟩ := Finset.mem_erase.mp hb
    obtain ⟨hcy, hc⟩ := Finset.mem_erase.mp hc
    by_cases hxW : x ∈ W
    · simp only [Fan, potNext_old hxW] at hab hbc ⊢
      exact h.fanTrans x hxW a ha b hb c hc hxa hxb hxc hab hbc
    · have hyx := adj hx hxW
      have h₁ := h.pot y hy a ha x hx.1 hxa.symm hay hx.2.1
      have h₂ := h.pot y hy b hb x hx.1 hxb.symm hby hx.2.1
      have h₃ := h.pot y hy c hc x hx.1 hxc.symm hcy hx.2.1
      have h₄ := hR.rev hyx a
      have h₅ := hR.rev hyx b
      have h₆ := hR.rev hyx c
      simp only [Fan, potNext_new hxW] at hab hbc ⊢
      have nab : a ≠ b := by
        rintro rfl
        omega
      have nbc : b ≠ c := by
        rintro rfl
        omega
      have nac : a ≠ c := by
        rintro rfl
        omega
      have h₇ := hR.star hyx.symm hxa hxc hay.symm nac hcy.symm
      have h₈ := hR.star hxa hxb hxc nab nbc nac
      omega

/-- An edge between marked vertices has no end strictly inside another such edge and the other end
strictly outside. -/
private theorem Front.nested (hR : RayCount G R) (h : Front G R S W p) {x w v : V} (hy : y ∈ W)
    (hx : x ∈ W) (hw : w ∈ W) (hv : v ∈ W) (hyx : G.Adj y x) (hwv : G.Adj w v)
    (h₁ : Before p y w) (h₂ : Before p w x) (hvy : v ≠ y) (hvx : v ≠ x) :
    Before p y v ∧ Before p v x := by
  have hwy : w ≠ y := by
    rintro rfl
    simp [Before] at h₁
  have hwx : w ≠ x := by
    rintro rfl
    simp [Before] at h₂
  have sy := h.sub y hy
  have sx := h.sub x hx
  have sw := h.sub w hw
  have sv := h.sub v hv
  have e₁ := h.pot w hw y sy x sx hyx hwy.symm hwx.symm
  have e₂ := h.pot v hv y sy x sx hyx hvy.symm hvx.symm
  have e₃ := h.pot y hy w sw v sv hwv hwy hvy
  have e₄ := h.pot x hx w sw v sv hwv hwx hvx
  have e₅ := hR.recip hyx.symm hwv hwx.symm hvx.symm hwy.symm hvy.symm
  have e₆ := hR.rev hwv y
  have e₇ := hR.rev hwv x
  have t₁ := h.tot y hy v hv hvy.symm
  have t₂ := h.tot v hv x hx hvx
  have t₃ := h.trans y hy w hw x hx h₁ h₂
  have t₄ := h.trans v hv y hy x hx
  simp only [Before] at *
  omega

/-- The marked vertex `y` can be removed: every marked neighbor of `y` is next to it. -/
private def Free (G : SimpleGraph V) (W : Set V) (p : V → V → ℤ) (y : V) : Prop :=
  ∀ x ∈ W, G.Adj y x → ∀ w ∈ W, ¬(Before p y w ∧ Before p w x) ∧ ¬(Before p x w ∧ Before p w y)

/-- Some marked vertex can be removed: any one if no edge between marked vertices passes over a
marked vertex, and otherwise any one under such an edge that passes over as few as possible. -/
private theorem Front.exists_free (hR : RayCount G R) (h : Front G R S W p) (hW : W.Nonempty) :
    ∃ y ∈ W, Free G W p y := by
  classical
  let under (y x : V) : Finset V := S.filter fun w => w ∈ W ∧ Before p y w ∧ Before p w x
  have mem {y x w : V} : w ∈ under y x ↔ w ∈ W ∧ Before p y w ∧ Before p w x := by
    simp only [under, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hw => h.sub w hw.1
  let P := (S ×ˢ S).filter fun e =>
    e.1 ∈ W ∧ e.2 ∈ W ∧ G.Adj e.1 e.2 ∧ (under e.1 e.2).Nonempty
  have memP {y x w : V} (hy : y ∈ W) (hx : x ∈ W) (hyx : G.Adj y x) (hw : w ∈ under y x) :
      (y, x) ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.sub y hy, h.sub x hx⟩, hy, hx, hyx, w, hw⟩
  rcases P.eq_empty_or_nonempty with hP | hP
  · obtain ⟨y, hy⟩ := hW
    refine ⟨y, hy, fun x hx hyx w hw => ⟨fun hb => ?_, fun hb => ?_⟩⟩
    · simpa [hP] using memP hy hx hyx (mem.mpr ⟨hw, hb⟩)
    · simpa [hP] using memP hx hy hyx.symm (mem.mpr ⟨hw, hb⟩)
  obtain ⟨⟨y, x⟩, he, hmin⟩ := P.exists_min_image (fun e => (under e.1 e.2).card) hP
  obtain ⟨-, hy, hx, hyx, w, hw⟩ := Finset.mem_filter.mp he
  obtain ⟨hwW, h₁, h₂⟩ := mem.mp hw
  refine ⟨w, hwW, fun v hv hwv u hu => ⟨fun hb => ?_, fun hb => ?_⟩⟩
  · have hb' := h.trans w hwW u hu v hv hb.1 hb.2
    have hvy : v ≠ y := by
      rintro rfl
      simp only [Before] at h₁ hb'
      omega
    refine (Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz => ?_).mpr
      ⟨w, hw, fun hz => ?_⟩)).not_ge (hmin _ (memP hwW hv hwv (mem.mpr ⟨hu, hb⟩)))
    · obtain ⟨hzW, z₁, z₂⟩ := mem.mp hz
      refine mem.mpr ⟨hzW, h.trans y hy w hwW z hzW h₁ z₁, ?_⟩
      by_cases hvx : v = x
      · exact hvx ▸ z₂
      · exact h.trans z hzW v hv x hx z₂ (h.nested hR hy hx hwW hv hyx hwv h₁ h₂ hvy hvx).2
    · simpa [Before] using (mem.mp hz).2.1
  · have hb' := h.trans v hv u hu w hwW hb.1 hb.2
    have hvx : v ≠ x := by
      rintro rfl
      simp only [Before] at h₂ hb'
      omega
    refine (Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz => ?_).mpr
      ⟨w, hw, fun hz => ?_⟩)).not_ge (hmin _ (memP hv hwW hwv.symm (mem.mpr ⟨hu, hb⟩)))
    · obtain ⟨hzW, z₁, z₂⟩ := mem.mp hz
      refine mem.mpr ⟨hzW, ?_, h.trans z hzW w hwW x hx z₂ h₂⟩
      by_cases hvy : v = y
      · exact hvy ▸ z₁
      · exact h.trans y hy v hv z hzW (h.nested hR hy hx hwW hv hyx hwv h₁ h₂ hvy hvx).1 z₁
    · simpa [Before] using (mem.mp hz).2.2

/-- Ranks that fit a state: they separate the edges between remaining vertices, each marked vertex
is below every other remaining vertex in rank `1` or in rank `2`, and along the boundary rank `1`
increases and rank `2` decreases. -/
private structure Fits (G : SimpleGraph V) (S : Finset V) (W : Set V) (p : V → V → ℤ)
    (t : Fin 3 → V → ℕ) : Prop where
  edge : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → z ≠ x → z ≠ y →
    ∃ j, t j x < t j z ∧ t j y < t j z
  mark : ∀ w ∈ W, ∀ z ∈ S, z ≠ w → t 1 w < t 1 z ∨ t 2 w < t 2 z
  mono : ∀ u ∈ W, ∀ w ∈ W, Before p u w → t 1 u < t 1 w ∧ t 2 w < t 2 u

/-- After doubling the ranks there is room for a new one just above those of `A`. -/
private theorem exists_slot (A : Finset V) (f : V → ℕ) :
    ∃ b, (∀ w ∈ A, 2 * f w + 1 < b) ∧ ∀ z, (∀ w ∈ A, f w < f z) → b < 2 * f z + 1 := by
  refine ⟨A.sup fun w => 2 * f w + 2, fun w hw => ?_, fun z hz => ?_⟩
  · exact Nat.lt_of_succ_le (Finset.le_sup (f := fun w => 2 * f w + 2) hw)
  · refine (Finset.sup_lt_iff (Nat.succ_pos _)).mpr fun w hw => ?_
    have := hz w hw
    omega

/-- Ranks for the state after removing the marked vertex `y` extend to `y`: it goes on top in rank
`0`, just above the marked vertices before it in rank `1`, and just above those after it in
rank `2`. -/
private theorem Fits.extend [DecidableEq V] (hR : RayCount G R) (h : Front G R S W p) (hy : y ∈ W)
    (hfree : Free G W p y) {t : Fin 3 → V → ℕ}
    (ht : Fits G (S.erase y) (markNext G S W y) (potNext R W p y) t) : ∃ t', Fits G S W p t' := by
  classical
  have er {z : V} (hz : z ∈ S) (hzy : z ≠ y) : z ∈ S.erase y := Finset.mem_erase.mpr ⟨hzy, hz⟩
  have old {w : V} (hw : w ∈ W) (hwy : w ≠ y) : w ∈ markNext G S W y :=
    ⟨h.sub w hw, hwy, Or.inl hw⟩
  have mono {u w : V} (hu : u ∈ W) (hw : w ∈ W) (huy : u ≠ y) (hwy : w ≠ y)
      (hb : Before p u w) : t 1 u < t 1 w ∧ t 2 w < t 2 u :=
    ht.mono u (old hu huy) w (old hw hwy) (by
      simpa only [Before, potNext_old hu, potNext_old hw] using hb)
  have irr (u : V) : ¬Before p u u := by simp [Before]
  let A := S.filter fun w => w ∈ W ∧ Before p w y
  let B := S.filter fun w => w ∈ W ∧ Before p y w
  have memA {w : V} : w ∈ A ↔ w ∈ W ∧ Before p w y := by
    simp only [A, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hw => h.sub w hw.1
  have memB {w : V} : w ∈ B ↔ w ∈ W ∧ Before p y w := by
    simp only [B, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hw => h.sub w hw.1
  have neA {w : V} (hw : w ∈ A) : w ≠ y := by
    rintro rfl
    exact irr _ (memA.mp hw).2
  have neB {w : V} (hw : w ∈ B) : w ≠ y := by
    rintro rfl
    exact irr _ (memB.mp hw).2
  have hAB {u w : V} (hu : u ∈ A) (hw : w ∈ B) : t 1 u < t 1 w ∧ t 2 w < t 2 u :=
    mono (memA.mp hu).1 (memB.mp hw).1 (neA hu) (neB hw)
      (h.trans u (memA.mp hu).1 y hy w (memB.mp hw).1 (memA.mp hu).2 (memB.mp hw).2)
  -- The neighbors of `y` lie between the marked vertices before `y` and those after `y`.
  have nearA {x w : V} (hx : x ∈ S) (hyx : G.Adj y x) (hw : w ∈ A) : t 1 w ≤ t 1 x := by
    obtain ⟨hwW, hwy⟩ := memA.mp hw
    by_cases hwx : w = x
    · rw [hwx]
    by_cases hxW : x ∈ W
    · rcases h.tot w hwW x hxW hwx with hb | hb
      · exact (mono hwW hxW (neA hw) hyx.ne' hb).1.le
      · exact absurd ⟨hb, hwy⟩ (hfree x hxW hyx w hwW).2
    · have e := h.replace hR hy hx hxW hyx hwW (neA hw)
      refine (ht.mono w (old hwW (neA hw)) x ⟨hx, hyx.ne', Or.inr hyx⟩ ?_).1.le
      simp only [Before] at hwy ⊢
      omega
  have nearB {x w : V} (hx : x ∈ S) (hyx : G.Adj y x) (hw : w ∈ B) : t 2 w ≤ t 2 x := by
    obtain ⟨hwW, hwy⟩ := memB.mp hw
    by_cases hwx : w = x
    · rw [hwx]
    by_cases hxW : x ∈ W
    · rcases h.tot w hwW x hxW hwx with hb | hb
      · exact absurd ⟨hwy, hb⟩ (hfree x hxW hyx w hwW).1
      · exact (mono hxW hwW hyx.ne' (neB hw) hb).2.le
    · have e := h.replace hR hy hx hxW hyx hwW (neB hw)
      refine (ht.mono x ⟨hx, hyx.ne', Or.inr hyx⟩ w (old hwW (neB hw)) ?_).2.le
      simp only [Before] at hwy ⊢
      omega
  obtain ⟨a, ha₁, -⟩ := exists_slot S (t 0)
  obtain ⟨b, hb₁, hb₂⟩ := exists_slot A (t 1)
  obtain ⟨c, hc₁, hc₂⟩ := exists_slot B (t 2)
  let T (j : Fin 3) (v : V) : ℕ := if v = y then ![a, b, c] j else 2 * t j v + 1
  have T0 : T 0 y = a := by simp [T]
  have T1 : T 1 y = b := by simp [T]
  have T2 : T 2 y = c := by simp [T]
  have Told {v : V} (hv : v ≠ y) (j : Fin 3) : T j v = 2 * t j v + 1 := by simp [T, hv]
  have edgeY {x z : V} (hx : x ∈ S) (hz : z ∈ S) (hyx : G.Adj y x) (hzy : z ≠ y) (hzx : z ≠ x) :
      ∃ j, T j y < T j z ∧ T j x < T j z := by
    rcases ht.mark x ⟨hx, hyx.ne', Or.inr hyx⟩ z (er hz hzy) hzx with hm | hm
    · refine ⟨1, ?_, ?_⟩
      · rw [T1, Told hzy]
        exact hb₂ z fun w hw => (nearA hx hyx hw).trans_lt hm
      · rw [Told hyx.ne', Told hzy]
        omega
    · refine ⟨2, ?_, ?_⟩
      · rw [T2, Told hzy]
        exact hc₂ z fun w hw => (nearB hx hyx hw).trans_lt hm
      · rw [Told hyx.ne', Told hzy]
        omega
  refine ⟨T, ?_, ?_, ?_⟩
  · intro x hx x' hx' z hz hadj hzx hzx'
    by_cases h₁ : x = y
    · subst h₁
      exact edgeY hx' hz hadj hzx hzx'
    by_cases h₂ : x' = y
    · subst h₂
      obtain ⟨j, j₁, j₂⟩ := edgeY hx hz hadj.symm hzx' hzx
      exact ⟨j, j₂, j₁⟩
    by_cases h₃ : z = y
    · subst h₃
      refine ⟨0, ?_, ?_⟩
      · rw [T0, Told h₁]
        exact ha₁ x hx
      · rw [T0, Told h₂]
        exact ha₁ x' hx'
    obtain ⟨j, j₁, j₂⟩ := ht.edge x (er hx h₁) x' (er hx' h₂) z (er hz h₃) hadj hzx hzx'
    refine ⟨j, ?_, ?_⟩
    · rw [Told h₁, Told h₃]
      omega
    · rw [Told h₂, Told h₃]
      omega
  · intro w hw z hz hzw
    by_cases h₁ : w = y
    · subst h₁
      rw [T1, T2, Told hzw, Told hzw]
      by_contra! hn
      have h₂ : ∃ u ∈ A, t 1 z ≤ t 1 u := by
        by_contra! hA
        exact absurd (hb₂ z hA) (not_lt_of_ge hn.1)
      have h₃ : ∃ u ∈ B, t 2 z ≤ t 2 u := by
        by_contra! hB
        exact absurd (hc₂ z hB) (not_lt_of_ge hn.2)
      obtain ⟨u, hu, hu'⟩ := h₂
      obtain ⟨u', hv, hv'⟩ := h₃
      have h₄ := hAB hu hv
      by_cases hzu : z = u
      · subst hzu
        omega
      · have := ht.mark u (old (memA.mp hu).1 (neA hu)) z (er hz hzw) hzu
        omega
    by_cases h₂ : z = y
    · subst h₂
      rw [T1, T2, Told h₁, Told h₁]
      rcases h.tot w hw z hy h₁ with hb | hb
      · exact Or.inl (hb₁ w (memA.mpr ⟨hw, hb⟩))
      · exact Or.inr (hc₁ w (memB.mpr ⟨hw, hb⟩))
    have := ht.mark w (old hw h₁) z (er hz h₂) hzw
    rw [Told h₁, Told h₁, Told h₂, Told h₂]
    omega
  · intro u hu w hw hb
    by_cases h₁ : u = y
    · subst h₁
      have hwB := memB.mpr ⟨hw, hb⟩
      rw [T1, T2, Told (neB hwB), Told (neB hwB)]
      exact ⟨hb₂ w fun v hv => (hAB hv hwB).1, hc₁ w hwB⟩
    by_cases h₂ : w = y
    · subst h₂
      have huA := memA.mpr ⟨hu, hb⟩
      rw [T1, T2, Told h₁, Told h₁]
      exact ⟨hb₁ u huA, hc₂ u fun v hv => (hAB huA hv).2⟩
    have := mono hu hw h₁ h₂ hb
    rw [Told h₁, Told h₁, Told h₂, Told h₂]
    omega

/-- Every state has ranks that fit it. When no vertex is marked, the peeling starts again from an
outer vertex. -/
private theorem Front.exists_fits (hR : RayCount G R) (h : Front G R S W p) :
    ∃ t, Fits G S W p t := by
  classical
  induction S using Finset.strongInduction generalizing W p with
  | H S ih =>
    have main {W : Set V} {p : V → V → ℤ} (h : Front G R S W p) (hW : W.Nonempty) :
        ∃ t, Fits G S W p t := by
      obtain ⟨y, hy, hfree⟩ := h.exists_free hR hW
      obtain ⟨t, ht⟩ := ih _ (Finset.erase_ssubset (h.sub y hy)) (h.next hR hy)
      exact ht.extend hR h hy hfree
    rcases W.eq_empty_or_nonempty with rfl | hW
    · rcases S.eq_empty_or_nonempty with rfl | hS
      · exact ⟨fun _ _ => 0, by simp, by simp, by simp⟩
      · obtain ⟨v, hv, h₀, s, hs⟩ := hR.outer S hS
        have hstart : Front G R S {v} fun _ _ => 0 := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · rintro w rfl
            exact hv
          · rintro w rfl a ha b hb - hav hbv
            rw [h₀ b hb a ha hbv hav]
            rfl
          · rintro u rfl w rfl huw
            exact absurd rfl huw
          · rintro u rfl w rfl z rfl hb -
            exact hb
          · rintro w rfl a ha b hb hwa hwb hab
            have := hs a ha b hb hwa hwb hab
            simp only [Fan]
            omega
          · rintro w rfl a ha b hb c hc hwa hwb hwc hab hbc
            simp only [Fan] at hab hbc ⊢
            have nab : a ≠ b := by
              rintro rfl
              omega
            have nbc : b ≠ c := by
              rintro rfl
              omega
            have l₁ : s b < s a := (hs a ha b hb hwa hwb nab).elim (·.1) fun h => by omega
            have l₂ : s c < s b := (hs b hb c hc hwb hwc nbc).elim (·.1) fun h => by omega
            have nac : a ≠ c := by
              rintro rfl
              exact lt_asymm l₁ l₂
            rcases hs a ha c hc hwa hwc nac with h | h
            · omega
            · exact absurd h.1 (lt_asymm (l₂.trans l₁))
        obtain ⟨t, ht⟩ := main hstart ⟨v, rfl⟩
        exact ⟨t, ht.edge, by simp, by simp⟩
    · exact main h hW

end Peeling

/-- **Completeness of the ranks.** A planar graph on `n` vertices is separated by three ranks with
values at most `n`. -/
private theorem exists_separates {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsPlanar) :
    ∃ t : Fin 3 → V → ℕ, Separates G t ∧ ∀ j v, t j v ≤ Fintype.card V := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨fun _ _ => 0, fun x => hV.elim x, fun _ _ => Nat.zero_le _⟩
  obtain ⟨D⟩ := drawing_of_planar hG
  have h : Front G (turn D) Finset.univ ∅ fun _ _ => 0 := by
    constructor <;> simp
  obtain ⟨t, ht⟩ := h.exists_fits (rayCount_turn D)
  -- Replace each rank by the number of vertices of smaller rank.
  have lt {j : Fin 3} {x z : V} (hx : t j x < t j z) :
      (Finset.univ.filter fun u => t j u < t j x).card <
        (Finset.univ.filter fun u => t j u < t j z).card := by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun u hu => ?_).mpr ⟨x, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu.trans hx
    · simpa using hx
    · simp
  refine ⟨fun j v => (Finset.univ.filter fun u => t j u < t j v).card, fun x y z hxy hzx hzy => ?_,
    fun _ _ => Finset.card_le_univ _⟩
  obtain ⟨j, h₁, h₂⟩ := ht.edge x (Finset.mem_univ x) y (Finset.mem_univ y) z (Finset.mem_univ z)
    hxy hzx hzy
  exact ⟨j, lt h₁, lt h₂⟩

/-! ### The graph of an edge list -/

section EdgeList

open Cslib.Complexity.Karp (edgeGraph)

variable {n K : ℕ} {E : List (ℕ × ℕ)}

/-- The edge list `E` describes a simple graph on the vertices `0, …, n - 1`: no edge is repeated,
is a loop, or occurs in both directions. -/
private def Simple (n : ℕ) (E : List (ℕ × ℕ)) : Prop :=
  E.Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E

/-- The edge `e` has the end `v`. -/
private def hasEnd (v : ℕ) (e : ℕ × ℕ) : Bool := decide (e.1 = v) || decide (e.2 = v)

private theorem adj_iff (hE : Simple n E) {v w : Fin n} : (edgeGraph n E).Adj v w ↔
    ((v : ℕ), (w : ℕ)) ∈ E ∨ ((w : ℕ), (v : ℕ)) ∈ E := by
  rw [edgeGraph, SimpleGraph.fromRel_adj, and_iff_right_iff_imp]
  rintro (h | h) rfl
  · exact (hE.2 _ h).2.2.1 rfl
  · exact (hE.2 _ h).2.2.1 rfl

/-- The degree of `v` is the number of listed edges with the end `v`. -/
private theorem degree_eq_countP (hE : Simple n E) (v : Fin n)
    [Fintype ((edgeGraph n E).neighborSet v)] :
    (edgeGraph n E).degree v = E.countP (hasEnd v) := by
  classical
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hE.1.filter _),
    ← SimpleGraph.card_neighborFinset_eq_degree]
  -- A neighbor `w` corresponds to the one of the edges `(v, w)` and `(w, v)` that is listed.
  refine Finset.card_bij (fun w _ => if ((v : ℕ), (w : ℕ)) ∈ E then ((v : ℕ), (w : ℕ))
    else ((w : ℕ), (v : ℕ))) (fun w hw => ?_) (fun w hw w' hw' he => ?_) (fun e he => ?_)
  · have h := (adj_iff hE).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
    split_ifs with hm
    · simp [hm, hasEnd]
    · simp [h.resolve_left hm, hasEnd]
  · have h := ((SimpleGraph.mem_neighborFinset _ _ _).mp hw).ne
    have h' := ((SimpleGraph.mem_neighborFinset _ _ _).mp hw').ne
    rw [ne_eq, Fin.ext_iff] at h h'
    rw [Fin.ext_iff]
    split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega
  · simp only [hasEnd, List.mem_toFinset, List.mem_filter, Bool.or_eq_true,
      decide_eq_true_eq] at he
    obtain ⟨heE, hv⟩ := he
    obtain ⟨h₁, h₂, -, hr⟩ := hE.2 e heE
    rcases hv with hv | hv
    · have hm : ((v : ℕ), e.2) ∈ E := hv ▸ heE
      exact ⟨⟨e.2, h₂⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((adj_iff hE).mpr (Or.inl hm)),
        (ite_eq_left hm).trans (Prod.ext hv.symm rfl)⟩
    · have hm : (e.1, (v : ℕ)) ∈ E := hv ▸ heE
      have hm' : ((v : ℕ), e.1) ∉ E := hv ▸ hr
      exact ⟨⟨e.1, h₁⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((adj_iff hE).mpr (Or.inr hm)),
        (ite_eq_right hm').trans (Prod.ext rfl hv.symm)⟩

end EdgeList

/-! ### The certificate and its check -/

/-- The certificate entry of a vertex: its three ranks, and whether it is in the independent set. -/
private abbrev Row := ℕ × ℕ × ℕ × Bool

/-- The three ranks of an entry. -/
private def Row.rank (r : Row) : Fin 3 → ℕ := ![r.1, r.2.1, r.2.2.1]

/-- One of the ranks is larger in `r` than in both `p` and `q`. -/
private def exceeds (p q r : Row) : Bool :=
  (decide (p.1 < r.1) && decide (q.1 < r.1)) ||
    ((decide (p.2.1 < r.2.1) && decide (q.2.1 < r.2.1)) ||
      (decide (p.2.2.1 < r.2.2.1) && decide (q.2.2.1 < r.2.2.1)))

private theorem exceeds_iff (p q r : Row) :
    exceeds p q r = true ↔ ∃ j, p.rank j < r.rank j ∧ q.rank j < r.rank j := by
  simp [exceeds, Row.rank, Fin.exists_fin_succ]

/-- The edges `e` and `f` have the same first and the same second end. -/
private def same (e f : ℕ × ℕ) : Bool := decide (f.1 = e.1) && decide (f.2 = e.2)

private theorem same_iff (e f : ℕ × ℕ) : same e f = true ↔ f = e := by
  simp [same, Prod.ext_iff]

/-- The edge `e` of the list `E` passes the tests of `Simple n E`. -/
private def edgeOk (n : ℕ) (E : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  decide (E.countP (same e) < 2) && (decide (e.1 < n) && (decide (e.2 < n) &&
    (!decide (e.1 = e.2) && decide (E.countP (same (e.2, e.1)) = 0))))

/-- The edge `e` passes the test of the entries `p` and `q` of its ends: not both ends are in the
set, and every other vertex exceeds them in some rank. An entry comes with its position, which is
the vertex. -/
private def pairOk (Z : List (Row × ℕ)) (e : ℕ × ℕ) (p q : Row × ℕ) : Bool :=
  !(decide (p.2 = e.1) && decide (q.2 = e.2)) || (!(p.1.2.2.2 && q.1.2.2.2) &&
    Z.all fun r => hasEnd r.2 e || exceeds p.1 q.1 r.1)

/-- The check of a list `T` of entries, one for each vertex, against an instance `(n, E, K)`: the
edge list describes a simple graph, `0 < K ≤ n`, every vertex has degree `3`, at least `K` entries
are in the set, and every edge passes the test of its ends. -/
private def check (i : IndependentSetCubicPlanarInstance) (T : List Row) : Bool :=
  i.2.1.all (edgeOk i.1 i.2.1) &&
    ((decide (T.length = i.1) && (decide (0 < i.2.2) && decide (i.2.2 < i.1 + 1))) &&
      ((T.zipIdx.all fun r => decide (i.2.1.countP (hasEnd r.2) = 3)) &&
        (decide (i.2.2 < T.countP (fun r => r.2.2.2) + 1) &&
          i.2.1.all fun e => T.zipIdx.all fun p => T.zipIdx.all fun q => pairOk T.zipIdx e p q)))

section Meaning

open Cslib.Complexity.Karp (edgeGraph)

variable {n K : ℕ} {E : List (ℕ × ℕ)}

private theorem all_edgeOk : E.all (edgeOk n E) = true ↔ Simple n E := by
  have h₁ (e : ℕ × ℕ) : E.countP (same e) = E.count e := by
    rw [List.count]
    exact List.countP_congr fun f _ => by rw [same_iff, beq_iff_eq]
  simp only [Simple, List.all_eq_true, edgeOk, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, h₁, List.count_eq_zero,
    List.nodup_iff_count_le_one]
  constructor
  · refine fun h => ⟨fun e => ?_, fun e he => (h e he).2⟩
    by_cases he : e ∈ E
    · exact Nat.le_of_lt_succ (h e he).1
    · rw [List.count_eq_zero_of_not_mem he]
      exact Nat.zero_le _
  · exact fun h e he => ⟨Nat.lt_succ_of_le (h.1 e), h.2 e he⟩

/-- A test of all entries with their positions is a test of all vertices. -/
private theorem all_zipIdx {f : Fin n → Row} {P : Row × ℕ → Bool} :
    (List.ofFn f).zipIdx.all P = true ↔ ∀ v : Fin n, P (f v, v) = true := by
  rw [List.all_eq_true]
  constructor
  · refine fun h v => h _ (List.mem_zipIdx_iff_getElem?.mpr ?_)
    simp
  · rintro h ⟨r, k⟩ hr
    obtain ⟨hk, he⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hr)
    have hk' : k < n := by simpa using hk
    have he' : f ⟨k, hk'⟩ = r := by simpa using he
    exact he' ▸ h ⟨k, hk'⟩

private theorem countP_ofFn (f : Fin n → Row) :
    (List.ofFn f).countP (fun r => r.2.2.2) =
      (Finset.univ.filter fun v => (f v).2.2.2 = true).card := by
  rw [List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext v
  simp

/-- What the check says about the entries `f` of the vertices. -/
private theorem check_iff (f : Fin n → Row) : check (n, E, K) (List.ofFn f) = true ↔
    Simple n E ∧ (0 < K ∧ K ≤ n) ∧ (∀ v : Fin n, E.countP (hasEnd v) = 3) ∧
      K ≤ (Finset.univ.filter fun v => (f v).2.2.2 = true).card ∧
        (edgeGraph n E).IsIndepSet {v | (f v).2.2.2 = true} ∧
          Separates (edgeGraph n E) fun j v => (f v).rank j := by
  rw [check, Bool.and_eq_true, all_edgeOk, and_congr_right_iff]
  intro hE
  simp only [Bool.and_eq_true, all_zipIdx, List.length_ofFn, decide_true, true_and,
    decide_eq_true_eq, Nat.lt_succ_iff, countP_ofFn, and_congr_right_iff]
  intro _ _ _
  rw [List.all_eq_true]
  simp only [all_zipIdx, pairOk, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, Bool.and_eq_true, decide_eq_false_iff_not, hasEnd, decide_eq_true_eq,
    exceeds_iff]
  constructor
  · intro h
    have key {v w : Fin n} (hm : ((v : ℕ), (w : ℕ)) ∈ E) :=
      (h _ hm v w).resolve_left fun h => h.elim (fun h => h rfl) fun h => h rfl
    constructor
    · intro v hv w hw _ hadj
      simp only [Set.mem_ofPred_eq] at hv hw
      rcases (adj_iff hE).mp hadj with hm | hm
      · simpa [hv, hw] using (key hm).1
      · simpa [hv, hw] using (key hm).1
    · intro x y z hadj hzx hzy
      rw [ne_eq, Fin.ext_iff] at hzx hzy
      rcases (adj_iff hE).mp hadj with hm | hm
      · exact ((key hm).2 z).resolve_left fun h => h.elim (hzx ·.symm) (hzy ·.symm)
      · obtain ⟨j, h₁, h₂⟩ :=
          ((key hm).2 z).resolve_left fun h => h.elim (hzy ·.symm) (hzx ·.symm)
        exact ⟨j, h₂, h₁⟩
  · rintro ⟨hind, hsep⟩ e he v w
    by_cases h₁ : (v : ℕ) = e.1
    · by_cases h₂ : (w : ℕ) = e.2
      · have hadj : (edgeGraph n E).Adj v w := (adj_iff hE).mpr (Or.inl (by rw [h₁, h₂]; exact he))
        refine Or.inr ⟨?_, fun z => ?_⟩
        · by_contra! hb
          exact hind (by simpa using hb.1) (by simpa using hb.2) hadj.ne hadj
        · by_cases hz₁ : z = v
          · exact Or.inl (Or.inl (by rw [hz₁, h₁]))
          by_cases hz₂ : z = w
          · exact Or.inl (Or.inr (by rw [hz₂, h₂]))
          exact Or.inr (hsep hadj hz₁ hz₂)
      · exact Or.inl (Or.inr h₂)
    · exact Or.inl (Or.inl h₁)

/-! ### Soundness and completeness -/

/-- **Soundness.** An instance with entries that pass the check is a yes-instance. -/
private theorem check_sound (i : IndependentSetCubicPlanarInstance) (T : List Row)
    (h : check i T = true) : WellFormed i ∧ IndependentSetCubicPlanarFeasible i := by
  classical
  obtain ⟨n, E, K⟩ := i
  have hT : T.length = n := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2.1.1
  subst hT
  obtain ⟨hE, hK, hdeg, hcard, hind, hsep⟩ := (check_iff T.get).mp (by rwa [List.ofFn_get])
  have hreg : (edgeGraph T.length E).IsRegularOfDegree 3 := fun v => by
    rw [degree_eq_countP hE, hdeg]
  refine ⟨⟨hE, ?_, isPlanar_of_separates hsep fun u v huv => ?_, hK⟩,
    Finset.univ.filter fun v => (T.get v).2.2.2 = true, hcard, ?_⟩
  · exact fun v => (degree_eq_countP hE v).trans (hdeg v)
  · -- The vertex `u` has a neighbor other than `v`.
    have hc : 1 < ((edgeGraph T.length E).neighborFinset u).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u]
      norm_num
    obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne hc v
    obtain ⟨j, hj, -⟩ := hsep ((SimpleGraph.mem_neighborFinset _ _ _).mp hw) huv.symm hwv.symm
    exact ⟨j, hj⟩
  · simpa [Graph] using hind

/-- The encoding of entries with ranks at most `m` is short. -/
private theorem length_encode_rows (m : ℕ) (T : List Row)
    (hT : ∀ r ∈ T, r.1 ≤ m ∧ r.2.1 ≤ m ∧ r.2.2.1 ≤ m) :
    (BitstringEncoding.bitEncode T).length ≤ T.length * (12 * m + 9) := by
  have size {k : ℕ} (hk : k ≤ m) : (BitstringEncoding.bitEncode k).length ≤ m := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans hk
  induction T with
  | nil => simp [Cslib.Complexity.PolynomialEncoding.PolyRaw.encode_nil]
  | cons r T ih =>
    obtain ⟨h₁, h₂, h₃⟩ := hT r List.mem_cons_self
    have h := ih fun q hq => hT q (List.mem_cons_of_mem r hq)
    have s₁ := size h₁
    have s₂ := size h₂
    have s₃ := size h₃
    simp only [Cslib.Complexity.PolynomialEncoding.PolyRaw.encode_cons,
      Cslib.Complexity.PolynomialEncoding.PolyRaw.encode_prod,
      Cslib.Complexity.PolynomialEncoding.PolyRaw.encode_bool, List.length_append,
      BitstringEncoding.length_delimit, List.length_cons, List.length_nil, Nat.add_mul] at h ⊢
    omega

/-- A cubic graph has at most twice as many vertices as listed edges. -/
private theorem card_le_two_mul (hdeg : ∀ v : Fin n, E.countP (hasEnd v) = 3) :
    n ≤ 2 * E.length := by
  have hsub : Finset.range n ⊆ (E.map Prod.fst ++ E.map Prod.snd).toFinset := by
    intro v hv
    have hp : 0 < E.countP (hasEnd v) := by
      rw [hdeg ⟨v, Finset.mem_range.mp hv⟩]
      norm_num
    obtain ⟨e, he, hev⟩ := List.countP_pos_iff.mp hp
    simp only [hasEnd, Bool.or_eq_true, decide_eq_true_eq] at hev
    rw [List.mem_toFinset, List.mem_append, List.mem_map, List.mem_map]
    exact hev.imp (fun h => ⟨e, he, h⟩) fun h => ⟨e, he, h⟩
  have := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  simpa [two_mul] using this

/-- **Completeness.** A yes-instance has entries that pass the check, of size polynomial in the
length of a bit string that decodes to the instance. -/
private theorem check_complete (x : List Bool) (i : IndependentSetCubicPlanarInstance)
    (hx : BitstringEncoding.bitDecode x = some i)
    (h : WellFormed i ∧ IndependentSetCubicPlanarFeasible i) :
    ∃ T : List Row, check i T = true ∧ (BitstringEncoding.bitEncode T).length ≤
      (Polynomial.C 48 * Polynomial.X ^ 2 + Polynomial.C 18 * Polynomial.X : Polynomial ℕ).eval
        x.length := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨⟨hE, hreg, hpl, hK⟩, s, hs, hind⟩ := h
  obtain ⟨t, ht, hle⟩ := exists_separates hpl
  have hdeg (v : Fin n) : E.countP (hasEnd v) = 3 := (degree_eq_countP hE v).symm.trans (hreg v)
  let f (v : Fin n) : Row := (t 0 v, t 1 v, t 2 v, decide (v ∈ s))
  have hrank (v : Fin n) (j : Fin 3) : (f v).rank j = t j v := by fin_cases j <;> rfl
  refine ⟨List.ofFn f, (check_iff f).mpr ⟨hE, hK, hdeg, ?_, ?_, ?_⟩, ?_⟩
  · simpa [f] using hs
  · simpa [f, Graph] using hind
  · intro a b c hab hca hcb
    simpa only [hrank] using ht hab hca hcb
  · have hn : n ≤ 2 * x.length := (card_le_two_mul hdeg).trans
      (Nat.mul_le_mul_left 2
        (Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx))
    have hl := length_encode_rows n (List.ofFn f) fun r hr => by
      obtain ⟨v, rfl⟩ := (List.mem_ofFn' _ _).mp hr
      simpa using And.intro (hle 0 v) (And.intro (hle 1 v) (hle 2 v))
    rw [List.length_ofFn] at hl
    have hm : n * (12 * n + 9) ≤ 2 * x.length * (12 * (2 * x.length) + 9) := by gcongr
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    nlinarith

end Meaning

/-! ### The check is polynomial-time -/

section PolyTime

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.PolyRaw

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem polyLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (hf.pair hg).comp natLt

private theorem polyEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (hf.pair hg).comp natEq

private theorem polyAnd {f g : α → Bool} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a && g a := hf.boolOp (· && ·) hg

private theorem polyOr {f g : α → Bool} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a || g a := hf.boolOp (· || ·) hg

private theorem polyNot {f : α → Bool} (hf : PolyRaw f) : PolyRaw fun a => !f a :=
  hf.boolOp (fun b _ => !b) hf

/-- Counting the elements of a list that pass a test is polynomial-time. -/
private theorem polyCount {l : α → List β} {P : α → β → Bool} (hl : PolyRaw l)
    (hP : PolyRaw fun q : α × β => P q.1 q.2) : PolyRaw fun a => (l a).countP (P a) := by
  refine ((hl.listFlatMap (f := fun a b => if P a b then [true] else [])
    (hP.ite (const [true]) (const []))).comp length).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons b l ih => by_cases h : P a b <;> simp [h, ih]

/-- Testing all elements of a list is polynomial-time: no element fails the test. -/
private theorem polyAll {l : α → List β} {P : α → β → Bool} (hl : PolyRaw l)
    (hP : PolyRaw fun q : α × β => P q.1 q.2) : PolyRaw fun a => (l a).all (P a) := by
  refine (polyEq (polyCount (P := fun a b => !P a b) hl (polyNot hP)) (const 0)).congr fun a => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.countP_eq_zero, List.all_eq_true]
  simp

private theorem polyHasEnd {v : α → ℕ} {e : α → ℕ × ℕ} (hv : PolyRaw v) (he : PolyRaw e) :
    PolyRaw fun a => hasEnd (v a) (e a) :=
  polyOr (polyEq (he.comp fst) hv) (polyEq (he.comp snd) hv)

private theorem polySame {e f : α → ℕ × ℕ} (he : PolyRaw e) (hf : PolyRaw f) :
    PolyRaw fun a => same (e a) (f a) :=
  polyAnd (polyEq (hf.comp fst) (he.comp fst)) (polyEq (hf.comp snd) (he.comp snd))

private theorem polyExceeds {p q r : α → Row} (hp : PolyRaw p) (hq : PolyRaw q)
    (hr : PolyRaw r) : PolyRaw fun a => exceeds (p a) (q a) (r a) := by
  have above {k : Row → ℕ} (hk : PolyRaw k) :
      PolyRaw fun a => decide (k (p a) < k (r a)) && decide (k (q a) < k (r a)) :=
    polyAnd (polyLt (hp.comp hk) (hr.comp hk)) (polyLt (hq.comp hk) (hr.comp hk))
  exact polyOr (above fst) (polyOr (above (snd.comp fst)) (above (snd.comp (snd.comp fst))))

private theorem polyEdgeOk : PolyRaw fun q : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) =>
    edgeOk q.1.1 q.1.2 q.2 := by
  have hn : PolyRaw fun q : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1 := fst.comp fst
  have hE : PolyRaw fun q : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2 := fst.comp snd
  have h₁ : PolyRaw fun q : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => q.2.1 := snd.comp fst
  have h₂ : PolyRaw fun q : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => q.2.2 := snd.comp snd
  exact polyAnd (polyLt (polyCount hE (polySame (fst.comp snd) snd)) (const 2))
    (polyAnd (polyLt h₁ hn) (polyAnd (polyLt h₂ hn) (polyAnd (polyNot (polyEq h₁ h₂))
      (polyEq (polyCount hE (polySame (fst.comp (h₂.pair h₁)) snd)) (const 0)))))

private theorem polyPairOk {Z : α → List (Row × ℕ)} {e : α → ℕ × ℕ} {p q : α → Row × ℕ}
    (hZ : PolyRaw Z) (he : PolyRaw e) (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw fun a => pairOk (Z a) (e a) (p a) (q a) := by
  have flag : PolyRaw fun r : Row => r.2.2.2 := snd.comp (snd.comp snd)
  exact polyOr
    (polyNot (polyAnd (polyEq (hp.comp snd) (he.comp fst)) (polyEq (hq.comp snd) (he.comp snd))))
    (polyAnd (polyNot (polyAnd ((hp.comp fst).comp flag) ((hq.comp fst).comp flag)))
      (polyAll hZ (polyOr (polyHasEnd (snd.comp snd) (fst.comp he))
        (polyExceeds (fst.comp (hp.comp fst)) (fst.comp (hq.comp fst)) (snd.comp fst)))))

private theorem polyCheck :
    PolyRaw fun q : IndependentSetCubicPlanarInstance × List Row => check q.1 q.2 := by
  let C := IndependentSetCubicPlanarInstance × List Row
  have hn : PolyRaw fun q : C => q.1.1 := fst.comp fst
  have hE : PolyRaw fun q : C => q.1.2.1 := fst.comp (snd.comp fst)
  have hK : PolyRaw fun q : C => q.1.2.2 := fst.comp (snd.comp snd)
  have hT : PolyRaw fun q : C => q.2 := snd
  have hZ : PolyRaw fun q : C => q.2.zipIdx := snd.comp zipIdx
  refine polyAnd (polyAll hE ((((fst.comp hn).pair (fst.comp hE)).pair snd).comp polyEdgeOk))
    (polyAnd (polyAnd (polyEq (hT.comp length) hn)
      (polyAnd (polyLt (const 0) hK) (polyLt hK (hn.comp succ))))
      (polyAnd (polyAll hZ (polyEq (polyCount (fst.comp hE) (polyHasEnd (fst.comp (snd.comp snd))
        snd)) (const 3)))
        (polyAnd (polyLt hK ((polyCount hT (snd.comp (snd.comp (snd.comp snd)))).comp succ))
          (polyAll hE (polyAll (fst.comp hZ) (polyAll (fst.comp (fst.comp hZ))
            (polyPairOk (fst.comp (fst.comp (fst.comp hZ))) (fst.comp (fst.comp snd))
              (fst.comp snd) snd)))))))

end PolyTime

/-! ### Membership in NP -/

open BitstringEncoding Cslib.Complexity.PolynomialEncoding
  Cslib.Complexity.PolynomialEncoding.FrameLoop in
/-- **INDEPENDENT SET on cubic planar graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem independentSetCubicPlanar_mem_NP :
    independentSetCubicPlanarDec ∈ Cslib.Complexity.NP
    := by
  have dInst : PolyDecodable IndependentSetCubicPlanarInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have cInst : PolyCanonical IndependentSetCubicPlanarInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat)
  have dCert : PolyDecodable (List Row) :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_bool)))
  have cCert : PolyCanonical (List Row) :=
    polyCanonical_list (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod polyCanonical_nat polyCanonical_bool)))
  refine DirectedTwoDisjointConnectingPaths.mem_NP_of_check
    (P := fun i => WellFormed i ∧ IndependentSetCubicPlanarFeasible i) (fun x => ?_)
    (check := check)
    (R := fun x w => (bitDecode (α := IndependentSetCubicPlanarInstance × List Row)
      (delimit x ++ w)).elim false fun q => check q.1 q.2)
    (fun {x w i T} hx hw => ?_) dInst dCert (fun hX hW => ?_) _ check_sound check_complete
  · cases hx : bitDecode (α := IndependentSetCubicPlanarInstance) x <;>
      simp [independentSetCubicPlanarDec, hx]
  · have hp : bitDecode (α := IndependentSetCubicPlanarInstance × List Row) (delimit x ++ w) =
        some (i, T) := by
      rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
      simp [hx, hw]
    simp only [hp, Option.elim_some]
  · exact (polyPack hX hW).comp
      (polyCheck.decodeElim (polyCanonical_prod cInst cCert) (polyDecodable_prod dInst dCert) false)

end MetaMathlibExt.Complexity.NPComplete.IndependentSetCubicPlanar
