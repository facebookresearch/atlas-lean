/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FourColorabilityP7FreeDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# SAT reduces to 4-colorability of graphs without an induced path on seven vertices

The reduction goes through 3-colorability of an edge list (`GraphColoring.Hardness`), written as
a system of clauses with three literals each: every vertex has one of three colors, and no edge
has both ends in the same color.

## The graph of a clause system

A variable gets three vertices: two adjacent *literal* vertices, one for each truth value, and an
*anchor*. A clause gets a 7-cycle with three pairwise non-adjacent *ports*, one per literal; the
port of a literal is joined to the vertex of that literal and to the anchor of its variable. The
other four vertices of the cycle are *hubs*, joined to all vertices of all variables.

* **Colorings with four colors** (`colorable_of_true`, `literal_true`). Two hubs of a clause are
  adjacent, so they use two colors that occur on no variable vertex, and the two literal vertices
  of each variable have the other two. Call a literal true when its vertex has the color of the
  anchor. The port of a false literal sees both of these colors. If all three literals of a clause
  were false, its 7-cycle would therefore be colored with two colors. Conversely, the port of a
  true literal can take the one of these colors that it does not see, and the rest of the cycle is
  a path, which two colors suffice for.
* **Induced paths** (`no_path`). Ports are pairwise non-adjacent, and every hub is adjacent to
  every variable vertex. If an induced path on seven vertices met both hubs and variable vertices,
  then away from an adjacent pair of these it would have two consecutive ports. Without hubs, the
  path stays with one variable, so at most three of its vertices are not ports, and they must be
  the second, the fourth and the sixth; but the two literal vertices are adjacent. Without variable
  vertices, the path would fill a 7-cycle.

## The reduction

`GraphColoring.Hardness` turns a bit string into the unary encoding of a graph, and this into the
canonical encoding of an edge list that is 3-colorable exactly when the bit string encodes a
satisfiable formula. The sum of the lengths of these two encodings bounds the vertices and the
number of edges of the list; the index `i` ranges below it. The variable `(i, c)` says that the
vertex `i` has color `c`. The clauses of index `i` say that the vertex `i` has a color and, for each
color `c`, that the ends of the edge number `i` do not both have color `c`; past the end of the edge
list the latter are tautologies. So each index carries 9 variable vertices and 28 clause vertices,
numbered consecutively, and two nested loops over the indices write the edges.

The underlying NP-hardness result is due to S. Huang, *Improved complexity results on k-coloring
P_t-free graphs*, European Journal of Combinatorics 51 (2016), 336-346 (not read; unverified). The
proofs below are derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FourColorabilityP7Free

open BitstringEncoding ComplexityTheory Computability SimpleGraph
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open GraphColoring (GraphColoringInstance Graph)
open GraphColoring.Hardness GraphColoring.Transducer
open KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)

/-! ### The graph of a clause system -/

section Gadget

variable {I J : Type*}

-- `inl (i, b)`: for `b = 0`, `b = 1` the literal vertices "`i` is false", "`i` is true" and for
-- `b = 2` the anchor of the variable `i`. `inr (j, a)`: the vertex `a` on the cycle of clause `j`.
private abbrev Vertex (I J : Type*) := I × Fin 3 ⊕ J × Fin 7

-- The literal that a cycle vertex is the port of; `none` for the hubs.
private def port : Fin 7 → Option (Fin 3) := ![some 0, none, some 1, none, some 2, none, none]

-- The port of a literal.
private def place : Fin 3 → Fin 7 := ![0, 2, 4]

private theorem port_eq_some : ∀ a t, port a = some t ↔ a = place t := by decide

private theorem ports : ∀ a b, port a ≠ none → port b ≠ none → b ≠ a + 1 := by decide

-- The literal `t` of the clause `j` is the variable `(lit j t).1`, negated if `(lit j t).2` is
-- false. The edges are directed from literal vertex 0 to 1, around the cycles, and from the clauses
-- to the variables.
private def Arc (lit : J → Fin 3 → I × Bool) : Vertex I J → Vertex I J → Prop
  | .inl p, .inl q => p.1 = q.1 ∧ p.2 = 0 ∧ q.2 = 1
  | .inr p, .inr q => p.1 = q.1 ∧ q.2 = p.2 + 1
  | .inr p, .inl q => ∀ t, port p.2 = some t →
      q.1 = (lit p.1 t).1 ∧ q.2 ≠ if (lit p.1 t).2 then 0 else 1
  | .inl _, .inr _ => False

private def gadgetGraph (lit : J → Fin 3 → I × Bool) : SimpleGraph (Vertex I J) :=
  fromRel (Arc lit)

variable {lit : J → Fin 3 → I × Bool}

private theorem Arc.asymm {x y : Vertex I J} (h : Arc lit x y) : ¬ Arc lit y x := by
  have two : ∀ a : Fin 7, a ≠ a + 1 + 1 := by decide
  rcases x with ⟨i, b⟩ | ⟨j, a⟩ <;> rcases y with ⟨i', b'⟩ | ⟨j', a'⟩ <;> intro h'
  · exact absurd (h.2.1.symm.trans h'.2.2) (by decide)
  · exact h
  · exact h'
  · exact two a (by rw [← h.2]; exact h'.2)

private theorem Arc.adj {x y : Vertex I J} (h : Arc lit x y) : (gadgetGraph lit).Adj x y :=
  (fromRel_adj _ _ _).2 ⟨by rintro rfl; exact h.asymm h, Or.inl h⟩

private theorem arc_of_adj {x y : Vertex I J} (h : (gadgetGraph lit).Adj x y) :
    Arc lit x y ∨ Arc lit y x := ((fromRel_adj _ _ _).1 h).2

/-! ### No induced path on seven vertices -/

-- Away from two adjacent places on the path there are two consecutive places.
private theorem far : ∀ r s : Fin 7, (r.val + 1 = s.val ∨ s.val + 1 = r.val) →
    ∃ q q' : Fin 7, q.val + 1 = q'.val ∧ ∀ x ∈ [q, q'], ∀ y ∈ [r, s],
      ¬ (x.val + 1 = y.val ∨ y.val + 1 = x.val) := by decide

-- Three places can meet every pair of consecutive places in one way only.
private theorem cover : ∀ s : Finset (Fin 7), s.card ≤ 3 →
    (∀ r r' : Fin 7, r.val + 1 = r'.val → r ∈ s ∨ r' ∈ s) → s = {1, 3, 5} := by
  decide +kernel

-- Three distinct vertices of a variable include both literal vertices.
private theorem two_literals : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z →
    (x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0) ∨ (x = 0 ∧ z = 1 ∨ x = 1 ∧ z = 0) ∨
      (y = 0 ∧ z = 1 ∨ y = 1 ∧ z = 0) := by decide

-- What does not change from one place to the next is constant along the path.
private theorem along {α : Type*} {g : Fin 7 → α}
    (h : ∀ r s : Fin 7, r.val + 1 = s.val → g r = g s) (r : Fin 7) : g r = g 0 := by
  induction r using Fin.induction with
  | zero => rfl
  | succ r ih => exact (h _ _ rfl).symm.trans ih

private theorem no_path (lit : J → Fin 3 → I × Bool) :
    ¬ (pathGraph 7).IsIndContained (gadgetGraph lit) := by
  rintro ⟨f⟩
  have adj (r s : Fin 7) : (gadgetGraph lit).Adj (f r) (f s) ↔
      (r.val + 1 = s.val ∨ s.val + 1 = r.val) := by
    rw [f.map_adj_iff, pathGraph_adj]
  -- Two consecutive places are not both ports.
  have indep (r s : Fin 7) (h : r.val + 1 = s.val) :
      ((∃ p, f r = .inl p) ∨ ∃ p, f r = .inr p ∧ port p.2 = none) ∨
        ((∃ p, f s = .inl p) ∨ ∃ p, f s = .inr p ∧ port p.2 = none) := by
    have ha := arc_of_adj ((adj r s).2 (Or.inl h))
    rcases hr : f r with p | p <;> rcases hs : f s with q | q <;>
      simp only [reduceCtorEq, exists_false, Sum.inl.injEq, Sum.inr.injEq, exists_eq',
        exists_eq_left', true_or, or_true, false_or]
    by_contra! hn
    rw [hr, hs] at ha
    exact ha.elim (fun ha => ports _ _ hn.1 hn.2 ha.2) fun ha => ports _ _ hn.2 hn.1 ha.2
  have join {r s : Fin 7} {p q} (hr : f r = .inl p) (hs : f s = .inr q) (hq : port q.2 = none) :
      r.val + 1 = s.val ∨ s.val + 1 = r.val := (adj r s).1 <| Adj.symm <| Arc.adj <| by
    rw [hr, hs]
    exact fun t ht => by simp [hq] at ht
  by_cases hV : ∃ r p, f r = .inl p
  · obtain ⟨r, p, hr⟩ := hV
    by_cases hH : ∃ s q, f s = .inr q ∧ port q.2 = none
    · obtain ⟨s, q, hs, hq⟩ := hH
      obtain ⟨x, y, hxy, hfar⟩ := far r s (join hr hs hq)
      have hx := hfar x (by simp)
      have hy := hfar y (by simp)
      rcases indep x y hxy with (⟨_, h⟩ | ⟨_, h, h'⟩) | ⟨_, h⟩ | ⟨_, h, h'⟩
      · exact hx s (by simp) (join h hs hq)
      · exact hx r (by simp) (join hr h h').symm
      · exact hy s (by simp) (join h hs hq)
      · exact hy r (by simp) (join hr h h').symm
    · push Not at hH
      -- `g` is the variable that a variable vertex or a port belongs to.
      let g : Vertex I J → I := Sum.elim Prod.fst fun q => (lit q.1 ((port q.2).getD 0)).1
      have side {p q} (hq : port q.2 ≠ none) (h : (gadgetGraph lit).Adj (.inl p) (.inr q)) :
          g (.inl p) = g (.inr q) := by
        obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hq
        simpa [g, ht] using ((arc_of_adj h).resolve_left id t ht).1
      have hg : ∀ r, g (f r) = g (f 0) := along fun r s h => by
        have ha := (adj r s).2 (Or.inl h)
        rcases hr : f r with p | p <;> rcases hs : f s with q | q <;> rw [hr, hs] at ha
        · exact (arc_of_adj ha).elim And.left fun h => h.1.symm
        · exact side (hH s q hs) ha
        · exact (side (hH r p hr) ha.symm).symm
        · have := indep r s h
          simp [hr, hs, hH r p hr, hH s q hs] at this
      have same {r s p q} (hr : f r = .inl p) (hs : f s = .inl q) : p.1 = q.1 := by
        have := (hg r).trans (hg s).symm
        rwa [hr, hs] at this
      have inj {r s p q} (hr : f r = .inl p) (hs : f s = .inl q) (h : p.2 = q.2) : r = s :=
        f.injective (by rw [hr, hs, Prod.ext (same hr hs) h])
      have link {r s p q} (hr : f r = .inl p) (hs : f s = .inl q)
          (h : p.2 = 0 ∧ q.2 = 1 ∨ p.2 = 1 ∧ q.2 = 0) : r.val + 1 = s.val ∨ s.val + 1 = r.val := by
        rw [← adj, hr, hs]
        rcases h with h | h
        · exact Arc.adj ⟨same hr hs, h⟩
        · refine Adj.symm (Arc.adj ?_)
          exact ⟨same hs hr, h.symm⟩
      have mem (r : Fin 7) :
          r ∈ Finset.univ.filter (fun r => (f r).isLeft) ↔ ∃ p, f r = .inl p := by
        simp [Sum.isLeft_iff]
      have odd := cover (Finset.univ.filter fun r => (f r).isLeft) (by
        refine Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin 3)))
          (fun r => Sum.elim Prod.snd (fun _ => 0) (f r)) (by simp) fun r hr s hs h => ?_
        obtain ⟨p, hp⟩ := (mem r).1 hr
        obtain ⟨q, hq⟩ := (mem s).1 hs
        exact inj hp hq (by simpa [hp, hq] using h)) fun r s h => by
          rw [mem, mem]
          exact (indep r s h).imp (Or.resolve_right · fun ⟨p, h, h'⟩ => hH r p h h')
            (Or.resolve_right · fun ⟨p, h, h'⟩ => hH s p h h')
      obtain ⟨x, hx⟩ := (mem 1).1 (by rw [odd]; decide)
      obtain ⟨y, hy⟩ := (mem 3).1 (by rw [odd]; decide)
      obtain ⟨z, hz⟩ := (mem 5).1 (by rw [odd]; decide)
      rcases two_literals x.2 y.2 z.2 (fun h => absurd (inj hx hy h) (by decide))
        (fun h => absurd (inj hx hz h) (by decide)) (fun h => absurd (inj hy hz h) (by decide))
        with h | h | h
      · exact absurd (link hx hy h) (by decide)
      · exact absurd (link hx hz h) (by decide)
      · exact absurd (link hy hz h) (by decide)
  · have hr (r : Fin 7) : ∃ p, f r = .inr p := by
      rcases h : f r with p | p
      · exact (hV ⟨r, p, h⟩).elim
      · exact ⟨p, rfl⟩
    choose p hp using hr
    have hj : ∀ r, (p r).1 = (p 0).1 := along fun r s h => by
      have ha := arc_of_adj ((adj r s).2 (Or.inl h))
      rw [hp, hp] at ha
      exact ha.elim And.left fun h => h.1.symm
    have onto : Function.Surjective fun r => (p r).2 := Finite.injective_iff_surjective.1
      fun r s h => f.injective (by rw [hp, hp, Prod.ext ((hj r).trans (hj s).symm) h])
    have next {r s : Fin 7} (h : (p s).2 = (p r).2 + 1) : r.val + 1 = s.val ∨ s.val + 1 = r.val :=
      (adj r s).1 (by rw [hp, hp]; exact Arc.adj ⟨(hj r).trans (hj s).symm, h⟩)
    -- The first place has one neighbor on the path but two on the cycle.
    obtain ⟨x, hx⟩ := onto ((p 0).2 + 1)
    obtain ⟨y, hy⟩ := onto ((p 0).2 + 6)
    have back : ∀ a : Fin 7, a = a + 6 + 1 := by decide
    have hx1 : x = 1 := by have := next hx; omega
    have hy1 : y = 1 := by
      have := next (r := y) (s := 0) ((back _).trans (congrArg (· + 1) hy.symm))
      omega
    subst hx1 hy1
    exact absurd (add_left_cancel (hx.symm.trans hy)) (by decide)

/-! ### Colorings with four colors -/

-- The color of a cycle vertex by its distance along the cycle from the port of a true literal: that
-- port has color 2, and the colors 0 and 1 alternate on the others.
private def shade : Fin 7 → Fin 4 := ![2, 0, 1, 0, 1, 0, 1]

private theorem shade_step : ∀ d, shade d ≠ shade (d + 1) := by decide

private theorem shade_low : ∀ d, d ≠ 0 → shade d ≠ 2 ∧ shade d ≠ 3 := by decide

-- The colors of the vertices of a variable with truth value `v`: the anchor and the vertex of the
-- true literal have color 3.
private def truth (v : Bool) : Fin 3 → Fin 4 := ![if v then 2 else 3, if v then 3 else 2, 3]

private theorem truth_spec : ∀ v s : Bool, truth v 0 ≠ truth v 1 ∧
    (∀ b, truth v b = 2 ∨ truth v b = 3) ∧
    ∀ b, v = s → b ≠ (if s then 0 else 1) → truth v b = 3 := by decide

private theorem colorable_of_true {v : I → Bool} (h : ∀ j, ∃ t, v (lit j t).1 = (lit j t).2) :
    (gadgetGraph lit).Colorable 4 := by
  choose t ht using h
  let κ : Vertex I J → Fin 4 :=
    Sum.elim (fun p => truth (v p.1) p.2) fun q => shade (q.2 - place (t q.1))
  have key : ∀ x y, Arc lit x y → κ x ≠ κ y := by
    rintro (⟨i, b⟩ | ⟨j, a⟩) (⟨i', b'⟩ | ⟨j', a'⟩) h
    · obtain ⟨rfl, rfl, rfl⟩ := h
      exact (truth_spec _ true).1
    · exact h.elim
    · obtain ⟨-, hv, hs⟩ := truth_spec (v i') (lit j (t j)).2
      change shade (a - place (t j)) ≠ truth (v i') b'
      by_cases ha : a = place (t j)
      · obtain ⟨rfl, hb⟩ := h _ ((port_eq_some _ _).2 ha)
        rw [ha, sub_self, hs b' (ht j) hb]
        decide
      · obtain ⟨h2, h3⟩ := shade_low _ (sub_ne_zero.2 ha)
        rcases hv b' with h | h <;> rw [h] <;> assumption
    · obtain ⟨rfl, rfl⟩ := h
      change shade _ ≠ shade _
      rw [add_sub_right_comm]
      exact shade_step _
  exact ⟨Coloring.mk κ fun {x y} h =>
    (arc_of_adj h).elim (key x y) fun h => (key y x h).symm⟩

-- A color other than `x` and `y` is one of the two remaining colors.
private theorem forced : ∀ x y a b c : Fin 4, x ≠ y → a ≠ b → a ≠ x ∧ a ≠ y → b ≠ x ∧ b ≠ y →
    c ≠ x ∧ c ≠ y → c = a ∨ c = b := by decide

-- Read a variable as true when its anchor has the color of its literal vertex 1. This makes a
-- literal of the clause `j` true if the coloring is proper on a set `S` that contains the cycle of
-- `j` and the vertices of its variables.
private theorem literal_true {κ : Vertex I J → Fin 4} {S : Set (Vertex I J)}
    (hκ : ∀ x ∈ S, ∀ y ∈ S, Arc lit x y → κ x ≠ κ y) {j : J} (hj : ∀ a, .inr (j, a) ∈ S)
    (hi : ∀ t b, .inl ((lit j t).1, b) ∈ S) :
    ∃ t, decide (κ (.inl ((lit j t).1, 2)) = κ (.inl ((lit j t).1, 1))) = (lit j t).2 := by
  by_contra! hn
  let c (a : Fin 7) : Fin 4 := κ (.inr (j, a))
  have step (a : Fin 7) : c a ≠ c (a + 1) := hκ _ (hj a) _ (hj _) ⟨rfl, rfl⟩
  have pair (t : Fin 3) : κ (.inl ((lit j t).1, 0)) ≠ κ (.inl ((lit j t).1, 1)) :=
    hκ _ (hi t 0) _ (hi t 1) ⟨rfl, rfl, rfl⟩
  have hub {a : Fin 7} (ha : port a = none) (t b : Fin 3) : c a ≠ κ (.inl ((lit j t).1, b)) :=
    hκ _ (hj a) _ (hi t b) fun t' h => by simp [ha] at h
  -- The whole cycle uses only the colors of its vertices 5 and 6, which are hubs.
  have low (a : Fin 7) (t : Fin 3) (ha : port a = none ∨ port a = some t) :
      c a = c 5 ∨ c a = c 6 := by
    refine forced _ _ _ _ _ (pair t) (step 5) ⟨hub rfl t 0, hub rfl t 1⟩
      ⟨hub rfl t 0, hub rfl t 1⟩ ?_
    rcases ha with ha | ha
    · exact ⟨hub ha t 0, hub ha t 1⟩
    · have h (b : Fin 3) (hb : b ≠ if (lit j t).2 then 0 else 1) :
          c a ≠ κ (.inl ((lit j t).1, b)) := hκ _ (hj a) _ (hi t b) fun t' h => by
        obtain rfl : t = t' := Option.some.inj (ha.symm.trans h)
        exact ⟨rfl, hb⟩
      have h2 := h 2 (by split <;> decide)
      have hd := hn t
      cases hs : (lit j t).2 with
      | false =>
        simp only [hs, ne_eq, decide_eq_false_iff_not, not_not] at hd
        exact ⟨h 0 (by simp [hs]), hd ▸ h2⟩
      | true =>
        simp only [hs, ne_eq, decide_eq_true_eq] at hd
        have h5 (b : Fin 3) := (hub (a := 5) rfl t b).symm
        have h6 (b : Fin 3) := (hub (a := 6) rfl t b).symm
        refine ⟨?_, h 1 (by simp [hs])⟩
        rcases forced _ _ _ _ _ (step 5) (Ne.symm hd) ⟨h5 1, h6 1⟩ ⟨h5 2, h6 2⟩ ⟨h5 0, h6 0⟩
          with h | h
        · exact absurd h (pair t)
        · exact h ▸ h2
  have all (a : Fin 7) : c a = c 5 ∨ c a = c 6 := by
    cases h : port a with
    | none => exact low a 0 (Or.inl h)
    | some t => exact low a t (Or.inr h)
  have h0 := step 0; have h1 := step 1; have h2 := step 2; have h3 := step 3; have h4 := step 4
  have h5 := step 5; have h6 := step 6
  have a0 := all 0; have a1 := all 1; have a2 := all 2; have a3 := all 3; have a4 := all 4
  simp only [Fin.reduceAdd] at *
  grind

end Gadget

/-! ### The clauses of a 3-coloring -/

-- The variable `(u, c)` says that the vertex `u` has color `c`. The clause `(i, none)` says that
-- the vertex `i` has a color, and `(i, some c)` that the edge number `i` has an end whose color is
-- not `c`.
private abbrev Var := ℕ × Fin 3
private abbrev Clause := ℕ × Option (Fin 3)

-- `e i` are the ends of the edge number `i`, and `p i` tells whether there is such an edge. If
-- not, the literals 0 and 2 of `(i, some c)` are complementary.
private def lits (e : ℕ → ℕ × ℕ) (p : ℕ → Bool) : Clause → Fin 3 → Var × Bool
  | (i, none), t => ((i, t), true)
  | (i, some c), t => ((if t = 1 then (e i).2 else (e i).1, c), decide (t = 2) && !p i)

variable {e : ℕ → ℕ × ℕ} {p : ℕ → Bool}

private theorem lits_of_coloring {c : ℕ → Fin 3} (hc : ∀ i, p i → c (e i).1 ≠ c (e i).2)
    (j : Clause) : ∃ t, decide (c (lits e p j t).1.1 = (lits e p j t).1.2) = (lits e p j t).2 := by
  obtain ⟨i, _ | k⟩ := j
  · exact ⟨c i, by simp [lits]⟩
  · by_cases h : c (e i).1 = k
    · cases hp : p i with
      | false => exact ⟨2, by simp [lits, h, hp]⟩
      | true => exact ⟨1, by simpa [lits] using fun h' => hc i hp (h.trans h'.symm)⟩
    · exact ⟨0, by simp [lits, h]⟩

private theorem coloring_of_lits {L : ℕ} (hL : ∀ i, p i → i < L ∧ (e i).1 < L ∧ (e i).2 < L)
    {v : Var → Bool} (hv : ∀ j : Clause, j.1 < L → (j.2 = none ∨ p j.1) →
      ∃ t, v (lits e p j t).1 = (lits e p j t).2) :
    ∃ c : ℕ → Fin 3, ∀ i, p i → c (e i).1 ≠ c (e i).2 := by
  have pick (u : ℕ) : ∃ k, u < L → v (u, k) = true := by
    by_cases hu : u < L
    · obtain ⟨t, ht⟩ := hv (u, none) hu (Or.inl rfl)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => (hu h).elim⟩
  choose c hc using pick
  refine ⟨c, fun i hi h => ?_⟩
  obtain ⟨hl, h1, h2⟩ := hL i hi
  have h1 := hc _ h1
  have h2 := hc _ h2
  rw [h] at h1
  obtain ⟨t, ht⟩ := hv (i, some (c (e i).2)) hl (Or.inr hi)
  by_cases h' : t = 1 <;> simp [lits, h', hi, h1, h2] at ht

/-! ### The instance -/

-- The 9 variable vertices and 28 clause vertices of one index.
private abbrev Label := Fin 3 × Fin 3 ⊕ Option (Fin 3) × Fin 7

private def label : Label ≃ Fin 37 :=
  (finProdFinEquiv.sumCongr
    (((finSuccEquiv 3).symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv)).trans finSumFinEquiv

private def cell : ℕ × Label ≃ Vertex Var Clause :=
  (Equiv.prodSumDistrib _ _ _).trans
    ((Equiv.prodAssoc _ _ _).symm.sumCongr (Equiv.prodAssoc _ _ _).symm)

private def number : Vertex Var Clause ≃ ℕ :=
  (cell.symm.trans ((Equiv.refl ℕ).prodCongr label)).trans (Nat.divModEquiv 37).symm

private theorem number_cell (i : ℕ) (l : Label) : number (cell (i, l)) = i * 37 + label l := by
  simp [number]

private theorem number_lt {L : ℕ} {x : Vertex Var Clause} :
    number x < L * 37 ↔ (cell.symm x).1 < L := by
  obtain ⟨⟨i, l⟩, rfl⟩ := cell.surjective x
  have := (label l).isLt
  rw [number_cell, Equiv.symm_apply_apply]
  dsimp only
  omega

private noncomputable def vertices (L : ℕ) : List (Vertex Var Clause) :=
  (List.range L ×ˢ (Finset.univ : Finset Label).toList).map cell

open Classical in
private noncomputable def edges (e : ℕ → ℕ × ℕ) (p : ℕ → Bool) (L : ℕ) : List (ℕ × ℕ) :=
  ((vertices L ×ˢ vertices L).filter fun q => Arc (lits e p) q.1 q.2).map (Prod.map number number)

private noncomputable def output (e : ℕ → ℕ × ℕ) (p : ℕ → Bool) (L : ℕ) : GraphColoringInstance :=
  (L * 37, edges e p L, 4)

private theorem mem_edges {L u v : ℕ} : (u, v) ∈ edges e p L ↔
    (u < L * 37 ∧ v < L * 37) ∧ Arc (lits e p) (number.symm u) (number.symm v) := by
  have hm (x : Vertex Var Clause) : x ∈ vertices L ↔ number x < L * 37 := by
    rw [number_lt]
    simp [vertices, ← Equiv.eq_symm_apply, Prod.ext_iff]
  obtain ⟨x, rfl⟩ := number.surjective u
  obtain ⟨y, rfl⟩ := number.surjective v
  simp [edges, hm]

private theorem output_adj {L : ℕ} {u v : Fin (L * 37)} :
    (gadgetGraph (lits e p)).Adj (number.symm u) (number.symm v) ↔
      (Graph (output e p L)).Adj u v := by
  change _ ↔ (edgeGraph (L * 37) (edges e p L)).Adj u v
  simp [edgeGraph, gadgetGraph, mem_edges, Fin.ext_iff]

private theorem output_wellFormed (e : ℕ → ℕ × ℕ) (p : ℕ → Bool) (L : ℕ) :
    WellFormed (output e p L) := by
  have hn : (vertices L).Nodup :=
    (List.nodup_range.product (Finset.nodup_toList _)).map cell.injective
  refine ⟨⟨((hn.product hn).filter _).map (number.injective.prodMap number.injective), ?_⟩, rfl,
    fun h => no_path (lits e p) (h.trans ⟨⟨⟨fun u => number.symm u.val,
      number.symm.injective.comp Fin.val_injective⟩, output_adj⟩⟩)⟩
  rintro ⟨u, v⟩ h
  obtain ⟨⟨hu, hv⟩, h⟩ := mem_edges.1 h
  exact ⟨hu, hv, fun he => h.adj.ne (congrArg _ he), fun hr => h.asymm (mem_edges.1 hr).2⟩

private theorem output_colorable {L : ℕ} (hL : ∀ i, p i → i < L ∧ (e i).1 < L ∧ (e i).2 < L) :
    (Graph (output e p L)).Colorable 4 ↔ ∃ c : ℕ → Fin 3, ∀ i, p i → c (e i).1 ≠ c (e i).2 := by
  constructor
  · rintro ⟨C⟩
    let κ (x : Vertex Var Clause) : Fin 4 :=
      if h : number x < L * 37 then C ⟨number x, h⟩ else 0
    refine coloring_of_lits hL
      (v := fun q => decide (κ (.inl (q, 2)) = κ (.inl (q, 1)))) fun j hj hp => ?_
    refine literal_true (S := {x | number x < L * 37}) (fun x hx y hy h => ?_)
      (fun a => number_lt.2 hj) fun t b => number_lt.2 ?_
    · simp only [κ, show number x < L * 37 from hx, show number y < L * 37 from hy, dite_true]
      refine C.valid (output_adj.1 ?_)
      simpa only [Equiv.symm_apply_apply] using h.adj
    · change (lits e p j t).1.1 < L
      obtain ⟨i, _ | k⟩ := j
      · exact hj
      · obtain ⟨-, h1, h2⟩ := hL i (hp.resolve_left (by simp))
        by_cases h : t = 1 <;> simpa [lits, h]
  · rintro ⟨c, hc⟩
    obtain ⟨C⟩ := colorable_of_true (v := fun q : Var => decide (c q.1 = q.2)) (lits_of_coloring hc)
    exact ⟨Coloring.mk (fun u => C (number.symm u)) fun h => C.valid (output_adj.2 h)⟩

/-! ### Writing the instance in polynomial time -/

-- The ends of the edge number `i` in an encoded edge list, and whether there is one.
private def ends (w : List Bool) (i : ℕ) : ℕ × ℕ :=
  (decodeNat (firstFrame (frameAt (encodeNat i) w)),
    decodeNat (afterFrame (frameAt (encodeNat i) w)))

private def present (w : List Bool) (i : ℕ) : Bool := frameLt (encodeNat i) w

private theorem read_edge {es : List (ℕ × ℕ)} {i : ℕ} (h : present (bitEncode es) i) :
    ∃ hi : i < es.length, ends (bitEncode es) i = es[i] := by
  have hd := bitDecode_bitEncode es
  have hi : i < es.length := by simpa [present, frameLt_decode hd] using h
  have hf := decode_pair_fields (frameAt_decode hd (j := encodeNat i) (by simpa using hi))
  change some (ends (bitEncode es) i).1 = _ ∧ some (ends (bitEncode es) i).2 = _ at hf
  exact ⟨hi, by simpa [Prod.ext_iff] using hf⟩

-- Finitely many outputs in a row.
private theorem polyList {α : Type*} {f : α → List Bool → List Bool}
    (hf : ∀ a, IsPolyTime (f a)) : ∀ l : List α, IsPolyTime fun x => l.flatMap fun a => f a x
  | [] => polyConst []
  | a :: l => by simpa only [List.flatMap_cons] using polyAppend (hf a) (polyList hf l)

open Classical in
private theorem encode_edges (e : ℕ → ℕ × ℕ) (p : ℕ → Bool) (L : ℕ) : bitEncode (edges e p L) =
    (List.range L).flatMap fun i => (Finset.univ : Finset Label).toList.flatMap fun l =>
      (List.range L).flatMap fun j => (Finset.univ : Finset Label).toList.flatMap fun l' =>
        if decide (Arc (lits e p) (cell (i, l)) (cell (j, l'))) then
          delimit (delimit (bitEncode (i * 37 + label l)) ++ bitEncode (j * 37 + label l'))
        else [] := by
  have hf {α : Type} (l : List α) (q : α → Prop) (g : α → List Bool) :
      (l.filter fun a => q a).flatMap g = l.flatMap fun a => if decide (q a) then g a else [] := by
    induction l with
    | nil => rfl
    | cons a l ih => by_cases h : q a <;> simp [h, ih]
  rw [edges, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_map, hf]
  simp only [vertices, SProd.sprod, List.product, List.flatMap_map, List.flatMap_assoc,
    List.map_flatMap, List.map_map, Function.comp_apply, Prod.map_apply, number_cell]
  rfl

open Classical in
private theorem polyArc {w : List Bool → List Bool} {i j : List Bool → ℕ} (hw : IsPolyTime w)
    (hi : PolyCount i) (hj : PolyCount j) (l l' : Label) : IsPolyTime fun s =>
      decide (Arc (lits (ends (w s)) (present (w s))) (cell (i s, l)) (cell (j s, l'))) := by
  have const (b : Bool) : IsPolyTime (fun _ : List Bool => b) :=
    polyDecode (polyConst (bitEncode b))
  have both {a b : List Bool → Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime fun s => a s && b s := IsPolyTime.combine Bool.and ha hb
  have same := hi.eq hj
  rcases l with ⟨c, b⟩ | ⟨k, a⟩ <;> rcases l' with ⟨c', b'⟩ | ⟨k', a'⟩
  · convert both same (const (decide (c = c' ∧ b = 0 ∧ b' = 1))) using 2 with s
    simp [cell, Arc, and_assoc]
  · convert const false using 2
    exact decide_eq_false id
  · cases ha : port a with
    | none =>
      convert const true using 2
      simp [cell, Arc, ha]
    | some t =>
      rcases k with _ | c
      · convert both same (const (decide (c' = t ∧ b' ≠ 0))) using 2 with s
        simp [cell, Arc, ha, lits, and_assoc, eq_comm]
      · have hp := polyFrameAt hi.binary hw
        have hend : IsPolyTime fun s =>
            decide (j s = if t = 1 then (ends (w s) (i s)).2 else (ends (w s) (i s)).1) := by
          have h1 := polyNatEq hj.binary (hp.comp polyFirstFrame)
          have h2 := polyNatEq hj.binary (hp.comp polyAfterFrame)
          simp only [BinaryNatEncoding.bitEncode_nat, decode_encodeNat] at h1 h2
          split
          · exact h2
          · exact h1
        convert both (both hend (const (decide (c' = c)))) (polyIteB (polyFrameLt hi.binary hw)
          (const (decide (b' ≠ 1))) (const (decide (b' ≠ if t = 2 then 0 else 1)))) using 2 with s
        rw [Bool.eq_iff_iff]
        by_cases h : frameLt (encodeNat (i s)) (w s) <;>
          simp [cell, Arc, ha, lits, present, h, and_assoc]
  · convert both same (const (decide (k = k' ∧ a' = a + 1))) using 2 with s
    simp [cell, Arc, and_assoc]

private theorem polyEdges {w : List Bool → List Bool} {L : List Bool → ℕ} (hw : IsPolyTime w)
    (hL : PolyCount L) :
    IsPolyTime fun z => bitEncode (edges (ends (w z)) (present (w z)) (L z)) := by
  simp only [encode_edges]
  refine polyFlatMapRange hL (polyList (fun l => ?_) _)
  refine polyFlatMapRange (n := fun s => L (afterFrame s)) (polyAfterFrame.comp hL)
    (polyList (fun l' => ?_) _)
  have hi : PolyCount fun s => (firstFrame (afterFrame s)).length :=
    PolyCount.length (polyAfterFrame.comp polyFirstFrame)
  have hj : PolyCount fun s => (firstFrame s).length := PolyCount.length polyFirstFrame
  exact polyIte (polyArc ((polyAfterFrame.comp polyAfterFrame).comp hw) hi hj _ _)
    ((polyPack ((hi.mul (.const 37)).add (.const (label l))).binary
      ((hj.mul (.const 37)).add (.const (label l'))).binary).comp polyDelimit) (polyConst [])

private noncomputable def build (z : List Bool) : List Bool :=
  let w := firstFrame (afterFrame (convF z))
  bitEncode (output (ends w) (present w) (z.length + w.length))

private theorem polyBuild : IsPolyTime build :=
  have hw := (isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame
  have hL := (PolyCount.length (polyDecode polyEncode)).add (PolyCount.length hw)
  polyPack (hL.mul (.const 37)).binary
    (polyPack (polyEdges hw hL) (polyConst (bitEncode (4 : ℕ))))

/-! ### The reduction -/

/-- **SAT reduces to 4-COLORABILITY OF P7-FREE GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4]; Huang (2016). -/
public theorem satDec_polyManyOneRed_fourColorabilityP7Free :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec fourColorabilityP7FreeDec := by
  refine ⟨build ∘ reduceCol, isPolyTime_reduceCol.comp polyBuild, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hg := (gad_good n es n le_rfl hb').2
  have hw : firstFrame (afterFrame (convF (encodeE n es))) = bitEncode (gad n es) := by
    rw [convF_encodeE]
    change firstFrame (afterFrame (delimit (bitEncode (n + 3 * es.length)) ++
      (delimit (bitEncode (gad n es)) ++ bitEncode (3 : ℕ)))) = _
    rw [afterFrame_delimit, firstFrame_delimit]
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, Bool.eq_iff_iff,
    col3Dec_encodeE_eq_true, and_iff_right hb', ← colorable_target_iff hb]
  simp only [build, hw, fourColorabilityP7FreeDec, bitDecode_bitEncode, decide_eq_true_eq,
    output_wellFormed, true_and]
  refine Iff.trans ?_ (output_colorable fun i hi => ?_).symm
  · change (edgeGraph (n + 3 * es.length) (gad n es)).Colorable 3 ↔ _
    rw [colorable_iff_exists_colProper fun e he =>
      ⟨(hg e he).2.1, (hg e he).2.2.1, (hg e he).2.2.2.1⟩]
    refine exists_congr fun c => ⟨fun h i hi => ?_, fun h e he => ?_⟩
    · obtain ⟨hi, he⟩ := read_edge hi
      exact he ▸ h _ (List.getElem_mem hi)
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
      have hp : present (bitEncode (gad n es)) i := by
        simpa [present, frameLt_decode (bitDecode_bitEncode _)] using hi
      exact (read_edge hp).2 ▸ h i hp
  · -- The unary encoding is longer than `n`, and there are at least `3 * es.length` edges.
    obtain ⟨hi, he⟩ := read_edge hi
    obtain ⟨-, h1, h2, -⟩ := hg _ (List.getElem_mem hi)
    have hz : n < (encodeE n es).length := by simp [encodeE_eq]
    have hm : ∀ c, 3 * es.length ≤ (gad c es).length := by
      clear * -
      induction es with
      | nil => simp
      | cons e es ih => intro c; have := ih (c + 3); simp [gad, gadget]; omega
    have hm := hm n
    have hl := decoded_list_length_le (bitDecode_bitEncode (gad n es))
    rw [he]
    omega

end MetaMathlibExt.Complexity.NPComplete.FourColorabilityP7Free
