/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DirectedSteinerTreePlanarAcyclicDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# SAT reduces to DIRECTED STEINER TREE in planar acyclic graphs with equal weights

A dense CNF formula is written on a board of cells, one column for each literal of each variable
and one row for each clause. The board is a digraph on the points of an integer lattice.

## Counting

Every terminal other than the source needs an incoming arc of its own. Some terminals, the gates,
receive arcs only from points of their own that are no terminals, their options. The bound is the
number of terminals plus the number of gates, so a solution enters exactly one option of every gate
and nothing else besides the terminals (`Network`).

## Cells

The gate `z` of a cell has the options `p₁, p₂, p₃, p₄`. They stand for the four values of a
horizontal signal `a` and a vertical signal `b` that cross in the cell, in the cyclic order
`(0,0), (0,1), (1,1), (1,0)`. So the options on each side of the cell share the value of one
signal: `a = 0` on the left, `b = 1` above, `a = 1` on the right and `b = 0` below. A terminal
between two cells of a column receives arcs from the lower side of the upper cell and the upper
side of the lower cell, hence on the way down `b` can only change from off to on. Between two cells
of a row, the terminals `l` and `r` and a gate `Q` with the options `g₁, g₂` have the effect that on
the way to the right `a` can only change from on to off. The signal `a` is off at the left end and
has to be on at the right end of every row.

A half-cell can be merged: with a merged upper half, `p₃` is missing and `p₂` also has an arc to
`r`, so that `a` leaves the cell switched on whenever `b = 1`. In the same way a merged lower half
switches `a` on whenever `b = 0`. So a board has a solution exactly when there are signals `b`, one
for each column, that on the way down only change from off to on, such that every row has a cell
whose upper half is merged and in which `b = 1`, or whose lower half is merged and in which `b = 0`
(`Board.signals_of_feasible`, `Board.feasible_of_signals`).

The columns of the literals `x` and `¬x` are neighbours. The first rows of the board say `x ∨ ¬x`,
the last ones that `x` and `¬x` are not both true, and the clauses lie in between. Since the
signals are never switched off, exactly one of the two columns is on in the rows of the clauses
(`Formula`).

## Supply lines and the drawing

Every option also needs an arc from a terminal. The supply line `H, H', {g₁, g₂}, Q` between two
columns crosses the horizontal signals at the gates `Q` and feeds the options next to it through
`e`, `d` and `i`. This is the block of six columns and four rows of lattice points that is repeated
over the board:

```
d   H   e   i   f   .
.   H'  .   .   p₂  p₃
g₁  .   g₂  l   z   r
.   Q   .   .   p₁  p₄
```

Here `f` is the terminal between a cell and the cell above it. The first row of the board is a path
from the source that feeds all supply lines. All arcs join points at distance at most one in each
coordinate, and no unit square contains both of its diagonals, so the drawing is planar
(`Drawing`). A rank that grows along the arcs excludes directed cycles (`Board.rank`).

The arcs are given by a finite table of rules (`Layout.rules`). The instance is written by a scan of
all lattice points of the board that tests every rule at every point, which takes polynomial time
(`Writer`).

The reduction is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedSteinerTreePlanarAcyclic

namespace Network

/-! ### Counting the arcs of a solution -/

/-- A rank that grows along every arc grows along every directed path. -/
private theorem rank_lt_of_transGen {A : List (ℕ × ℕ)} {rk : ℕ → ℕ}
    (h : ∀ u v, (u, v) ∈ A → rk u < rk v) {u v : ℕ} (p : Relation.TransGen (ArcRel A) u v) :
    rk u < rk v := by
  simpa only [Relation.transGen_eq_self] using Relation.TransGen.lift (p := (· < ·)) rk h _ _ p

/-- Each vertex reached from the source is the source or the head of a chosen arc whose tail is
the source or again a head. -/
private theorem head_of_reach {A : List (ℕ × ℕ)} {s t : ℕ}
    (h : Relation.ReflTransGen (ArcRel A) s t) (hst : t ≠ s) :
    ∃ u, (u, t) ∈ A ∧ (u = s ∨ u ∈ A.map Prod.snd) := by
  cases h with
  | refl => exact absurd rfl hst
  | @tail u _ h₁ h₂ =>
    refine ⟨u, h₂, ?_⟩
    cases h₁ with
    | refl => exact Or.inl rfl
    | tail _ h₃ => exact Or.inr (List.mem_map.mpr ⟨_, h₃, rfl⟩)

/-- Counting argument. Let `T` be the terminals and let `D ⊆ T`. Suppose that the in-neighbours of
the vertices of `D` are neither terminals nor the source, that each of them is an in-neighbour of
only one vertex of `D`, and that a solution has at most `|T| + |D|` arcs. Then the source and the
set `S` of the heads of its arcs contain an in-neighbour of every terminal, and `S` contains only
one in-neighbour of each vertex of `D`. -/
private theorem heads_of_feasible {A A' : List (ℕ × ℕ)} {T D : List ℕ} {s : ℕ}
    (hA : A'.Sublist A) (hT : T.Nodup) (hD : D.Nodup) (hDT : ∀ d ∈ D, d ∈ T) (hs : s ∉ T)
    (hlen : A'.length ≤ T.length + D.length)
    (hreach : ∀ t ∈ T, Relation.ReflTransGen (ArcRel A') s t)
    (hopt : ∀ u, ∀ d ∈ D, (u, d) ∈ A → u ∉ T ∧ u ≠ s)
    (hown : ∀ u, ∀ d ∈ D, ∀ d' ∈ D, (u, d) ∈ A → (u, d') ∈ A → d = d') :
    ∃ S : ℕ → Prop, (∀ t ∈ T, ∃ u, (u, t) ∈ A ∧ (u = s ∨ S u)) ∧
      ∀ u v, ∀ d ∈ D, (u, d) ∈ A → (v, d) ∈ A → S u → S v → u = v := by
  classical
  have hpred (t : ℕ) (ht : t ∈ T) : ∃ u, (u, t) ∈ A ∧ (u = s ∨ u ∈ A'.map Prod.snd) := by
    obtain ⟨u, hu, hu'⟩ := head_of_reach (hreach t ht) (fun h => hs (h ▸ ht))
    exact ⟨u, hA.subset hu, hu'⟩
  refine ⟨fun u => u ∈ A'.map Prod.snd, hpred, ?_⟩
  choose! f hf using hpred
  have hfS (d : ℕ) (hd : d ∈ D) : f d ∈ A'.map Prod.snd :=
    (hf d (hDT d hd)).2.resolve_left (hopt _ d hd (hf d (hDT d hd)).1).2
  let S := (A'.map Prod.snd).toFinset
  let K := T.toFinset ∪ D.toFinset.image f
  have hKS : K ⊆ S := by
    intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · have ht := List.mem_toFinset.mp h
      cases hreach u ht with
      | refl => exact absurd ht hs
      | tail _ h₂ => exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, h₂, rfl⟩)
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
      exact List.mem_toFinset.mpr (hfS d (List.mem_toFinset.mp hd))
  have hdisj : Disjoint T.toFinset (D.toFinset.image f) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hu'
    have hd := List.mem_toFinset.mp hd
    exact (hopt _ d hd (hf d (hDT d hd)).1).1 (List.mem_toFinset.mp hu)
  have hinj : Set.InjOn f (D.toFinset : Set ℕ) := by
    intro d hd d' hd' h
    have hd := List.mem_toFinset.mp (Finset.mem_coe.mp hd)
    have hd' := List.mem_toFinset.mp (Finset.mem_coe.mp hd')
    exact hown (f d) d hd d' hd' (hf d (hDT d hd)).1 (h ▸ (hf d' (hDT d' hd')).1)
  have hcard : S.card ≤ K.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj,
      List.toFinset_card_of_nodup hT, List.toFinset_card_of_nodup hD]
    exact (List.toFinset_card_le _).trans (by simpa using hlen)
  have hSK := Finset.eq_of_subset_of_card_le hKS hcard
  have huniq (u d : ℕ) (hd : d ∈ D) (hu : (u, d) ∈ A) (hS : u ∈ A'.map Prod.snd) : u = f d := by
    have hu' : u ∈ K := hSK ▸ List.mem_toFinset.mpr hS
    rcases Finset.mem_union.mp hu' with h | h
    · exact absurd (List.mem_toFinset.mp h) (hopt u d hd hu).1
    · obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp h
      have hd' := List.mem_toFinset.mp hd'
      rw [hown _ d hd d' hd' hu (hf d' (hDT d' hd')).1]
  intro u v d hd hu hv hSu hSv
  rw [huniq u d hd hu hSu, huniq v d hd hv hSv]

/-- Conversely, choose a vertex `f d` for every `d ∈ D`. If every terminal and every chosen vertex
has an in-neighbour among the source, the terminals and the chosen vertices, and a rank grows along
every arc, then one incoming arc for each of them is a solution within the budget. -/
private theorem feasible_of_choice {A : List (ℕ × ℕ)} {T D : List ℕ} {s : ℕ} {rk f : ℕ → ℕ}
    (hA : A.Nodup) (hrk : ∀ u v, (u, v) ∈ A → rk u < rk v)
    (hpar : ∀ v, v ∈ T ∨ v ∈ D.map f → ∃ u, (u, v) ∈ A ∧ (u = s ∨ u ∈ T ∨ u ∈ D.map f)) :
    ∃ A' : List (ℕ × ℕ), A'.Sublist A ∧ A'.length ≤ T.length + D.length ∧
      ∀ t ∈ T, Relation.ReflTransGen (ArcRel A') s t := by
  classical
  choose! p hp using hpar
  let A' := A.filter fun e => decide ((e.2 ∈ T ∨ e.2 ∈ D.map f) ∧ e.1 = p e.2)
  have hmem (v : ℕ) (hv : v ∈ T ∨ v ∈ D.map f) : (p v, v) ∈ A' :=
    List.mem_filter.mpr ⟨(hp v hv).1, by simpa using hv⟩
  refine ⟨A', List.filter_sublist, ?_, ?_⟩
  · have hnd : (A'.map Prod.snd).Nodup := by
      refine List.Nodup.map_on ?_ (hA.filter _)
      rintro ⟨a, b⟩ h ⟨a', b'⟩ h' (rfl : b = b')
      have h₁ := (List.mem_filter.mp h).2
      have h₂ := (List.mem_filter.mp h').2
      simp only [decide_eq_true_eq] at h₁ h₂
      rw [h₁.2, h₂.2]
    have hsub : A'.map Prod.snd ⊆ T ++ D.map f := by
      intro v hv
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
      have h₁ := (List.mem_filter.mp he).2
      simp only [decide_eq_true_eq] at h₁
      exact List.mem_append.mpr h₁.1
    simpa using (hnd.subperm hsub).length_le
  · have key (n : ℕ) : ∀ v, rk v = n → v ∈ T ∨ v ∈ D.map f →
        Relation.ReflTransGen (ArcRel A') s v := by
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro v hv hvT
        obtain ⟨h₁, h₂⟩ := hp v hvT
        have hlt := hrk _ _ h₁
        refine Relation.ReflTransGen.tail ?_ (hmem v hvT)
        rcases h₂ with h | h
        · rw [h]
        · exact ih _ (hv ▸ hlt) _ rfl h
    exact fun t ht => key _ t rfl (Or.inl ht)

end Network

namespace Drawing

/-! ### Planar drawings on the lattice -/

/-- A lattice point as a point of the plane. -/
private def pt (p : ℕ × ℕ) : ℝ × ℝ := (p.1, p.2)

private theorem pt_injective : Function.Injective pt := fun p q h => by
  simpa [pt, Prod.ext_iff] using h

/-- The four kinds of segments between different lattice points at distance at most one in each
coordinate, by their first end: right, down, and the two diagonals of a unit square. -/
private inductive Step : ℕ × ℕ → ℕ × ℕ → Prop
  | right (a b : ℕ) : Step (a, b) (a + 1, b)
  | down (a b : ℕ) : Step (a, b) (a, b + 1)
  | fall (a b : ℕ) : Step (a, b) (a + 1, b + 1)
  | rise (a b : ℕ) : Step (a + 1, b) (a, b + 1)

/-- The segments from `p` to `q` and from `r` to `s` are the two diagonals of one unit square. -/
private def Crossed (p q r s : ℕ × ℕ) : Prop :=
  ∃ a b, (p = (a, b) ∧ q = (a + 1, b + 1) ∧ r = (a + 1, b) ∧ s = (a, b + 1)) ∨
    (r = (a, b) ∧ s = (a + 1, b + 1) ∧ p = (a + 1, b) ∧ q = (a, b + 1))

/-- A point inside one step that lies on another step forces the two steps to be equal or to be the
two diagonals of one unit square. -/
private theorem step_meet {p q r s : ℕ × ℕ} (h : Step p q) (h' : Step r s) {t u : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hx : (p.1 : ℝ) + t * (q.1 - p.1) = r.1 + u * (s.1 - r.1))
    (hy : (p.2 : ℝ) + t * (q.2 - p.2) = r.2 + u * (s.2 - r.2)) :
    (p = r ∧ q = s) ∨ Crossed p q r s := by
  have key (m n : ℕ) (h₁ : (m : ℝ) < n + 1) (h₂ : (n : ℝ) < m + 1) : m = n := by
    have h₁ : m < n + 1 := by exact_mod_cast h₁
    have h₂ : n < m + 1 := by exact_mod_cast h₂
    omega
  have frac (m : ℤ) (h₁ : 0 < (m : ℝ)) (h₂ : (m : ℝ) < 1) : False := by
    have h₁ : (0 : ℤ) < m := by exact_mod_cast h₁
    have h₂ : m < 1 := by exact_mod_cast h₂
    omega
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    rcases h' with ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ <;> push_cast at hx hy
  · obtain rfl := key a c (by linarith) (by linarith)
    obtain rfl := key b d (by linarith) (by linarith)
    exact Or.inl ⟨rfl, rfl⟩
  · exact (frac (c - a) (by push_cast; linarith) (by push_cast; linarith)).elim
  · exact (frac (c + b - d - a) (by push_cast; linarith) (by push_cast; linarith)).elim
  · exact (frac (c + 1 - b + d - a) (by push_cast; linarith) (by push_cast; linarith)).elim
  · exact (frac (d - b) (by push_cast; linarith) (by push_cast; linarith)).elim
  · obtain rfl := key a c (by linarith) (by linarith)
    obtain rfl := key b d (by linarith) (by linarith)
    exact Or.inl ⟨rfl, rfl⟩
  · exact (frac (d + a - c - b) (by push_cast; linarith) (by push_cast; linarith)).elim
  · exact (frac (d + c + 1 - a - b) (by push_cast; linarith) (by push_cast; linarith)).elim
  · exact (frac (d - b) (by push_cast; linarith) (by push_cast; linarith)).elim
  · exact (frac (c - a) (by push_cast; linarith) (by push_cast; linarith)).elim
  · obtain rfl := key a c (by linarith) (by linarith)
    obtain rfl := key b d (by linarith) (by linarith)
    exact Or.inl ⟨rfl, rfl⟩
  · obtain rfl := key a c (by linarith) (by linarith)
    obtain rfl := key b d (by linarith) (by linarith)
    exact Or.inr ⟨a, b, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · exact (frac (d - b) (by push_cast; linarith) (by push_cast; linarith)).elim
  · exact (frac (a + 1 - c) (by push_cast; linarith) (by push_cast; linarith)).elim
  · obtain rfl := key a c (by linarith) (by linarith)
    obtain rfl := key b d (by linarith) (by linarith)
    exact Or.inr ⟨a, b, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
  · obtain rfl := key a c (by linarith) (by linarith)
    obtain rfl := key b d (by linarith) (by linarith)
    exact Or.inl ⟨rfl, rfl⟩

/-- Two different steps that are not the diagonals of one unit square meet at most in a common
end. -/
private theorem step_inter {p q r s : ℕ × ℕ} (h : Step p q) (h' : Step r s)
    (hne : ¬(p = r ∧ q = s)) (hc : ¬Crossed p q r s) :
    SimpleGraph.Segment (pt p) (pt q) ∩ SimpleGraph.Segment (pt r) (pt s) ⊆
      ({pt p, pt q} : Set (ℝ × ℝ)) ∩ {pt r, pt s} := by
  rintro z ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨u, hu₀, hu₁, hx', hy'⟩⟩
  have ends {p q : ℕ × ℕ} {t : ℝ} (hx : z.1 = (pt p).1 + t * ((pt q).1 - (pt p).1))
      (hy : z.2 = (pt p).2 + t * ((pt q).2 - (pt p).2)) (ht : t = 0 ∨ t = 1) :
      z ∈ ({pt p, pt q} : Set (ℝ × ℝ)) := by
    rcases ht with rfl | rfl
    · exact Or.inl (Prod.ext (by rw [hx]; ring) (by rw [hy]; ring))
    · exact Or.inr (Prod.ext (by rw [hx]; ring) (by rw [hy]; ring))
  have inside {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (h : ¬(t = 0 ∨ t = 1)) : 0 < t ∧ t < 1 := by
    rw [not_or] at h
    exact ⟨lt_of_le_of_ne h₀ (Ne.symm h.1), lt_of_le_of_ne h₁ h.2⟩
  refine ⟨ends hx hy ?_, ends hx' hy' ?_⟩
  · by_contra ht
    obtain ⟨h₀, h₁⟩ := inside ht₀ ht₁ ht
    exact (step_meet h h' h₀ h₁ hu₀ hu₁ (hx.symm.trans hx') (hy.symm.trans hy')).elim hne hc
  · by_contra ht
    obtain ⟨h₀, h₁⟩ := inside hu₀ hu₁ ht
    rcases step_meet h' h h₀ h₁ ht₀ ht₁ (hx'.symm.trans hx) (hy'.symm.trans hy) with h₂ | h₂
    · exact hne ⟨h₂.1.symm, h₂.2.symm⟩
    · obtain ⟨a, b, h₂ | h₂⟩ := h₂
      · exact hc ⟨a, b, Or.inr h₂⟩
      · exact hc ⟨a, b, Or.inl h₂⟩

/-- **Lattice drawings.** Place the vertices of a graph at distinct lattice points so that every
edge is a side or a diagonal of a unit square, and no unit square contains both of its diagonals.
Then the graph is planar. -/
private theorem isPlanar_of_steps {V : Type*} {G : SimpleGraph V} (f : V → ℕ × ℕ)
    (hf : Function.Injective f) (hG : ∀ v w, G.Adj v w → (Step (f v) (f w) ∨ Step (f w) (f v)))
    (hcross : ∀ v w x y a b, G.Adj v w → G.Adj x y → f v = (a, b) → f w = (a + 1, b + 1) →
      f x = (a + 1, b) → f y = (a, b + 1) → False) : G.IsPlanar := by
  -- Every edge is a step in one of its two directions.
  have orient {v w : V} (h : G.Adj v w) {z : ℝ × ℝ}
      (hz : z ∈ SimpleGraph.Segment (pt (f v)) (pt (f w))) : ∃ a b, G.Adj a b ∧
        Step (f a) (f b) ∧ ({a, b} : Set V) = {v, w} ∧
          z ∈ SimpleGraph.Segment (pt (f a)) (pt (f b)) := by
    rcases hG v w h with hs | hs
    · exact ⟨v, w, h, hs, rfl, hz⟩
    · obtain ⟨t, h₀, h₁, hx, hy⟩ := hz
      exact ⟨w, v, h.symm, hs, Set.pair_comm w v, 1 - t, sub_nonneg.mpr h₁, sub_le_self 1 h₀,
        hx.trans (by ring), hy.trans (by ring)⟩
  refine Or.inr ⟨fun v => pt (f v), pt_injective.comp hf,
    fun v w h he => h.ne (hf (pt_injective he)), ?_⟩
  rintro v w x y h h' hne z ⟨hz, hz'⟩
  obtain ⟨a, b, hab, hs, he, hz⟩ := orient h hz
  obtain ⟨c, d, hcd, hs', he', hz'⟩ := orient h' hz'
  rw [← he, ← he'] at hne
  have key := step_inter hs hs' (fun ⟨h₁, h₂⟩ => hne (by rw [hf h₁, hf h₂])) (by
    rintro ⟨i, j, ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩⟩
    · exact hcross a b c d i j hab hcd h₁ h₂ h₃ h₄
    · exact hcross c d a b i j hcd hab h₁ h₂ h₃ h₄) ⟨hz, hz'⟩
  have image {a b v w : V} (h : ({a, b} : Set V) = {v, w}) :
      ({pt (f a), pt (f b)} : Set (ℝ × ℝ)) = {pt (f v), pt (f w)} := by
    simpa only [Set.image_pair] using congrArg (Set.image fun v => pt (f v)) h
  rwa [image he, image he'] at key

end Drawing

namespace Layout

/-! ### Boards -/

/-- The eight neighbours of a lattice point; the first coordinate grows to the right (east) and
the second one downwards (south). -/
private inductive Dir | n | s | w | e | nw | ne | sw | se
  deriving DecidableEq

private def Dir.x : Dir → ℕ → ℕ
  | .n, x | .s, x => x
  | .w, x | .nw, x | .sw, x => x - 1
  | .e, x | .ne, x | .se, x => x + 1

private def Dir.y : Dir → ℕ → ℕ
  | .w, y | .e, y => y
  | .n, y | .nw, y | .ne, y => y - 1
  | .s, y | .sw, y | .se, y => y + 1

/-- A board has cells in columns `1, …, cols` and rows `0, …, rows - 1`. The flags record whether
the upper and the lower half of a cell are merged. -/
private structure Board where
  cols : ℕ
  rows : ℕ
  top : ℕ → ℕ → Bool
  bot : ℕ → ℕ → Bool

/-- Conditions on the column index of a block. -/
private inductive InCol | any | pos | cell
  deriving DecidableEq

/-- Conditions on the row index of a block. -/
private inductive InRow | any | first | pos | mid
  deriving DecidableEq

/-- Conditions on the flags of a cell. -/
private inductive Flag | any | top | topOff | bot | botOff | botOffAbove
  deriving DecidableEq

/-- In every block that meets the conditions, the point in column `r` and row `q` receives an arc
from its neighbour in direction `d`. -/
private structure Rule where
  r : ℕ
  q : ℕ
  d : Dir
  col : InCol
  row : InRow
  flag : Flag
  deriving DecidableEq

/-- The rules for all arcs of a board. -/
private def rules : List Rule :=
  -- the top row, a directed path from the source
  [⟨0, 0, .w, .pos, .first, .any⟩, ⟨1, 0, .w, .any, .first, .any⟩,
    ⟨2, 0, .w, .any, .first, .any⟩, ⟨3, 0, .w, .any, .first, .any⟩,
    ⟨4, 0, .w, .any, .first, .any⟩, ⟨5, 0, .w, .any, .first, .any⟩,
    -- the supply line between two cells: branches in row 0, then the gate and its two options
    ⟨1, 0, .n, .pos, .pos, .any⟩, ⟨0, 0, .e, .pos, .pos, .any⟩, ⟨2, 0, .w, .pos, .pos, .any⟩,
    ⟨3, 0, .w, .pos, .pos, .any⟩, ⟨1, 1, .n, .pos, .any, .any⟩, ⟨0, 2, .ne, .pos, .any, .any⟩,
    ⟨2, 2, .nw, .pos, .any, .any⟩, ⟨1, 3, .nw, .pos, .any, .any⟩, ⟨1, 3, .ne, .pos, .any, .any⟩,
    -- the four options of a cell and its gate
    ⟨4, 1, .nw, .pos, .any, .any⟩, ⟨5, 1, .ne, .pos, .any, .topOff⟩,
    ⟨4, 3, .sw, .pos, .any, .any⟩, ⟨5, 3, .se, .pos, .any, .botOff⟩,
    ⟨4, 2, .n, .pos, .any, .any⟩, ⟨4, 2, .s, .pos, .any, .any⟩,
    ⟨4, 2, .ne, .pos, .any, .topOff⟩, ⟨4, 2, .se, .pos, .any, .botOff⟩,
    -- the terminal on the left of a cell
    ⟨3, 2, .w, .pos, .any, .any⟩, ⟨3, 2, .ne, .cell, .any, .any⟩, ⟨3, 2, .se, .cell, .any, .any⟩,
    -- the terminal on the right of a cell
    ⟨5, 2, .e, .any, .any, .any⟩, ⟨5, 2, .nw, .pos, .any, .top⟩, ⟨5, 2, .n, .pos, .any, .topOff⟩,
    ⟨5, 2, .sw, .pos, .any, .bot⟩, ⟨5, 2, .s, .pos, .any, .botOff⟩,
    -- the terminal between a cell and the cell above it
    ⟨4, 0, .n, .pos, .mid, .any⟩, ⟨4, 0, .s, .pos, .mid, .any⟩,
    ⟨4, 0, .ne, .pos, .mid, .botOffAbove⟩, ⟨4, 0, .se, .pos, .mid, .topOff⟩]

namespace Board

variable (g : Board)

private def width : ℕ := 6 * g.cols + 10
private def height : ℕ := 4 * g.rows + 1
private def size : ℕ := g.height * g.width

/-- The number of the lattice point `(x, y)`. -/
private def code (x y : ℕ) : ℕ := y * g.width + x

private def inCol (c : ℕ) : InCol → Bool
  | .any => true
  | .pos => decide (0 < c)
  | .cell => decide (0 < c) && decide (c ≤ g.cols)

private def inRow (j : ℕ) : InRow → Bool
  | .any => true
  | .first => decide (j < 1)
  | .pos => decide (0 < j)
  | .mid => decide (0 < j) && decide (j < g.rows)

private def flagged (c j : ℕ) : Flag → Bool
  | .any => true
  | .top => g.top c j
  | .topOff => !g.top c j
  | .bot => g.bot c j
  | .botOff => !g.bot c j
  | .botOffAbove => !g.bot c (j - 1)

/-- Whether a rule applies to the point `(x, y)`. -/
private def applies (x y : ℕ) (ρ : Rule) : Bool :=
  (decide (x % 6 = ρ.r) && decide (y % 4 = ρ.q)) &&
    (g.inCol (x / 6) ρ.col && (g.inRow (y / 4) ρ.row && g.flagged (x / 6) (y / 4) ρ.flag))

private def arcs : List (ℕ × ℕ) :=
  (List.range g.size).flatMap fun v =>
    (rules.filter (g.applies (v % g.width) (v / g.width))).map fun ρ =>
      (g.code (ρ.d.x (v % g.width)) (ρ.d.y (v / g.width)), v)

/-- The points that a solution has to reach. -/
private def GoalAt (x y : ℕ) : Prop :=
  y = 0 ∧ 0 < x ∨ x % 6 = 5 ∧ y % 4 = 2 ∨
    0 < x / 6 ∧ (y % 4 = 0 ∧ 0 < y ∧ (x % 6 < 4 ∨ x % 6 = 4 ∧ y / 4 < g.rows) ∨
      x % 6 = 1 ∧ (y % 4 = 1 ∨ y % 4 = 3) ∨ y % 4 = 2 ∧ (x % 6 = 3 ∨ x % 6 = 4))

/-- The points among them whose incoming arcs come from options of their own. -/
private def GateAt (x y : ℕ) : Prop :=
  0 < x / 6 ∧ (x % 6 = 4 ∧ y % 4 = 2 ∨ x % 6 = 1 ∧ y % 4 = 3)

private instance instDecidableGoalAt (x y : ℕ) : Decidable (g.GoalAt x y) := by
  unfold GoalAt; infer_instance

private instance instDecidableGateAt (x y : ℕ) : Decidable (GateAt x y) := by
  unfold GateAt; infer_instance

private def goals : List ℕ :=
  (List.range g.size).filter fun v => decide (g.GoalAt (v % g.width) (v / g.width))

private def gates : List ℕ :=
  (List.range g.size).filter fun v => decide (GateAt (v % g.width) (v / g.width))

private def instanceOf : DirectedSteinerTreePlanarAcyclicInstance :=
  (g.size, g.arcs, 0, g.goals, g.goals.length + g.gates.length)

/-! ### Coordinates -/

variable {g}

private theorem width_pos : 0 < g.width := by unfold width; omega

private theorem code_mod {x : ℕ} (hx : x < g.width) (y : ℕ) : g.code x y % g.width = x := by
  rw [code, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]

private theorem code_div {x : ℕ} (hx : x < g.width) (y : ℕ) : g.code x y / g.width = y := by
  rw [code, Nat.mul_comm, Nat.mul_add_div width_pos, Nat.div_eq_of_lt hx, Nat.add_zero]

private theorem code_lt {x y : ℕ} (hx : x < g.width) (hy : y < g.height) : g.code x y < g.size :=
  (Nat.div_lt_iff_lt_mul width_pos).mp ((code_div hx y).trans_lt hy)

private theorem code_eta (v : ℕ) : g.code (v % g.width) (v / g.width) = v :=
  Nat.div_add_mod' v g.width

private theorem code_inj {x y x' y' : ℕ} (hx : x < g.width) (hx' : x' < g.width)
    (h : g.code x y = g.code x' y') : x = x' ∧ y = y' :=
  ⟨by rw [← code_mod hx y, h, code_mod hx'], by rw [← code_div hx y, h, code_div hx']⟩

private theorem mod_lt (v : ℕ) : v % g.width < g.width := Nat.mod_lt _ width_pos

private theorem div_lt {v : ℕ} (hv : v < g.size) : v / g.width < g.height :=
  (Nat.div_lt_iff_lt_mul width_pos).mpr hv

/-! ### Consequences of the table of rules -/

/-- Checking a statement for every rule that applies to a point. -/
private theorem rule_cases {x y : ℕ} {P : Rule → Prop}
    (h : ∀ ρ ∈ rules, (x % 6 = ρ.r ∧ y % 4 = ρ.q) ∧ (g.inCol (x / 6) ρ.col = true ∧
      g.inRow (y / 4) ρ.row = true ∧ g.flagged (x / 6) (y / 4) ρ.flag = true) → P ρ) :
    ∀ ρ ∈ rules, g.applies x y ρ = true → P ρ := fun ρ hρ hx =>
  h ρ hρ (by simpa [applies] using hx)

/-- Splits a statement about all rules into one goal per rule. -/
local macro "each_rule" : tactic => `(tactic| (
  simp only [rules, List.forall_mem_cons, inCol, inRow, flagged, Dir.x, Dir.y, Bool.and_eq_true,
    decide_eq_true_eq, List.not_mem_nil, false_implies, implies_true, and_true, true_and,
    or_true, true_or, false_and, and_false, false_or, or_false, reduceCtorEq, Bool.not_eq_true',
    Nat.add_zero, Nat.add_one_sub_one]
  repeat' apply And.intro))

/-- The neighbour that sends an arc into a point of the board lies on the board. -/
private theorem dir_lt {x y : ℕ} (hx : x < g.width) (hy : y < g.height) :
    ∀ ρ ∈ rules, g.applies x y ρ = true → ρ.d.x x < g.width ∧ ρ.d.y y < g.height := by
  apply rule_cases
  unfold width height at *
  each_rule
  all_goals omega

/-- A neighbour to the left, for which `d.x 1 = 0`, is not cut off at the left border, nor is a
neighbour above, for which `d.y 1 = 0`, cut off at the top. -/
private theorem dir_pos {x y : ℕ} : ∀ ρ ∈ rules, g.applies x y ρ = true →
    (0 < x ∨ 0 < ρ.d.x 1) ∧ (0 < y ∨ 0 < ρ.d.y 1) := by
  apply rule_cases
  each_rule
  all_goals omega

/-- Two rules that apply to the same point use different neighbours. -/
private theorem rule_inj {x y : ℕ} {ρ σ : Rule} (hρ : ρ ∈ rules) (hσ : σ ∈ rules)
    (h : g.applies x y ρ = true) (h' : g.applies x y σ = true) (hx : ρ.d.x x = σ.d.x x)
    (hy : ρ.d.y y = σ.d.y y) : ρ = σ := by
  have hd : ρ.d = σ.d := by
    have h₁ := dir_pos ρ hρ h
    have h₂ := dir_pos σ hσ h'
    generalize ρ.d = d at *
    generalize σ.d = d' at *
    cases d <;> cases d' <;> first | rfl | (simp only [Dir.x, Dir.y] at *; omega)
  have table : ∀ ρ ∈ rules, ∀ σ ∈ rules, ρ.r = σ.r → ρ.q = σ.q → ρ.d = σ.d →
      ρ = σ ∨ ρ.row = .first ∧ σ.row = .pos ∨ ρ.row = .pos ∧ σ.row = .first := by decide
  simp only [applies, Bool.and_eq_true, decide_eq_true_eq] at h h'
  rcases table ρ hρ σ hσ (h.1.1.symm.trans h'.1.1) (h.1.2.symm.trans h'.1.2) hd with
    h₁ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact h₁
  all_goals
    simp only [h₁, h₂, inRow, decide_eq_true_eq] at h h'
    omega

private theorem mem_arcs {u v : ℕ} : (u, v) ∈ g.arcs ↔ v < g.size ∧
    ∃ ρ ∈ rules, g.applies (v % g.width) (v / g.width) ρ = true ∧
      u = g.code (ρ.d.x (v % g.width)) (ρ.d.y (v / g.width)) := by
  simp only [arcs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨w, hw, ρ, ⟨hρ, h⟩, h₁, rfl⟩
    exact ⟨hw, ρ, hρ, h, h₁.symm⟩
  · rintro ⟨hv, ρ, hρ, h, rfl⟩
    exact ⟨v, hv, ρ, ⟨hρ, h⟩, rfl, rfl⟩

private theorem nodup_arcs : g.arcs.Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun v hv => ?_, List.nodup_range.imp fun h => ?_⟩
  · refine List.Nodup.map_on ?_ (List.Nodup.filter _ (by decide))
    intro ρ hρ σ hσ h
    obtain ⟨hρ, h₁⟩ := List.mem_filter.mp hρ
    obtain ⟨hσ, h₂⟩ := List.mem_filter.mp hσ
    have hy := div_lt (List.mem_range.mp hv)
    obtain ⟨h₃, h₄⟩ := code_inj (dir_lt (mod_lt v) hy ρ hρ h₁).1 (dir_lt (mod_lt v) hy σ hσ h₂).1
      (congrArg Prod.fst h)
    exact rule_inj hρ hσ h₁ h₂ h₃ h₄
  · simp only [Function.onFun, List.disjoint_left, List.mem_map, not_exists, not_and]
    rintro _ ⟨ρ, -, rfl⟩ σ - he
    exact h (congrArg Prod.snd he).symm

private theorem arc_lt {u v : ℕ} (h : (u, v) ∈ g.arcs) : u < g.size ∧ v < g.size := by
  obtain ⟨hv, ρ, hρ, h₁, rfl⟩ := mem_arcs.mp h
  have := dir_lt (mod_lt v) (div_lt hv) ρ hρ h₁
  exact ⟨code_lt this.1 this.2, hv⟩

/-! ### The arcs run in a planar drawing without directed cycles -/

variable (g) in
/-- A rank that grows along every arc: first the top row from left to right, then the supply
points row by row, then the optional points of the cells, then the remaining terminals. -/
private def rank (x y : ℕ) : ℕ :=
  if y = 0 then x
  else if x % 6 = 4 ∨ x % 6 = 5 then g.width + 6 * g.height + (if y % 2 = 1 then 10 else 11)
  else if x % 6 = 3 ∧ y % 4 = 2 then g.width + 6 * g.height + 11
  else g.width + 6 * y + (if x % 6 = 1 then 0 else if x % 6 = 3 then 2 else 1)

/-- The values of the rank, by the kind of the point. -/
private def RankAt (W H x y k : ℕ) : Prop :=
  y = 0 ∧ k = x ∨
    0 < y ∧ ((x % 6 = 4 ∨ x % 6 = 5) ∧
        (y % 2 = 1 ∧ k = W + 6 * H + 10 ∨ y % 2 = 0 ∧ k = W + 6 * H + 11) ∨
      x % 6 = 3 ∧ (y % 4 = 2 ∧ k = W + 6 * H + 11 ∨ y % 4 ≠ 2 ∧ k = W + 6 * y + 2) ∨
      x % 6 = 1 ∧ k = W + 6 * y ∨ (x % 6 = 0 ∨ x % 6 = 2) ∧ k = W + 6 * y + 1)

private theorem rankAt_rank (x y : ℕ) : RankAt g.width g.height x y (g.rank x y) := by
  unfold rank RankAt
  split_ifs with h₀ h₁ h₂ h₂ h₃ h₄
  · exact Or.inl ⟨h₀, rfl⟩
  · exact Or.inr ⟨by omega, Or.inl ⟨h₁, Or.inl ⟨h₂, rfl⟩⟩⟩
  · exact Or.inr ⟨by omega, Or.inl ⟨h₁, Or.inr ⟨by omega, rfl⟩⟩⟩
  · exact Or.inr ⟨by omega, Or.inr (Or.inl ⟨h₂.1, Or.inl ⟨h₂.2, rfl⟩⟩)⟩
  · exact Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨h₃, rfl⟩))⟩
  · exact Or.inr ⟨by omega, Or.inr (Or.inl ⟨h₄, Or.inr ⟨by omega, rfl⟩⟩)⟩
  · exact Or.inr ⟨by omega, Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))⟩

private theorem rank_lt {x y : ℕ} (hx : x < g.width) (hy : y < g.height) (ρ : Rule)
    (hρ : ρ ∈ rules) (h : g.applies x y ρ = true) :
    g.rank (ρ.d.x x) (ρ.d.y y) < g.rank x y := by
  have hlt := dir_lt hx hy ρ hρ h
  have h₁ := g.rankAt_rank x y
  have h₂ := g.rankAt_rank (ρ.d.x x) (ρ.d.y y)
  generalize g.rank x y = a at *
  generalize g.rank (ρ.d.x x) (ρ.d.y y) = b at *
  revert hlt h₂
  revert ρ
  apply rule_cases
  unfold RankAt at *
  each_rule
  all_goals
    rintro h₂ h₃ h₄
    omega

private theorem rank_of_arc {u v : ℕ} (h : (u, v) ∈ g.arcs) :
    g.rank (u % g.width) (u / g.width) < g.rank (v % g.width) (v / g.width) := by
  obtain ⟨hv, ρ, hρ, h₁, rfl⟩ := mem_arcs.mp h
  have := dir_lt (mod_lt v) (div_lt hv) ρ hρ h₁
  rw [code_mod this.1, code_div this.1]
  exact rank_lt (mod_lt v) (div_lt hv) ρ hρ h₁

private theorem acyclic (v : ℕ) : ¬Relation.TransGen (ArcRel g.arcs) v v := fun h =>
  lt_irrefl _ (Network.rank_lt_of_transGen (rk := fun v => g.rank (v % g.width) (v / g.width))
    (fun _ _ h => rank_of_arc h) h)

/-- Every arc is a step of the drawing. -/
private theorem step_of_rule {x y : ℕ} (ρ : Rule) (hρ : ρ ∈ rules) (h : g.applies x y ρ = true) :
    Drawing.Step (ρ.d.x x, ρ.d.y y) (x, y) ∨ Drawing.Step (x, y) (ρ.d.x x, ρ.d.y y) := by
  have hp := dir_pos ρ hρ h
  generalize ρ.d = d at *
  cases d <;> simp only [Dir.x, Dir.y] at hp ⊢
  all_goals
    obtain ⟨hx, hy⟩ := hp
  · obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
    exact Or.inl (.down x y)
  · exact Or.inr (.down x y)
  · obtain ⟨x, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
    exact Or.inl (.right x y)
  · exact Or.inr (.right x y)
  · obtain ⟨x, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
    obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
    exact Or.inl (.fall x y)
  · obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
    exact Or.inl (.rise x y)
  · obtain ⟨x, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
    exact Or.inr (.rise x y)
  · exact Or.inr (.fall x y)

/-- No unit square contains both of its diagonals. -/
private theorem not_crossed {a b : ℕ} {ρ σ : Rule} (hρ : ρ ∈ rules) (hσ : σ ∈ rules)
    (h : ρ.d = .nw ∧ g.applies (a + 1) (b + 1) ρ = true ∨ ρ.d = .se ∧ g.applies a b ρ = true)
    (h' : σ.d = .ne ∧ g.applies a (b + 1) σ = true ∨ σ.d = .sw ∧ g.applies (a + 1) b σ = true) :
    False := by
  simp only [applies, Bool.and_eq_true, decide_eq_true_eq] at h h'
  rcases h with ⟨hd, ⟨hr, hq⟩, -, -, hf⟩ | ⟨hd, ⟨hr, hq⟩, -, -, hf⟩ <;>
    rcases h' with ⟨hd', ⟨hr', hq'⟩, -, -, hf'⟩ | ⟨hd', ⟨hr', hq'⟩, -, -, hf'⟩
  · have table : ∀ ρ ∈ rules, ∀ σ ∈ rules, ρ.d = .nw → σ.d = .ne → ρ.r = (σ.r + 1) % 6 →
        ρ.q = σ.q → σ.r = 4 ∧ ρ.flag = .top ∧ σ.flag = .topOff := by decide
    obtain ⟨h₁, h₂, h₃⟩ := table ρ hρ σ hσ hd hd' (by omega) (by omega)
    rw [h₂, show (a + 1) / 6 = a / 6 by omega] at hf
    rw [h₃] at hf'
    simp_all [flagged]
  · have table : ∀ ρ ∈ rules, ∀ σ ∈ rules, ρ.d = .nw → σ.d = .sw → ρ.r = σ.r →
        ρ.q ≠ (σ.q + 1) % 4 := by decide
    exact table ρ hρ σ hσ hd hd' (by omega) (by omega)
  · have table : ∀ ρ ∈ rules, ∀ σ ∈ rules, ρ.d = .se → σ.d = .ne → ρ.r = σ.r →
        σ.q ≠ (ρ.q + 1) % 4 := by decide
    exact table ρ hρ σ hσ hd hd' (by omega) (by omega)
  · have table : ∀ ρ ∈ rules, ∀ σ ∈ rules, ρ.d = .se → σ.d = .sw → σ.r = (ρ.r + 1) % 6 →
        ρ.q = σ.q → ρ.r = 4 ∧ ρ.flag = .botOff ∧ σ.flag = .bot := by decide
    obtain ⟨h₁, h₂, h₃⟩ := table ρ hρ σ hσ hd hd' (by omega) (by omega)
    rw [h₂] at hf
    rw [h₃, show (a + 1) / 6 = a / 6 by omega] at hf'
    simp_all [flagged]

/-- The direction of a diagonal arc, read off the coordinates of its ends. -/
private theorem dir_eq {a b : ℕ} (d : Dir) :
    (a = d.x (a + 1) → b = d.y (b + 1) → d = .nw) ∧
      (a + 1 = d.x a → b + 1 = d.y b → d = .se) ∧
      (a + 1 = d.x a → b = d.y (b + 1) → d = .ne) ∧
      (a = d.x (a + 1) → b + 1 = d.y b → d = .sw) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h₁ h₂ <;> cases d <;> first
    | rfl
    | (simp only [Dir.x, Dir.y] at h₁ h₂; omega)

private theorem planar : (UnderlyingGraph g.instanceOf).IsPlanar := by
  let f (v : Fin g.size) : ℕ × ℕ := (v.val % g.width, v.val / g.width)
  -- The rule behind an arc, in terms of the coordinates of its ends.
  have arc {u v : Fin g.size} (h : (u.val, v.val) ∈ g.arcs) {x y x' y' : ℕ} (hu : f u = (x', y'))
      (hv : f v = (x, y)) : ∃ ρ ∈ rules, g.applies x y ρ = true ∧ x' = ρ.d.x x ∧ y' = ρ.d.y y := by
    obtain ⟨hv', ρ, hρ, h₁, h₂⟩ := mem_arcs.mp h
    have hlt := dir_lt (mod_lt v.val) (div_lt hv') ρ hρ h₁
    simp only [f, h₂, code_mod hlt.1, code_div hlt.1, Prod.mk.injEq] at hu hv
    rw [hv.1, hv.2] at h₁ hu
    exact ⟨ρ, hρ, h₁, hu.1.symm, hu.2.symm⟩
  have adj {v w : Fin g.size} (h : (UnderlyingGraph g.instanceOf).Adj v w) :
      (v.val, w.val) ∈ g.arcs ∨ (w.val, v.val) ∈ g.arcs := h.2
  refine Drawing.isPlanar_of_steps f (fun v w h => Fin.ext ?_) (fun v w h => ?_) ?_
  · rw [← g.code_eta v.val, ← g.code_eta w.val]
    exact congrArg (fun p : ℕ × ℕ => g.code p.1 p.2) h
  · rcases adj h with h | h
    · obtain ⟨ρ, hρ, h₁, h₂, h₃⟩ := arc h rfl rfl
      simpa only [← h₂, ← h₃] using step_of_rule ρ hρ h₁
    · obtain ⟨ρ, hρ, h₁, h₂, h₃⟩ := arc h rfl rfl
      simpa only [← h₂, ← h₃] using (step_of_rule ρ hρ h₁).symm
  · intro v w x y a b h h' hv hw hx hy
    obtain ⟨ρ, hρ, hfall⟩ : ∃ ρ ∈ rules, ρ.d = .nw ∧ g.applies (a + 1) (b + 1) ρ = true ∨
        ρ.d = .se ∧ g.applies a b ρ = true := by
      rcases adj h with h | h
      · obtain ⟨ρ, hρ, h₁, h₂, h₃⟩ := arc h hv hw
        exact ⟨ρ, hρ, Or.inl ⟨(dir_eq ρ.d).1 h₂ h₃, h₁⟩⟩
      · obtain ⟨ρ, hρ, h₁, h₂, h₃⟩ := arc h hw hv
        exact ⟨ρ, hρ, Or.inr ⟨(dir_eq ρ.d).2.1 h₂ h₃, h₁⟩⟩
    obtain ⟨σ, hσ, hrise⟩ : ∃ σ ∈ rules, σ.d = .ne ∧ g.applies a (b + 1) σ = true ∨
        σ.d = .sw ∧ g.applies (a + 1) b σ = true := by
      rcases adj h' with h | h
      · obtain ⟨σ, hσ, h₁, h₂, h₃⟩ := arc h hx hy
        exact ⟨σ, hσ, Or.inl ⟨(dir_eq σ.d).2.2.1 h₂ h₃, h₁⟩⟩
      · obtain ⟨σ, hσ, h₁, h₂, h₃⟩ := arc h hy hx
        exact ⟨σ, hσ, Or.inr ⟨(dir_eq σ.d).2.2.2 h₂ h₃, h₁⟩⟩
    exact not_crossed hρ hσ hfall hrise

private theorem mem_goals {v : ℕ} :
    v ∈ g.goals ↔ v < g.size ∧ g.GoalAt (v % g.width) (v / g.width) := by simp [goals]

private theorem mem_gates {v : ℕ} :
    v ∈ g.gates ↔ v < g.size ∧ GateAt (v % g.width) (v / g.width) := by simp [gates]

private theorem wellFormed : WellFormed g.instanceOf := by
  have hpos : 1 < g.size := by
    have : 1 * 10 ≤ g.height * g.width :=
      Nat.mul_le_mul (by unfold height; omega) (by unfold width; omega)
    unfold size
    omega
  have hw : 1 < g.width := by unfold width; omega
  refine ⟨nodup_arcs, fun a ha => arc_lt ha, acyclic, planar, by change 0 < g.size; omega,
    List.nodup_range.filter _, fun t (ht : t ∈ g.goals) => (mem_goals.mp ht).1, ?_⟩
  have h : 1 ∈ g.goals := mem_goals.mpr ⟨hpos, Or.inl
    ⟨Nat.div_eq_of_lt hw, by rw [Nat.mod_eq_of_lt hw]; exact one_pos⟩⟩
  have := List.length_pos_of_mem h
  change 0 < g.goals.length + g.gates.length
  omega

/-! ### Arcs, terminals and options by coordinates -/

private theorem applies_iff {c r j q : ℕ} (hr : r < 6) (hq : q < 4) (ρ : Rule) :
    g.applies (6 * c + r) (4 * j + q) ρ = true ↔ (r = ρ.r ∧ q = ρ.q) ∧
      (g.inCol c ρ.col = true ∧ g.inRow j ρ.row = true ∧ g.flagged c j ρ.flag = true) := by
  have h₁ : (6 * c + r) % 6 = r ∧ (6 * c + r) / 6 = c := by omega
  have h₂ : (4 * j + q) % 4 = q ∧ (4 * j + q) / 4 = j := by omega
  simp only [applies, h₁.1, h₁.2, h₂.1, h₂.2, Bool.and_eq_true, decide_eq_true_eq]

private theorem arc_of {x y : ℕ} (hx : x < g.width) (hy : y < g.height) {ρ : Rule}
    (hρ : ρ ∈ rules) (h : g.applies x y ρ = true) :
    (g.code (ρ.d.x x) (ρ.d.y y), g.code x y) ∈ g.arcs :=
  mem_arcs.mpr ⟨code_lt hx hy, ρ, hρ, by rwa [code_mod hx, code_div hx],
    by rw [code_mod hx, code_div hx]⟩

private theorem rule_of {u x y : ℕ} (hx : x < g.width) (h : (u, g.code x y) ∈ g.arcs) :
    ∃ ρ ∈ rules, g.applies x y ρ = true ∧ u = g.code (ρ.d.x x) (ρ.d.y y) := by
  simpa only [code_mod hx, code_div hx] using (mem_arcs.mp h).2

private theorem goal_code {x y : ℕ} (hx : x < g.width) (hy : y < g.height) :
    g.code x y ∈ g.goals ↔ g.GoalAt x y := by
  rw [mem_goals, code_mod hx, code_div hx, and_iff_right (code_lt hx hy)]

private theorem gate_code {x y : ℕ} (hx : x < g.width) (hy : y < g.height) :
    g.code x y ∈ g.gates ↔ GateAt x y := by
  rw [mem_gates, code_mod hx, code_div hx, and_iff_right (code_lt hx hy)]

private theorem gates_subset (v : ℕ) (h : v ∈ g.gates) : v ∈ g.goals := by
  obtain ⟨hv, h⟩ := mem_gates.mp h
  refine mem_goals.mpr ⟨hv, ?_⟩
  unfold GateAt at h
  unfold GoalAt
  omega

/-- The options of a gate are no terminals, and they determine the gate. -/
private theorem option_of_gate {x y : ℕ} (h : GateAt x y) : ∀ ρ ∈ rules, g.applies x y ρ = true →
    ¬g.GoalAt (ρ.d.x x) (ρ.d.y y) ∧ 0 < ρ.d.y y ∧
      ((ρ.d.y y % 4 = 2 ∧ x = 6 * (ρ.d.x x / 6) + 1 ∧ y = ρ.d.y y + 1) ∨
        (ρ.d.y y % 4 ≠ 2 ∧ x = 6 * (ρ.d.x x / 6) + 4 ∧ y = 4 * (ρ.d.y y / 4) + 2)) := by
  unfold GateAt at h
  apply rule_cases
  unfold GoalAt
  each_rule
  all_goals omega

/-- The state read off a solution: a set of points that contains a source of an arc into every
terminal outside the first two rows of the lattice, and only one source of an arc into each
gate. -/
private theorem state_of_feasible (h : DirectedSteinerTreePlanarAcyclicFeasible g.instanceOf) :
    ∃ P : ℕ → ℕ → Prop,
      (∀ x y, x < g.width → y < g.height → g.GoalAt x y → 1 < y →
        ∃ ρ ∈ rules, g.applies x y ρ = true ∧ P (ρ.d.x x) (ρ.d.y y)) ∧
      ∀ x y, x < g.width → y < g.height → GateAt x y → ∀ ρ ∈ rules, ∀ σ ∈ rules,
        g.applies x y ρ = true → g.applies x y σ = true →
          P (ρ.d.x x) (ρ.d.y y) → P (σ.d.x x) (σ.d.y y) → ρ = σ := by
  obtain ⟨A', hA, hlen, hreach⟩ := h
  have hzero : (0 : ℕ) ∉ g.goals := by
    intro h
    have := (mem_goals.mp h).2
    simp [GoalAt] at this
  have gate {u d : ℕ} (hd : d ∈ g.gates) (h : (u, d) ∈ g.arcs) :
      ¬g.GoalAt (u % g.width) (u / g.width) ∧ 0 < u / g.width ∧
        ((u / g.width % 4 = 2 ∧ d % g.width = 6 * (u % g.width / 6) + 1 ∧
            d / g.width = u / g.width + 1) ∨
          (u / g.width % 4 ≠ 2 ∧ d % g.width = 6 * (u % g.width / 6) + 4 ∧
            d / g.width = 4 * (u / g.width / 4) + 2)) := by
    obtain ⟨hv, ρ, hρ, h₁, rfl⟩ := mem_arcs.mp h
    have hlt := dir_lt (mod_lt d) (div_lt hv) ρ hρ h₁
    rw [code_mod hlt.1, code_div hlt.1]
    exact option_of_gate (mem_gates.mp hd).2 ρ hρ h₁
  obtain ⟨S, h₁, h₂⟩ := Network.heads_of_feasible (T := g.goals) (D := g.gates) hA
    (List.nodup_range.filter _) (List.nodup_range.filter _) gates_subset hzero hlen hreach
    (fun u d hd h => ⟨fun hu => (gate hd h).1 (mem_goals.mp hu).2, fun hu => by
      have := (gate hd h).2.1
      simp [hu] at this⟩)
    (fun u d hd d' hd' h h' => by
      have h₁ := (gate hd h).2.2
      have h₂ := (gate hd' h').2.2
      rw [← g.code_eta d, ← g.code_eta d']
      congr 1 <;> omega)
  refine ⟨fun x y => S (g.code x y), fun x y hx hy hxy hy₁ => ?_, ?_⟩
  · obtain ⟨u, hu, hS⟩ := h₁ _ ((goal_code hx hy).mpr hxy)
    obtain ⟨ρ, hρ, h₃, rfl⟩ := rule_of hx hu
    refine ⟨ρ, hρ, h₃, hS.resolve_left fun h => ?_⟩
    have hlt := dir_lt hx hy ρ hρ h₃
    have h₄ := code_div hlt.1 (ρ.d.y y)
    rw [h, Nat.zero_div] at h₄
    generalize ρ.d = d at h₄
    cases d <;> simp only [Dir.y] at h₄ <;> omega
  · intro x y hx hy hxy ρ hρ σ hσ h₃ h₄ h₅ h₆
    have h := h₂ _ _ _ ((gate_code hx hy).mpr hxy) (arc_of hx hy hρ h₃) (arc_of hx hy hσ h₄) h₅ h₆
    obtain ⟨h₇, h₈⟩ := code_inj (dir_lt hx hy ρ hρ h₃).1 (dir_lt hx hy σ hσ h₄).1 h
    exact rule_inj hρ hσ h₃ h₄ h₇ h₈

/-! ### From a solution to vertical signals -/

/-- The sources of the arcs into the terminal between two cells. -/
private theorem source_between {c j : ℕ} {P : ℕ → ℕ → Prop} (hj : 0 < j) :
    ∀ ρ ∈ rules, g.applies (6 * c + 4) (4 * j + 0) ρ = true →
      P (ρ.d.x (6 * c + 4)) (ρ.d.y (4 * j + 0)) →
        P (6 * c + 4) (4 * j - 1) ∨ (g.bot c (j - 1) = false ∧ P (6 * c + 5) (4 * j - 1)) ∨
          P (6 * c + 4) (4 * j + 1) ∨ (g.top c j = false ∧ P (6 * c + 5) (4 * j + 1)) := by
  simp only [applies_iff (show 4 < 6 by decide) (show 0 < 4 by decide)]
  each_rule
  all_goals first | omega | tauto

/-- The sources of the arcs into the terminal on the left of a cell. -/
private theorem source_left {c j : ℕ} {P : ℕ → ℕ → Prop} :
    ∀ ρ ∈ rules, g.applies (6 * c + 3) (4 * j + 2) ρ = true →
      P (ρ.d.x (6 * c + 3)) (ρ.d.y (4 * j + 2)) →
        P (6 * c + 2) (4 * j + 2) ∨
          (c ≤ g.cols ∧ (P (6 * c + 4) (4 * j + 1) ∨ P (6 * c + 4) (4 * j + 3))) := by
  simp only [applies_iff (show 3 < 6 by decide) (show 2 < 4 by decide)]
  each_rule
  all_goals first | omega | tauto

/-- The sources of the arcs into the terminal on the right of a cell. -/
private theorem source_right {c j : ℕ} {P : ℕ → ℕ → Prop} :
    ∀ ρ ∈ rules, g.applies (6 * c + 5) (4 * j + 2) ρ = true →
      P (ρ.d.x (6 * c + 5)) (ρ.d.y (4 * j + 2)) →
        P (6 * c + 6) (4 * j + 2) ∨ (0 < c ∧
          (g.top c j = true ∧ P (6 * c + 4) (4 * j + 1) ∨
            g.top c j = false ∧ P (6 * c + 5) (4 * j + 1) ∨
            g.bot c j = true ∧ P (6 * c + 4) (4 * j + 3) ∨
            g.bot c j = false ∧ P (6 * c + 5) (4 * j + 3))) := by
  simp only [applies_iff (show 5 < 6 by decide) (show 2 < 4 by decide)]
  each_rule
  all_goals first | omega | tauto

/-- A solution yields one vertical signal per column. On the way down a signal only changes from
off to on, and every row contains a merged half-cell on the side that the signal of its column
selects. -/
private theorem signals_of_feasible
    (h : DirectedSteinerTreePlanarAcyclicFeasible g.instanceOf) : ∃ b : ℕ → ℕ → Prop,
      (∀ c j, 0 < c → c ≤ g.cols → j + 1 < g.rows → b c j → b c (j + 1)) ∧
        ∀ j < g.rows, ∃ c, 0 < c ∧ c ≤ g.cols ∧
          (g.top c j = true ∧ b c j ∨ g.bot c j = true ∧ ¬b c j) := by
  obtain ⟨P, hT, hU⟩ := state_of_feasible h
  -- The options of a cell exclude each other.
  have cell (c j : ℕ) (hc : 0 < c) (hcC : c ≤ g.cols) (hj : j < g.rows) :
      ¬((P (6 * c + 4) (4 * j + 1) ∨ g.top c j = false ∧ P (6 * c + 5) (4 * j + 1)) ∧
          (P (6 * c + 4) (4 * j + 3) ∨ g.bot c j = false ∧ P (6 * c + 5) (4 * j + 3))) ∧
        ¬(P (6 * c + 4) (4 * j + 1) ∧ g.top c j = false ∧ P (6 * c + 5) (4 * j + 1)) ∧
        ¬(P (6 * c + 4) (4 * j + 3) ∧ g.bot c j = false ∧ P (6 * c + 5) (4 * j + 3)) := by
    have hs := hU (6 * c + 4) (4 * j + 2) (by unfold width; omega) (by unfold height; omega)
      (by unfold GateAt; omega)
    simp only [applies_iff (show 4 < 6 by decide) (show 2 < 4 by decide)] at hs
    have h₁ := hs ⟨4, 2, .n, .pos, .any, .any⟩ (by decide)
    have h₂ := hs ⟨4, 2, .s, .pos, .any, .any⟩ (by decide)
    have h₃ := hs ⟨4, 2, .ne, .pos, .any, .topOff⟩ (by decide)
    have h₁₂ := h₁ ⟨4, 2, .s, .pos, .any, .any⟩ (by decide)
    have h₁₃ := h₁ ⟨4, 2, .ne, .pos, .any, .topOff⟩ (by decide)
    have h₁₄ := h₁ ⟨4, 2, .se, .pos, .any, .botOff⟩ (by decide)
    have h₂₃ := h₂ ⟨4, 2, .ne, .pos, .any, .topOff⟩ (by decide)
    have h₂₄ := h₂ ⟨4, 2, .se, .pos, .any, .botOff⟩ (by decide)
    have h₃₄ := h₃ ⟨4, 2, .se, .pos, .any, .botOff⟩ (by decide)
    simp only [inCol, inRow, flagged, hc, Dir.x, Dir.y, true_and, and_true, decide_true,
      Bool.not_eq_true', Rule.mk.injEq, reduceCtorEq, and_false, imp_false, true_implies]
      at h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄
    refine ⟨?_, fun h => h₁₃ h.2.1 h.1 h.2.2, fun h => h₂₄ h.2.1 h.1 h.2.2⟩
    rintro ⟨h₅ | ⟨h₅, h₆⟩, h₇ | ⟨h₇, h₈⟩⟩
    · exact h₁₂ h₅ h₇
    · exact h₁₄ h₇ h₅ h₈
    · exact h₂₃ h₅ h₇ h₆
    · exact h₃₄ h₅ h₇ h₆ h₈
  -- So do the two options of a gate on a supply line.
  have line (c j : ℕ) (hc : 0 < c) (hcC : c ≤ g.cols + 1) (hj : j < g.rows) :
      ¬(P (6 * c) (4 * j + 2) ∧ P (6 * c + 2) (4 * j + 2)) := by
    have hs := hU (6 * c + 1) (4 * j + 3) (by unfold width; omega) (by unfold height; omega)
      (by unfold GateAt; omega)
    simp only [applies_iff (show 1 < 6 by decide) (show 3 < 4 by decide)] at hs
    have h₁₂ := hs ⟨1, 3, .nw, .pos, .any, .any⟩ (by decide) ⟨1, 3, .ne, .pos, .any, .any⟩
      (by decide)
    simp only [inCol, inRow, flagged, hc, Dir.x, Dir.y, and_true, decide_true, Rule.mk.injEq,
      reduceCtorEq, and_false, imp_false, true_implies] at h₁₂
    exact fun h => h₁₂ h.1 h.2
  refine ⟨fun c j => P (6 * c + 4) (4 * j + 1) ∨ g.top c j = false ∧ P (6 * c + 5) (4 * j + 1),
    fun c j hc hcC hj hb => ?_, fun j hj => ?_⟩
  · obtain ⟨ρ, hρ, h₁, h₂⟩ := hT (6 * c + 4) (4 * (j + 1) + 0) (by unfold width; omega)
      (by unfold height; omega) (by unfold GoalAt; omega) (by omega)
    have h₃ := source_between (j := j + 1) (by omega) ρ hρ h₁ h₂
    have h₄ := (cell c j hc hcC (by omega)).1
    rw [show 4 * (j + 1) - 1 = 4 * j + 3 by omega, Nat.add_sub_cancel] at h₃
    rcases h₃ with h₃ | h₃ | h₃
    · exact absurd ⟨hb, Or.inl h₃⟩ h₄
    · exact absurd ⟨hb, Or.inr h₃⟩ h₄
    · exact h₃
  · by_contra hno
    -- No signal reaches the left side of a cell, so none leaves on its right side.
    have dark (c : ℕ) (hcC : c ≤ g.cols) : ¬P (6 * (c + 1) + 2) (4 * j + 2) := by
      induction c with
      | zero =>
        obtain ⟨ρ, hρ, h₁, h₂⟩ := hT (6 * 0 + 5) (4 * j + 2) (by unfold width; omega)
          (by unfold height; omega) (by unfold GoalAt; omega) (by omega)
        have h₃ := source_right ρ hρ h₁ h₂
        have h₄ := line 1 j one_pos (by omega) hj
        exact fun h₅ => h₄ ⟨h₃.resolve_right fun h => lt_irrefl _ h.1, h₅⟩
      | succ c ih =>
        have ih := ih (by omega)
        obtain ⟨ρ, hρ, h₁, h₂⟩ := hT (6 * (c + 1) + 3) (4 * j + 2) (by unfold width; omega)
          (by unfold height; omega) (by unfold GoalAt; omega) (by omega)
        have hl := source_left ρ hρ h₁ h₂
        obtain ⟨ρ, hρ, h₁, h₂⟩ := hT (6 * (c + 1) + 5) (4 * j + 2) (by unfold width; omega)
          (by unfold height; omega) (by unfold GoalAt; omega) (by omega)
        have hr := source_right ρ hρ h₁ h₂
        obtain ⟨hz₁, hz₂, hz₃⟩ := cell (c + 1) j (Nat.succ_pos c) hcC hj
        have hn := fun h => hno ⟨c + 1, Nat.succ_pos c, hcC, h⟩
        have hP : P (6 * (c + 1) + 6) (4 * j + 2) := by
          refine hr.resolve_right ?_
          rintro ⟨-, h₃⟩
          rcases hl.resolve_left ih with ⟨-, h₄ | h₄⟩
          · rcases h₃ with h₃ | h₃ | h₃ | h₃
            · exact hn (Or.inl ⟨h₃.1, Or.inl h₄⟩)
            · exact hz₂ ⟨h₄, h₃⟩
            · exact hz₁ ⟨Or.inl h₄, Or.inl h₃.2⟩
            · exact hz₁ ⟨Or.inl h₄, Or.inr h₃⟩
          · have hb := fun h => hz₁ ⟨h, Or.inl h₄⟩
            rcases h₃ with h₃ | h₃ | h₃ | h₃
            · exact hb (Or.inl h₃.2)
            · exact hb (Or.inr h₃)
            · exact hn (Or.inr ⟨h₃.1, hb⟩)
            · exact hz₃ ⟨h₄, h₃⟩
        exact fun h => line (c + 1 + 1) j (Nat.succ_pos _) (by omega) hj ⟨hP, h⟩
    obtain ⟨ρ, hρ, h₁, h₂⟩ := hT (6 * (g.cols + 1) + 3) (4 * j + 2) (by unfold width; omega)
      (by unfold height; omega) (by unfold GoalAt; omega) (by omega)
    exact (source_left ρ hρ h₁ h₂).elim (dark g.cols le_rfl) fun h => by omega

/-! ### From vertical signals to a solution -/

/-- In row `j`, some cell to the left of column `c` has a merged half on the side that its signal
selects. -/
private def Lit (g : Board) (b : ℕ → ℕ → Prop) (c j : ℕ) : Prop :=
  ∃ c' < c, 0 < c' ∧ c' ≤ g.cols ∧ (g.top c' j = true ∧ b c' j ∨ g.bot c' j = true ∧ ¬b c' j)

open Classical in
/-- The option chosen for the gate at a point. -/
private noncomputable def choice (g : Board) (b : ℕ → ℕ → Prop) (x y : ℕ) : ℕ × ℕ :=
  if y % 4 = 3 then (if g.Lit b (x / 6) (y / 4) then x + 1 else x - 1, y - 1)
  else if b (x / 6) (y / 4) then
    (if g.top (x / 6) (y / 4) = false ∧ g.Lit b (x / 6) (y / 4) then x + 1 else x, y - 1)
  else (if g.bot (x / 6) (y / 4) = false ∧ g.Lit b (x / 6) (y / 4) then x + 1 else x, y + 1)

/-- The points used by the solution. -/
private def Used (g : Board) (b : ℕ → ℕ → Prop) (p : ℕ × ℕ) : Prop :=
  p = (0, 0) ∨ g.GoalAt p.1 p.2 ∨
    ∃ x y, x < g.width ∧ y < g.height ∧ GateAt x y ∧ p = g.choice b x y

/-- The choice at the gate of a supply line. -/
private theorem choice_line (b : ℕ → ℕ → Prop) (c j : ℕ) :
    (g.Lit b c j → g.choice b (6 * c + 1) (4 * j + 3) = (6 * c + 2, 4 * j + 2)) ∧
      (¬g.Lit b c j → g.choice b (6 * c + 1) (4 * j + 3) = (6 * c, 4 * j + 2)) := by
  have h₁ : (6 * c + 1) / 6 = c := by omega
  have h₂ : (4 * j + 3) / 4 = j ∧ (4 * j + 3) % 4 = 3 := by omega
  constructor <;> intro h <;> simp [choice, h₁, h₂.1, h₂.2, h]

/-- The choice at the gate of a cell. -/
private theorem choice_cell (b : ℕ → ℕ → Prop) (c j : ℕ) :
    (b c j → g.top c j = false ∧ g.Lit b c j →
      g.choice b (6 * c + 4) (4 * j + 2) = (6 * c + 5, 4 * j + 1)) ∧
    (b c j → ¬(g.top c j = false ∧ g.Lit b c j) →
      g.choice b (6 * c + 4) (4 * j + 2) = (6 * c + 4, 4 * j + 1)) ∧
    (¬b c j → g.bot c j = false ∧ g.Lit b c j →
      g.choice b (6 * c + 4) (4 * j + 2) = (6 * c + 5, 4 * j + 3)) ∧
    (¬b c j → ¬(g.bot c j = false ∧ g.Lit b c j) →
      g.choice b (6 * c + 4) (4 * j + 2) = (6 * c + 4, 4 * j + 3)) := by
  have h₁ : (6 * c + 4) / 6 = c := by omega
  have h₂ : (4 * j + 2) / 4 = j ∧ (4 * j + 2) % 4 = 2 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h h' <;> simp only [choice, h₁, h₂.1, h₂.2, h, h'] <;> simp

/-- The point `(x, y)` receives an arc from a used point. -/
private def Fed (g : Board) (b : ℕ → ℕ → Prop) (x y : ℕ) : Prop :=
  ∃ ρ ∈ rules, g.applies x y ρ = true ∧ g.Used b (ρ.d.x x, ρ.d.y y)

private theorem fed_of {b : ℕ → ℕ → Prop} {c r j q : ℕ} (hr : r < 6) (hq : q < 4) (ρ : Rule)
    (h : g.inCol c ρ.col = true ∧ g.inRow j ρ.row = true ∧ g.flagged c j ρ.flag = true)
    (hu : g.Used b (ρ.d.x (6 * c + r), ρ.d.y (4 * j + q))) (hρ : ρ ∈ rules := by decide)
    (hrq : r = ρ.r ∧ q = ρ.q := by decide) : g.Fed b (6 * c + r) (4 * j + q) :=
  ⟨ρ, hρ, (applies_iff hr hq ρ).mpr ⟨hrq, h⟩, hu⟩

private theorem used_goal {b : ℕ → ℕ → Prop} {x y : ℕ} (h : g.GoalAt x y) : g.Used b (x, y) :=
  Or.inr (Or.inl h)

private theorem used_choice {b : ℕ → ℕ → Prop} {x y : ℕ} {p : ℕ × ℕ} (hx : x < g.width)
    (hy : y < g.height) (h : GateAt x y) (hp : g.choice b x y = p) : g.Used b p :=
  Or.inr (Or.inr ⟨x, y, hx, hy, h, hp.symm⟩)

private theorem choice_lt (b : ℕ → ℕ → Prop) {x y : ℕ} (h : GateAt x y) (hx : x < g.width)
    (hy : y < g.height) : (g.choice b x y).1 < g.width ∧ (g.choice b x y).2 < g.height := by
  unfold GateAt at h
  unfold width height at *
  unfold choice
  split_ifs <;> simp only <;> omega

/-- The chosen options receive arcs from the supply lines. -/
private theorem fed_choice (b : ℕ → ℕ → Prop) {x y : ℕ} (h : GateAt x y) :
    g.Fed b (g.choice b x y).1 (g.choice b x y).2 := by
  unfold GateAt at h
  obtain ⟨c, j, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ : ∃ c j, 0 < c ∧
      (x = 6 * c + 4 ∧ y = 4 * j + 2 ∨ x = 6 * c + 1 ∧ y = 4 * j + 3) :=
    ⟨x / 6, y / 4, by omega, by omega⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := g.choice_cell b c j
    by_cases hb : b c j
    · by_cases ht : g.top c j = false ∧ g.Lit b c j
      · rw [h₁ hb ht]
        exact fed_of (by decide) (by decide) ⟨5, 1, .ne, .pos, .any, .topOff⟩
          (by simp [inCol, inRow, flagged, hc, ht.1])
          (used_goal (by simp only [Dir.x, Dir.y]; unfold GoalAt; omega))
      · rw [h₂ hb ht]
        exact fed_of (by decide) (by decide) ⟨4, 1, .nw, .pos, .any, .any⟩
          (by simp [inCol, inRow, flagged, hc])
          (used_goal (by simp only [Dir.x, Dir.y]; unfold GoalAt; omega))
    · by_cases ht : g.bot c j = false ∧ g.Lit b c j
      · rw [h₃ hb ht]
        exact fed_of (by decide) (by decide) ⟨5, 3, .se, .pos, .any, .botOff⟩
          (by simp [inCol, inRow, flagged, hc, ht.1])
          (used_goal (by simp only [Dir.x, Dir.y]; unfold GoalAt; omega))
      · rw [h₄ hb ht]
        exact fed_of (by decide) (by decide) ⟨4, 3, .sw, .pos, .any, .any⟩
          (by simp [inCol, inRow, flagged, hc])
          (used_goal (by simp only [Dir.x, Dir.y]; unfold GoalAt; omega))
  · obtain ⟨h₁, h₂⟩ := g.choice_line b c j
    by_cases hl : g.Lit b c j
    · rw [h₁ hl]
      exact fed_of (by decide) (by decide) ⟨2, 2, .nw, .pos, .any, .any⟩
        (by simp [inCol, inRow, flagged, hc])
        (used_goal (by simp only [Dir.x, Dir.y]; unfold GoalAt; omega))
    · rw [h₂ hl]
      exact fed_of (r := 0) (by decide) (by decide) ⟨0, 2, .ne, .pos, .any, .any⟩
        (by simp [inCol, inRow, flagged, hc])
        (used_goal (by simp only [Dir.x, Dir.y]; unfold GoalAt; omega))

/-- Every terminal receives an arc from a used point. -/
private theorem fed_goal {b : ℕ → ℕ → Prop}
    (hmono : ∀ c j, 0 < c → c ≤ g.cols → j + 1 < g.rows → b c j → b c (j + 1))
    (hrow : ∀ j < g.rows, g.Lit b (g.cols + 1) j) {x y : ℕ} (hx : x < g.width) (hy : y < g.height)
    (h : g.GoalAt x y) : g.Fed b x y := by
  obtain ⟨c, r, hr, rfl⟩ : ∃ c r, r < 6 ∧ x = 6 * c + r :=
    ⟨x / 6, x % 6, Nat.mod_lt _ (by decide), (Nat.div_add_mod x 6).symm⟩
  obtain ⟨j, q, hq, rfl⟩ : ∃ j q, q < 4 ∧ y = 4 * j + q :=
    ⟨y / 4, y % 4, Nat.mod_lt _ (by decide), (Nat.div_add_mod y 4).symm⟩
  have h : (j = 0 ∧ q = 0 ∧ 0 < 6 * c + r) ∨ (r = 5 ∧ q = 2) ∨ 0 < c ∧
      ((q = 0 ∧ 0 < j ∧ (r < 4 ∨ r = 4 ∧ j < g.rows)) ∨ (r = 1 ∧ (q = 1 ∨ q = 3)) ∨
        (q = 2 ∧ (r = 3 ∨ r = 4))) := by
    unfold GoalAt at h
    omega
  have hw : g.width = 6 * g.cols + 10 := rfl
  have hh : g.height = 4 * g.rows + 1 := rfl
  -- The choice at the gate of a cell or of a supply line is used.
  have cell (c j : ℕ) (hc : 0 < c) (hcC : c ≤ g.cols) (hj : j < g.rows) {p : ℕ × ℕ}
      (hp : g.choice b (6 * c + 4) (4 * j + 2) = p) : g.Used b p :=
    used_choice (by omega) (by omega) (by unfold GateAt; omega) hp
  have line (c j : ℕ) (hc : 0 < c) (hcC : c ≤ g.cols + 1) (hj : j < g.rows) {p : ℕ × ℕ}
      (hp : g.choice b (6 * c + 1) (4 * j + 3) = p) : g.Used b p :=
    used_choice (by omega) (by omega) (by unfold GateAt; omega) hp
  rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨hc, ⟨rfl, hj, hr' | ⟨rfl, hj'⟩⟩ | ⟨rfl, rfl | rfl⟩ |
    ⟨rfl, rfl | rfl⟩⟩
  · -- the top row
    have hρ : (⟨r, 0, .w, if r = 0 then .pos else .any, .first, .any⟩ : Rule) ∈ rules := by
      interval_cases r <;> decide
    refine fed_of hr hq _ ⟨?_, by simp [inRow], rfl⟩ ?_ hρ ⟨rfl, rfl⟩
    · split_ifs with h₀
      · simp only [inCol, decide_eq_true_eq]; omega
      · rfl
    · by_cases h₁ : 6 * c + r = 1
      · exact Or.inl (by simp only [Dir.x, Dir.y, h₁])
      · exact used_goal (Or.inl ⟨rfl, by simp only [Dir.x]; omega⟩)
  · -- the terminal on the right of a cell
    by_cases hl : g.Lit b (c + 1) j
    · have hs : 0 < c ∧ (g.Lit b c j ∨ g.top c j = true ∧ b c j ∨ g.bot c j = true ∧ ¬b c j) := by
        obtain ⟨c', hc', h₀, h₁, h₂⟩ := hl
        rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with h₃ | rfl
        · exact ⟨by omega, Or.inl ⟨c', h₃, h₀, h₁, h₂⟩⟩
        · exact ⟨h₀, Or.inr h₂⟩
      obtain ⟨hc, hs⟩ := hs
      obtain ⟨h₁, h₂, h₃, h₄⟩ := g.choice_cell b c j
      by_cases hb : b c j
      · by_cases ht : g.top c j = true
        · exact fed_of hr hq ⟨5, 2, .nw, .pos, .any, .top⟩
            (by simp [inCol, inRow, flagged, hc, ht])
            (cell c j hc (by omega) (by omega) (h₂ hb (by simp [ht])))
        · have hl : g.Lit b c j := by tauto
          have ht := Bool.eq_false_iff.mpr ht
          exact fed_of hr hq ⟨5, 2, .n, .pos, .any, .topOff⟩
            (by simp [inCol, inRow, flagged, hc, ht])
            (cell c j hc (by omega) (by omega) (h₁ hb ⟨ht, hl⟩))
      · by_cases ht : g.bot c j = true
        · exact fed_of hr hq ⟨5, 2, .sw, .pos, .any, .bot⟩
            (by simp [inCol, inRow, flagged, hc, ht])
            (cell c j hc (by omega) (by omega) (h₄ hb (by simp [ht])))
        · have hl : g.Lit b c j := by tauto
          have ht := Bool.eq_false_iff.mpr ht
          exact fed_of hr hq ⟨5, 2, .s, .pos, .any, .botOff⟩
            (by simp [inCol, inRow, flagged, hc, ht])
            (cell c j hc (by omega) (by omega) (h₃ hb ⟨ht, hl⟩))
    · exact fed_of hr hq ⟨5, 2, .e, .any, .any, .any⟩ ⟨rfl, rfl, rfl⟩
        (line (c + 1) j (by omega) (by omega) (by omega) ((g.choice_line b (c + 1) j).2 hl))
  · -- the lower rows of the supply lines
    interval_cases r
    · exact fed_of hr hq ⟨0, 0, .e, .pos, .pos, .any⟩
        (by simp [inCol, inRow, flagged, hc, hj])
        (used_goal (by simp only [Dir.x, Dir.y]; unfold GoalAt; omega))
    · exact fed_of hr hq ⟨1, 0, .n, .pos, .pos, .any⟩
        (by simp [inCol, inRow, flagged, hc, hj])
        (used_goal (by simp only [Dir.x, Dir.y]; unfold GoalAt; omega))
    · exact fed_of hr hq ⟨2, 0, .w, .pos, .pos, .any⟩
        (by simp [inCol, inRow, flagged, hc, hj])
        (used_goal (by simp only [Dir.x, Dir.y]; unfold GoalAt; omega))
    · exact fed_of hr hq ⟨3, 0, .w, .pos, .pos, .any⟩
        (by simp [inCol, inRow, flagged, hc, hj])
        (used_goal (by simp only [Dir.x, Dir.y]; unfold GoalAt; omega))
  · -- the terminal between two cells
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    by_cases hb : b c (j + 1)
    · obtain ⟨h₁, h₂, -, -⟩ := g.choice_cell b c (j + 1)
      by_cases ht : g.top c (j + 1) = false ∧ g.Lit b c (j + 1)
      · exact fed_of hr hq ⟨4, 0, .se, .pos, .mid, .topOff⟩
          (by simp [inCol, inRow, flagged, hc, hj', ht.1])
          (cell c (j + 1) hc (by omega) hj' (h₁ hb ht))
      · exact fed_of hr hq ⟨4, 0, .s, .pos, .mid, .any⟩
          (by simp [inCol, inRow, flagged, hc, hj'])
          (cell c (j + 1) hc (by omega) hj' (h₂ hb ht))
    · have hb : ¬b c j := fun h => hb (hmono c j hc (by omega) hj' h)
      obtain ⟨-, -, h₃, h₄⟩ := g.choice_cell b c j
      by_cases ht : g.bot c j = false ∧ g.Lit b c j
      · exact fed_of hr hq ⟨4, 0, .ne, .pos, .mid, .botOffAbove⟩
          (by simp [inCol, inRow, flagged, hc, hj', ht.1])
          (cell c j hc (by omega) (by omega) (h₃ hb ht))
      · exact fed_of hr hq ⟨4, 0, .n, .pos, .mid, .any⟩
          (by simp [inCol, inRow, flagged, hc, hj'])
          (cell c j hc (by omega) (by omega) (h₄ hb ht))
  · -- the supply line above a gate
    exact fed_of hr hq ⟨1, 1, .n, .pos, .any, .any⟩
      (by simp [inCol, inRow, flagged, hc])
      (used_goal (by simp only [Dir.x, Dir.y]; unfold GoalAt; omega))
  · -- the gate of a supply line
    obtain ⟨h₁, h₂⟩ := g.choice_line b c j
    by_cases hl : g.Lit b c j
    · exact fed_of hr hq ⟨1, 3, .ne, .pos, .any, .any⟩
        (by simp [inCol, inRow, flagged, hc]) (line c j hc (by omega) (by omega) (h₁ hl))
    · exact fed_of hr hq ⟨1, 3, .nw, .pos, .any, .any⟩
        (by simp [inCol, inRow, flagged, hc]) (line c j hc (by omega) (by omega) (h₂ hl))
  · -- the terminal on the left of a cell
    by_cases hl : g.Lit b c j
    · exact fed_of hr hq ⟨3, 2, .w, .pos, .any, .any⟩
        (by simp [inCol, inRow, flagged, hc])
        (line c j hc (by omega) (by omega) ((g.choice_line b c j).1 hl))
    · have hcC : c ≤ g.cols := by
        by_contra h
        obtain rfl : c = g.cols + 1 := by omega
        exact hl (hrow j (by omega))
      obtain ⟨-, h₂, -, h₄⟩ := g.choice_cell b c j
      by_cases hb : b c j
      · exact fed_of hr hq ⟨3, 2, .ne, .cell, .any, .any⟩
          (by simp [inCol, inRow, flagged, hc, hcC])
          (cell c j hc hcC (by omega) (h₂ hb fun h => hl h.2))
      · exact fed_of hr hq ⟨3, 2, .se, .cell, .any, .any⟩
          (by simp [inCol, inRow, flagged, hc, hcC])
          (cell c j hc hcC (by omega) (h₄ hb fun h => hl h.2))
  · -- the gate of a cell
    obtain ⟨h₁, h₂, h₃, h₄⟩ := g.choice_cell b c j
    have hcC : c ≤ g.cols := by omega
    by_cases hb : b c j
    · by_cases ht : g.top c j = false ∧ g.Lit b c j
      · exact fed_of hr hq ⟨4, 2, .ne, .pos, .any, .topOff⟩
          (by simp [inCol, inRow, flagged, hc, ht.1]) (cell c j hc hcC (by omega) (h₁ hb ht))
      · exact fed_of hr hq ⟨4, 2, .n, .pos, .any, .any⟩
          (by simp [inCol, inRow, flagged, hc]) (cell c j hc hcC (by omega) (h₂ hb ht))
    · by_cases ht : g.bot c j = false ∧ g.Lit b c j
      · exact fed_of hr hq ⟨4, 2, .se, .pos, .any, .botOff⟩
          (by simp [inCol, inRow, flagged, hc, ht.1]) (cell c j hc hcC (by omega) (h₃ hb ht))
      · exact fed_of hr hq ⟨4, 2, .s, .pos, .any, .any⟩
          (by simp [inCol, inRow, flagged, hc]) (cell c j hc hcC (by omega) (h₄ hb ht))

/-- Signals that on the way down only change from off to on, and that select a merged half-cell in
every row, give a solution. -/
private theorem feasible_of_signals {b : ℕ → ℕ → Prop}
    (hmono : ∀ c j, 0 < c → c ≤ g.cols → j + 1 < g.rows → b c j → b c (j + 1))
    (hrow : ∀ j < g.rows, ∃ c, 0 < c ∧ c ≤ g.cols ∧
      (g.top c j = true ∧ b c j ∨ g.bot c j = true ∧ ¬b c j)) :
    DirectedSteinerTreePlanarAcyclicFeasible g.instanceOf := by
  have hrow (j : ℕ) (hj : j < g.rows) : g.Lit b (g.cols + 1) j := by
    obtain ⟨c, h₀, h₁, h₂⟩ := hrow j hj
    exact ⟨c, by omega, h₀, h₁, h₂⟩
  let f (v : ℕ) : ℕ :=
    g.code (g.choice b (v % g.width) (v / g.width)).1 (g.choice b (v % g.width) (v / g.width)).2
  -- A point with a used source has an incoming arc from the source, a terminal or a chosen option.
  have feed {x y : ℕ} (hx : x < g.width) (hy : y < g.height) (h : g.Fed b x y) :
      ∃ u, (u, g.code x y) ∈ g.arcs ∧ (u = 0 ∨ u ∈ g.goals ∨ u ∈ g.gates.map f) := by
    obtain ⟨ρ, hρ, h₁, h₂⟩ := h
    have hlt := dir_lt hx hy ρ hρ h₁
    refine ⟨_, arc_of hx hy hρ h₁, ?_⟩
    rcases h₂ with h₂ | h₂ | ⟨x', y', hx', hy', h₃, h₄⟩
    · obtain ⟨h₃, h₄⟩ := Prod.ext_iff.mp h₂
      exact Or.inl (by simp only at h₃ h₄; rw [h₃, h₄, code, Nat.zero_mul])
    · exact Or.inr (Or.inl ((goal_code hlt.1 hlt.2).mpr h₂))
    · refine Or.inr (Or.inr (List.mem_map.mpr ⟨_, (gate_code hx' hy').mpr h₃, ?_⟩))
      simp only [f, code_mod hx', code_div hx', ← h₄]
  obtain ⟨A', h₁, h₂, h₃⟩ := Network.feasible_of_choice (A := g.arcs) (T := g.goals)
    (D := g.gates) (s := 0) (rk := fun v => g.rank (v % g.width) (v / g.width)) (f := f) nodup_arcs
    (fun u v h => rank_of_arc h)
    (fun v hv => by
      rcases hv with hv | hv
      · obtain ⟨hv, h⟩ := mem_goals.mp hv
        have := feed (mod_lt v) (div_lt hv) (fed_goal hmono hrow (mod_lt v) (div_lt hv) h)
        rwa [code_eta] at this
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hv
        obtain ⟨hd, h⟩ := mem_gates.mp hd
        have hlt := choice_lt b h (mod_lt d) (div_lt hd)
        exact feed hlt.1 hlt.2 (fed_choice b h))
  exact ⟨A', h₁, h₂, h₃⟩

end Board

end Layout

namespace Formula

open Layout Cslib.Complexity.DenseSAT

/-! ### The board of a formula -/

/-- The board of a formula with `n` variables and `m` clauses, where `lit j k` says that clause `j`
contains the literal `k`: variable `k / 2`, positive for even `k`. Column `k + 1` belongs to
literal `k`. The first `n` rows say that one of the two literals of a variable is true, the next
`m` rows are the clauses, and the last `n` rows say that one of the two literals is false. -/
private def board (n m : ℕ) (lit : ℕ → ℕ → Bool) : Board where
  cols := 2 * n
  rows := 2 * n + m
  top c j := decide (j < n) && decide ((c - 1) / 2 = j) ||
    (decide (n ≤ j) && decide (j < n + m)) && lit (j - n) (c - 1)
  bot c j := decide (n + m ≤ j) && decide ((c - 1) / 2 = j - (n + m))

/-- The board of a formula has a solution exactly when an assignment makes a literal of every
clause true. -/
private theorem board_feasible_iff (n m : ℕ) (lit : ℕ → ℕ → Bool) :
    DirectedSteinerTreePlanarAcyclicFeasible (board n m lit).instanceOf ↔
      ∃ a : ℕ → Bool, ∀ j < m, ∃ k < 2 * n, lit j k = true ∧ a (k / 2) = decide (k % 2 = 0) := by
  classical
  constructor
  · intro h
    obtain ⟨b, hmono, hrow⟩ := Board.signals_of_feasible h
    change ∀ c j, 0 < c → c ≤ 2 * n → j + 1 < 2 * n + m → b c j → b c (j + 1) at hmono
    change ∀ j < 2 * n + m, ∃ c, 0 < c ∧ c ≤ 2 * n ∧ _ at hrow
    have later {c j j' : ℕ} (hc : 0 < c) (hc' : c ≤ 2 * n) (hj : j ≤ j') (hj' : j' < 2 * n + m)
        (hb : b c j) : b c j' := by
      induction j', hj using Nat.le_induction with
      | base => exact hb
      | succ j' _ ih => exact hmono c j' hc hc' hj' (ih (by omega))
    refine ⟨fun i => decide (b (2 * i + 1) i), fun j hj => ?_⟩
    obtain ⟨c, hc, hc', h₁⟩ := hrow (n + j) (by omega)
    simp only [board, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h₁
    have h₂ : lit j (c - 1) = true ∧ b c (n + j) := by
      rcases h₁ with ⟨⟨h, -⟩ | ⟨-, h⟩, hb⟩ | ⟨⟨h, -⟩, -⟩
      · omega
      · exact ⟨by rwa [Nat.add_sub_cancel_left] at h, hb⟩
      · omega
    obtain ⟨hlit, hb⟩ := h₂
    -- One literal of the variable is on from its own row on, and the other one is off at the end.
    obtain ⟨p, hp, hp', h₁⟩ := hrow ((c - 1) / 2) (by omega)
    simp only [board, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h₁
    have hpb : (p - 1) / 2 = (c - 1) / 2 ∧ b p ((c - 1) / 2) := by
      rcases h₁ with ⟨⟨-, h⟩ | ⟨⟨h, -⟩, -⟩, hb⟩ | ⟨⟨h, -⟩, -⟩
      · exact ⟨h, hb⟩
      · omega
      · omega
    obtain ⟨q, hq, hq', h₁⟩ := hrow (n + m + (c - 1) / 2) (by omega)
    simp only [board, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h₁
    have hqb : (q - 1) / 2 = (c - 1) / 2 ∧ ¬b q (n + m + (c - 1) / 2) := by
      rcases h₁ with ⟨⟨h, -⟩ | ⟨⟨-, h⟩, -⟩, -⟩ | ⟨⟨-, h⟩, hb⟩
      · omega
      · omega
      · exact ⟨by omega, hb⟩
    have hqc : q ≠ c := by
      rintro rfl
      exact hqb.2 (later hq hq' (by omega) (by omega) hb)
    have hqp : q ≠ p := by
      rintro rfl
      exact hqb.2 (later hq hq' (by omega) (by omega) hpb.2)
    obtain rfl : p = c := by omega
    refine ⟨p - 1, by omega, hlit, ?_⟩
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · intro h
      by_contra h'
      rw [show 2 * ((p - 1) / 2) + 1 = q by omega] at h
      exact hqb.2 (later hq hq' (by omega) (by omega) h)
    · intro h
      rw [show 2 * ((p - 1) / 2) + 1 = p by omega]
      exact hpb.2
  · rintro ⟨a, ha⟩
    refine Board.feasible_of_signals (b := fun c _ => a ((c - 1) / 2) = decide ((c - 1) % 2 = 0))
      (fun _ _ _ _ _ h => h) fun j hj => ?_
    change j < 2 * n + m at hj
    change ∃ c, 0 < c ∧ c ≤ 2 * n ∧ _
    simp only [board, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rcases lt_or_ge j n with h₁ | h₁
    · refine ⟨2 * j + (if a j then 0 else 1) + 1, by omega, by split_ifs <;> omega,
        Or.inl ⟨Or.inl ⟨h₁, by split_ifs <;> omega⟩, ?_⟩⟩
      have h₂ : (2 * j + (if a j then 0 else 1) + 1 - 1) / 2 = j := by split_ifs <;> omega
      rw [h₂]
      cases a j <;> simp
    rcases lt_or_ge j (n + m) with h₂ | h₂
    · obtain ⟨k, hk, hlit, hak⟩ := ha (j - n) (by omega)
      exact ⟨k + 1, by omega, by omega,
        Or.inl ⟨Or.inr ⟨⟨h₁, h₂⟩, by rwa [Nat.add_sub_cancel]⟩, by rwa [Nat.add_sub_cancel]⟩⟩
    · obtain ⟨i, hi⟩ : ∃ i, i = j - (n + m) := ⟨_, rfl⟩
      rw [← hi]
      refine ⟨2 * i + (if a i then 1 else 0) + 1, by omega, by split_ifs <;> omega,
        Or.inr ⟨⟨h₂, by split_ifs <;> omega⟩, ?_⟩⟩
      have h₃ : (2 * i + (if a i then 1 else 0) + 1 - 1) / 2 = i := by split_ifs <;> omega
      rw [h₃]
      cases a i <;> simp

open DominatingSetPartialGrid.Construction DominatingSetPartialGrid.PadDense

/-- Whether clause `j` of the formula coded by `w` contains the literal `k`. -/
private def litOf (w : List Bool) (j k : ℕ) : Bool :=
  (paddedBits (w.length / 2) (decodeCNF w)).getD (j * (2 * (w.length / 2)) + k) false

private theorem satisfiable_iff (w : List Bool) :
    (∃ a : ℕ → Bool, ∀ j < (decodeCNF w).length, ∃ k < 2 * (w.length / 2),
      litOf w j k = true ∧ a (k / 2) = decide (k % 2 = 0)) ↔ SAT w := by
  have hlen := decodeCNF_clause_length_le w
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨(List.range (w.length / 2)).map a, fun c hc => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨k, hk, hlit, hak⟩ := ha j hj
    refine ⟨k / 2, decide (k % 2 = 0), (getD_paddedBits hlen hj hk).mp hlit, ?_⟩
    have hk' : k / 2 < w.length / 2 := by omega
    simp [hk', hak]
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a.getD i false, fun j hj => ?_⟩
    obtain ⟨i, b, hslot, hval⟩ := ha _ (List.getElem_mem hj)
    have hi := (List.getElem?_eq_some_iff.mp hslot).1.trans_le (hlen _ (List.getElem_mem hj))
    have hk : 2 * i + (if b then 0 else 1) < 2 * (w.length / 2) := by split_ifs <;> omega
    have hk₁ : (2 * i + (if b then 0 else 1)) / 2 = i := by split_ifs <;> omega
    have hk₂ : decide ((2 * i + (if b then 0 else 1)) % 2 = 0) = b := by cases b <;> simp
    refine ⟨_, hk, (getD_paddedBits hlen hj hk).mpr ?_, ?_⟩
    · rw [hk₁, hk₂, hslot]
    · rw [hk₁, hk₂]
      simp [List.getD_eq_getElem?_getD, hval]

end Formula

namespace Writer

open Layout Formula MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open MetaMathlibExt.ComplexityTheory.PolyTime (comp2 const band bor bnot)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan BinaryNatArith
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)
open DominatingSetPartialGrid.Construction DominatingSetPartialGrid.PadDense
open Cslib.Complexity.DenseSAT (decodeCNF SAT denseSatDec)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

/-! ### The reduction on bit strings -/

/-- One step of reading the three fields of `1ⁿ 0 1ᵐ 0 x`, named `some false`, `some true` and
`none`. The state is the field that is being read, and only the bits of the field `i` are copied,
those of the first two fields as zeros. -/
private def fieldStep (i : Option Bool) : Option Bool → Bool → Option Bool × List Bool
  | none, b => (none, if i = none then [b] else [])
  | some false, true => (some false, if i = some false then [false] else [])
  | some false, false => (some true, [])
  | some true, true => (some true, if i = some true then [false] else [])
  | some true, false => (none, [])

private def readField (i : Option Bool) : List Bool → List Bool :=
  scan (fieldStep i) (fun _ => []) (some false)

private theorem readField_eq (i : Option Bool) (n m : ℕ) (x : List Bool) :
    readField i (List.replicate n true ++ false :: (List.replicate m true ++ false :: x)) =
      if i = none then x else if i = some false then List.replicate n false
        else List.replicate m false := by
  have h₂ (x : List Bool) :
      scan (fieldStep i) (fun _ => []) none x = if i = none then x else [] := by
    induction x with
    | nil => simp [scan]
    | cons b x ih => by_cases h : i = none <;> simp_all [scan, fieldStep]
  have h₁ (m : ℕ) : scan (fieldStep i) (fun _ => []) (some true)
      (List.replicate m true ++ false :: x) =
        if i = none then x else if i = some true then List.replicate m false else [] := by
    induction m with
    | zero => rcases i with _ | _ | _ <;> simp [scan, fieldStep, h₂]
    | succ m ih =>
      rcases i with _ | _ | _ <;> simp_all [scan, fieldStep, List.replicate_succ]
  unfold readField
  induction n with
  | zero => rcases i with _ | _ | _ <;> simp [scan, fieldStep, h₁]
  | succ n ih => rcases i with _ | _ | _ <;> simp_all [scan, fieldStep, List.replicate_succ]

/-- The board read off a padded formula `1ⁿ 0 1ᵐ 0 x`. -/
private def boardOf (y : List Bool) : Board :=
  board (readField (some false) y).length (readField (some true) y).length fun j k =>
    (readField none y).getD (j * (2 * (readField (some false) y).length) + k) false

private def reduce (w : List Bool) : List Bool := bitEncode (boardOf (padDense w)).instanceOf

private theorem reduce_correct (w : List Bool) :
    denseSatDec w = directedSteinerTreePlanarAcyclicDec (reduce w) := by
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, directedSteinerTreePlanarAcyclicDec, reduce, bitDecode_bitEncode,
    decide_eq_true_eq]
  rw [and_iff_right Board.wellFormed, boardOf, board_feasible_iff, ← satisfiable_iff]
  by_cases h : (decodeCNF w).isEmpty
  · have hp : padDense w = [] := by simp [padDense, h]
    have hl : (decodeCNF w).length = 0 := by simpa using h
    simp [hp, hl, readField, scan]
  · have hp : padDense w = List.replicate (w.length / 2) true ++ false ::
        (List.replicate (decodeCNF w).length true ++ false ::
          paddedBits (w.length / 2) (decodeCNF w)) := by
      simp [padDense, h]
    simp only [hp, readField_eq, reduceCtorEq, ↓reduceIte, Option.some.injEq, Bool.true_eq_false,
      List.length_replicate, litOf]

/-! ### The writer runs in polynomial time -/

private theorem poly_id : IsPolyTime (fun y : List Bool => y) := ⟨Turing.idComputableInPolyTime _⟩

private theorem poly_field (i : Option Bool) : IsPolyTime (readField i) := polyScan _ _ _

private theorem count_vars : PolyCount fun y => (readField (some false) y).length :=
  PolyCount.length (poly_field _)

private theorem count_clauses : PolyCount fun y => (readField (some true) y).length :=
  PolyCount.length (poly_field _)

private theorem count_size : PolyCount fun y => (boardOf y).size :=
  ((((PolyCount.const 4).mul (((PolyCount.const 2).mul count_vars).add count_clauses)).add
    (PolyCount.const 1)).mul
      (((PolyCount.const 6).mul ((PolyCount.const 2).mul count_vars)).add (PolyCount.const 10)))

/-- A count in unary is a polynomial-time number. -/
private theorem number {n : List Bool → ℕ} (hn : PolyCount n) : IsPolyTime n :=
  polyDecode hn.binary

section Expressions

variable {f h : List Bool → ℕ} {p q : List Bool → Bool}

private theorem poly_add (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime fun s => f s + h s := comp2 hf hh isPolyTime_natAdd

private theorem poly_sub (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime fun s => f s - h s := comp2 hf hh isPolyTime_natSub

private theorem poly_mul (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime fun s => f s * h s := comp2 hf hh isPolyTime_natMul

private theorem poly_div (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime fun s => f s / h s := comp2 hf hh isPolyTime_natDiv

private theorem poly_mod (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime fun s => f s % h s := comp2 hf hh isPolyTime_natMod

private theorem poly_lt (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime fun s => decide (f s < h s) := comp2 hf hh isPolyTime_natLt

private theorem poly_le (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime fun s => decide (f s ≤ h s) := comp2 hf hh isPolyTime_natLe

private theorem poly_and (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun s => p s && q s := comp2 hp hq band

private theorem poly_or (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun s => p s || q s := comp2 hp hq bor

private theorem poly_eq (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime fun s => decide (f s = h s) := by
  convert poly_and (poly_le hf hh) (poly_le hh hf) using 2 with s
  rw [← Bool.decide_and]
  exact decide_eq_decide.mpr le_antisymm_iff

end Expressions

private theorem frameAt_bits (x : List Bool) (i : ℕ) :
    (frameAt (bitEncode i) (bitEncode x)).headD false = x.getD i false := by
  have h : undelimitBlocks (bitEncode x) = some (x.map bitEncode) :=
    undelimitBlocks_flatten_delimit _
  simp only [frameAt, h, BinaryNatEncoding.bitEncode_nat, decode_encodeNat,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  cases x[i]? <;> rfl

section Board

variable {y : List Bool → List Bool} {f h : List Bool → ℕ}

private theorem poly_top (hy : IsPolyTime y) (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime fun s => (boardOf (y s)).top (f s) (h s) := by
  have hn := hy.comp (number count_vars)
  have hm := hy.comp (number count_clauses)
  have hk := poly_sub hf (const 1)
  have hi := poly_add (poly_mul (poly_sub hh hn) (poly_mul (const 2) hn)) hk
  have hl := polyHead
    (polyFrameAt (hi.comp polyEncode) ((hy.comp (poly_field none)).comp polyEncode))
  simp only [Function.comp_apply, frameAt_bits] at hl
  exact poly_or (poly_and (poly_lt hh hn) (poly_eq (poly_div hk (const 2)) hh))
    (poly_and (poly_and (poly_le hn hh) (poly_lt hh (poly_add hn hm))) hl)

private theorem poly_bot (hy : IsPolyTime y) (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime fun s => (boardOf (y s)).bot (f s) (h s) := by
  have hs := poly_add (hy.comp (number count_vars)) (hy.comp (number count_clauses))
  exact poly_and (poly_le hs hh)
    (poly_eq (poly_div (poly_sub hf (const 1)) (const 2)) (poly_sub hh hs))

private theorem poly_cols (hy : IsPolyTime y) : IsPolyTime fun s => (boardOf (y s)).cols :=
  poly_mul (const 2) (hy.comp (number count_vars))

private theorem poly_rows (hy : IsPolyTime y) : IsPolyTime fun s => (boardOf (y s)).rows :=
  poly_add (poly_mul (const 2) (hy.comp (number count_vars))) (hy.comp (number count_clauses))

private theorem poly_width (hy : IsPolyTime y) : IsPolyTime fun s => (boardOf (y s)).width :=
  poly_add (poly_mul (const 6) (poly_cols hy)) (const 10)

private theorem poly_applies (ρ : Rule) (hy : IsPolyTime y) (hf : IsPolyTime f)
    (hh : IsPolyTime h) : IsPolyTime fun s => (boardOf (y s)).applies (f s) (h s) ρ := by
  have hc := poly_div hf (const 6)
  have hj := poly_div hh (const 4)
  refine poly_and (poly_and (poly_eq (poly_mod hf (const 6)) (const _))
    (poly_eq (poly_mod hh (const 4)) (const _))) (poly_and ?_ (poly_and ?_ ?_))
  · cases ρ.col
    · exact const true
    · exact poly_lt (const 0) hc
    · exact poly_and (poly_lt (const 0) hc) (poly_le hc (poly_cols hy))
  · cases ρ.row
    · exact const true
    · exact poly_lt hj (const 1)
    · exact poly_lt (const 0) hj
    · exact poly_and (poly_lt (const 0) hj) (poly_lt hj (poly_rows hy))
  · cases ρ.flag
    · exact const true
    · exact poly_top hy hc hj
    · exact (poly_top hy hc hj).comp bnot
    · exact poly_bot hy hc hj
    · exact (poly_bot hy hc hj).comp bnot
    · exact (poly_bot hy hc (poly_sub hj (const 1))).comp bnot

private theorem poly_goal (hy : IsPolyTime y) (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime fun s => decide ((boardOf (y s)).GoalAt (f s) (h s)) := by
  have hc := poly_lt (const 0) (poly_div hf (const 6))
  have x (r : ℕ) := poly_eq (poly_mod hf (const 6)) (const r)
  have q (r : ℕ) := poly_eq (poly_mod hh (const 4)) (const r)
  have h := poly_or (poly_and (poly_eq hh (const 0)) (poly_lt (const 0) hf))
    (poly_or (poly_and (x 5) (q 2)) (poly_and hc (poly_or
      (poly_and (q 0) (poly_and (poly_lt (const 0) hh) (poly_or (poly_lt (poly_mod hf (const 6))
        (const 4)) (poly_and (x 4) (poly_lt (poly_div hh (const 4)) (poly_rows hy))))))
      (poly_or (poly_and (x 1) (poly_or (q 1) (q 3))) (poly_and (q 2) (poly_or (x 3) (x 4)))))))
  convert h using 2 with s
  rw [Bool.eq_iff_iff]
  simp only [Board.GoalAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

private theorem poly_gate (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime fun s => decide (Board.GateAt (f s) (h s)) := by
  have x (r : ℕ) := poly_eq (poly_mod hf (const 6)) (const r)
  have q (r : ℕ) := poly_eq (poly_mod hh (const 4)) (const r)
  have h := poly_and (poly_lt (const 0) (poly_div hf (const 6)))
    (poly_or (poly_and (x 4) (q 2)) (poly_and (x 1) (q 3)))
  convert h using 2 with s
  rw [Bool.eq_iff_iff]
  simp only [Board.GateAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

private theorem poly_source (d : Dir) (hy : IsPolyTime y) (hf : IsPolyTime f)
    (hh : IsPolyTime h) :
    IsPolyTime fun s => (boardOf (y s)).code (d.x (f s)) (d.y (h s)) := by
  have hx : IsPolyTime fun s => d.x (f s) := by
    cases d <;> first | exact hf | exact poly_sub hf (const 1) | exact poly_add hf (const 1)
  have hy' : IsPolyTime fun s => d.y (h s) := by
    cases d <;> first | exact hh | exact poly_sub hh (const 1) | exact poly_add hh (const 1)
  exact poly_add (poly_mul hy' (poly_width hy)) hx

end Board

/-- Writing the elements of a list that pass a test is writing, for each element, its code or
nothing. -/
private theorem write_filter {α β : Type} (l : List α) (p : α → Bool) (f : α → List β) :
    (l.filter p).flatMap f = l.flatMap fun a => if p a then f a else [] := by
  rw [← List.filterMap_eq_filter, List.filterMap_eq_flatMap_toList, List.flatMap_assoc]
  exact congrArg l.flatMap (funext fun a => by cases h : p a <;> simp [Option.guard, h])

private theorem poly_arcs : IsPolyTime fun y => bitEncode (boardOf y).arcs := by
  simp only [Board.arcs, bitEncode_eq_flatMap, List.flatMap_assoc, List.flatMap_map, write_filter]
  have hv := polyFirstFrame.comp (number (PolyCount.length poly_id))
  have hx := poly_mod hv (poly_width polyAfterFrame)
  have hy := poly_div hv (poly_width polyAfterFrame)
  refine polyFlatMapRange count_size ?_
  -- One writer per rule, one after the other.
  generalize rules = l
  induction l with
  | nil => exact polyConst []
  | cons ρ l ih =>
    exact polyAppend (polyIte (poly_applies ρ polyAfterFrame hx hy)
      ((comp2 (poly_source ρ.d polyAfterFrame hx hy) hv PolyTime.polyId).comp
        (polyEncode.comp polyDelimit)) (polyConst [])) ih

/-- A test on the coordinates of the points, evaluated at the point whose number is the length of
the first frame. -/
private theorem poly_point {p : Board → ℕ → ℕ → Bool}
    (hp : ∀ {y : List Bool → List Bool} {f h : List Bool → ℕ}, IsPolyTime y → IsPolyTime f →
      IsPolyTime h → IsPolyTime fun s => p (boardOf (y s)) (f s) (h s)) :
    IsPolyTime fun s => p (boardOf (afterFrame s))
      ((firstFrame s).length % (boardOf (afterFrame s)).width)
      ((firstFrame s).length / (boardOf (afterFrame s)).width) :=
  have hv := polyFirstFrame.comp (number (PolyCount.length poly_id))
  hp polyAfterFrame (poly_mod hv (poly_width polyAfterFrame))
    (poly_div hv (poly_width polyAfterFrame))

private theorem count_filter {p : List Bool → ℕ → Bool}
    (hp : IsPolyTime fun s => p (afterFrame s) (firstFrame s).length) :
    PolyCount fun y => ((List.range (boardOf y).size).filter (p y)).length := by
  have h := PolyCount.length (polyFlatMapRange count_size
    (f := fun y v => if p y v then [false] else []) (polyIte hp (polyConst [false]) (polyConst [])))
  convert h using 2 with y
  rw [← write_filter, List.length_flatMap]
  simp

private theorem poly_goals : IsPolyTime fun y => bitEncode (boardOf y).goals := by
  simp only [Board.goals, bitEncode_eq_flatMap, write_filter]
  exact polyFlatMapRange count_size (polyIte
    (poly_point (p := fun g x y => decide (g.GoalAt x y)) fun hy hf hh => poly_goal hy hf hh)
    ((polyFirstFrame.comp (number (PolyCount.length poly_id))).comp
      (polyEncode.comp polyDelimit)) (polyConst []))

private theorem poly_reduce : IsPolyTime reduce := by
  have hgoals : PolyCount fun y => (boardOf y).goals.length := count_filter
    (p := fun y v => decide ((boardOf y).GoalAt (v % (boardOf y).width) (v / (boardOf y).width)))
    (poly_point (p := fun g x y => decide (g.GoalAt x y)) fun hy hf hh => poly_goal hy hf hh)
  have hgates : PolyCount fun y => (boardOf y).gates.length := count_filter
    (p := fun y v => decide (Board.GateAt (v % (boardOf y).width) (v / (boardOf y).width)))
    (poly_point (p := fun _ x y => decide (Board.GateAt x y)) fun _ hf hh => poly_gate hf hh)
  have h := polyPack count_size.binary (polyPack poly_arcs (polyPack (polyConst (bitEncode 0))
    (polyPack poly_goals (hgoals.add hgates).binary)))
  exact isPolyTime_padDense.comp h

end Writer

/-- **SAT reduces to DIRECTED STEINER TREE in planar acyclic graphs with equal weights.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson (1984), STEINER TREE IN GRAPHS [ND12] (Provan,
1983). -/
public theorem satDec_polyManyOneRed_directedSteinerTreePlanarAcyclic :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec directedSteinerTreePlanarAcyclicDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
      Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨Writer.reduce, Writer.poly_reduce, Writer.reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.DirectedSteinerTreePlanarAcyclic
