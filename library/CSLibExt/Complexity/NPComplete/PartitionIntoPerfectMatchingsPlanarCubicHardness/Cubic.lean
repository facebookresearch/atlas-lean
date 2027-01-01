/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.Ports
public import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicDefs
import Mathlib.Data.List.ProdSigma

/-!
# Cubic graphs assembled from blocks

A layout specifies the internal graph of each block and a destination block and vertex for
each terminal. A reciprocal connection between different blocks supplies exactly the missing
neighbor. Enumerating increasing pairs gives an edge list in the required simple format.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic

open PartitionIntoPerfectMatchings (PartitionIntoPerfectMatchingsInstance Graph
  PartitionIntoPerfectMatchingsFeasible)

/-- A sequence of twelve-vertex blocks, with a destination (block, vertex) for each terminal. -/
structure Layout where
  size : ℕ
  shape : ℕ → Shape
  dest : ℕ → ℕ → ℕ × ℕ

namespace Layout

/-- A nonempty layout in which terminals are paired across distinct blocks. -/
structure Wired (l : Layout) : Prop where
  pos : 0 < l.size
  joins : ∀ b < l.size, ∀ i < 12, (l.shape b).terminal i →
    let p := l.dest b i
    p.1 < l.size ∧ p.2 < 12 ∧ p.1 ≠ b ∧ (l.shape p.1).terminal p.2 ∧ l.dest p.1 p.2 = (b, i)

/-- Local adjacency or the designated connection, expressed in block coordinates. -/
def Near (l : Layout) (b i c j : ℕ) : Prop :=
  (b = c ∧ (l.shape b).internal i j) ∨
  ((l.shape b).terminal i ∧ l.dest b i = (c, j))

open Classical in
/-- Enumerate increasing adjacent pairs of vertex numbers in lexicographic order. -/
noncomputable def edges (l : Layout) : List (ℕ × ℕ) :=
  let vs := List.range (12 * l.size)
  (vs ×ˢ vs).filter fun e => decide (e.1 < e.2 ∧
    l.Near (e.1 / 12) (e.1 % 12) (e.2 / 12) (e.2 % 12))

/-- The matching instance for the layout, with a bound of two on the number of parts. -/
noncomputable abbrev instanceOf (l : Layout) : PartitionIntoPerfectMatchingsInstance :=
  (12 * l.size, l.edges, 2)

/-- The bits seen at the external neighbors of a block. -/
def outside (l : Layout) (f : ℕ → ℕ → Bool) (b i : ℕ) : Bool :=
  f (l.dest b i).1 (l.dest b i).2

/-- Every closed neighborhood in each block contains two bits of each value. -/
def Balanced (l : Layout) (f : ℕ → ℕ → Bool) : Prop :=
  ∀ b < l.size, (l.shape b).Balanced (f b) (l.outside f b)

variable {l : Layout}

private theorem edge_iff (l : Layout) (x y : ℕ) :
    (x, y) ∈ l.edges ↔ (x < 12 * l.size ∧ y < 12 * l.size) ∧ x < y ∧
      l.Near (x / 12) (x % 12) (y / 12) (y % 12) := by
  simp only [edges, List.mem_filter, List.mem_product, List.mem_range, decide_eq_true_eq]

/-- A wired layout has a simple edge list and a positive palette bound at most its order. -/
theorem simple (h : l.Wired) : PartitionIntoPerfectMatchings.WellFormed l.instanceOf := by
  have hp := h.pos
  refine ⟨⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩,
    show 0 < 2 by decide, show 2 ≤ 12 * l.size by omega⟩
  rintro ⟨x, y⟩ he
  obtain ⟨⟨hx, hy⟩, hxy, _⟩ := (edge_iff l x y).mp he
  exact ⟨hx, hy, hxy.ne, fun hyx => hxy.asymm ((edge_iff l y x).mp hyx).2.1⟩

private theorem reverse (h : l.Wired) {b i c j : ℕ} (hb : b < l.size)
    (hi : i < 12) (hj : j < 12) (he : l.Near b i c j) : l.Near c j b i := by
  rcases he with ⟨rfl, he⟩ | ⟨ht, he⟩
  · exact .inl ⟨rfl, ((l.shape b).symm hi hj).mp he⟩
  have q := h.joins b hb i hi ht
  rw [he] at q
  exact .inr q.2.2.2

/-- For a wired layout, adjacency of two encoded vertices is exactly layout adjacency
at the quotient and remainder of each vertex number by twelve. -/
theorem adj (h : l.Wired) (v w : Fin (12 * l.size)) :
    (Graph l.instanceOf).Adj v w ↔
      l.Near (v.val / 12) (v.val % 12) (w.val / 12) (w.val % 12) := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  change (v ≠ w ∧ ((v.val, w.val) ∈ l.edges ∨ (w.val, v.val) ∈ l.edges)) ↔ _
  rw [edge_iff, edge_iff]
  have hv := v.isLt
  have hw := w.isLt
  constructor
  · rintro ⟨_, ⟨_, _, h'⟩ | ⟨_, _, h'⟩⟩
    · exact h'
    exact reverse h (by omega) (by omega) (by omega) h'
  intro he
  have hn : v ≠ w := by
    rintro rfl
    rcases he with ⟨_, _, he⟩ | ⟨ht, he⟩
    · have := (l.shape (v.val / 12)).neighbors (i := v.val % 12) (by omega)
      exact he.elim this.2.2.2.1 (fun e => e.elim this.2.2.2.2.1 this.2.2.2.2.2)
    have q := h.joins _ (by omega) _ (by omega) ht
    rw [he] at q
    exact q.2.2.1 rfl
  refine ⟨hn, ?_⟩
  rcases lt_or_gt_of_ne (show v.val ≠ w.val from fun e => hn (Fin.ext e)) with hlt | hgt
  · exact .inl ⟨⟨hv, hw⟩, hlt, he⟩
  exact .inr ⟨⟨hw, hv⟩, hgt, reverse h (by omega) (by omega) (by omega) he⟩

private def vertex (l : Layout) (b i : ℕ) (hb : b < l.size) (hi : i < 12) :
    Fin (12 * l.size) := ⟨12 * b + i, by omega⟩

private def third (l : Layout) (b i : ℕ) : ℕ × ℕ :=
  if ((l.shape b).nb i).2.2 = 12 then l.dest b i else (b, ((l.shape b).nb i).2.2)

private theorem neighborhood (h : l.Wired) (v : Fin (12 * l.size)) :
    let b := v.val / 12
    let i := v.val % 12
    let p := (l.shape b).nb i
    ∃ x y z : Fin (12 * l.size),
      x.val / 12 = b ∧ x.val % 12 = p.1 ∧ y.val / 12 = b ∧ y.val % 12 = p.2.1 ∧
      z.val / 12 = (l.third b i).1 ∧ z.val % 12 = (l.third b i).2 ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ∀ u, (Graph l.instanceOf).Adj v u ↔ u = x ∨ u = y ∨ u = z := by
  intro b i p
  have hb : b < l.size := by unfold b; omega
  have hi : i < 12 := by unfold i; omega
  obtain ⟨h1, h2, h3, _⟩ := (l.shape b).neighbors hi
  change p.1 < p.2.1 at h1
  change p.2.1 < p.2.2 at h2
  change p.2.2 ≤ 12 at h3
  have ht : (l.third b i).1 < l.size ∧ (l.third b i).2 < 12 ∧
      ((l.third b i).1 = b → (l.third b i).2 = p.2.2) := by
    unfold third
    split
    · rename_i he
      obtain ⟨hc, hj, hn, _⟩ := h.joins b hb i hi he
      exact ⟨hc, hj, fun e => (hn e).elim⟩
    · rename_i he
      change p.2.2 ≠ 12 at he
      exact ⟨hb, by change p.2.2 < 12; omega, fun _ => rfl⟩
  refine ⟨l.vertex b p.1 hb (by omega), l.vertex b p.2.1 hb (by omega),
    l.vertex _ _ ht.1 ht.2.1, ?_⟩
  have h4 := ht.2.1
  have h5 := ht.2.2
  simp only [vertex, ne_eq, Fin.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, fun u => ?_⟩
  rw [adj h, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
  change l.Near b i _ _ ↔ _
  unfold Near Shape.internal Shape.terminal
  simp only [third, ← show p = (l.shape b).nb i from rfl, Prod.ext_iff] at h4 ⊢
  split_ifs at h4 ⊢ <;> omega

open Classical in
/-- Every vertex of a wired layout has degree three. -/
theorem cubic (h : l.Wired) : (Graph l.instanceOf).IsRegularOfDegree 3 := by
  intro v
  obtain ⟨x, y, z, _, _, _, _, _, _, hxy, hxz, hyz, hu⟩ := neighborhood h v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_three]
  refine ⟨x, y, z, hxy, hxz, hyz, ?_⟩
  ext u
  rw [SimpleGraph.mem_neighborFinset, hu]
  simp

private theorem one {V : Type} (P : V → Prop) (f : V → Bool) (a : Bool) {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hp : ∀ u, P u ↔ u = x ∨ u = y ∨ u = z) :
    (∃! u, P u ∧ f u = a) ↔ a.toNat + (f x).toNat + (f y).toNat + (f z).toNat = 2 := by
  simp only [ExistsUnique, hp, or_and_right, and_assoc, exists_or, exists_eq_left,
    or_imp, forall_and, forall_eq, and_imp, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz]
  cases a <;> cases f x <;> cases f y <;> cases f z <;> simp

private theorem local_iff (h : l.Wired) (f : ℕ → ℕ → Bool) (v : Fin (12 * l.size)) :
    let b := v.val / 12
    let i := v.val % 12
    let p := (l.shape b).nb i
    (∃! u, (Graph l.instanceOf).Adj v u ∧ f (u.val / 12) (u.val % 12) = f b i) ↔
      (f b i).toNat + (f b p.1).toNat + (f b p.2.1).toNat +
        (if p.2.2 = 12 then l.outside f b i else f b p.2.2).toNat = 2 := by
  intro b i p
  obtain ⟨x, y, z, a, b', c, d, e, g, hxy, hxz, hyz, hu⟩ := neighborhood h v
  rw [one _ (fun u : Fin (12 * l.size) => f (u.val / 12) (u.val % 12)) _ hxy hxz hyz hu]
  simp only [a, b', c, d, e, g, third, outside, p, b, i]
  split <;> rfl

private theorem global_iff (h : l.Wired) (f : ℕ → ℕ → Bool) :
    (∀ v : Fin (12 * l.size), ∃! u, (Graph l.instanceOf).Adj v u ∧
      f (u.val / 12) (u.val % 12) = f (v.val / 12) (v.val % 12)) ↔ l.Balanced f := by
  constructor
  · intro hc b hb i hi
    have e := (local_iff h f _).mp (hc (l.vertex b i hb hi))
    simpa only [vertex, show (12 * b + i) / 12 = b by omega,
      show (12 * b + i) % 12 = i by omega] using e
  · intro hf v
    exact (local_iff h f v).mpr (hf _ (by omega) _ (by omega))

/-- For a wired layout, the induced matching condition with palette bound two
is equivalent to the existence of balanced bits on the blocks. -/
theorem feasible (h : l.Wired) :
    PartitionIntoPerfectMatchingsFeasible l.instanceOf ↔ ∃ f, l.Balanced f := by
  constructor
  · rintro ⟨k, hk, c, hc⟩
    change k ≤ 2 at hk
    let f (b i : ℕ) := if e : 12 * b + i < 12 * l.size then decide ((c ⟨_, e⟩).val = 0)
      else false
    have val (v : Fin (12 * l.size)) :
        f (v.val / 12) (v.val % 12) = decide ((c v).val = 0) := by
      simp only [f, Nat.div_add_mod, dite_eq_left v.isLt, Fin.eta]
    have eq (v u : Fin (12 * l.size)) :
        f (u.val / 12) (u.val % 12) = f (v.val / 12) (v.val % 12) ↔ c u = c v := by
      rw [val, val, decide_eq_decide, Fin.ext_iff]
      omega
    refine ⟨f, (global_iff h f).mp ?_⟩
    intro v
    have hm := hc (c v) (v := v) rfl
    simp only [SimpleGraph.Subgraph.induce_adj, SimpleGraph.Subgraph.top_adj,
      Set.mem_ofPred_eq, true_and] at hm
    simpa only [eq, and_comm] using hm
  · rintro ⟨f, hf⟩
    let c (v : Fin (12 * l.size)) : Fin 2 :=
      ⟨(f (v.val / 12) (v.val % 12)).toNat, Bool.toNat_lt _⟩
    have eq (v u : Fin (12 * l.size)) : c u = c v ↔
        f (u.val / 12) (u.val % 12) = f (v.val / 12) (v.val % 12) := by
      simp only [c, Fin.ext_iff]
      cases f (u.val / 12) (u.val % 12) <;> cases f (v.val / 12) (v.val % 12) <;> decide
    refine ⟨2, le_rfl, c, ?_⟩
    intro j v hv
    change c v = j at hv
    subst j
    have hm := (global_iff h f).mpr hf v
    simp only [SimpleGraph.Subgraph.induce_adj, SimpleGraph.Subgraph.top_adj,
      Set.mem_ofPred_eq, true_and]
    simpa only [eq, and_comm] using hm

end Layout
end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic
