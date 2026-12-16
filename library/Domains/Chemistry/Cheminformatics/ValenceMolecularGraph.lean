/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Molecular graphs under valence constraints

On a finite vertex type `V`, each vertex has an atom type and each unordered pair of distinct
vertices carries at most one bond, of order one, two, or three. The explicit degree counts bond
orders, not neighbors. For a budget `ν : A → ℕ`, admissibility means that every explicit degree
is at most the budget of the corresponding atom type. No enumeration of the alphabet is needed:
in particular this applies to every finite alphabet. Admissibility alone implies neither chemical
stability nor syntactic validity. Under a fixed SMILES syntax and interpretation, semantic validity
requires both valid syntax and an admissible denoted graph.

For each vertex, its ordinary degree bounds its explicit degree from below and three times its
ordinary degree bounds it from above. Summing the explicit degrees counts each bond order twice.
If the graph respects `ν`, twice its total bond order is at most its total budget. A change at
a pair of distinct vertices preserves admissibility exactly when both endpoints of an initially
admissible graph can pay the increase. Deleting a bond or lowering its order preserves
admissibility. If the starting graph is `ν`-admissible and the hydrogen convention permits adding
single-bonded hydrogens at every vertex, filling the remaining valence at each original vertex
saturates both the original vertices and the new hydrogens.

Source: Alston Lo et al., *Recent advances in the self-referencing embedded strings (SELFIES)
library*, §3, [doi:10.1039/d3dd00044c](https://doi.org/10.1039/d3dd00044c).
-/

@[expose] public section

namespace Domains.Chemistry.Cheminformatics.ValenceMolecularGraph

/-- The allowed orders of one bond between distinct vertices: single, double, or triple. -/
inductive BondOrder where
  | single | double | triple
  deriving DecidableEq

/-- The number of valence units spent at each endpoint of a single, double, or triple bond
is respectively one, two, or three. -/
def BondOrder.val : BondOrder → ℕ
  | .single => 1
  | .double => 2
  | .triple => 3

/-- Every bond order `o` spends at least one and at most three units per endpoint. -/
theorem BondOrder.val_bounds (o : BondOrder) : 1 ≤ o.val ∧ o.val ≤ 3 := by
  cases o <;> decide

/-- A molecular graph on finite vertices `V` with decidable equality and atom types in `A`
assigns a type to each vertex and at most one bond order to each unordered, distinct pair. -/
structure MolecularGraph (V A : Type*) [Fintype V] [DecidableEq V] where
  /-- The atom type assigned to each vertex. -/
  atomType : V → A
  /-- An unordered pair carries either no bond or one bond with a specified order. -/
  bondOrder : Sym2 V → Option BondOrder
  /-- No diagonal pair carries a bond. -/
  loopless : ∀ v, bondOrder s(v, v) = none

namespace MolecularGraph

variable {V A : Type*} [Fintype V] [DecidableEq V] (G : MolecularGraph V A)

/-- The underlying simple graph joins `u` and `v` exactly when their unordered pair has a bond. -/
def graph : SimpleGraph V where
  Adj u v := (G.bondOrder s(u, v)).isSome
  symm := ⟨fun u v h => by rwa [Sym2.eq_swap (a := v) (b := u)]⟩
  loopless := ⟨fun v => by simp [G.loopless]⟩

/-- Adjacency in the underlying graph is decidable by inspecting the optional bond. -/
instance : DecidableRel G.graph.Adj := fun u v =>
  inferInstanceAs (Decidable ((G.bondOrder s(u, v)).isSome = true))

/-- For every unordered pair `e`, the bond table has an order at `e` if and only if `e` is an
edge of the underlying simple graph. -/
theorem bondOrder_isSome_iff (e : Sym2 V) : (G.bondOrder e).isSome ↔ e ∈ G.graph.edgeSet := by
  obtain ⟨u, v⟩ := e
  exact (G.graph.mem_edgeSet (v := u) (w := v)).symm

/-- The weight of a pair is its numerical bond order, or zero if there is no bond. -/
def weight (e : Sym2 V) : ℕ := (G.bondOrder e).elim 0 BondOrder.val

/-- The explicit degree of `v` sums the orders of its bonds to all vertices, with nonbonds
contributing zero. Thus a double or triple bond counts twice or three times, respectively. -/
def explicitDegree (v : V) : ℕ := ∑ u, G.weight s(v, u)

/-- Under a budget `ν`, the implicit valence of `v` is its budget less its explicit degree,
truncated at zero. On an admissible graph this is the unspent budget. -/
def implicitValence (ν : A → ℕ) (v : V) : ℕ := ν (G.atomType v) - G.explicitDegree v

/-- A molecular graph respects `ν` exactly when each vertex spends at most its atom-type budget. -/
def IsAdmissible (ν : A → ℕ) : Prop := ∀ v, G.explicitDegree v ≤ ν (G.atomType v)

/-- Admissibility for any `ν` is decidable by checking the budget at each vertex. -/
instance (ν : A → ℕ) : Decidable (G.IsAdmissible ν) :=
  inferInstanceAs (Decidable (∀ v, G.explicitDegree v ≤ ν (G.atomType v)))

/-- The total bond order sums weights over the edges of the underlying simple graph, counting
an unordered edge just once. -/
def totalBondOrder : ℕ := ∑ e ∈ G.graph.edgeFinset, G.weight e

/-- For every `v`, its explicit degree equals the sum of the bond weights over its neighbors. -/
theorem explicitDegree_eq_sum_neighbors (v : V) :
    G.explicitDegree v = ∑ u ∈ G.graph.neighborFinset v, G.weight s(v, u) := by
  apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro u _ hu
  rw [SimpleGraph.mem_neighborFinset] at hu
  change ¬(G.bondOrder s(v, u)).isSome = true at hu
  cases h : G.bondOrder s(v, u) <;> simp_all [weight]

private theorem weight_bounds {e : Sym2 V} (he : e ∈ G.graph.edgeSet) :
    1 ≤ G.weight e ∧ G.weight e ≤ 3 := by
  obtain ⟨u, v⟩ := e
  change (G.bondOrder s(u, v)).isSome = true at he
  cases h : G.bondOrder s(u, v) with
  | none => simp [h] at he
  | some o => simpa [weight, h] using o.val_bounds

/-- For every vertex of a molecular graph, its ordinary degree is at most its explicit degree,
and its explicit degree is at most three times its ordinary degree. -/
theorem degree_bounds (v : V) :
    G.graph.degree v ≤ G.explicitDegree v ∧ G.explicitDegree v ≤ 3 * G.graph.degree v := by
  rw [G.explicitDegree_eq_sum_neighbors, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hb (u) (h : u ∈ G.graph.neighborFinset v) :=
    G.weight_bounds (G.graph.mem_edgeSet.mpr ((G.graph.mem_neighborFinset v u).mp h))
  constructor
  · simpa using Finset.sum_le_sum (fun u h => (hb u h).1)
  · simpa [Nat.mul_comm] using Finset.sum_le_sum (fun u h => (hb u h).2)

/-- For every vertex `v`, its explicit degree equals the sum of bond orders over the
unordered edges incident to `v`. -/
theorem explicitDegree_eq_sum_incidence (v : V) :
    G.explicitDegree v = ∑ e ∈ G.graph.incidenceFinset v, G.weight e := by
  rw [G.explicitDegree_eq_sum_neighbors]
  rw [Finset.sum_subtype _ (G.graph.mem_neighborFinset v) (fun u => G.weight s(v, u)),
    Finset.sum_subtype _ (fun _ => SimpleGraph.mem_incidenceFinset) G.weight]
  exact Fintype.sum_equiv (G.graph.incidenceSetEquivNeighborSet v).symm _ _ (fun _ => rfl)

/-- In every molecular graph the sum of all explicit degrees is twice the sum of the bond
orders over unordered edges: each edge has two distinct endpoints. -/
theorem sum_explicitDegree : ∑ v, G.explicitDegree v = 2 * G.totalBondOrder := by
  simp_rw [G.explicitDegree_eq_sum_incidence, G.graph.incidenceFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm, totalBondOrder, two_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.sum_filter]
  have h : Finset.univ.filter (fun v => v ∈ e) = e.toFinset := by ext; simp
  have hn := SimpleGraph.not_isDiag_of_mem_edgeFinset he
  rw [h, Finset.sum_const, e.card_toFinset_of_not_isDiag hn, two_nsmul]

/-- The sum of the explicit degrees of any molecular graph is even. -/
theorem even_sum_explicitDegree : Even (∑ v, G.explicitDegree v) :=
  ⟨G.totalBondOrder, G.sum_explicitDegree.trans (two_mul _)⟩

/-- If `G` is admissible for `ν`, its total explicit degree is at most its total atom budget. -/
theorem sum_explicitDegree_le_budget {ν : A → ℕ} (h : G.IsAdmissible ν) :
    ∑ v, G.explicitDegree v ≤ ∑ v, ν (G.atomType v) :=
  Finset.sum_le_sum fun v _ => h v

/-- If `G` is admissible for `ν`, twice its total bond order is at most its total atom budget. -/
theorem twice_totalBondOrder_le_budget {ν : A → ℕ} (h : G.IsAdmissible ν) :
    2 * G.totalBondOrder ≤ ∑ v, ν (G.atomType v) :=
  G.sum_explicitDegree ▸ G.sum_explicitDegree_le_budget h

/-- If `G` is admissible for `ν`, twice its number of distinct edges is at most the total
atom budget. Every edge uses at least one unit at each of its two endpoints. -/
theorem twice_card_edges_le_budget {ν : A → ℕ} (h : G.IsAdmissible ν) :
    2 * G.graph.edgeFinset.card ≤ ∑ v, ν (G.atomType v) := by
  have hle : G.graph.edgeFinset.card ≤ G.totalBondOrder := by
    simpa [totalBondOrder] using Finset.sum_le_sum
      (fun e he => (G.weight_bounds (SimpleGraph.mem_edgeFinset.mp he)).1)
  exact (Nat.mul_le_mul_left 2 hle).trans (G.twice_totalBondOrder_le_budget h)

/-- A molecular graph with no vertices is admissible for every budget. -/
theorem isAdmissible_of_isEmpty [IsEmpty V] (ν : A → ℕ) : G.IsAdmissible ν :=
  fun v => isEmptyElim v

/-- In an admissible graph, the explicit degree plus the implicit valence at each vertex
is exactly its atom-type budget. -/
theorem explicitDegree_add_implicitValence {ν : A → ℕ} (h : G.IsAdmissible ν) (v : V) :
    G.explicitDegree v + G.implicitValence ν v = ν (G.atomType v) :=
  Nat.add_sub_of_le (h v)

/-- In an admissible graph, a vertex whose atom type has budget zero is isolated. -/
theorem isIsolated_of_budget_zero {ν : A → ℕ} (h : G.IsAdmissible ν) {v : V}
    (hz : ν (G.atomType v) = 0) : G.graph.IsIsolated v := by
  apply (G.graph.degree_eq_zero v).mp
  exact Nat.le_zero.mp (hz ▸ ((G.degree_bounds v).1.trans (h v)))

/-- For distinct endpoints `u` and `v`, replace the order on their unordered pair by `b`,
leaving all atom types and every other pair unchanged. Setting `b = none` deletes the bond. -/
def setBond {u v : V} (hne : u ≠ v) (b : Option BondOrder) : MolecularGraph V A where
  atomType := G.atomType
  bondOrder e := if e = s(u, v) then b else G.bondOrder e
  loopless x := by
    have hx : s(x, x) ≠ s(u, v) := fun h => by rcases Sym2.eq_iff.mp h with h | h <;> grind
    simp [hx, G.loopless]

private theorem weight_setBond {u v : V} (hne : u ≠ v) (b : Option BondOrder) (e : Sym2 V) :
    (G.setBond hne b).weight e = if e = s(u, v) then b.elim 0 BondOrder.val else G.weight e := by
  by_cases h : e = s(u, v) <;> simp [weight, setBond, h]

private theorem degree_setBond_other {u v x : V} (hne : u ≠ v) (b : Option BondOrder)
    (hxu : x ≠ u) (hxv : x ≠ v) : (G.setBond hne b).explicitDegree x = G.explicitDegree x := by
  refine Finset.sum_congr rfl fun y _ => ?_
  have h : s(x, y) ≠ s(u, v) := fun h => (Sym2.eq_iff.mp h).elim
    (fun h => hxu h.1) (fun h => hxv h.1)
  simp [weight_setBond, h]

private theorem degree_setBond_endpoint {u v x y : V} (hne : u ≠ v) (b : Option BondOrder)
    (hxy : s(x, y) = s(u, v)) :
    (G.setBond hne b).explicitDegree x + G.weight s(u, v) =
      G.explicitDegree x + b.elim 0 BondOrder.val := by
  let t := (Finset.univ : Finset V).erase y
  have hold := Finset.sum_erase_add Finset.univ (fun z => G.weight s(x, z)) (Finset.mem_univ y)
  have hnew := Finset.sum_erase_add Finset.univ (fun z => (G.setBond hne b).weight s(x, z))
    (Finset.mem_univ y)
  have heq : ∑ z ∈ t, (G.setBond hne b).weight s(x, z) = ∑ z ∈ t, G.weight s(x, z) := by
    refine Finset.sum_congr rfl fun z hz => ?_
    have hne' : s(x, z) ≠ s(u, v) := fun h => (Finset.mem_erase.mp hz).1
      ((Sym2.mkEmbedding x).injective (h.trans hxy.symm))
    simp [weight_setBond, hne']
  change (∑ z, (G.setBond hne b).weight s(x, z)) + _ = (∑ z, G.weight s(x, z)) + _
  rw [← hnew, ← hold, ← hxy]
  change (∑ z ∈ t, _) + _ + _ = (∑ z ∈ t, _) + _ + _
  rw [heq, weight_setBond, ite_eq_left hxy]
  omega

/-- Starting from a `ν`-admissible graph, replacing the order at distinct `u,v` by `b` is
admissible exactly when both endpoints can afford the increase from the old to the new weight.
A decrease has truncated increase zero. -/
theorem isAdmissible_setBond_iff {ν : A → ℕ} (h : G.IsAdmissible ν) {u v : V} (hne : u ≠ v)
    (b : Option BondOrder) :
    (G.setBond hne b).IsAdmissible ν ↔
      b.elim 0 BondOrder.val - G.weight s(u, v) ≤ G.implicitValence ν u ∧
      b.elim 0 BondOrder.val - G.weight s(u, v) ≤ G.implicitValence ν v := by
  have endpoint (x y : V) (he : s(x, y) = s(u, v)) :
      (G.setBond hne b).explicitDegree x ≤ ν (G.atomType x) ↔
        b.elim 0 BondOrder.val - G.weight s(u, v) ≤ G.implicitValence ν x := by
    have := G.degree_setBond_endpoint hne b he
    have := h x
    unfold implicitValence
    omega
  have hu := endpoint u v rfl
  have hv := endpoint v u Sym2.eq_swap
  refine ⟨fun h' => ⟨hu.mp (h' u), hv.mp (h' v)⟩, fun ⟨hu', hv'⟩ x => ?_⟩
  by_cases hxu : x = u
  · subst x
    exact hu.mpr hu'
  by_cases hxv : x = v
  · subst x
    exact hv.mpr hv'
  exact (G.degree_setBond_other hne b hxu hxv) ▸ h x

/-- From an admissible graph, adding a bond of order `k` between distinct, nonadjacent vertices
preserves admissibility exactly when each endpoint has at least `k.val` units left. -/
theorem isAdmissible_addBond_iff {ν : A → ℕ} (h : G.IsAdmissible ν) {u v : V} (hne : u ≠ v)
    (hn : ¬G.graph.Adj u v) (k : BondOrder) :
    (G.setBond hne (some k)).IsAdmissible ν ↔
      k.val ≤ G.implicitValence ν u ∧ k.val ≤ G.implicitValence ν v := by
  change ¬(G.bondOrder s(u, v)).isSome = true at hn
  cases he : G.bondOrder s(u, v) <;>
    simp_all [G.isAdmissible_setBond_iff h, weight]

/-- For distinct endpoints with existing order `a` in an admissible graph, promoting to `b`
of value `a.val + δ` is admissible exactly when both endpoints can spend the increment `δ`. -/
theorem isAdmissible_promoteBond_iff {ν : A → ℕ} (h : G.IsAdmissible ν) {u v : V} (hne : u ≠ v)
    {a b : BondOrder} (he : G.bondOrder s(u, v) = some a) {δ : ℕ} (hδ : b.val = a.val + δ) :
    (G.setBond hne (some b)).IsAdmissible ν ↔
      δ ≤ G.implicitValence ν u ∧ δ ≤ G.implicitValence ν v := by
  simp [G.isAdmissible_setBond_iff h, weight, he, hδ]

/-- If `G` is admissible for `ν`, then so is any graph `H` on the same vertices with unchanged
atom types and no larger weight at any unordered pair. This allows arbitrary bond deletions
and lowerings, not just a change at a single edge. -/
theorem isAdmissible_of_weight_le {ν : A → ℕ} (h : G.IsAdmissible ν) (H : MolecularGraph V A)
    (ht : H.atomType = G.atomType) (hw : ∀ e, H.weight e ≤ G.weight e) : H.IsAdmissible ν := by
  intro v
  rw [ht]
  exact (Finset.sum_le_sum (fun w _ => hw s(v, w))).trans (h v)

/-- In an admissible graph, deleting the bond at any two distinct vertices preserves admissibility,
whether or not the vertices were initially joined. -/
theorem isAdmissible_deleteBond {ν : A → ℕ} (h : G.IsAdmissible ν) {u v : V} (hne : u ≠ v) :
    (G.setBond hne none).IsAdmissible ν := by
  simp [G.isAdmissible_setBond_iff h]

/-- In an admissible graph, replacing the bond between distinct endpoints by any order no larger
than its existing order preserves admissibility. -/
theorem isAdmissible_lowerBond {ν : A → ℕ} (h : G.IsAdmissible ν) {u v : V} (hne : u ≠ v)
    {a b : BondOrder} (he : G.bondOrder s(u, v) = some a) (hle : b.val ≤ a.val) :
    (G.setBond hne (some b)).IsAdmissible ν := by
  simp [G.isAdmissible_setBond_iff h, weight, he, Nat.sub_eq_zero_of_le hle]

/-- Under the convention that each old vertex may take implicit hydrogen, attach one new,
distinct hydrogen leaf for every unit of its remaining valence. Old types are tagged `some`
and the new hydrogen type is `none`; bonds between old vertices are unchanged. -/
def saturate (ν : A → ℕ) :
    MolecularGraph (V ⊕ (Σ v : V, Fin (G.implicitValence ν v))) (Option A) where
  atomType := Sum.elim (fun v => some (G.atomType v)) (fun _ => none)
  bondOrder := Sym2.lift ⟨fun x y => match x, y with
    | .inl u, .inl v => G.bondOrder s(u, v)
    | .inl v, .inr h | .inr h, .inl v => if v = h.1 then some .single else none
    | .inr _, .inr _ => none, by
      intro x y
      cases x <;> cases y <;> first | rfl | exact congrArg G.bondOrder Sym2.eq_swap⟩
  loopless x := by cases x <;> first | exact G.loopless _ | rfl

private theorem explicitDegree_saturate_inl (ν : A → ℕ) (v : V) :
    (G.saturate ν).explicitDegree (.inl v) = G.explicitDegree v + G.implicitValence ν v := by
  rw [explicitDegree, Fintype.sum_sum_type]
  congr 1
  rw [Fintype.sum_sigma]
  change (∑ u : V, ∑ _ : Fin (G.implicitValence ν u),
    (if v = u then some BondOrder.single else none).elim 0 BondOrder.val) = _
  simp [apply_ite (fun b : Option BondOrder => b.elim 0 BondOrder.val), BondOrder.val]

private theorem explicitDegree_saturate_inr (ν : A → ℕ) (h : Σ v : V, Fin (G.implicitValence ν v)) :
    (G.saturate ν).explicitDegree (.inr h) = 1 := by
  rw [explicitDegree, Fintype.sum_sum_type]
  change (∑ u : V, (if u = h.1 then some BondOrder.single else none).elim 0 BondOrder.val) +
    (∑ _ : (Σ v : V, Fin (G.implicitValence ν v)), 0) = 1
  simp [apply_ite (fun b : Option BondOrder => b.elim 0 BondOrder.val), BondOrder.val]

/-- If `G` respects `ν`, attaching its implicit hydrogens saturates *every* vertex: the old
ones attain their original budgets, and each added hydrogen has explicit degree one. -/
theorem saturate_explicitDegree {ν : A → ℕ} (h : G.IsAdmissible ν)
    (x : V ⊕ (Σ v : V, Fin (G.implicitValence ν v))) :
    (G.saturate ν).explicitDegree x = ((G.saturate ν).atomType x).elim 1 ν := by
  cases x with
  | inl v =>
    exact (G.explicitDegree_saturate_inl ν v).trans (G.explicitDegree_add_implicitValence h v)
  | inr a => exact G.explicitDegree_saturate_inr ν a

/-- No constant budget `c` makes every molecular graph admissible: a star with `c + 1`
singly bonded leaves spends `c + 1` at its center. Only one atom type is needed. -/
theorem exists_not_isAdmissible_const (c : ℕ) :
    ∃ S : MolecularGraph (Option (Fin (c + 1))) Unit, ¬S.IsAdmissible (fun _ => c) := by
  let S : MolecularGraph (Option (Fin (c + 1))) Unit := {
    atomType := fun _ => ()
    bondOrder := Sym2.lift ⟨fun x y => if x.isNone = y.isNone then none else some .single,
      fun x y => by cases x <;> cases y <;> rfl⟩
    loopless := fun x => by simp }
  refine ⟨S, fun h => ?_⟩
  have hc := h none
  change (∑ u, S.weight s(none, u)) ≤ c at hc
  rw [Fintype.sum_option] at hc
  simp [S, weight, BondOrder.val] at hc

end MolecularGraph

end Domains.Chemistry.Cheminformatics.ValenceMolecularGraph
