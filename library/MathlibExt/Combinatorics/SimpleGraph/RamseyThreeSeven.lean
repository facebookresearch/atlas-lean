/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The statement restates the entry for R(3,7) in the Known values table of
`SqueezeBench/Problems/Ramsey3/README.md` (leansolving/SqueezeBench, revision
e2e19eef093a77882da57f348def029533ec2d5e;
P. Manrique, H. Xia and S. Szeider) (not read; unverified).
That table is licensed under Apache 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The proof and its finite certificates are new.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Ramsey
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSix
import MathlibExt.Combinatorics.SimpleGraph.RamseyErdosLowerBound
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Bitwise
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Witness
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Realization
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Catalogues
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Assembly
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Small8
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Small11
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Small12
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Regular.Group1
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Regular.Group2
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Regular.Group3

/-!
# The Ramsey number for triangles and independent seven-sets

Every simple graph on 23 vertices contains a triangle or seven independent vertices, and there
is a graph on 22 vertices containing neither.

## References

* [J. E. Graver and J. Yackel, *Some graph theoretic results associated with Ramsey's theorem*
  (Computations L and O, pp. 144–147)][graverYackel1968Ramsey].
* [S. P. Radziszowski, *Small Ramsey Numbers* (§2, classical two-color table)][radziszowski1994DS1].
* [J. G. Kalbfleisch, *Chromatic Graphs and Ramsey's Theorem*
  (1966 thesis, lower bound)][kalbfleisch1966Chromatic] (not read; unverified).
* [OEIS Foundation, *A000791* (entry 7)][oeisA000791].
* [P. Manrique, H. Xia and S. Szeider, *SqueezeBench*
  (Ramsey3, Known values, entry 7)][squeezeBenchRamsey3KnownValues] (not read; unverified).
-/

namespace MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven
open _root_.SimpleGraph Finset
open MathlibExt.Combinatorics.RamseyErdosLowerBound

/-- By `graphRamsey_three_six`, a finite triangle-free graph with no independent six-set has
fewer than eighteen vertices. -/
public lemma card_lt_eighteen {V : Type} [Fintype V] {H : SimpleGraph V}
    (ht : H.CliqueFree 3) (hi : Hᶜ.CliqueFree 6) : Fintype.card V < 18 := by
  classical
  have hmin : classicalRamsey 3 6 18 := by
    rw [← graphRamsey_three_six, graphRamsey_eq_sInf]
    exact Nat.sInf_mem (s := {n | classicalRamsey 3 6 n}) (exists_classicalRamsey 3 6)
  by_contra! h
  let f : Fin 18 ↪ V := (Fin.castLEEmb h).trans (Fintype.equivFin V).symm.toEmbedding
  let K := H.comap f
  rcases hmin K with hK | hK
  · obtain ⟨g⟩ := hK
    exact (show (completeGraph (Fin 3)).IsContained H from
      ⟨⟨⟨f ∘ g, fun he => g.toHom.map_adj he⟩, f.injective.comp g.injective⟩⟩).not_cliqueFree ht
  · obtain ⟨g⟩ := hK
    apply (not_cliqueFree_iff_top_isContained 6).mpr _ hi
    refine ⟨⟨⟨f ∘ g, fun {a b} he => ?_⟩, f.injective.comp g.injective⟩⟩
    have hg := (compl_adj ..).mp (g.toHom.map_adj he)
    exact (compl_adj ..).mpr ⟨f.injective.ne hg.1, hg.2⟩

private lemma degree_bounds {G : SimpleGraph (Fin 23)} [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 7) (v : Fin 23) :
    5 ≤ G.degree v ∧ G.degree v ≤ 6 := by
  classical
  obtain ⟨ht', hi'⟩ := induce_nonneighbors_cliqueFree (v := v) ht hi
  have h := card_lt_eighteen ht' hi'
  rw [card_neighborSet_eq_degree, degree_compl, Fintype.card_fin] at h
  have := degree_lt_of_cliqueFree_three ht hi v
  omega

/-- In a finite triangle-free graph with independence number at most `k`, an independent subset
of the non-neighbors and the neighbors missing it have combined size at most `k`. -/
public lemma cone_constraint {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree (k + 1)) (v : V)
    {s : Finset V} (hs : s ⊆ Gᶜ.neighborFinset v) (hI : G.IsIndepSet s) :
    s.card + ((G.neighborFinset v).filter (fun x => ∀ y ∈ s, ¬ G.Adj x y)).card ≤ k := by
  classical
  let U := (G.neighborFinset v).filter (fun x => ∀ y ∈ s, ¬ G.Adj x y)
  have hd : Disjoint s U := disjoint_left.mpr fun x hx hu =>
    ((compl_adj ..).mp ((Gᶜ.mem_neighborFinset ..).mp (hs hx))).2
      ((G.mem_neighborFinset ..).mp (mem_filter.mp hu).1)
  have hU : G.IsIndepSet (↑U : Set V) := (G.isIndepSet_neighborSet_of_triangleFree ht v).mono
    (fun _ hx => (G.mem_neighborFinset ..).mp (mem_filter.mp hx).1)
  have hSU : G.IsIndepSet (↑(s ∪ U) : Set V) := by
    intro x hx y hy hxy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hI hx hy hxy
    · exact fun he => (mem_filter.mp hy).2 x hx he.symm
    · exact (mem_filter.mp hx).2 y hy
    · exact hU hx hy hxy
  by_contra! hc
  change k < s.card + U.card at hc
  rw [← card_union_of_disjoint hd] at hc
  obtain ⟨t, ht', he⟩ := exists_subset_card_eq (s := s ∪ U) hc
  exact hi t ⟨G.isClique_compl.mpr (hSU.mono ht'), he⟩

-- The neighbors are independent, so their incident edge sets are pairwise disjoint.
/-- In a finite triangle-free graph, the edges outside the closed neighborhood and the degrees
of the neighbors account for all edges exactly once. -/
public lemma delete_neighborhood_edges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (ht : G.CliqueFree 3) (v : V) :
    (G.induce (Gᶜ.neighborFinset v : Set V)).edgeFinset.card +
      ∑ x ∈ G.neighborFinset v, G.degree x = G.edgeFinset.card := by
  classical
  let N := G.neighborFinset v
  let M := Gᶜ.neighborFinset v
  let U := N.biUnion (fun x => G.incidenceFinset x)
  have hsub : U ⊆ G.edgeFinset := biUnion_subset.mpr fun x _ => G.incidenceFinset_subset x
  have hcard : U.card = ∑ x ∈ N, G.degree x := by
    rw [show U.card = ∑ x ∈ N, (G.incidenceFinset x).card from card_biUnion (by
      intro x hx y hy hxy
      exact disjoint_left.mpr fun e h₁ h₂ => G.isIndepSet_neighborSet_of_triangleFree ht v
        ((G.mem_neighborFinset ..).mp hx) ((G.mem_neighborFinset ..).mp hy) hxy
        (G.adj_of_mem_incidenceSet hxy (G.mem_incidenceFinset.mp h₁) (G.mem_incidenceFinset.mp
          h₂)))]
    simp only [card_incidenceFinset_eq_degree]
  have hrem : G.edgeFinset \ U = G.edgeFinset.filter (fun e => e.toFinset ⊆ M) := by
    ext e
    obtain ⟨a, b⟩ := e
    simp only [U, N, M, mem_sdiff, mem_filter, mem_biUnion, mem_incidenceFinset,
      mk'_mem_incidenceSet_iff, mem_edgeFinset, mem_edgeSet, Sym2.toFinset_mk_eq,
      insert_subset_iff, singleton_subset_iff, mem_neighborFinset, compl_adj]
    grind [G.adj_symm]
  have he := card_sdiff_add_card_eq_card hsub
  rw [hrem, card_filter_edgeFinset_toFinset_subset, hcard] at he
  exact he

private lemma sparse_neighborhood {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (ht : G.CliqueFree 3) {D : Finset V}
    (hn : D.Nonempty) : ∃ v ∈ D, 2 * (G.neighborFinset v ∩ D).card ≤ D.card := by
  classical
  by_cases h : ∃ a ∈ D, ∃ b ∈ D, G.Adj a b
  · obtain ⟨a, ha, b, hb, hab⟩ := h
    let A := G.neighborFinset a ∩ D
    let B := G.neighborFinset b ∩ D
    have hd : Disjoint A B := disjoint_left.mpr fun x hx hy =>
      G.isIndepSet_neighborSet_of_triangleFree ht x
        ((G.mem_neighborFinset ..).mp (mem_inter.mp hx).1).symm
        ((G.mem_neighborFinset ..).mp (mem_inter.mp hy).1).symm hab.ne hab
    have hs : A ∪ B ⊆ D := union_subset inter_subset_right inter_subset_right
    have hc := card_le_card hs
    rw [card_union_of_disjoint hd] at hc
    by_cases hA : 2 * A.card ≤ D.card
    · exact ⟨a, ha, hA⟩
    · exact ⟨b, hb, by change 2 * B.card ≤ D.card; omega⟩
  · obtain ⟨v, hv⟩ := hn
    refine ⟨v, hv, ?_⟩
    have he : G.neighborFinset v ∩ D = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      h ⟨v, hv, x, (mem_inter.mp hx).2, (G.mem_neighborFinset ..).mp (mem_inter.mp hx).1⟩
    simp [he]

-- Prefer a degree-five vertex with few degree-five neighbors; otherwise the graph is regular.
private lemma core_alternative {G : SimpleGraph (Fin 23)} [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 7) : ∃ v : Fin 23,
    let M := Gᶜ.neighborFinset v
    let H := G.induce (M : Set (Fin 23))
    (G.degree v = 5 ∧ M.card = 17 ∧ H.edgeFinset.card ≤ 39) ∨
    ((∀ w, G.degree w = 6) ∧ M.card = 16 ∧ H.edgeFinset.card = 33) := by
  classical
  let D := univ.filter (fun w => G.degree w = 5)
  have count (s : Finset (Fin 23)) : (∑ w ∈ s, G.degree w) + (s ∩ D).card = 6 * s.card := by
    have he : s ∩ D = s.filter (fun w => G.degree w = 5) := by ext; simp [D]
    have hc : (s.filter (fun w => G.degree w = 5)).card =
        ∑ w ∈ s, (if G.degree w = 5 then (1 : ℕ) else 0) := by simp
    rw [he, hc, ← sum_add_distrib]
    calc
      _ = ∑ _w ∈ s, 6 := sum_congr rfl fun w _ => by
        have := degree_bounds ht hi w
        split <;> omega
      _ = 6 * s.card := by simp [mul_comm]
  have total := count univ
  rw [G.sum_degrees_eq_twice_card_edges] at total
  simp only [univ_inter, card_univ, Fintype.card_fin] at total
  rcases D.eq_empty_or_nonempty with he | hn
  · have reg (w : Fin 23) : G.degree w = 6 := by
      have hn : w ∉ D := by simp [he]
      have := degree_bounds ht hi w
      simp only [D, mem_filter, mem_univ, true_and] at hn
      omega
    refine ⟨0, Or.inr ⟨reg, by simp [card_neighborFinset_eq_degree, degree_compl, reg], ?_⟩⟩
    have h := delete_neighborhood_edges ht (0 : Fin 23)
    simp only [reg, sum_const, card_neighborFinset_eq_degree, smul_eq_mul] at h
    simp only [he, card_empty] at total
    omega
  · obtain ⟨v, hv, hsmall⟩ := sparse_neighborhood ht hn
    have hv5 := (mem_filter.mp hv).2
    refine ⟨v, Or.inl ⟨hv5, by simp [card_neighborFinset_eq_degree, degree_compl, hv5], ?_⟩⟩
    have h := delete_neighborhood_edges ht v
    have hnbr := count (G.neighborFinset v)
    rw [card_neighborFinset_eq_degree, hv5] at hnbr
    omega

private lemma regular_cones {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 7)
    (reg : ∀ w, G.degree w = 6) (v : V) :
    let N := G.neighborFinset v
    let M := Gᶜ.neighborFinset v
    let row := fun x => G.neighborFinset x ∩ M
    (∀ x ∈ N, (row x).card = 5 ∧ G.IsIndepSet (↑(row x) : Set V)) ∧
    ∀ x ∈ N, ∀ y ∈ N, x ≠ y → ∀ s ⊆ M, s.card = 5 → G.IsIndepSet s →
      ¬ Disjoint s (row x ∪ row y) := by
  intro N M row
  constructor
  · intro x hx
    have hvx := (G.mem_neighborFinset ..).mp hx
    have eqrow : row x = (G.neighborFinset x).erase v := by
      ext w
      simp only [row, M, mem_inter, mem_erase, mem_neighborFinset, compl_adj]
      exact ⟨fun ⟨hxw, hne, _⟩ => ⟨hne.symm, hxw⟩, fun ⟨hne, hxw⟩ => ⟨hxw, hne.symm,
        fun hvw => G.isIndepSet_neighborSet_of_triangleFree ht v hvx hvw hxw.ne hxw⟩⟩
    refine ⟨?_, (G.isIndepSet_neighborSet_of_triangleFree ht x).mono
      (fun _ hz => (G.mem_neighborFinset ..).mp (mem_inter.mp hz).1)⟩
    rw [eqrow, card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvx.symm),
      card_neighborFinset_eq_degree, reg]
  · intro x hx y hy hxy s hs h5 hI hd
    have hsmall := cone_constraint (k := 6) ht hi v hs hI
    rw [h5] at hsmall
    apply (by decide : ¬ 5 + 2 ≤ 6)
    refine (Nat.add_le_add_left ?_ 5).trans hsmall
    rw [← card_pair hxy]
    apply card_le_card
    refine insert_subset ?_ (singleton_subset_iff.mpr ?_)
    · exact mem_filter.mpr ⟨hx, fun w hw h => disjoint_left.mp hd hw
        (mem_union_left _ (mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr h, hs hw⟩))⟩
    · exact mem_filter.mpr ⟨hy, fun w hw h => disjoint_left.mp hd hw
        (mem_union_right _ (mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr h, hs hw⟩))⟩

/-- In a finite graph, the subgraph induced on the vertices outside the closed neighborhood of
`v`. -/
public abbrev Core {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) := G.induce (Gᶜ.neighborFinset v : Set V)

/-- For a finite triangle-free graph, summing the squared degree plus the edge count
in the core over all vertices gives the order times the number of edges. -/
public lemma sum_core {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ht : G.CliqueFree 3) :
    ∑ v, ((G.degree v) ^ 2 + (Core G v).edgeFinset.card) = Fintype.card V * G.edgeFinset.card := by
  have walk : (∑ v, ∑ u ∈ G.neighborFinset v, G.degree u) = ∑ v, (G.degree v) ^ 2 := by
    simp_rw [neighborFinset_eq_filter, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    simp_rw [show ∀ v, G.Adj v u ↔ G.Adj u v from fun v => G.adj_comm v u, ← sum_filter]
    simp [← G.neighborFinset_eq_filter, sq]
  rw [sum_add_distrib, ← walk, ← sum_add_distrib]
  simpa only [sum_const, card_univ, smul_eq_mul] using
    sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => (add_comm ..).trans
      (delete_neighborhood_edges ht v))

/-- By `SimpleGraph.induce_nonneighbors_cliqueFree`, a finite triangle-free graph with no
independent `(k + 1)`-set has triangle-free cores with no independent `k`-set. -/
public lemma core_data {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree (k + 1)) (v : V) :
    (Core G v).CliqueFree 3 ∧ (Core G v)ᶜ.CliqueFree k := by
  unfold Core
  rw [Gᶜ.coe_neighborFinset v]
  exact induce_nonneighbors_cliqueFree ht hi

/-- In a finite graph, the order of the core is the order of the graph minus one and the root
degree, by `SimpleGraph.degree_compl`. -/
public lemma core_size {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : Fintype.card (Gᶜ.neighborFinset v) =
    Fintype.card V - 1 - G.degree v := by
  rw [Fintype.card_coe, card_neighborFinset_eq_degree, degree_compl]

/-- Every triangle-free graph on `n` vertices with independence number at most `k`
has at least `b` edges. -/
public abbrev EdgeBound (k n b : ℕ) := ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V = n → G.CliqueFree 3 →
    Gᶜ.CliqueFree (k + 1) → b ≤ G.edgeFinset.card

/-- In a finite triangle-free graph of order `n` and size `e`, suppose the squared degree
plus the core edge count at each vertex of degree `d` is at least `a * d + b`. Then
`2 * a * e + n * b ≤ n * e`. -/
public lemma affine_bound {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ht : G.CliqueFree 3) (a b : ℕ)
    (h : ∀ v, a * G.degree v + b ≤ (G.degree v) ^ 2 + (Core G v).edgeFinset.card) :
    a * (2 * G.edgeFinset.card) + Fintype.card V * b ≤ Fintype.card V * G.edgeFinset.card := by
  have hs := sum_le_sum (s := (univ : Finset V)) (fun v _ => h v)
  rwa [sum_core ht, sum_add_distrib, ← mul_sum, G.sum_degrees_eq_twice_card_edges,
    sum_const, card_univ, smul_eq_mul] at hs

private lemma lower_two {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 3) :
    Fintype.card V * (Fintype.card V - 3) ≤ 2 * G.edgeFinset.card := by
  classical
  have h (v : V) : Fintype.card V - 3 ≤ G.degree v := by
    have hc := degree_lt_of_cliqueFree_three hi (by simpa only [compl_compl] using ht) v
    rw [degree_compl] at hc
    omega
  simpa only [sum_const, card_univ, smul_eq_mul, G.sum_degrees_eq_twice_card_edges] using
    sum_le_sum (s := (univ : Finset V)) (fun v _ => h v)

/-- Every finite triangle-free graph with independence number at most `k` has fewer than `m`
vertices. -/
public abbrev OrderBound (k m : ℕ) := ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    G.CliqueFree 3 → Gᶜ.CliqueFree (k + 1) → Fintype.card V < m

/-- Suppose finite triangle-free graphs of independence number at most `k` have order below `m`
and at least `f t` edges at each order `t`. Assume `a * d + b ≤ d² + f t` for `d ≤ k + 1`,
`t < m` and `d + t + 1 = n`, and `2 * a * e + n * b ≤ n * e` implies `c ≤ e` for all natural
`e`. Then at order `n` and independence number at most `k + 1`, a triangle-free graph has at
least `c` edges. -/
public lemma lift_bound {k n m a b c : ℕ} {f : ℕ → ℕ} (ord : OrderBound k m)
    (prev : ∀ t, EdgeBound k t (f t))
    (test : ∀ d : Fin (k + 2), ∀ t : Fin m, d.val + t.val + 1 = n → a * d.val + b ≤ d.val ^ 2 + f t)
    (concl : ∀ e : ℕ, a * (2 * e) + n * b ≤ n * e → c ≤ e) : EdgeBound (k + 1) n c := by
  intro V _ _ G _ hn ht hi
  apply concl
  rw [← hn]
  apply affine_bound ht
  intro v
  obtain ⟨ht', hi'⟩ := core_data ht hi v
  let t := Fintype.card (Gᶜ.neighborFinset v)
  have hm : t < m := ord (Core G v) ht' hi'
  have hd := degree_lt_of_cliqueFree_three ht hi v
  have hn' := core_size G v
  have hlt := G.degree_lt_card_verts v
  have hsum : G.degree v + t + 1 = n := by dsimp [t]; omega
  exact (test ⟨_, hd⟩ ⟨t, hm⟩ hsum).trans (Nat.add_le_add_left (prev t (Core G v) rfl ht' hi') _)

private def lb2 : ℕ → ℕ | 5 => 5 | 4 => 2 | _ => 0
/-- Edge lower bounds by order for finite triangle-free graphs with independence number at most
three. -/
@[expose] public def lb3 : ℕ → ℕ | 8 => 10 | 7 => 6 | 6 => 3 | _ => 0
/-- Edge lower bounds by order for finite triangle-free graphs with independence number at most
four. -/
@[expose] public def lb4 : ℕ → ℕ | 13 => 26 | 12 => 20 | 11 => 15 | 10 => 10 | _ => 0

private lemma table_two (n : ℕ) : EdgeBound 2 n (lb2 n) := by
  intro V _ _ G _ hn ht hi
  have h := lower_two ht hi
  rw [hn] at h
  unfold lb2
  split <;> subst_vars <;> omega

/-- The edge bounds in `lb3` hold for finite triangle-free graphs of independence number at
most three. -/
public lemma table_three (n : ℕ) : EdgeBound 3 n (lb3 n) := by
  have o : OrderBound 2 6 := fun _ h i => card_lt_six_of_cliqueFree_three_three h i
  unfold lb3
  split
  · intro V _ _ G _ hn ht hi
    exact lift_bound (n := 8) (c := 10) (a := 2) (b := 5) o table_two (by decide) (by omega)
      G hn ht hi
  · intro V _ _ G _ hn ht hi
    exact lift_bound (n := 7) (c := 6) (a := 0) (b := 6) o table_two (by decide) (by omega)
      G hn ht hi
  · intro V _ _ G _ hn ht hi
    exact lift_bound (n := 6) (c := 3) (a := 0) (b := 3) o table_two (by decide) (by omega)
      G hn ht hi
  · intro _ _ _ _ _ _ _ _; omega

/-- The edge bounds in `lb4` hold for finite triangle-free graphs of independence number at
most four. -/
public lemma table_four (n : ℕ) : EdgeBound 4 n (lb4 n) := by
  have o : OrderBound 3 9 := fun _ h i => card_lt_nine_of_cliqueFree_three_four h i
  unfold lb4
  split
  · intro V _ _ G _ hn ht hi
    exact lift_bound (n := 13) (c := 26) (a := 0) (b := 26) o table_three (by decide) (by omega)
      G hn ht hi
  · intro V _ _ G _ hn ht hi
    exact lift_bound (n := 12) (c := 20) (a := 3) (b := 10) o table_three (by decide) (by omega)
      G hn ht hi
  · intro V _ _ G _ hn ht hi
    exact lift_bound (n := 11) (c := 15) (a := 1) (b := 12) o table_three (by decide) (by omega)
      G hn ht hi
  · intro V _ _ G _ hn ht hi
    exact lift_bound (n := 10) (c := 10) (a := 0) (b := 10) o table_three (by decide) (by omega)
      G hn ht hi
  · intro _ _ _ _ _ _ _ _; omega

/-- In a finite triangle-free graph with no independent five-set, degrees are between the order
minus nine and four, inclusive, by `card_lt_nine_of_cliqueFree_three_four` on each core and
`degree_lt_of_cliqueFree_three` on the graph. -/
public lemma degree_four_bounds {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 5) (v : V) :
    Fintype.card V - 9 ≤ G.degree v ∧ G.degree v ≤ 4 := by
  classical
  obtain ⟨ht', hi'⟩ := core_data ht hi v
  have h := card_lt_nine_of_cliqueFree_three_four ht' hi'
  change Fintype.card (Gᶜ.neighborFinset v) < 9 at h
  rw [core_size] at h
  have := degree_lt_of_cliqueFree_three ht hi v
  omega

/-- A finite triangle-free graph with no independent five-set has fewer than fourteen vertices. -/
public lemma order_four : OrderBound 4 14 := by
  intro V _ G ht hi
  classical
  by_contra! hn
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have := degree_four_bounds ht hi v
  omega

private lemma deficit_seventeen {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : Fintype.card V = 17) (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 6) :
    340 + 3 * (univ.filter (fun v => G.degree v = 3)).card ≤ 9 * G.edgeFinset.card := by
  classical
  have h (v : V) : (4 * G.degree v + 20) + 3 * (if G.degree v = 3 then 1 else 0) ≤
      (G.degree v) ^ 2 + (Core G v).edgeFinset.card := by
    obtain ⟨ht', hi'⟩ := core_data ht hi v
    let t := Fintype.card (Gᶜ.neighborFinset v)
    have hm : t < 14 := order_four (Core G v) ht' hi'
    have hd := degree_lt_of_cliqueFree_three ht hi v
    have tdef := core_size G v
    have hlt := G.degree_lt_card_verts v
    have hsum : G.degree v + t + 1 = 17 := by dsimp [t]; omega
    have cert : ∀ d : Fin 6, ∀ u : Fin 14, d.val + u.val + 1 = 17 →
        (4 * d.val + 20) + 3 * (if d.val = 3 then 1 else 0) ≤ d.val ^ 2 + lb4 u := by decide
    exact (cert ⟨_, hd⟩ ⟨t, hm⟩ hsum).trans
      (Nat.add_le_add_left (table_four t (Core G v) rfl ht' hi') _)
  have hs := sum_le_sum (s := (univ : Finset V)) (fun v _ => h v)
  rw [sum_core ht, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    G.sum_degrees_eq_twice_card_edges, sum_const, card_univ, smul_eq_mul, hn] at hs
  simp only [sum_boole, Nat.cast_id] at hs
  omega

private lemma degree_split {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (v : V) (w : Gᶜ.neighborFinset v) :
    (Core G v).degree w + (G.neighborFinset w.val ∩ G.neighborFinset v).card = G.degree w.val := by
  classical
  let M := Gᶜ.neighborFinset v
  let N := G.neighborFinset v
  let A := G.neighborFinset w.val
  have hc : (Core G v).degree w = (A ∩ M).card := by
    have eq := congrArg Finset.card (map_neighborFinset_induce (G := G) (s := (↑M : Set V)) w)
    simp only [card_map, toFinset_coe, card_neighborFinset_eq_degree] at eq
    convert! eq using 1
    congr 1
    exact Subsingleton.elim _ _
  have hd : Disjoint (A ∩ M) (A ∩ N) := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    exact ((compl_adj ..).mp ((Gᶜ.mem_neighborFinset ..).mp (mem_inter.mp hz).2)).2
      ((G.mem_neighborFinset ..).mp (mem_inter.mp hz').2)
  have hu : (A ∩ M) ∪ (A ∩ N) = A := by
    ext z
    have hvw := ((compl_adj ..).mp ((Gᶜ.mem_neighborFinset ..).mp w.prop)).2
    simp only [A, M, N, mem_union, mem_inter, mem_neighborFinset, compl_adj]
    grind [G.adj_symm]
  rw [hc]
  change (A ∩ M).card + (A ∩ N).card = A.card
  rw [← card_union_of_disjoint hd, hu]

private lemma row_eq_erase {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ht : G.CliqueFree 3) {v x : V} (hvx : G.Adj v x) :
    G.neighborFinset x ∩ Gᶜ.neighborFinset v = (G.neighborFinset x).erase v := by
  ext w
  simp only [mem_inter, mem_neighborFinset, compl_adj, mem_erase]
  exact ⟨fun ⟨hxw, hne, _⟩ => ⟨hne.symm, hxw⟩, fun ⟨hne, hxw⟩ => ⟨hxw, hne.symm,
    fun hvw => G.isIndepSet_neighborSet_of_triangleFree ht v hvx hvw hxw.ne hxw⟩⟩

-- At degree three, the thirteen non-neighbors form a four-regular graph.
/-- Every vertex in a triangle-free graph on seventeen vertices with no independent
six-set has degree at least four. -/
public lemma minimum_four_seventeen {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : Fintype.card V = 17) (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 6)
    (v : V) : 4 ≤ G.degree v := by
  classical
  obtain ⟨ht', hi'⟩ := core_data ht hi v
  let M := Gᶜ.neighborFinset v
  let N := G.neighborFinset v
  have hm : Fintype.card M < 14 := order_four (Core G v) ht' hi'
  have tdef := core_size G v
  change Fintype.card M = _ at tdef
  by_contra! hlow
  have hd : G.degree v = 3 := by omega
  have hm13 : Fintype.card M = 13 := by omega
  have hD : 0 < (univ.filter (fun u => G.degree u = 3)).card := card_pos.mpr ⟨v, by simp [hd]⟩
  have deficit := deficit_seventeen hn ht hi
  have he := table_four 13 (Core G v) hm13 ht' hi'
  have hreg (w : M) : (Core G v).degree w = 4 := by
    have h := degree_four_bounds ht' hi' w
    change Fintype.card M - 9 ≤ _ ∧ _ at h
    omega
  have heq : (Core G v).edgeFinset.card = 26 := by
    have hh := (Core G v).sum_degrees_eq_twice_card_edges
    simp only [hreg, sum_const, card_univ, smul_eq_mul] at hh
    change Fintype.card M * 4 = _ at hh
    omega
  have hsum := delete_neighborhood_edges ht v
  obtain ⟨x, hx, hx5⟩ : ∃ x ∈ N, 5 ≤ G.degree x := by
    by_contra! hh
    have hsum' := sum_le_sum (fun x hx => (show G.degree x ≤ 4 from by have := hh x hx; omega))
    have hN : N.card = 3 := hd
    simp only [sum_const, hN, smul_eq_mul] at hsum'
    change (Core G v).edgeFinset.card + ∑ x ∈ N, G.degree x = G.edgeFinset.card at hsum
    omega
  let s := G.neighborFinset x ∩ M
  have hvx := (G.mem_neighborFinset ..).mp hx
  have hs : s.card = 4 := by
    have hu := degree_lt_of_cliqueFree_three ht hi x
    have hrow := row_eq_erase ht hvx
    change (G.neighborFinset x ∩ Gᶜ.neighborFinset v).card = 4
    rw [hrow, card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvx.symm),
      card_neighborFinset_eq_degree]
    omega
  have cc := cone_constraint ht hi v (s := s) inter_subset_right
    ((G.isIndepSet_neighborSet_of_triangleFree ht x).mono
      (fun _ hz => (G.mem_neighborFinset ..).mp (mem_inter.mp hz).1))
  have hsub : N.erase x ⊆ N.filter (fun y => ∀ w ∈ s, ¬ G.Adj y w) := by
    intro y hy
    obtain ⟨hyx, hyN⟩ := mem_erase.mp hy
    refine mem_filter.mpr ⟨hyN, fun w hw hyw => ?_⟩
    let w' : M := ⟨w, (mem_inter.mp hw).2⟩
    have h := degree_split v w'
    have h4 := hreg w'
    have h5 := degree_lt_of_cliqueFree_three ht hi w
    have hinc : {y, x} ⊆ G.neighborFinset w ∩ N := by
      refine insert_subset (mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hyw.symm, hyN⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨?_, hx⟩))
      exact (G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp (mem_inter.mp hw).1).symm
    have h2 := card_le_card hinc
    rw [card_pair hyx] at h2
    change _ + (G.neighborFinset w ∩ N).card = G.degree w at h
    omega
  have hout := card_le_card hsub
  rw [card_erase_of_mem hx, show N.card = 3 from hd] at hout
  rw [hs] at cc
  change 4 + (N.filter (fun y => ∀ w ∈ s, ¬ G.Adj y w)).card ≤ 5 at cc
  omega

-- With at most 39 edges, at least one of the smaller core bounds must be attained.
private lemma seventeen_tight_core {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : Fintype.card V = 17) (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 6)
    (he : G.edgeFinset.card ≤ 39) : ∃ v : V,
    (G.degree v = 4 ∧ Fintype.card (Gᶜ.neighborFinset v) = 12 ∧ (Core G v).edgeFinset.card = 20) ∨
    (G.degree v = 5 ∧ Fintype.card (Gᶜ.neighborFinset v) = 11 ∧ (Core G v).edgeFinset.card =
      15) := by
  by_contra! hall
  have h := affine_bound ht 4 21 (fun v => by
    have hno := hall v
    have hs := core_size G v
    obtain ⟨ht', hi'⟩ := core_data ht hi v
    have hlo := minimum_four_seventeen hn ht hi v
    have hhi := degree_lt_of_cliqueFree_three ht hi v
    by_cases h4 : G.degree v = 4
    · have hn' : Fintype.card (Gᶜ.neighborFinset v) = 12 := by omega
      have hmin : 20 ≤ (Core G v).edgeFinset.card := table_four 12 (Core G v) hn' ht' hi'
      have hneq := hno.1 h4 hn'
      rw [h4]
      omega
    · have h5 : G.degree v = 5 := by omega
      have hn' : Fintype.card (Gᶜ.neighborFinset v) = 11 := by omega
      have hmin : 15 ≤ (Core G v).edgeFinset.card := table_four 11 (Core G v) hn' ht' hi'
      have hneq := hno.2 h5 hn'
      rw [h5]
      omega)
  rw [hn] at h
  omega

-- Internal degree two would give two neighbors of degree at least four and a 26-edge core.
private lemma regular_core_min_three {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : Fintype.card V = 23) (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 7)
    (reg : ∀ u, G.degree u = 6) (v : V) (w : Gᶜ.neighborFinset v) : 3 ≤ (Core G v).degree w := by
  let N := G.neighborFinset v
  let H := Core G v
  obtain ⟨hHt, hHi⟩ := core_data ht hi v
  have h16 : Fintype.card (Gᶜ.neighborFinset v) = 16 := by rw [core_size, hn, reg]
  have he33 : H.edgeFinset.card = 33 := by
    have h := delete_neighborhood_edges ht v
    have hs := G.sum_degrees_eq_twice_card_edges
    simp only [reg, sum_const, card_neighborFinset_eq_degree, card_univ, smul_eq_mul, hn] at h hs
    change H.edgeFinset.card + 6 * 6 = _ at h
    omega
  obtain ⟨hKt, hKi⟩ := core_data hHt hHi w
  have hk := order_four (Core H w) hKt hKi
  change Fintype.card (Hᶜ.neighborFinset w) < 14 at hk
  have hc := core_size H w
  have hc' : Fintype.card (Hᶜ.neighborFinset w) = 16 - 1 - H.degree w := by
    rw [hc]
    congr 2
  by_contra! hlow
  change H.degree w < 3 at hlow
  have h2 : H.degree w = 2 := by omega
  have h13 : Fintype.card (Hᶜ.neighborFinset w) = 13 := by omega
  have hk26 : 26 ≤ (Core H w).edgeFinset.card := table_four 13 _ h13 hKt hKi
  have hw := degree_split v w
  have hC : (N \ G.neighborFinset w.val).card = 2 := by
    have hc' := card_sdiff_add_card_inter N (G.neighborFinset w.val)
    rw [inter_comm, show N.card = 6 from reg v] at hc'
    change H.degree w + (G.neighborFinset w.val ∩ N).card = G.degree w.val at hw
    rw [reg] at hw
    omega
  have hx4 (x) (hx : x ∈ H.neighborFinset w) : 4 ≤ H.degree x := by
    have sub : G.neighborFinset x.val ∩ N ⊆ N \ G.neighborFinset w.val := by
      intro z hz
      have hwx : G.Adj w.val x.val := (H.mem_neighborFinset ..).mp hx
      refine mem_sdiff.mpr ⟨(mem_inter.mp hz).2, fun hwz => ?_⟩
      have hxz := (G.mem_neighborFinset ..).mp (mem_inter.mp hz).1
      exact G.isIndepSet_neighborSet_of_triangleFree ht w.val hwx
        ((G.mem_neighborFinset ..).mp hwz) hxz.ne hxz
    have hh := degree_split v x
    have hh' := card_le_card sub
    rw [hC] at hh'
    change H.degree x + (G.neighborFinset x.val ∩ N).card = _ at hh
    rw [reg] at hh
    omega
  have h8 := sum_le_sum hx4
  simp only [sum_const, card_neighborFinset_eq_degree, h2, smul_eq_mul] at h8
  have he := delete_neighborhood_edges hHt w
  change (Core H w).edgeFinset.card + ∑ x ∈ H.neighborFinset w, H.degree x = H.edgeFinset.card at he
  omega

end MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate

open _root_.SimpleGraph Finset
open MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven

/-- In a finite triangle-free graph, the row from a neighbor `x` into the core has size one
less than the degree of `x`, by `row_eq_erase`. -/
public lemma size_row {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ht : G.CliqueFree 3) {v x : V} (hx : x ∈ G.neighborFinset v) :
    ((Gᶜ.neighborFinset v).filter (G.Adj x)).card + 1 = G.degree x := by
  have hvx := (G.mem_neighborFinset ..).mp hx
  have hrow := row_eq_erase ht hvx
  have eq : (Gᶜ.neighborFinset v).filter (G.Adj x) = G.neighborFinset x ∩ Gᶜ.neighborFinset v := by
    ext z; simp [G.mem_neighborFinset, and_comm]
  have hp := Finset.card_pos.mpr (show (G.neighborFinset x).Nonempty from
    ⟨v, (G.mem_neighborFinset ..).mpr hvx.symm⟩)
  rw [eq, hrow, card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvx.symm)]
  change _ - 1 + 1 = _
  change (G.neighborFinset x).card - 1 + 1 = (G.neighborFinset x).card
  omega

/-- In a finite triangle-free graph, the core edges, edges at the root, and edges from its
neighbors into the core account for all edges. -/
public lemma row_budget {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ht : G.CliqueFree 3) (v : V) :
    (Core G v).edgeFinset.card + G.degree v +
      ∑ x ∈ G.neighborFinset v, ((Gᶜ.neighborFinset v).filter (G.Adj x)).card =
        G.edgeFinset.card := by
  have hh := delete_neighborhood_edges ht v
  have hs := sum_congr (s₁ := G.neighborFinset v) rfl fun x hx => size_row ht hx
  rw [sum_add_distrib] at hs
  simp only [sum_const, card_neighborFinset_eq_degree, smul_eq_mul, mul_one] at hs
  change (Core G v).edgeFinset.card + _ = G.edgeFinset.card at hh
  omega

/-- Some matrix in the catalogue labels the entire finite graph. -/
public abbrev InClass {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cs : List (Array Nat)) := ∃ r ∈ cs, Nonempty (Whole G r)

/-- A representative of a finite graph supplies a catalogue matrix and a labeling of the whole
graph by that matrix. -/
public lemma present {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {cs : List (Array Nat)} (rep : Representative G cs) : InClass G cs :=
  ⟨rep.matrix, rep.member, ⟨rep.model⟩⟩

private lemma classify_step {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k lo room d : Nat} {r : Array Nat} {cs : List (Array Nat)}
      {es : List Entry}
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree (k + 1)) (v : V) (hd : G.degree v = d)
    (lower : ∀ x, lo + 1 ≤ G.degree x) (L : Whole (Core G v) r)
    (budget : ∑ x ∈ G.neighborFinset v, ((Gᶜ.neighborFinset v).filter (G.Adj x)).card ≤ room)
    (ok : check r k d lo room (covered r cs es) = true) : InClass G cs := by
  rw [← hd] at ok
  refine present (extendModel ht v (inAmbient G _ L) k lo room ok ?_ budget
    (fun _ hs his => cone_constraint ht hi v hs his))
  intro x hx
  have hr := size_row ht hx
  have hu := degree_lt_of_cliqueFree_three ht hi x
  have hl := lower x
  exact ⟨by omega, by omega⟩

/-- Every triangle-free graph on `n` vertices with independence number at most `k` and at most
`b` edges admits a labeling by some matrix in the catalogue. -/
public abbrev BoundClass (k n b : ℕ) (cs : List (Array ℕ)) := ∀ {V : Type} [Fintype V]
    [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V = n → G.CliqueFree 3 →
    Gᶜ.CliqueFree (k + 1) →
    G.edgeFinset.card ≤ b → InClass G cs

/-- Let a finite triangle-free graph have independence number at most `k`, at most `cap` edges
and minimum degree at least `lo + 1`. Suppose the core at a degree-`d` root has a labeling in
`ps`. For each matrix `r` in `ps`, assume there is a list of relabeling entries that covers
every leaf of the `d`-row check in `cs`, with row sizes in `[lo, k)` and budget
`cap - (arcs r / 2 + d)`. Then some matrix in `cs` labels the whole graph. -/
public lemma step_from {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    {k d lo cap : ℕ} {ps cs : List (Array ℕ)} (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree (k + 1))
    (he : G.edgeFinset.card ≤ cap) (v : V) (hd : G.degree v = d) (hl : ∀ x, lo + 1 ≤ G.degree x)
    (hbase : InClass (Core G v) ps)
    (chk : ∀ r ∈ ps, ∃ es, check r k d lo (cap - (arcs r / 2 + d)) (covered r cs es) = true) :
    InClass G cs := by
  obtain ⟨r, hr, ⟨L⟩⟩ := hbase
  obtain ⟨es, ok⟩ := chk r hr
  apply classify_step ht hi v hd hl L _ ok
  have hh := row_budget ht v
  have hc := L.twiceEdges
  omega

/-- In a finite graph, the order times the minimum degree is at most twice the edge count. -/
public lemma min_sum {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    Fintype.card V * G.minDegree ≤ 2 * G.edgeFinset.card := by
  simpa only [sum_const, card_univ, smul_eq_mul, G.sum_degrees_eq_twice_card_edges] using
    sum_le_sum (s := (univ : Finset V)) (fun v _ => G.minDegree_le_degree v)

/-- In a finite triangle-free graph of independence number at most `k`, twice the edge count is
at most the order times `k`, by summing `SimpleGraph.degree_lt_of_cliqueFree_three`. -/
public lemma edge_upper {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree (k + 1)) :
    2 * G.edgeFinset.card ≤ Fintype.card V * k := by
  simpa only [sum_const, card_univ, smul_eq_mul, G.sum_degrees_eq_twice_card_edges] using
    sum_le_sum (s := (univ : Finset V)) (fun v _ => Nat.le_of_lt_succ
      (degree_lt_of_cliqueFree_three ht hi v))

private lemma census_eight (b4 : boundedCensus 4 2 c4 = true) (b5 : boundedCensus 5 2 c5 = true)
    (s4 : ∀ r ∈ c4, ∃ es, check r 3 3 2 (12 - (arcs r / 2 + 3)) (covered r c8 es) = true)
    (s5 : ∀ r ∈ c5, ∃ es, check r 3 2 1 (12 - (arcs r / 2 + 2)) (covered r c8 es) = true) :
    BoundClass 3 8 12 c8 := by
  intro V _ _ G _ hn ht hi he
  let nonemptyV : Nonempty V := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  obtain ⟨hht, hhi⟩ := core_data ht hi v
  have hc := card_lt_six_of_cliqueFree_three_three hht hhi
  change Fintype.card (Gᶜ.neighborFinset v) < 6 at hc
  have hs := core_size G v
  have hd := degree_lt_of_cliqueFree_three ht hi v
  have hu : (univ : Finset (Gᶜ.neighborFinset v)).card = Fintype.card (Gᶜ.neighborFinset v) :=
    card_univ
  by_cases h2 : G.degree v = 2
  · have hm : (univ : Finset (Gᶜ.neighborFinset v)).card = 5 := by omega
    apply step_from ht hi he v h2 (fun x => by have := G.minDegree_le_degree x; omega) _ s5
    apply present ∘ smallModel hht hhi
    have he : (univ : Finset (↑(↑(Gᶜ.neighborFinset v) : Set V))).card = 5 := by
      rw [card_univ]; rw [card_univ] at hm; convert! hm using 1
    rw [he]; exact b5
  · have h3 : G.degree v = 3 := by omega
    have hm : (univ : Finset (Gᶜ.neighborFinset v)).card = 4 := by omega
    apply step_from ht hi he v h3 (fun x => by have := G.minDegree_le_degree x; omega) _ s4
    apply present ∘ smallModel hht hhi
    have he : (univ : Finset (↑(↑(Gᶜ.neighborFinset v) : Set V))).card = 4 := by
      rw [card_univ]; rw [card_univ] at hm; convert! hm using 1
    rw [he]; exact b4

private lemma census_middle (n b d : ℕ) (cs : List (Array ℕ)) (hnd : n =
    d + 9) (hmin : 0 < d) (hb : 2 * b < n * (d + 1))
    (c : BoundClass 3 8 12 c8)
    (s8 : ∀ r ∈ c8, ∃ es, check r 4 d (d - 1) (b - (arcs r / 2 + d)) (covered r cs es) = true) :
    BoundClass 4 n b cs := by
  intro V _ _ G _ hn ht hi he
  let nonemptyV : Nonempty V := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  have hd := (degree_four_bounds ht hi v).1
  have hm := min_sum (G := G)
  rw [hn, hv] at hm
  have hd' : G.degree v = d := by
    rcases le_or_gt (G.degree v) d with h | h
    · omega
    · have hm' : n * (d + 1) ≤ n * G.degree v := Nat.mul_le_mul_left n (show d + 1 ≤
        G.degree v by omega)
      omega
  obtain ⟨hht, hhi⟩ := core_data ht hi v
  have hcard : Fintype.card (Gᶜ.neighborFinset v) = 8 := by rw [core_size, hn, hd']; omega
  apply step_from ht hi he v hd' (fun x => by have := G.minDegree_le_degree x; omega) _ s8
  have hh : Fintype.card (↑(↑(Gᶜ.neighborFinset v) : Set V)) = 8 := by convert! hcard using 1
  have hend := edge_upper hht hhi
  rw [hh] at hend
  exact c (Core G v) hh hht hhi (by omega)

-- Even one extra edge in every degree-three and degree-four core exceeds the total budget.
private lemma tight16 {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj]
    (hn : Fintype.card V = 16) (ht : H.CliqueFree 3) (hi : Hᶜ.CliqueFree 6)
    (he : H.edgeFinset.card = 33) (hmin : ∀ w, 3 ≤ H.degree w) : ∃ w,
    (H.degree w = 3 ∧ Fintype.card (Hᶜ.neighborFinset w) = 12 ∧ (Core H w).edgeFinset.card ≤ 21) ∨
    (H.degree w = 4 ∧ Fintype.card (Hᶜ.neighborFinset w) = 11 ∧ (Core H w).edgeFinset.card ≤
      16) := by
  by_contra! hall
  have h := affine_bound ht 2 25 (fun w => by
    have hno := hall w
    have hs := core_size H w
    obtain ⟨hKt, hKi⟩ := core_data ht hi w
    have hlo := hmin w
    have hhi := degree_lt_of_cliqueFree_three ht hi w
    by_cases h3 : H.degree w = 3
    · have hn' : Fintype.card (Hᶜ.neighborFinset w) = 12 := by omega
      have hgt := hno.1 h3 hn'
      rw [h3]; omega
    by_cases h4 : H.degree w = 4
    · have hn' : Fintype.card (Hᶜ.neighborFinset w) = 11 := by omega
      have hgt := hno.2 h4 hn'
      rw [h4]; omega
    · have h5 : H.degree w = 5 := by omega
      have hn' : Fintype.card (Hᶜ.neighborFinset w) = 10 := by omega
      have h10 : 10 ≤ (Core H w).edgeFinset.card := table_four 10 _ hn' hKt hKi
      rw [h5]; omega)
  rw [he, hn] at h
  omega

private lemma cardCore {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (v : V) {n : Nat} (h : Fintype.card (Gᶜ.neighborFinset v) = n) :
    Fintype.card (↑(↑(Gᶜ.neighborFinset v) : Set V)) = n := by convert! h using 1

/-- A triangle-free graph on sixteen vertices with thirty-three edges, minimum degree at least
three and independence number at most five admits a labeling in `big` under the following
assumptions. Each triangle-free graph of independence number at most four on eleven vertices
with at most 16 edges admits a labeling in `c11`, and each such graph on twelve vertices with
at most 21 edges admits one in `c12`. For each representative in either catalogue there is a
list of relabeling entries covering every leaf in `big` for the four-row check from `c11` or
the three-row check from `c12`, respectively, at edge cap 33 and row sizes two through four. -/
public lemma sixteen_class {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj]
    (hn : Fintype.card V = 16) (ht : H.CliqueFree 3) (hi : Hᶜ.CliqueFree 6)
    (he : H.edgeFinset.card = 33) (hmin : ∀ w, 3 ≤ H.degree w) {big : List (Array Nat)}
    (cA : BoundClass 4 11 16 c11) (cB : BoundClass 4 12 21 c12)
    (sA : ∀ r ∈ c11, ∃ es, check r 5 4 2 (33 - (arcs r / 2 + 4)) (covered r big es) = true)
    (sB : ∀ r ∈ c12, ∃ es, check r 5 3 2 (33 - (arcs r / 2 + 3)) (covered r big es) = true) :
    InClass H big := by
  obtain ⟨w, hw | hw⟩ := tight16 hn ht hi he hmin
  · obtain ⟨hKt, hKi⟩ := core_data ht hi w
    apply step_from ht hi he.le w hw.1 hmin _ sB
    exact cB _ (cardCore H w hw.2.1) hKt hKi hw.2.2
  · obtain ⟨hKt, hKi⟩ := core_data ht hi w
    apply step_from ht hi he.le w hw.1 hmin _ sA
    exact cA _ (cardCore H w hw.2.1) hKt hKi hw.2.2

private lemma table_at {r : Array Nat} {k d lo room cap : Nat} {cs : List (Array Nat)}
    (t : Table r k d lo room cs) (h : room = cap) :
    ∃ es, check r k d lo cap (covered r cs es) = true := h ▸ ⟨t.entries, t.valid⟩

private lemma step8p4 (r : Array Nat) (hr : r ∈ c4) :
    ∃ es, check r 3 3 2 (12 - (arcs r / 2 + 3)) (covered r c8 es) = true := by
  simp only [c4, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact table_at table8_4_0 (by decide +kernel)
  · exact table_at table8_4_1 (by decide +kernel)
  · exact table_at table8_4_2 (by decide +kernel)

private lemma step8p5 (r : Array Nat) (hr : r ∈ c5) :
    ∃ es, check r 3 2 1 (12 - (arcs r / 2 + 2)) (covered r c8 es) = true := by
  simp only [c5, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact table_at table8_5_0 (by decide +kernel)

private lemma step11p8 (r : Array Nat) (hr : r ∈ c8) :
    ∃ es, check r 4 2 1 (16 - (arcs r / 2 + 2)) (covered r c11 es) = true := by
  simp only [c8, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact table_at table11_8_0 (by decide +kernel)
  · exact table_at table11_8_1 (by decide +kernel)
  · exact table_at table11_8_2 (by decide +kernel)

private lemma step12p8 (r : Array Nat) (hr : r ∈ c8) :
    ∃ es, check r 4 3 2 (21 - (arcs r / 2 + 3)) (covered r c12 es) = true := by
  simp only [c8, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact table_at table12_8_0 (by decide +kernel)
  · exact table_at table12_8_1 (by decide +kernel)
  · exact table_at table12_8_2 (by decide +kernel)

/-- For each member of `c11` there is a list of relabeling entries covering every leaf of the
four-row check in `c16` with row sizes two through four and edge cap 33. -/
public lemma step16p11 (r : Array Nat) (hr : r ∈ c11) :
    ∃ es, check r 5 4 2 (33 - (arcs r / 2 + 4)) (covered r c16 es) = true := by
  simp only [c11, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact table_at case16From11A (by decide +kernel)
  · exact table_at case16From11B (by decide +kernel)
  · exact table_at case16From11C (by decide +kernel)
  · exact table_at case16From11D (by decide +kernel)
  · exact table_at case16From11E (by decide +kernel)
  · exact table_at case16From11F (by decide +kernel)
  · exact table_at case16From11G (by decide +kernel)

/-- For each member of `c12` there is a list of relabeling entries covering every leaf of the
three-row check in `c16` with row sizes two through four and edge cap 33. -/
public lemma step16p12 (r : Array Nat) (hr : r ∈ c12) :
    ∃ es, check r 5 3 2 (33 - (arcs r / 2 + 3)) (covered r c16 es) = true := by
  simp only [c12, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact table_at case16From12A (by decide +kernel)
  · exact table_at case16From12B (by decide +kernel)
  · exact table_at case16From12C (by decide +kernel)

/-- Every triangle-free graph on eight vertices with independence number at most three and at
most twelve edges admits a labeling by some matrix in `c8`. -/
public lemma class8 : BoundClass 3 8 12 c8 := fun G _ hn ht hi he =>
  census_eight (by decide +kernel) (by decide +kernel) step8p4 step8p5 G hn ht hi he

/-- Every triangle-free graph on eleven vertices with independence number at most four and at
most sixteen edges admits a labeling by some matrix in `c11`. -/
public lemma class11 : BoundClass 4 11 16 c11 := fun G _ hn ht hi he =>
  census_middle 11 16 2 c11 rfl (by decide) (by decide) class8 step11p8 G hn ht hi he

/-- Every triangle-free graph on twelve vertices with independence number at most four and at
most twenty-one edges admits a labeling by some matrix in `c12`. -/
public lemma class12 : BoundClass 4 12 21 c12 := fun G _ hn ht hi he =>
  census_middle 12 21 3 c12 rfl (by decide) (by decide) class8 step12p8 G hn ht hi he

private lemma no_extension17 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 6) (hn : Fintype.card V = 17)
    (he : G.edgeFinset.card ≤ 39) {v : V} {r : Array Nat} (L : CoreLabel G (Gᶜ.neighborFinset v) r)
    {d e cap : ℕ} (hd : G.degree v = d) (hc : (Core G v).edgeFinset.card = e)
    (hcap : 39 ≤ e + d + cap) {entries : List Entry}
    (ok : check r 5 d 3 cap (covered r [] entries) = true) : False := by
  rw [← hd] at ok
  let rep := extendModel ht v L 5 3 cap ok (by
    intro x hx
    have hr := size_row ht hx
    have hmin := minimum_four_seventeen hn ht hi x
    have hmax := degree_lt_of_cliqueFree_three ht hi x
    exact ⟨by omega, by omega⟩) (by
    have h := row_budget ht v
    omega) (fun _ hs his => cone_constraint ht hi v hs his)
  exact List.not_mem_nil rep.member

/-- A triangle-free graph with seventeen vertices and no independent six-set has at least
forty edges. -/
public lemma edge17 : EdgeBound 5 17 40 := by
  intro V _ _ G _ hn ht hi
  by_contra! h
  have he : G.edgeFinset.card ≤ 39 := by omega
  obtain ⟨v, hv | hv⟩ := seventeen_tight_core hn ht hi he
  · obtain ⟨hht, hhi⟩ := core_data ht hi v
    obtain ⟨r, hr, ⟨L⟩⟩ := class12 (Core G v) (cardCore G v hv.2.1) hht hhi (by rw [hv.2.2]; decide)
    have hc := L.twiceEdges
    rw [hv.2.2] at hc
    have checks : c12.all (fun a => arcs a != 40 || a == h12) = true := by decide +kernel
    have hR := List.all_eq_true.mp checks r hr
    have heq : r = h12 := by simpa [←hc] using hR
    subst r
    exact no_extension17 ht hi hn he (inAmbient G _ L) hv.1 hv.2.2 (by decide) case17From12A.valid
  · obtain ⟨hht, hhi⟩ := core_data ht hi v
    obtain ⟨r, hr, ⟨L⟩⟩ := class11 (Core G v) (cardCore G v hv.2.1) hht hhi (by rw [hv.2.2]; decide)
    have hc := L.twiceEdges
    rw [hv.2.2] at hc
    have checks : c11.all (fun a => arcs a != 30 || a == h11) = true := by decide +kernel
    have hR := List.all_eq_true.mp checks r hr
    have heq : r = h11 := by simpa [←hc] using hR
    subst r
    exact no_extension17 ht hi hn he (inAmbient G _ L) hv.1 hv.2.2 (by decide) case17From11E.valid

private lemma checked_regular (r : Array Nat) (hr : r ∈ c16) (he : arcs r = 66) :
    checkCore r = true := by
  let blocks := [regularBlock0, regularBlock1, regularBlock2, regularBlock3, regularBlock4,
    regularBlock5, regularBlock6, regularBlock7, regularBlock8]
  have eq : c16 = blocks.flatMap (·.val) := by rfl
  rw [eq] at hr
  obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hr
  simpa [he] using List.all_eq_true.mp b.prop r hb

-- In the regular case, the six neighbors all require compatible five-sets in the same core.
private lemma upper (a : ∀ r ∈ c11, ∃ es, check r 5 4 2 (33 - (arcs r / 2 + 4)) (covered r c16 es)
    = true)
    (b : ∀ r ∈ c12, ∃ es, check r 5 3 2 (33 - (arcs r / 2 + 3)) (covered r c16 es) = true)
    (ok : ∀ r ∈ c16, arcs r = 66 → checkCore r = true) : classicalRamsey 3 7 23 := by
  classical
  intro G
  rw [← not_cliqueFree_iff_top_isContained, ← not_cliqueFree_iff_top_isContained]
  by_contra! hh
  obtain ⟨ht, hi⟩ := hh
  obtain ⟨v, hv | hv⟩ := core_alternative ht hi
  · obtain ⟨hHt, hHi⟩ := core_data ht hi v
    have hcard : Fintype.card (Gᶜ.neighborFinset v) = 17 := by rw [Fintype.card_coe]; exact hv.2.1
    have h40 := edge17 _ (cardCore G v hcard) hHt hHi
    exact (Nat.not_succ_le_self 39) (h40.trans hv.2.2)
  · obtain ⟨hHt, hHi⟩ := core_data ht hi v
    have hcard : Fintype.card (Gᶜ.neighborFinset v) = 16 := by rw [Fintype.card_coe]; exact hv.2.1
    have hmin := regular_core_min_three (by simp : Fintype.card (Fin 23) = 23) ht hi hv.1 v
    obtain ⟨r, hr, ⟨L⟩⟩ := sixteen_class (cardCore G v hcard) hHt hHi hv.2.2 hmin class11 class12
      a b
    have he := L.twiceEdges
    rw [hv.2.2] at he
    obtain ⟨hrows, hp⟩ := regular_cones ht hi hv.1 v
    exact (inAmbient G _ L).excludes (ok r hr (by omega)) (G.neighborFinset v) (hv.1 v)
      (fun x => G.neighborFinset x ∩ Gᶜ.neighborFinset v) (fun _ _ => inter_subset_right)
      (fun x hx => (hrows x hx).1) (fun x hx => (hrows x hx).2) hp

private lemma twenty_three : classicalRamsey 3 7 23 :=
  upper step16p11 step16p12 checked_regular

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate

namespace MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted

open _root_.SimpleGraph Finset
open MathlibExt.Combinatorics.RamseyErdosLowerBound (classicalRamsey_mono exists_classicalRamsey)

namespace ThreeSeven

private lemma lower : 23 ≤ graphRamsey 3 7 := by
  rw [graphRamsey_eq_sInf]
  refine le_csInf (exists_classicalRamsey 3 7) fun n hn => ?_
  by_contra! h
  obtain ⟨G, ht, hi⟩ := MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.lowerWitness
  exact (classicalRamsey_mono (by omega : n ≤ 22) hn G).elim
    (fun c => c.not_cliqueFree ht) (fun c => c.not_cliqueFree hi)

end ThreeSeven

/-- **The value of $R(3, 7)$.** The classical Ramsey number $R(3, 7)$ equals $23$.

Source: J. G. Kalbfleisch, *Chromatic graphs and Ramsey's theorem*, Ph.D.
thesis, University of Waterloo (1966) (lower bound); J. E. Graver and
J. Yackel, *Some graph theoretic results associated with Ramsey's theorem*,
J. Combin. Theory 4 (1968), 125–175 (upper bound); Radziszowski, DS1;
OEIS A000791; listed in SqueezeBench `SqueezeBench/Problems/Ramsey3/README.md`. -/
public theorem graphRamsey_three_seven : graphRamsey 3 7 = 23 := by
  refine le_antisymm ?_ ThreeSeven.lower
  rw [graphRamsey_eq_sInf]
  exact Nat.sInf_le MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.twenty_three

end MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted
