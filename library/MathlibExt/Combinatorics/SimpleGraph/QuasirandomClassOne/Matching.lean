/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.HallTutteMatchings
public import MathlibExt.Combinatorics.LinearHypergraph.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Perfect matchings avoiding a prescribed vertex set

A graph in which every vertex has degree at least $3t$ and any two disjoint vertex sets of
size at least $t$ are joined by an edge has a perfect matching if its order is even. This is the
matching step of the regularisation in the proof of Theorem 1.6 of S. Glock, D. Kühn and
D. Osthus, *Optimal path and cycle decompositions of dense quasirandom graphs*, J. Combin.
Theory Ser. B 118 (2016), with perfect matchings of $G - W$ in place of their linear forests.

## Main results

* `exists_isPerfectMatching_of_joined`: the matching criterion for a `SimpleGraph`, via Tutte's
  theorem.
* `exists_matching_avoiding`: the same for a graph given as a set of two-element vertex sets,
  restricted to the complement of a vertex set $U$: there is a set $N$ of edges covering every
  vertex outside $U$ exactly once and no vertex of $U$.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

open Finset

section Obstruction

variable {α : Type*} [Fintype α] (Γ : SimpleGraph α) [DecidableRel Γ.Adj]

-- **No Tutte obstruction in a joined graph.** Let every vertex have degree at least
-- $\delta \ge 3t$, and let any two disjoint vertex sets of size at least $t$ be joined by an edge.
-- Then there is no vertex set $S$ together with $|S| + 2$ pairwise disjoint nonempty vertex sets
-- avoiding $S$ that are closed under adjacency outside $S$.
private theorem not_tutte_obstruction_of_joined (t δ : ℝ) (hδ : 3 * t ≤ δ)
    (hdeg : ∀ v, δ ≤ Γ.degree v)
    (hjoin : ∀ X Y : Finset α, Disjoint X Y → t ≤ X.card → t ≤ Y.card →
      ∃ x ∈ X, ∃ y ∈ Y, Γ.Adj x y)
    {ι : Type*} (I : Finset ι) (K : ι → Finset α) (S : Finset α)
    (hne : ∀ i ∈ I, (K i).Nonempty)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (K i) (K j))
    (hS : ∀ i ∈ I, Disjoint (K i) S)
    (hclosed : ∀ i ∈ I, ∀ v ∈ K i, ∀ w, Γ.Adj v w → w ∈ S ∨ w ∈ K i)
    (hcard : S.card + 2 ≤ I.card) : False := by
  classical
  have key : ∀ J ⊆ I, ∀ J' ⊆ I, Disjoint J J' → t ≤ (J.biUnion K).card →
      t ≤ (J'.biUnion K).card → False := by
    intro J hJ J' hJ' hJJ' h1 h2
    have hXY : Disjoint (J.biUnion K) (J'.biUnion K) := by
      rw [disjoint_biUnion_left]
      intro i hi
      rw [disjoint_biUnion_right]
      intro j hj
      exact hdisj i (hJ hi) j (hJ' hj) fun h => disjoint_left.1 hJJ' hi (h ▸ hj)
    obtain ⟨x, hx, y, hy, hxy⟩ := hjoin _ _ hXY h1 h2
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.1 hx
    obtain ⟨j, hj, hyj⟩ := mem_biUnion.1 hy
    rcases hclosed i (hJ hi) x hxi y hxy with hyS | hyi
    · exact disjoint_left.1 (hS j (hJ' hj)) hyj hyS
    · have hij : i ≠ j := fun h => disjoint_left.1 hJJ' hi (h ▸ hj)
      exact disjoint_left.1 (hdisj i (hJ hi) j (hJ' hj) hij) hyi hyj
  have hpd : (I : Set ι).PairwiseDisjoint K := fun i hi j hj hij => hdisj i hi j hj hij
  have hcardJ : ∀ J ⊆ I, J.card ≤ (J.biUnion K).card := by
    intro J hJ
    rw [card_biUnion (hpd.subset hJ), card_eq_sum_ones]
    exact sum_le_sum fun i hi => card_pos.2 (hne i (hJ hi))
  set c := ⌈t⌉₊ with hc
  by_cases hI : 2 * c ≤ I.card
  · obtain ⟨J, hJI, hJc⟩ := exists_subset_card_eq (s := I) (n := c) (by omega)
    refine key J hJI (I \ J) sdiff_subset disjoint_sdiff ?_ ?_
    · have : c ≤ (J.biUnion K).card := by
        rw [← hJc]
        exact hcardJ J hJI
      exact (Nat.le_ceil t).trans (by exact_mod_cast this)
    · have h1 := hcardJ (I \ J) sdiff_subset
      have h2 : (I \ J).card = I.card - c := by rw [card_sdiff_of_subset hJI, hJc]
      have : c ≤ ((I \ J).biUnion K).card := by omega
      exact (Nat.le_ceil t).trans (by exact_mod_cast this)
  · push Not at hI
    have hc0 : 0 < c := by omega
    have ht : 0 < t := Nat.ceil_pos.1 hc0
    have hct : (c : ℝ) < t + 1 := Nat.ceil_lt_add_one ht.le
    have hS3 : S.card + 3 ≤ 2 * c := by omega
    have hS3R : (S.card : ℝ) + 3 ≤ 2 * c := by exact_mod_cast hS3
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (by omega : 1 < I.card)
    have big : ∀ l ∈ I, t ≤ (K l).card := by
      intro l hl
      obtain ⟨v, hv⟩ := hne l hl
      have hsub : Γ.neighborFinset v ⊆ S ∪ (K l).erase v := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        rcases hclosed l hl v hv w hw with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_erase.2 ⟨(Γ.ne_of_adj hw).symm, h⟩)
      have hKpos : 1 ≤ (K l).card := card_pos.2 ⟨v, hv⟩
      have h1 : Γ.degree v + 1 ≤ S.card + (K l).card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_erase_of_mem hv] at this
        omega
      have h1R : (Γ.degree v : ℝ) + 1 ≤ S.card + (K l).card := by exact_mod_cast h1
      have h2 := hdeg v
      linarith
    refine key {i} (singleton_subset_iff.2 hi) {j} (singleton_subset_iff.2 hj)
      (disjoint_singleton.2 hij) ?_ ?_
    · rw [singleton_biUnion]
      exact big i hi
    · rw [singleton_biUnion]
      exact big j hj

/-- **Perfect matchings in joined graphs.** Let $t, \delta$ be real numbers with $3t \le \delta$
and let $G$ be a simple graph on a finite vertex set $V$ with $|V|$ even. Suppose that
$d_G(v) \ge \delta$ for every vertex $v$, and that any two disjoint vertex sets $X, Y$ with
$|X|, |Y| \ge t$ are joined by an edge: some $x \in X$ is adjacent to some $y \in Y$. Then $G$
has a perfect matching. This is derived here from Tutte's theorem.

Source: [W. T. Tutte, *The factorization of linear graphs*][tutte1947factorization]
(not read; unverified). -/
theorem exists_isPerfectMatching_of_joined (t δ : ℝ) (hδ : 3 * t ≤ δ)
    (heven : Even (Fintype.card α)) (hdeg : ∀ v, δ ≤ Γ.degree v)
    (hjoin : ∀ X Y : Finset α, Disjoint X Y → t ≤ X.card → t ≤ Y.card →
      ∃ x ∈ X, ∃ y ∈ Y, Γ.Adj x y) :
    ∃ M : Γ.Subgraph, M.IsPerfectMatching := by
  classical
  by_contra hno
  obtain ⟨u, hu⟩ :=
    MathlibExt.Combinatorics.Matching.exists_ncard_add_two_le_of_not_exists_isPerfectMatching
      (by rwa [Nat.card_eq_fintype_card]) hno
  set H := ((⊤ : Γ.Subgraph).deleteVerts u).coe with hH
  have hmemV : ∀ v, v ∈ ((⊤ : Γ.Subgraph).deleteVerts u).verts ↔ v ∉ u := by
    intro v
    simp
  let K : H.ConnectedComponent → Finset α := fun c =>
    univ.filter fun v => ∃ h : v ∈ ((⊤ : Γ.Subgraph).deleteVerts u).verts,
      H.connectedComponentMk ⟨v, h⟩ = c
  have hmemK : ∀ c v, v ∈ K c ↔ ∃ h : v ∈ ((⊤ : Γ.Subgraph).deleteVerts u).verts,
      H.connectedComponentMk ⟨v, h⟩ = c := by
    intro c v
    simp [K]
  have hfin : H.oddComponents.Finite := Set.toFinite _
  set I := hfin.toFinset with hI
  set S := univ.filter fun v => v ∈ u with hS
  have hSu : (S : Set α) = u := by
    ext v
    simp [S]
  refine not_tutte_obstruction_of_joined Γ t δ hδ hdeg hjoin I K S ?_ ?_ ?_ ?_ ?_
  · intro c _
    obtain ⟨⟨v, hv⟩, hvc⟩ := c.exists_rep
    exact ⟨v, (hmemK c v).2 ⟨hv, hvc⟩⟩
  · intro c _ c' _ hcc'
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨h, rfl⟩ := (hmemK c v).1 hv
    obtain ⟨h', hc'⟩ := (hmemK c' v).1 hv'
    exact hcc' hc'
  · intro c _
    rw [Finset.disjoint_left]
    intro v hv hvS
    obtain ⟨h, -⟩ := (hmemK c v).1 hv
    exact (hmemV v).1 h (by simpa [S] using hvS)
  · intro c _ v hv w hadj
    by_cases hwu : w ∈ u
    · exact Or.inl (by simpa [S] using hwu)
    · right
      obtain ⟨h, hc⟩ := (hmemK c v).1 hv
      have hw : w ∈ ((⊤ : Γ.Subgraph).deleteVerts u).verts := (hmemV w).2 hwu
      have hadj' : H.Adj ⟨v, h⟩ ⟨w, hw⟩ :=
        SimpleGraph.Subgraph.deleteVerts_adj.2
          ⟨Set.mem_univ _, (hmemV v).1 h, Set.mem_univ _, hwu, by simpa using hadj⟩
      exact (hmemK c w).2 ⟨hw, (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        hadj').symm.trans hc⟩
  · have h1 : u.ncard = S.card := by rw [← hSu, Set.ncard_coe_finset]
    have h2 : H.oddComponents.ncard = I.card := Set.ncard_eq_toFinset_card _ hfin
    rw [← h1, ← h2]
    exact hu

end Obstruction

variable {V : Type*} [Fintype V] [DecidableEq V]

-- **Perfect matchings avoiding a vertex set.** Let $V$ be a finite set, $H$ a graph on $V$ (a
-- set of two-element subsets of $V$), $U \subseteq V$ with $|V \setminus U|$ even, and $t, \delta$
-- real numbers with $3t \le \delta$. Suppose every vertex $v \notin U$ has at least $\delta$
-- neighbours outside $U$, that is $|\{u \in V \setminus U : \{v, u\} \in H\}| \ge \delta$, and any
-- two disjoint sets $X, Y \subseteq V \setminus U$ with $|X|, |Y| \ge t$ are joined by an edge:
-- $\{x, y\} \in H$ for some $x \in X$ and $y \in Y$. Then there is $N \subseteq H$ with
-- $d_N(v) = 0$ for $v \in U$ and $d_N(v) = 1$ for $v \notin U$, where $d_N(v)$ is the number of
-- edges of $N$ containing $v$: a perfect matching of $H - U$.
theorem exists_matching_avoiding (H : Finset (Finset V)) (hH : ∀ e ∈ H, e.card = 2)
    (U : Finset V) (heven : Even Uᶜ.card) (t δ : ℝ) (hδ : 3 * t ≤ δ)
    (hdeg : ∀ v ∉ U, δ ≤ ((Uᶜ.filter fun u => ({v, u} : Finset V) ∈ H).card : ℝ))
    (hjoin : ∀ X Y : Finset V, Disjoint X U → Disjoint Y U → Disjoint X Y → t ≤ X.card →
      t ≤ Y.card → ∃ x ∈ X, ∃ y ∈ Y, ({x, y} : Finset V) ∈ H) :
    ∃ N ⊆ H, ∀ v, degree N v = if v ∈ U then 0 else 1 := by
  classical
  set W := Uᶜ with hW
  let Γ : SimpleGraph W := SimpleGraph.fromRel fun x y => ({x.1, y.1} : Finset V) ∈ H
  have hadj : ∀ x y : W, Γ.Adj x y ↔ ({x.1, y.1} : Finset V) ∈ H := by
    intro x y
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, h | h⟩
      · exact h
      · rwa [pair_comm]
    · intro h
      refine ⟨fun hxy => ?_, Or.inl h⟩
      have h2 := hH _ h
      rw [hxy] at h2
      simp at h2
  have hdegΓ : ∀ x : W, δ ≤ Γ.degree x := by
    intro x
    have hx : x.1 ∉ U := mem_compl.1 x.2
    refine (hdeg x.1 hx).trans ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have : (W.filter fun u => ({x.1, u} : Finset V) ∈ H).card ≤
        (Γ.neighborFinset x).card := by
      refine card_le_card_of_injOn (fun u => if hu : u ∈ W then ⟨u, hu⟩ else x) ?_ ?_
      · intro u hu
        rw [mem_coe, mem_filter] at hu
        simp only [mem_coe, hu.1, ↓reduceDIte, SimpleGraph.mem_neighborFinset, hadj]
        exact hu.2
      · intro u hu u' hu' heq
        rw [mem_coe, mem_filter] at hu hu'
        simp only [hu.1, hu'.1, ↓reduceDIte, Subtype.mk.injEq] at heq
        exact heq
    exact_mod_cast this
  have hjoinΓ : ∀ X Y : Finset W, Disjoint X Y → t ≤ X.card → t ≤ Y.card →
      ∃ x ∈ X, ∃ y ∈ Y, Γ.Adj x y := by
    intro X Y hXY hX hY
    set e := Function.Embedding.subtype (· ∈ W)
    have hU : ∀ Z : Finset W, Disjoint (Z.map e) U := fun Z =>
      disjoint_left.2 fun v hv hvU => by
        obtain ⟨z, -, rfl⟩ := mem_map.1 hv
        exact mem_compl.1 z.2 hvU
    obtain ⟨x, hx, y, hy, hxy⟩ := hjoin (X.map e) (Y.map e) (hU X) (hU Y)
      ((disjoint_map e).2 hXY) (by rwa [card_map]) (by rwa [card_map])
    obtain ⟨x', hx', rfl⟩ := mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := mem_map.1 hy
    exact ⟨x', hx', y', hy', (hadj x' y').2 hxy⟩
  have hevenW : Even (Fintype.card W) := by rwa [Fintype.card_coe]
  obtain ⟨M, hM⟩ := exists_isPerfectMatching_of_joined Γ t δ hδ hevenW hdegΓ hjoinΓ
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
  set N := ((univ : Finset (W × W)).filter fun p => M.Adj p.1 p.2).image
    fun p => ({p.1.1, p.2.1} : Finset V) with hN
  refine ⟨N, fun e he => ?_, fun v => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    rw [mem_filter] at hp
    exact (hadj _ _).1 (M.adj_sub hp.2)
  · by_cases hvU : v ∈ U
    · simp only [hvU, ↓reduceIte]
      rw [degree, card_eq_zero, filter_eq_empty_iff]
      intro e he hve
      obtain ⟨p, -, rfl⟩ := mem_image.1 he
      rw [mem_insert, mem_singleton] at hve
      rcases hve with h | h
      · exact mem_compl.1 p.1.2 (h ▸ hvU)
      · exact mem_compl.1 p.2.2 (h ▸ hvU)
    · simp only [hvU, ↓reduceIte]
      set x : W := ⟨v, mem_compl.2 hvU⟩ with hx
      obtain ⟨w, hw, hwu⟩ := hM x
      have hfil : N.filter (fun e => v ∈ e) = {({v, w.1} : Finset V)} := by
        ext e
        rw [mem_filter, mem_singleton]
        constructor
        · rintro ⟨he, hve⟩
          obtain ⟨p, hp, rfl⟩ := mem_image.1 he
          rw [mem_filter] at hp
          rw [mem_insert, mem_singleton] at hve
          rcases hve with h | h
          · have hp1 : p.1 = x := Subtype.ext h.symm
            have hp2 : p.2 = w := hwu p.2 (hp1 ▸ hp.2)
            rw [hp2, ← h]
          · have hp2 : p.2 = x := Subtype.ext h.symm
            have hp1 : p.1 = w := hwu p.1 (hp2 ▸ hp.2.symm)
            rw [pair_comm, hp1, ← h]
        · rintro rfl
          exact ⟨mem_image.2 ⟨(x, w), mem_filter.2 ⟨mem_univ _, hw⟩, rfl⟩, mem_insert_self _ _⟩
      rw [degree, hfil, card_singleton]

end MathlibExt.Combinatorics.LinearHypergraph
