/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.GraphMinor
public import MathlibExt.Combinatorics.SimpleGraph.TreeDecomposition
import MathlibExt.Combinatorics.Graph.Internal.EdgeSetRootedMinor
import MathlibExt.Combinatorics.Graph.MinorBranchSets

/-!
# Graphs of bounded tree-width are well-quasi-ordered by minors

For every `k`, the finite graphs of tree-width at most `k` are well-quasi-ordered by the minor
relation: this is the bounded case of the graph minor theorem of Robertson and Seymour.

## Main results

* `MetaMathlibExt.exists_isMinor_of_hasTreewidthAtMost`: every infinite sequence of finite graphs
  of tree-width at most `k` has two terms `G i`, `G j` with `i < j` such that `G i` is a minor of
  `G j`.

## References

* R. Diestel, *Graph Theory*, 6th edition, Chapter 12 (author's online preview of Chapter 12,
  PDF dated 28 June 2024), Section 12.4.
-/

public section

namespace MetaMathlibExt

open EdgeSet Relation SimpleGraph

universe u

/-! ### From tree-decompositions to branch-decompositions -/

section

variable {V Ω : Type*} [DecidableEq V] [DecidableEq Ω] {inc : Ω → Finset V} {w : ℕ}

private theorem verts_union (F F' : Finset Ω) :
    verts inc (F ∪ F') = verts inc F ∪ verts inc F' :=
  Finset.union_biUnion ..

/-- A set of edges whose ends lie in a set of at most `w` vertices has a branch-decomposition of
width at most `w`. -/
private theorem exists_isBranchDecomposition_of_subset {B : Finset V} (hB : B.card ≤ w)
    (F : Finset Ω) (hF : verts inc F ⊆ B) : ∃ t : BranchTree Ω,
      t.IsBranchDecomposition (fun F ↦ (boundary inc F).card) w ∧ t.ground = F := by
  have hle : ∀ F' ⊆ F, (boundary inc F').card ≤ w := fun F' hF' ↦
    (Finset.card_le_card (((boundary_subset_verts F').trans (verts_mono hF')).trans hF)).trans hB
  induction F using Finset.induction_on with
  | empty => exact ⟨.leaf ∅, ⟨by simp, hle _ subset_rfl⟩, rfl⟩
  | insert ω F hω ih =>
    have hsub := Finset.subset_insert ω F
    obtain ⟨t, ht, rfl⟩ := ih ((verts_mono hsub).trans hF)
      fun F' hF' ↦ hle F' (hF'.trans hsub)
    exact ⟨.node (.leaf {ω}) t, ⟨by simpa [BranchTree.ground] using hω, hle _ subset_rfl,
      ⟨by simp, hle _ (by simp)⟩, ht⟩, rfl⟩

/-- Let the nodes of a finite tree carry bags of at most `w` vertices such that every bag on the
path between two nodes contains the common vertices of their bags, and branch-decompositions `β i`
of width at most `w` of disjoint sets of edges. Suppose that any two of these sets only share
vertices of both bags, and that every edge that meets one of them lies in one of them. Then their
union has a branch-decomposition of width at most `w`. -/
private theorem exists_isBranchDecomposition_of_isTree (n : ℕ) : ∀ {ι : Type u} [Finite ι]
    {T : SimpleGraph ι}, T.IsTree → Nat.card ι = n → ∀ {bag : ι → Finset V},
    (∀ i, (bag i).card ≤ w) →
    (∀ i j z (p : T.Walk i j), p.IsPath → z ∈ p.support → ∀ v ∈ bag i, v ∈ bag j → v ∈ bag z) →
    ∀ {β : ι → BranchTree Ω},
    (∀ i, (β i).IsBranchDecomposition (fun F ↦ (boundary inc F).card) w) →
    (∀ i j, i ≠ j → Disjoint (β i).ground (β j).ground) →
    (∀ i j v, i ≠ j → v ∈ verts inc (β i).ground → v ∈ verts inc (β j).ground →
      v ∈ bag i) →
    (∀ i v ω, v ∈ verts inc (β i).ground → v ∈ inc ω → ∃ j, ω ∈ (β j).ground) →
    ∃ t : BranchTree Ω, t.IsBranchDecomposition (fun F ↦ (boundary inc F).card) w ∧
      ∀ ω, ω ∈ t.ground ↔ ∃ i, ω ∈ (β i).ground := by
  classical
  induction n with
  | zero =>
    intro ι _ T hT hn
    obtain ⟨i⟩ := hT.connected.nonempty
    have : Nonempty ι := ⟨i⟩
    exact (Nat.card_pos.ne' hn).elim
  | succ n ih =>
    intro ι _ T hT hn bag hbag hcoh β hβ hdisj hmeet hout
    rcases subsingleton_or_nontrivial ι with hι | hι
    · obtain ⟨i⟩ := hT.connected.nonempty
      exact ⟨β i, hβ i, fun ω ↦ ⟨fun h ↦ ⟨i, h⟩, fun ⟨j, h⟩ ↦ Subsingleton.elim j i ▸ h⟩⟩
    have := Fintype.ofFinite ι
    -- A leaf `t` with its only neighbour `s`.
    obtain ⟨t, ht⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨s, hts, hs⟩ := degree_eq_one_iff_existsUnique_adj.mp ht
    have hst : s ≠ t := hts.ne'
    let J : Set ι := {t}ᶜ
    have hT' : (T.induce J).IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one ht, hT.isAcyclic.induce J⟩
    -- A vertex on edges of `t` and of another node lies in the bag of `s`.
    have hbags : ∀ {j v}, j ≠ t → v ∈ verts inc (β t).ground →
        v ∈ verts inc (β j).ground → v ∈ bag s := fun {j v} hj hvt hvj ↦ by
      obtain ⟨p, hp⟩ := (hT.existsUnique_path t j).exists
      obtain ⟨s', hts', q, rfl⟩ := p.exists_eq_cons_of_ne hj.symm
      obtain rfl := hs s' hts'
      exact hcoh t j _ _ hp (by simp) v (hmeet t j v hj.symm hvt hvj) (hmeet j t v hj hvj hvt)
    have hmeet' : ∀ {j v}, j ≠ t → j ≠ s → v ∈ verts inc ((β s).ground ∪ (β t).ground) →
        v ∈ verts inc (β j).ground → v ∈ bag s ∧ v ∈ bag j := fun {j v} hj hjs hv hvj ↦ by
      rw [verts_union, Finset.mem_union] at hv
      rcases hv with hv | hv
      exacts [⟨hmeet s j v hjs.symm hv hvj, hmeet j s v hjs hvj hv⟩,
        ⟨hbags hj hv hvj, hmeet j t v hj hvj hv⟩]
    let β' : J → BranchTree Ω := fun i ↦ if i.1 = s then .node (β s) (β t) else β i
    have hβs : ∀ {i : J}, i.1 = s → (β' i).ground = (β s).ground ∪ (β t).ground := fun h ↦ by
      simp only [β', ite_eq_left h, BranchTree.ground]
    have hβn : ∀ {i : J}, i.1 ≠ s → β' i = β i := fun h ↦ ite_eq_right h
    have hex : ∀ ω, (∃ i, ω ∈ (β' i).ground) ↔ ∃ i, ω ∈ (β i).ground := fun ω ↦ by
      constructor
      · rintro ⟨i, hi⟩
        by_cases h : i.1 = s
        · rw [hβs h, Finset.mem_union] at hi
          exact hi.elim (fun h ↦ ⟨s, h⟩) fun h ↦ ⟨t, h⟩
        · exact ⟨i, hβn h ▸ hi⟩
      · rintro ⟨i, hi⟩
        by_cases hit : i = t
        · exact ⟨⟨s, hst⟩, hβs (i := ⟨s, hst⟩) rfl ▸ Finset.mem_union_right _ (hit ▸ hi)⟩
        by_cases his : i = s
        · exact ⟨⟨s, hst⟩, hβs (i := ⟨s, hst⟩) rfl ▸ Finset.mem_union_left _ (his ▸ hi)⟩
        · exact ⟨⟨i, hit⟩, (hβn (i := ⟨i, hit⟩) his).symm ▸ hi⟩
    have hout' : ∀ i v ω, v ∈ verts inc (β' i).ground → v ∈ inc ω →
        ∃ j, ω ∈ (β j).ground := fun i v ω hv hω ↦ by
      by_cases h : i.1 = s
      · rw [hβs h, verts_union, Finset.mem_union] at hv
        exact hv.elim (fun h ↦ hout s v ω h hω) fun h ↦ hout t v ω h hω
      · exact hout i v ω (hβn h ▸ hv) hω
    simp only [← hex]
    refine ih (T := T.induce J) hT' ?_ (bag := fun i ↦ bag i) (fun i ↦ hbag i)
      (fun i j z p hp hz ↦ ?_) (β := β') (fun i ↦ ?_) (fun i j hij ↦ ?_) (fun i j v hij hv hv' ↦ ?_)
      (fun i v ω hv hω ↦ (hex ω).mpr (hout' i v ω hv hω))
    · have := Set.ncard_add_ncard_compl {t}
      rw [Set.ncard_singleton, hn] at this
      have h : Nat.card J = ({t}ᶜ : Set ι).ncard := Nat.card_coe_set_eq _
      omega
    · have h := List.mem_map_of_mem (f := (Embedding.induce (G := T) J).toHom) hz
      rw [← Walk.support_map] at h
      exact hcoh i j z (p.map (Embedding.induce J).toHom)
        (hp.map Subtype.val_injective) h
    · by_cases h : i.1 = s
      · simp only [β', ite_eq_left h]
        refine ⟨hdisj s t hst, (Finset.card_le_card fun v hv ↦ ?_).trans (hbag s), hβ s, hβ t⟩
        obtain ⟨hv, ω, hω, hvω⟩ := mem_boundary.mp hv
        rw [← hβs h] at hv
        obtain ⟨j, hj⟩ := hout' i v ω (mem_verts.mpr hv) hvω
        rw [Finset.mem_union, not_or] at hω
        rw [hβs h] at hv
        exact (hmeet' (fun h ↦ hω.2 (h ▸ hj)) (fun h ↦ hω.1 (h ▸ hj)) (mem_verts.mpr hv)
          (mem_verts.mpr ⟨ω, hj, hvω⟩)).1
      · exact hβn h ▸ hβ i
    · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      by_cases hi : i.1 = s <;> by_cases hj : j.1 = s
      · exact absurd (hi.trans hj.symm) hij'
      · rw [hβs hi, hβn hj]
        exact Finset.disjoint_union_left.mpr ⟨hdisj s j (Ne.symm hj), hdisj t j (Ne.symm j.2)⟩
      · rw [hβs hj, hβn hi]
        exact Finset.disjoint_union_right.mpr ⟨hdisj i s hi, hdisj i t i.2⟩
      · rw [hβn hi, hβn hj]
        exact hdisj i j hij'
    · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      by_cases hi : i.1 = s <;> by_cases hj : j.1 = s
      · exact absurd (hi.trans hj.symm) hij'
      · rw [hβs hi] at hv
        rw [hβn hj] at hv'
        exact hi ▸ (hmeet' j.2 hj hv hv').1
      · rw [hβs hj] at hv'
        rw [hβn hi] at hv
        exact (hmeet' i.2 hi hv' hv).2
      · rw [hβn hi] at hv
        rw [hβn hj] at hv'
        exact hmeet i j v hij' hv hv'

end

/-! ### The disjoint union of a sequence of graphs -/

/-- The edges of all graphs in a sequence, each with a direction, and a loop at each vertex. -/
private abbrev SeqEdge (G : ℕ → FinGraph.{u}) : Type u :=
  Σ n, {p : (G n).V × (G n).V // p.1 = p.2 ∨ (G n).G.Adj p.1 p.2}

open scoped Classical in
/-- The ends of an edge of one of the graphs, in the disjoint union of their vertex sets. -/
private noncomputable def seqEnds (G : ℕ → FinGraph.{u}) (ω : SeqEdge G) : Finset (Σ n, (G n).V) :=
  {⟨ω.1, ω.2.1.1⟩, ⟨ω.1, ω.2.1.2⟩}

variable {G : ℕ → FinGraph.{u}}

private theorem mem_seqEnds {v : Σ n, (G n).V} {ω : SeqEdge G} :
    v ∈ seqEnds G ω ↔ v = ⟨ω.1, ω.2.1.1⟩ ∨ v = ⟨ω.1, ω.2.1.2⟩ := by
  simp [seqEnds]

private theorem exists_of_mem_seqEnds {v w : Σ n, (G n).V} {ω : SeqEdge G}
    (hv : v ∈ seqEnds G ω) (hw : w ∈ seqEnds G ω) :
    ∃ x y, v = ⟨ω.1, x⟩ ∧ w = ⟨ω.1, y⟩ ∧ (x = y ∨ (G ω.1).G.Adj x y) := by
  obtain ⟨n, p, hp⟩ := ω
  rcases mem_seqEnds.mp hv with hv | hv <;> rcases mem_seqEnds.mp hw with hw | hw
  exacts [⟨_, _, hv, hw, .inl rfl⟩, ⟨_, _, hv, hw, hp⟩, ⟨_, _, hv, hw, hp.imp .symm .symm⟩,
    ⟨_, _, hv, hw, .inl rfl⟩]

open scoped Classical in
/-- If the `n`-th graph has tree-width at most `k`, its edges have a branch-decomposition of width
at most `k + 1`. -/
private theorem exists_isBranchDecomposition_seq {k n : ℕ} (hG : (G n).G.HasTreewidthAtMost k) :
    ∃ t : BranchTree (SeqEdge G),
      t.IsBranchDecomposition (fun F ↦ (boundary (seqEnds G) F).card) (k + 1) ∧
        ∀ ω, ω ∈ t.ground ↔ ω.1 = n := by
  obtain ⟨D, hD⟩ := hG
  have := (G n).fin
  have := D.finite
  have := Fintype.ofFinite {p : (G n).V × (G n).V // p.1 = p.2 ∨ (G n).G.Adj p.1 p.2}
  -- Assign every edge to a bag containing its ends.
  have hα : ∀ p : {p : (G n).V × (G n).V // p.1 = p.2 ∨ (G n).G.Adj p.1 p.2},
      ∃ i, p.1.1 ∈ D.bag i ∧ p.1.2 ∈ D.bag i := by
    rintro ⟨⟨a, b⟩, h | h⟩
    · obtain rfl : a = b := h
      exact (D.cover a).imp fun _ h ↦ ⟨h, h⟩
    · exact D.edge_mem a b h
  choose α hα using hα
  let F : D.ι → Finset (SeqEdge G) := fun i ↦ (Finset.univ.filter (α · = i)).image (Sigma.mk n)
  have hF : ∀ {i ω}, ω ∈ F i ↔ ∃ p, α p = i ∧ ⟨n, p⟩ = ω := by simp [F]
  let bag : D.ι → Finset (Σ n, (G n).V) := fun i ↦
    (Set.toFinite (D.bag i)).toFinset.image (Sigma.mk n)
  have hbag : ∀ {i v}, v ∈ bag i ↔ ∃ x ∈ D.bag i, ⟨n, x⟩ = v := by simp [bag]
  have hcard : ∀ i, (bag i).card ≤ k + 1 := fun i ↦ by
    refine Finset.card_image_le.trans ?_
    rw [← Set.ncard_eq_toFinset_card]
    exact (Set.encard_le_coe_iff_finite_ncard_le.mp (by exact_mod_cast hD i)).2
  have hverts : ∀ i, verts (seqEnds G) (F i) ⊆ bag i := fun i v hv ↦ by
    obtain ⟨ω, hω, hv⟩ := mem_verts.mp hv
    obtain ⟨p, rfl, rfl⟩ := hF.mp hω
    rcases mem_seqEnds.mp hv with rfl | rfl
    exacts [hbag.mpr ⟨_, (hα p).1, rfl⟩, hbag.mpr ⟨_, (hα p).2, rfl⟩]
  choose β hβ hβF using fun i ↦ exists_isBranchDecomposition_of_subset (hcard i) (F i) (hverts i)
  obtain ⟨t, ht, hground⟩ := exists_isBranchDecomposition_of_isTree _ D.isTree rfl hcard
    (fun i j z p hp hz v hi hj ↦ by
      obtain ⟨x, hx, rfl⟩ := hbag.mp hi
      obtain ⟨y, hy, hxy⟩ := hbag.mp hj
      obtain rfl := sigma_mk_injective hxy
      exact hbag.mpr ⟨y, D.coherent i j z p hp hz ⟨hx, hy⟩, rfl⟩) hβ
    (fun i j hij ↦ by
      rw [hβF, hβF]
      refine Finset.disjoint_left.mpr fun ω hi hj ↦ hij ?_
      obtain ⟨p, rfl, rfl⟩ := hF.mp hi
      obtain ⟨q, rfl, hpq⟩ := hF.mp hj
      rw [sigma_mk_injective hpq])
    (fun i j v _ hv _ ↦ hverts i (hβF i ▸ hv))
    (fun i v ω hv hω ↦ by
      obtain ⟨x, -, rfl⟩ := hbag.mp (hverts i (hβF i ▸ hv))
      obtain ⟨m, p⟩ := ω
      obtain rfl : n = m := by
        rcases mem_seqEnds.mp hω with h | h <;> exact congrArg Sigma.fst h
      exact ⟨α p, hβF _ ▸ hF.mpr ⟨p, rfl, rfl⟩⟩)
  refine ⟨t, ht, fun ω ↦ (hground ω).trans ⟨?_, ?_⟩⟩
  · rintro ⟨i, hi⟩
    rw [hβF] at hi
    obtain ⟨p, -, rfl⟩ := hF.mp hi
    rfl
  · obtain ⟨m, p⟩ := ω
    rintro rfl
    exact ⟨α p, hβF _ ▸ hF.mpr ⟨p, rfl, rfl⟩⟩

open scoped Classical in
/-- Branch sets of the edges of one graph in those of another give a graph minor. -/
private theorem isMinor_of_isModel {i j : ℕ} {F F' : Finset (SeqEdge G)}
    (hF : ∀ ω, ω ∈ F ↔ ω.1 = i) (hF' : ∀ ω, ω ∈ F' ↔ ω.1 = j)
    {B : (Σ n, (G n).V) → Set (Σ n, (G n).V)} (hB : IsModel (seqEnds G) F F' B) :
    IsMinor (G i) (G j) := by
  have hinj : ∀ {n} {x y : (G n).V}, (⟨n, x⟩ : Σ n, (G n).V) = ⟨n, y⟩ → x = y := fun h ↦
    sigma_mk_injective (β := fun n ↦ (G n).V) h
  refine (isMinor_iff_exists_branchSetModel _ _).mpr
    ⟨fun v ↦ {x | (⟨j, x⟩ : Σ n, (G n).V) ∈ B ⟨i, v⟩}, ⟨fun v ↦ ?_, fun u v huv ↦ ?_, ?_⟩⟩
  · have hreach : ∀ {x} (hx : (⟨j, x⟩ : Σ n, (G n).V) ∈ B ⟨i, v⟩) {z},
        ReflTransGen (Link (seqEnds G) F' (B ⟨i, v⟩)) ⟨j, x⟩ z →
        ∀ {y} (hy : (⟨j, y⟩ : Σ n, (G n).V) ∈ B ⟨i, v⟩), z = ⟨j, y⟩ →
        ((G j).G.induce {x | (⟨j, x⟩ : Σ n, (G n).V) ∈ B ⟨i, v⟩}).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x hx z hz
      induction hz with
      | refl =>
        intro y hy hxy
        obtain rfl := hinj hxy
        exact .rfl
      | tail _ hbc ih =>
        obtain ⟨hb, -, ω, hω, hbω, hcω⟩ := hbc
        intro y hy hcy
        obtain ⟨b, c, rfl, rfl, hbc⟩ := exists_of_mem_seqEnds hbω hcω
        obtain rfl := (hF' ω).mp hω
        obtain rfl := hinj hcy
        rcases hbc with rfl | hbc
        exacts [ih hb rfl, (ih hb rfl).trans (Adj.reachable (induce_adj.mpr hbc))]
    obtain ⟨ω, hω, h⟩ := hB.exists_mem ((hF ⟨i, (v, v), .inl rfl⟩).mpr rfl)
    obtain ⟨x, hx, hxv⟩ := h ⟨i, v⟩ (mem_seqEnds.mpr (.inl rfl))
    obtain ⟨x, -, rfl, -⟩ := exists_of_mem_seqEnds hx hx
    obtain rfl := (hF' ω).mp hω
    have : Nonempty {x | (⟨ω.1, x⟩ : Σ n, (G n).V) ∈ B ⟨i, v⟩} := ⟨x, hxv⟩
    exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ hreach ha (hB.joined _ _ ha _ hb) hb rfl⟩
  · exact Set.disjoint_left.mpr fun x hu hv ↦ huv (hinj (hB.disjoint hu hv))
  · intro a b hab
    obtain ⟨ω, hω, h⟩ := hB.exists_mem ((hF ⟨i, (a, b), .inr hab⟩).mpr rfl)
    obtain ⟨x, hx, hxa⟩ := h ⟨i, a⟩ (mem_seqEnds.mpr (.inl rfl))
    obtain ⟨y, hy, hyb⟩ := h ⟨i, b⟩ (mem_seqEnds.mpr (.inr rfl))
    obtain ⟨x, y, rfl, rfl, hxy⟩ := exists_of_mem_seqEnds hx hy
    obtain rfl := (hF' ω).mp hω
    refine ⟨x, hxa, y, hyb, hxy.resolve_left ?_⟩
    rintro rfl
    exact hab.ne (hinj (hB.disjoint hxa hyb))

/-- **Graphs of bounded tree-width are well-quasi-ordered by minors (Robertson–Seymour).** For
every `k : ℕ`, every infinite sequence of finite graphs of tree-width at most `k` has two terms
`G i, G j` with `i < j` such that `G i` is a minor of `G j` (Diestel, *Graph Theory*, 6th ed.,
Theorem 12.4.2, stated there for tree-width `< k` with `k > 0`). -/
theorem exists_isMinor_of_hasTreewidthAtMost (k : ℕ) (G : ℕ → FinGraph.{0})
    (hG : ∀ n, (G n).G.HasTreewidthAtMost k) : ∃ i j, i < j ∧ IsMinor (G i) (G j) := by
  classical
  choose t ht hground using fun n ↦ exists_isBranchDecomposition_seq (hG n)
  obtain ⟨i, j, hij, -, B, hB, -⟩ :=
    exists_isRootedMinor_of_isBranchDecomposition (n := 2) (fun ω ↦ Finset.card_le_two) ht
  exact ⟨i, j, hij, isMinor_of_isModel (hground i) (hground j) hB⟩

end MetaMathlibExt
