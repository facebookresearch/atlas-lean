/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.BipartiteMatching
public import MathlibExt.Combinatorics.Order.Dilworth
public import Mathlib.Logic.Relation

/-!
# Chain covers from bipartite matchings

For a finite poset, match left copies to strictly larger right copies. A maximum matching
and a minimum vertex cover give a minimum chain cover and a maximum antichain, respectively.
The construction uses the chain cover definition, not Dilworth's equality.
-/

@[expose] public section

open Finset Relation

namespace Cslib.Algorithms.Lean.BipartiteMatching

variable {a b : ℕ} {adj : Fin a → List (Fin b)}

/-- For a bipartite graph given by its left adjacency lists, a vertex cover contains the
left or the right endpoint of each edge. The two sides are tagged separately. -/
def IsVertexCover (adj : Fin a → List (Fin b)) (K : Finset (Fin a ⊕ Fin b)) : Prop :=
  ∀ i j, j ∈ adj i → Sum.inl i ∈ K ∨ Sum.inr j ∈ K

/-- In a finite bipartite graph given by left adjacency lists, every matching has at most
as many edges as any vertex cover has vertices. -/
theorem IsMatching.card_le_vertexCover {M : Finset (Fin a × Fin b)} {K : Finset (Fin a ⊕ Fin b)}
    (hM : IsMatching adj M) (hK : IsVertexCover adj K) : M.card ≤ K.card := by
  let f (p : Fin a × Fin b) : Fin a ⊕ Fin b :=
    if Sum.inl p.1 ∈ K then Sum.inl p.1 else Sum.inr p.2
  refine card_le_card_of_injOn f (fun p hp => ?_) (fun p hp q hq he => ?_)
  · by_cases h : Sum.inl p.1 ∈ K
    · simp [f, h]
    · simpa [f, h] using (hK _ _ (hM.edge p hp)).resolve_left h
  · unfold f at he
    split_ifs at he
    · exact hM.left p hp q hq (Sum.inl.inj he)
    · exact hM.right p hp q hq (Sum.inr.inj he)

/-- For any finite bipartite graph given by left adjacency lists, take the Hopcroft–Karp
matching. From each matched edge choose the right endpoint if its left endpoint is reached
in the alternating search from free left vertices within `a` rounds (`a` left vertices),
and the left endpoint otherwise. -/
def hopcroftKarpCover (adj : Fin a → List (Fin b)) : Finset (Fin a ⊕ Fin b) :=
  let mate := hopcroftKarp adj
  (pairs mate).image fun p =>
    if p.1 ∈ (layers adj mate a).1 then Sum.inr p.2 else Sum.inl p.1

/-- For every finite bipartite graph given by left adjacency lists, the endpoints selected
by `hopcroftKarpCover` cover every edge and number exactly as many as the edges of the
Hopcroft–Karp matching. Thus no vertex cover is smaller.

The endpoint selection is derived here from the alternating search in
`BipartiteMatching.card_le_of_no_free`. -/
theorem hopcroftKarpCover_spec (adj : Fin a → List (Fin b)) :
    IsVertexCover adj (hopcroftKarpCover adj) ∧
      (hopcroftKarpCover adj).card = (pairs (hopcroftKarp adj)).card ∧
      ∀ K, IsVertexCover adj K → (hopcroftKarpCover adj).card ≤ K.card := by
  let mate := hopcroftKarp adj
  have hv : Valid adj mate := (hopcroftKarpAux_spec (b + 1) _ ⟨by simp, by simp⟩ (by omega)).1
  have stop : hkStep adj mate = none := by
    by_contra hn
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hn
    obtain ⟨hv', hlt⟩ := hkStep_some hv hm
    have hle : (pairs m).card ≤ (pairs mate).card := card_le_hopcroftKarp (isMatching_pairs hv')
    rw [card_pairs, card_pairs] at hle
    omega
  have hcov : IsVertexCover adj (hopcroftKarpCover adj) := by
    intro i j hij
    by_cases hi : i ∈ (layers adj mate a).1
    · right
      obtain ⟨k, hk, hkZ⟩ : ∃ k, mate j = some k ∧ k ∈ (layers adj mate a).1 := by
        by_cases h : mate j = some i
        · exact ⟨i, h, hi⟩
        have hr := mem_layers_succ_snd.mpr ⟨i, hi, hij, h⟩
        obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp (fun he => hkStep_none hv stop j he hr)
        refine ⟨k, hk, ?_⟩
        rw [← layers_fst_stable]
        exact mem_layers_succ_fst.mpr (.inr ⟨j, hr, hk⟩)
      exact mem_image.mpr ⟨(k, j), mem_filter.mpr ⟨mem_univ _, hk⟩, ite_eq_left hkZ⟩
    · left
      have hn : ¬ Free mate i := fun hf =>
        hi (layers_fst_mono (Nat.zero_le a) (mem_layers_zero_fst.mpr hf))
      obtain ⟨k, hk⟩ := not_forall.mp hn
      exact mem_image.mpr ⟨(i, k), mem_filter.mpr ⟨mem_univ _, not_not.mp hk⟩, ite_eq_right hi⟩
  have heq := le_antisymm (show (hopcroftKarpCover adj).card ≤ (pairs mate).card from
    card_image_le) (isMatching_hopcroftKarp.card_le_vertexCover hcov)
  exact ⟨hcov, heq, fun K hK => heq.le.trans (isMatching_hopcroftKarp.card_le_vertexCover hK)⟩

end Cslib.Algorithms.Lean.BipartiteMatching

namespace Cslib.Algorithms.Lean.ChainCover

open BipartiteMatching MathlibExt.Combinatorics.Order.DilworthWanted

variable {n : ℕ} {α : Type*}

/-- For a finite poset enumerated without repetition by `x`, the left copy of index `i` has the
right copies of exactly the indices `j` with `x i < x j` as neighbors, in index order. -/
noncomputable def strictAdj [order : PartialOrder α] (x : Fin n ≃ α) (i : Fin n) : List (Fin n) :=
  open Classical in (List.finRange n).filter fun j => decide (x i < x j)

/-- Given an enumeration `x` of a finite set and any pairs `M` of indices, start at each
index not occurring on the right. Collect the elements reachable from that index by zero
or more forward steps along pairs in `M`, one set per start. -/
noncomputable def mergedChains (x : Fin n ≃ α) (M : Finset (Fin n × Fin n)) : Finset (Finset α) :=
  open Classical in
  (M.image Prod.snd)ᶜ.image fun i =>
    (univ.filter (ReflTransGen (fun u v => (u, v) ∈ M) i)).image x

/-- For an enumeration `x` of a finite set and a set `K` of tagged indices, retain each
element for which neither the left nor the right index belongs to `K`. -/
noncomputable def uncovered (x : Fin n ≃ α) (K : Finset (Fin n ⊕ Fin n)) : Finset α :=
  open Classical in (K.image (Sum.elim id id))ᶜ.image x

variable [order : PartialOrder α] {x : Fin n ≃ α} {M : Finset (Fin n × Fin n)}
  {K : Finset (Fin n ⊕ Fin n)}

@[simp] theorem mem_strictAdj {i j : Fin n} : j ∈ strictAdj x i ↔ x i < x j := by
  simp [strictAdj]

/-- For a finite poset enumerated by `x` and any matching `M` from smaller left to larger
right elements, following the matched pairs from all unmatched right indices gives a chain
cover with `n - M.card` chains. Each matched pair lies in a common chain. -/
theorem mergedChains_spec (hM : IsMatching (strictAdj x) M) :
    IsChainCoverFin (mergedChains x M) ∧ (mergedChains x M).card = n - M.card ∧
      ∀ p ∈ M, ∃ s ∈ mergedChains x M, x p.1 ∈ s ∧ x p.2 ∈ s := by
  classical
  let step := fun i j => (i, j) ∈ M
  have inc : ∀ i j, step i j → x i < x j := fun i j h => mem_strictAdj.mp (hM.edge (i, j) h)
  have mono : ∀ {i j}, ReflTransGen step i j → x i ≤ x j := by
    intro i j h
    induction h with
    | refl => exact le_rfl
    | tail _ h ih => exact ih.trans (inc _ _ h).le
  have unique : Relator.RightUnique step := fun i j k hij hik =>
    congrArg Prod.snd (hM.left (i, j) hij (i, k) hik rfl)
  have start (j : Fin n) : ∃ i ∈ (M.image Prod.snd)ᶜ, ReflTransGen step i j := by
    have := Finite.of_equiv _ x
    induction j using (InvImage.wf x (wellFounded_lt (α := α))).induction with
    | h j ih =>
      by_cases hj : j ∈ M.image Prod.snd
      · obtain ⟨⟨k, l⟩, hk, rfl⟩ := mem_image.mp hj
        obtain ⟨i, hi, hik⟩ := ih k (inc k l hk)
        exact ⟨i, hi, hik.tail hk⟩
      · exact ⟨j, mem_compl.mpr hj, .refl⟩
  let block (i : Fin n) := (univ.filter (ReflTransGen step i)).image x
  have mem_block {i j : Fin n} : x j ∈ block i ↔ ReflTransGen step i j := by
    simp [block, x.injective.eq_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    intro u hu v hv _
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hu
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
    exact (ReflTransGen.total_of_right_unique unique (mem_filter.mp hj).2
      (mem_filter.mp hk).2).imp mono mono
  · intro u
    obtain ⟨j, rfl⟩ := x.surjective u
    obtain ⟨i, hi, hij⟩ := start j
    exact ⟨_, mem_image_of_mem block hi, mem_block.mpr hij⟩
  · have inj : Set.InjOn block ↑((M.image Prod.snd)ᶜ) := by
      intro i hi j _ he
      have h : x i ∈ block j := he ▸ mem_block.mpr (.refl : ReflTransGen step i i)
      rcases (mem_block.mp h).cases_tail with h | ⟨k, _, hk⟩
      · exact h
      · exact (mem_compl.mp hi (mem_image.mpr ⟨(k, i), hk, rfl⟩)).elim
    refine (card_image_iff.mpr inj).trans ?_
    rw [card_compl, Fintype.card_fin, card_image_iff.mpr (fun p hp q hq => hM.right p hp q hq)]
  · intro p hp
    obtain ⟨i, hi, hip⟩ := start p.1
    exact ⟨_, mem_image_of_mem block hi, mem_block.mpr hip, mem_block.mpr (hip.tail hp)⟩

/-- For a finite poset enumerated by `x`, if `K` covers every edge from a smaller left to
a larger right element, the elements missed on both sides form an antichain of size at
least `n - K.card`, with subtraction truncated at zero. -/
theorem uncovered_spec (hK : IsVertexCover (strictAdj x) K) :
    IsAntichain (· ≤ ·) (uncovered x K : Set α) ∧ n - K.card ≤ (uncovered x K).card := by
  classical
  constructor
  · apply isAntichain_iff_forall_not_lt.mpr
    intro u hu v hv hlt
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    rcases hK i j (mem_strictAdj.mpr hlt) with h | h
    · exact mem_compl.mp hi (mem_image.mpr ⟨.inl i, h, rfl⟩)
    · exact mem_compl.mp hj (mem_image.mpr ⟨.inr j, h, rfl⟩)
  · unfold uncovered
    rw [card_image_of_injective _ x.injective, card_compl, Fintype.card_fin]
    exact Nat.sub_le_sub_left card_image_le _

private theorem antichain_le_cover {A : Finset α} {C : Finset (Finset α)}
    (ha : IsAntichain (· ≤ ·) (A : Set α)) (hc : IsChainCoverFin C) : A.card ≤ C.card := by
  choose f hf hm using hc.2
  refine card_le_card_of_injOn f (fun i _ => hf i) (fun i hi j hj he => ?_)
  exact inter_subsingleton_of_isChain_of_isAntichain (hc.1 _ (hf i)) ha
    ⟨hm i, hi⟩ ⟨he.symm ▸ hm j, hj⟩

/-- **Minimum chain cover and maximum antichain by bipartite matching.** Enumerate a finite
poset by `x`. Join left `i` to right `j` precisely for `x i < x j`. Let `M` be a maximum
matching and `K` a minimum vertex cover. They have equal size. Merging matched pairs by
following them from each unmatched right index gives a minimum chain cover of size
`n - M.card`. The elements with neither copy in `K` form a maximum antichain of size
`n - K.card`. This includes the empty poset.

Source: ATLAS, *Minimum chain cover and maximum antichain by bipartite matching*, first
two sentences and proof sketch. The cardinality equalities are derived here.

Source: D. R. Fulkerson, *Note on Dilworth's Decomposition Theorem for Partially Ordered Sets*,
Proceedings of the American Mathematical Society 7(4), 1956 (not read; unverified).

Source: [R. P. Dilworth, *A Decomposition Theorem for Partially Ordered Sets*
(pp. 161–166)][dilworth1950] (not read; unverified). -/
theorem chainCoverViaMatching (hM : IsMatching (strictAdj x) M)
    (hmax : ∀ N, IsMatching (strictAdj x) N → N.card ≤ M.card)
    (hK : IsVertexCover (strictAdj x) K)
    (hmin : ∀ L, IsVertexCover (strictAdj x) L → K.card ≤ L.card) :
    K.card = M.card ∧ IsChainCoverFin (mergedChains x M) ∧
      (mergedChains x M).card = n - M.card ∧
      (∀ p ∈ M, ∃ s ∈ mergedChains x M, x p.1 ∈ s ∧ x p.2 ∈ s) ∧
      (∀ C, IsChainCoverFin (α := α) C → (mergedChains x M).card ≤ C.card) ∧
      IsAntichain (· ≤ ·) (uncovered x K : Set α) ∧ (uncovered x K).card = n - K.card ∧
      ∀ A : Finset α, IsAntichain (· ≤ ·) (A : Set α) → A.card ≤ (uncovered x K).card := by
  obtain ⟨hcov, heq, _⟩ := hopcroftKarpCover_spec (strictAdj x)
  have hKM := le_antisymm ((hmin _ hcov).trans (heq.le.trans (hmax _ isMatching_hopcroftKarp)))
    (hM.card_le_vertexCover hK)
  obtain ⟨hc, hc', hmerge⟩ := mergedChains_spec hM
  obtain ⟨ha, ha'⟩ := uncovered_spec hK
  have he : (mergedChains x M).card = (uncovered x K).card := by
    apply le_antisymm _ (antichain_le_cover ha hc)
    rwa [hc', ← hKM]
  exact ⟨hKM, hc, hc', hmerge, fun C hC => he.le.trans (antichain_le_cover ha hC),
    ha, by rw [← he, hc', hKM], fun A hA => (antichain_le_cover hA hc).trans he.le⟩

end Cslib.Algorithms.Lean.ChainCover
