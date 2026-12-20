/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Blossom.Basic
import CSLibExt.Algorithms.Lean.Graph.Blossom.Facts
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Subperm
import MathlibExt.Combinatorics.Matching.BergeLemma

/-!
# Edge-list matchings and simple graphs

Transfers Berge's lemma (`MetaMathlibExt.berge_iff_not_exists_isAugmentingWalk`) from matchings of
a simple graph to matchings of an edge list (`IsMatching`): a matching that is not maximum has an
augmenting path (`exists_isAugPath_of_not_isMaximum`). Also bounds the size of a matching
(`two_mul_length_le`), compares edge-list matchings with the sublist formulation of the matching
decision problem (`exists_sublist_iff`), and shows that renumbering the vertices by their
positions in `vertexList E` gives a well-formed edge list with the same matching sizes
(`relabel_wellFormed`, `exists_isMatching_relabel_iff`).

The proof of Berge's lemma views an edge list with endpoints below $n$ as a simple graph on
`Fin (n + 1)` and a matching as a finite set of `Sym2` edges, and reads an augmenting walk of the
graph back as a vertex list. Berge's theorem in this form is stated by Edmonds (§3.7, p. 453).

## References

* [J. Edmonds, *Paths, trees, and flowers* (§3.7, p. 453)][edmonds1965paths]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Blossom

/-! ### Matchings -/

-- Endpoints of a matching are endpoints of the edge list.
private theorem covered_of_isMatching {E M : List (ℕ × ℕ)} (hM : IsMatching E M) {x : ℕ}
    (hx : Covered M x) : Covered E x := by
  obtain ⟨e, he, hex⟩ := hx
  rcases (hM.adj e he).2 with h | h
  · exact ⟨_, h, hex⟩
  · exact ⟨_, h, hex.symm⟩

-- Endpoints of a matching are below any bound on the endpoints of the edge list.
private theorem lt_of_covered {n : ℕ} {E M : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (hM : IsMatching E M) {x : ℕ} (hx : Covered M x) : x < n := by
  obtain ⟨e, he, rfl | rfl⟩ := covered_of_isMatching hM hx
  · exact (hE e he).1
  · exact (hE e he).2

-- Mapping the endpoints of a matching by a function injective on them gives a matching.
private theorem isMatching_map {E E' M : List (ℕ × ℕ)} (f : ℕ → ℕ) (hM : IsMatching E M)
    (hinj : ∀ x y, Covered M x → Covered M y → f x = f y → x = y)
    (hadj : ∀ e ∈ M, Adj E' (f e.1) (f e.2)) :
    IsMatching E' (M.map fun e => (f e.1, f e.2)) where
  adj := by
    simp only [List.mem_map]
    rintro _ ⟨e, he, rfl⟩
    exact hadj e he
  pairwise := by
    rw [List.pairwise_map]
    refine hM.pairwise.imp_of_mem fun {a b} ha hb h => ?_
    have h1 : Covered M a.1 := ⟨a, ha, Or.inl rfl⟩
    have h2 : Covered M a.2 := ⟨a, ha, Or.inr rfl⟩
    have h3 : Covered M b.1 := ⟨b, hb, Or.inl rfl⟩
    have h4 : Covered M b.2 := ⟨b, hb, Or.inr rfl⟩
    exact ⟨fun h' => h.1 (hinj _ _ h1 h3 h'), fun h' => h.2.1 (hinj _ _ h1 h4 h'),
      fun h' => h.2.2.1 (hinj _ _ h2 h3 h'), fun h' => h.2.2.2 (hinj _ _ h2 h4 h')⟩

/-! ### Renumbering vertices -/

-- Membership in `addV`.
private theorem mem_addV {l : List ℕ} {x y : ℕ} : y ∈ addV l x ↔ y ∈ l ∨ y = x := by
  unfold addV memV
  split_ifs with h
  · simp only [List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨Or.inl, fun h' => h'.elim id (· ▸ ha)⟩
  · simp

-- Membership in the fold defining `vertexList`.
private theorem mem_foldl_addV {E : List (ℕ × ℕ)} {acc : List ℕ} {x : ℕ} :
    x ∈ E.foldl (fun acc e => addV (addV acc e.1) e.2) acc ↔ x ∈ acc ∨ Covered E x := by
  induction E generalizing acc with
  | nil => simp [Covered]
  | cons e E ih =>
    simp only [List.foldl_cons, ih, mem_addV, Covered, List.mem_cons, or_and_right, exists_or,
      exists_eq_left]
    grind

-- The vertices of `E` are the endpoints of its edges.
private theorem mem_vertexList {E : List (ℕ × ℕ)} {x : ℕ} :
    x ∈ vertexList E ↔ Covered E x := by
  simp [vertexList, mem_foldl_addV]

-- `idxOf l` is injective on the members of `l`.
private theorem idxOf_inj {l : List ℕ} {x y : ℕ} (hx : x ∈ l) (hy : y ∈ l)
    (h : idxOf l x = idxOf l y) : x = y := by
  rw [← (idxOf_lt_of_mem hx).2, ← (idxOf_lt_of_mem hy).2, h]

/-! ### Edge lists as simple graphs -/

-- The vertex `x mod (n + 1)` of `Fin (n + 1)`.
private def finVert (n x : ℕ) : Fin (n + 1) := ⟨x % (n + 1), Nat.mod_lt _ n.succ_pos⟩

private theorem val_finVert {n x : ℕ} (hx : x < n + 1) : (finVert n x : ℕ) = x :=
  Nat.mod_eq_of_lt hx

private theorem finVert_val {n : ℕ} (x : Fin (n + 1)) : finVert n x = x :=
  Fin.ext (val_finVert x.isLt)

private theorem finVert_inj {n x y : ℕ} (hx : x < n + 1) (hy : y < n + 1)
    (h : finVert n x = finVert n y) : x = y := by
  rw [← val_finVert hx, ← val_finVert hy, h]

-- The simple graph on `Fin (n + 1)` whose edges are those of `E`.
private def listGraph (n : ℕ) (E : List (ℕ × ℕ)) : SimpleGraph (Fin (n + 1)) :=
  SimpleGraph.fromRel fun a b => ((a : ℕ), (b : ℕ)) ∈ E

private theorem listGraph_adj {n : ℕ} {E : List (ℕ × ℕ)} {a b : Fin (n + 1)} :
    (listGraph n E).Adj a b ↔ Adj E a b := by
  simp only [listGraph, SimpleGraph.fromRel_adj, Adj, ne_eq, Fin.val_inj]

-- The entries of `L` as a set of edges on `Fin (n + 1)`.
private def matchingFinset (n : ℕ) (L : List (ℕ × ℕ)) : Finset (Sym2 (Fin (n + 1))) :=
  (L.map fun e => s(finVert n e.1, finVert n e.2)).toFinset

private theorem mk_mem_matchingFinset {n : ℕ} {L : List (ℕ × ℕ)}
    (hL : ∀ e ∈ L, e.1 < n + 1 ∧ e.2 < n + 1) {x y : Fin (n + 1)} :
    s(x, y) ∈ matchingFinset n L ↔ InM L x y := by
  simp only [matchingFinset, List.mem_toFinset, List.mem_map, Sym2.eq_iff]
  constructor
  · rintro ⟨a, ha, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · left
      rw [← h1, ← h2, val_finVert (hL a ha).1, val_finVert (hL a ha).2]
      exact ha
    · right
      rw [← h1, ← h2, val_finVert (hL a ha).1, val_finVert (hL a ha).2]
      exact ha
  · rintro (h | h)
    · exact ⟨_, h, Or.inl ⟨finVert_val x, finVert_val y⟩⟩
    · exact ⟨_, h, Or.inr ⟨finVert_val y, finVert_val x⟩⟩

private theorem exists_mem_matchingFinset {n : ℕ} {L : List (ℕ × ℕ)} {x : Fin (n + 1)}
    (hx : Covered L x) : ∃ z ∈ matchingFinset n L, x ∈ z := by
  obtain ⟨e, he, hex⟩ := hx
  refine ⟨s(finVert n e.1, finVert n e.2), List.mem_toFinset.2 (List.mem_map_of_mem he), ?_⟩
  rcases hex with h | h
  · rw [h, finVert_val]
    exact Sym2.mem_mk_left _ _
  · rw [h, finVert_val]
    exact Sym2.mem_mk_right _ _

-- A matching of `E` is a matching of `listGraph n E` with as many edges.
private theorem matchingFinset_spec {n : ℕ} {E L : List (ℕ × ℕ)}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (hL : IsMatching E L) :
    (∀ z ∈ matchingFinset n L, z ∈ (listGraph n E).edgeSet) ∧
      (∀ z₁ ∈ matchingFinset n L, ∀ z₂ ∈ matchingFinset n L, z₁ ≠ z₂ →
        ∀ w : Fin (n + 1), w ∈ z₁ → w ∉ z₂) ∧
      (matchingFinset n L).card = L.length := by
  have hlt : ∀ e ∈ L, e.1 < n + 1 ∧ e.2 < n + 1 := fun e he =>
    ⟨Nat.lt_succ_of_lt (lt_of_covered hE hL ⟨e, he, Or.inl rfl⟩),
      Nat.lt_succ_of_lt (lt_of_covered hE hL ⟨e, he, Or.inr rfl⟩)⟩
  refine ⟨fun z hz => ?_, fun z₁ hz₁ z₂ hz₂ hne w hw₁ hw₂ => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hz)
    rw [SimpleGraph.mem_edgeSet, listGraph_adj, val_finVert (hlt a ha).1,
      val_finVert (hlt a ha).2]
    exact hL.adj a ha
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hz₁)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hz₂)
    have hd := hL.disj ha hb fun hab => hne (hab ▸ rfl)
    obtain ⟨ha1, ha2⟩ := hlt a ha
    obtain ⟨hb1, hb2⟩ := hlt b hb
    rw [Sym2.mem_iff] at hw₁ hw₂
    rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h
    · exact hd.1 (finVert_inj ha1 hb1 h)
    · exact hd.2.1 (finVert_inj ha1 hb2 h)
    · exact hd.2.2.1 (finVert_inj ha2 hb1 h)
    · exact hd.2.2.2 (finVert_inj ha2 hb2 h)
  · rw [matchingFinset, List.toFinset_card_of_nodup, List.length_map]
    refine hL.nodup.map_on fun a ha b hb h => ?_
    obtain ⟨ha1, ha2⟩ := hlt a ha
    obtain ⟨hb1, hb2⟩ := hlt b hb
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact Prod.ext (finVert_inj ha1 hb1 h1) (finVert_inj ha2 hb2 h2)
    · by_contra hab
      exact (hL.disj ha hb hab).2.1 (finVert_inj ha1 hb2 h1)

-- In a chain whose consecutive entries differ in `p` and whose first entry fails `p`, the
-- entries satisfying `p` are those at odd positions.
private theorem iff_odd_of_isChain {α : Type*} {l : List α} {p : α → Prop}
    (hchain : l.IsChain fun a b => p a ≠ p b) (h0 : ∀ h : 0 < l.length, ¬ p l[0]) :
    ∀ i (h : i < l.length), (p l[i] ↔ i % 2 = 1) := by
  intro i
  induction i with
  | zero => exact fun h => iff_of_false (h0 h) (by omega)
  | succ i ih =>
    intro h
    have := hchain.getElem i h
    rw [ne_eq, eq_iff_iff, not_iff] at this
    rw [← this, ih (by omega)]
    omega

-- An augmenting walk of `listGraph n E` gives an augmenting path of `E`.
private theorem isAugPath_of_isAugmentingWalk {n : ℕ} {E M : List (ℕ × ℕ)}
    (hM : ∀ e ∈ M, e.1 < n + 1 ∧ e.2 < n + 1) {u v : Fin (n + 1)}
    {p : (listGraph n E).Walk u v}
    (hp : MetaMathlibExt.IsAugmentingWalk (matchingFinset n M) p) :
    IsAugPath E M (p.support.map Fin.val) := by
  obtain ⟨-, hnd, hu, hv, hchain, hpos⟩ := hp
  have hlen : (p.support.map Fin.val).length = p.length + 1 := by simp
  have hget : ∀ i ≤ p.length, (p.support.map Fin.val).getD i 0 = p.getVert i := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega), List.getElem_map,
      SimpleGraph.Walk.support_getElem_eq_getVert]
  have halt := iff_odd_of_isChain hchain fun h => by
    rw [SimpleGraph.Walk.getElem_edges, SimpleGraph.Walk.getVert_zero]
    exact fun h' => hu _ h' (Sym2.mem_mk_left _ _)
  have hedge : ∀ i < p.length, (InM M (p.getVert i) (p.getVert (i + 1)) ↔ i % 2 = 1) := by
    intro i h
    rw [← mk_mem_matchingFinset hM, ← SimpleGraph.Walk.getElem_edges (by simpa using h)]
    exact halt i _
  have hodd : p.length % 2 = 1 := by
    have h1 := hedge (p.length - 1) (by omega)
    rw [Nat.sub_add_cancel hpos, SimpleGraph.Walk.getVert_length, ← mk_mem_matchingFinset hM]
      at h1
    have h2 := h1.not.1 fun h' => hv _ h' (Sym2.mem_mk_right _ _)
    omega
  refine ⟨hnd.map Fin.val_injective, by omega, by omega, fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
  · rw [hget i (by omega), hget (i + 1) (by omega)]
    exact listGraph_adj.1 (p.adj_getVert_succ (by omega))
  · rw [hget i (by omega), hget (i + 1) (by omega)]
    exact hedge i (by omega)
  · rw [hget 0 (by omega), SimpleGraph.Walk.getVert_zero]
    intro hc
    obtain ⟨z, hz, huz⟩ := exists_mem_matchingFinset hc
    exact hu z hz huz
  · rw [hlen, Nat.add_sub_cancel, hget _ (Nat.le_refl _), SimpleGraph.Walk.getVert_length]
    intro hc
    obtain ⟨z, hz, hvz⟩ := exists_mem_matchingFinset hc
    exact hv z hz hvz

-- Every edge list has a bound on its endpoints.
private theorem exists_bound (E : List (ℕ × ℕ)) : ∃ n, ∀ e ∈ E, e.1 < n ∧ e.2 < n := by
  induction E with
  | nil => exact ⟨0, by simp⟩
  | cons e E ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + e.1 + e.2 + 1, fun f hf => ?_⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · omega
    · have := hn f hf
      omega

-- Berge's lemma for an edge list with endpoints below `n`, through the graph `listGraph n E`.
private theorem exists_isAugPath_of_lt {n : ℕ} {E M : List (ℕ × ℕ)}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (hM : IsMatching E M) (h : ¬ IsMaximum E M) :
    ∃ P, IsAugPath E M P := by
  obtain ⟨N, hN, hlen⟩ : ∃ N, IsMatching E N ∧ M.length < N.length := by
    by_contra h'
    exact h ⟨hM, fun N hN => Nat.le_of_not_lt fun hlt => h' ⟨N, hN, hlt⟩⟩
  obtain ⟨hGM, hMM, hcardM⟩ := matchingFinset_spec hE hM
  obtain ⟨hGN, hNN, hcardN⟩ := matchingFinset_spec hE hN
  have hnot : ¬ ∀ M' : Finset (Sym2 (Fin (n + 1))), (∀ e ∈ M', e ∈ (listGraph n E).edgeSet) →
      (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → ∀ v : Fin (n + 1), v ∈ e₁ → v ∉ e₂) →
        M'.card ≤ (matchingFinset n M).card := fun hmax => by
    have := hmax _ hGN hNN
    omega
  obtain ⟨u, v, p, hp⟩ := not_not.1
    (mt (MetaMathlibExt.berge_iff_not_exists_isAugmentingWalk _ _ hGM hMM).2 hnot)
  refine ⟨_, isAugPath_of_isAugmentingWalk (fun e he => ?_) hp⟩
  exact ⟨Nat.lt_succ_of_lt (lt_of_covered hE hM ⟨e, he, Or.inl rfl⟩),
    Nat.lt_succ_of_lt (lt_of_covered hE hM ⟨e, he, Or.inr rfl⟩)⟩

/-- **Berge's lemma on edge lists, augmenting direction.** Let $E$ be a list of pairs $(u, v)$ of
natural numbers, each joining $u$ and $v$ in either orientation, and let $M$ be a matching of $E$:
a list of pairs $(u, v)$ with $u \ne v$ that join two vertices adjacent in $E$, such that entries at
different positions share no vertex. If some matching of $E$ has more entries than $M$, then $E$
has an $M$-augmenting path: a list $p_0, \dots, p_t$ of distinct vertices with $t$ odd, such that
$p_i$ and $p_{i+1}$ are adjacent in $E$ for every $i < t$, the pair $\{p_i, p_{i+1}\}$ is an entry
of $M$ (in either orientation) exactly when $i$ is odd, and neither $p_0$ nor $p_t$ is an endpoint
of an entry of $M$. -/
theorem exists_isAugPath_of_not_isMaximum {E M : List (ℕ × ℕ)} (hM : IsMatching E M)
    (h : ¬ IsMaximum E M) : ∃ P, IsAugPath E M P :=
  (exists_bound E).elim fun _ hE => exists_isAugPath_of_lt hE hM h

/-- **Size of a matching.** Let every pair $(u, v)$ of the edge list $E$ have $u < n$ and $v < n$.
Then every matching $M$ of $E$ (a list of edges of $E$, no two entries of which share a vertex)
has at most $n / 2$ entries: $2 |M| \le n$. -/
theorem two_mul_length_le {n : ℕ} {E M : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (hM : IsMatching E M) : 2 * M.length ≤ n := by
  have hnd : (M.map Prod.fst ++ M.map Prod.snd).Nodup := by
    refine List.nodup_append.2 ⟨List.pairwise_map.2 (hM.pairwise.imp fun h => h.1),
      List.pairwise_map.2 (hM.pairwise.imp fun h => h.2.2.2), ?_⟩
    simp only [List.mem_map]
    rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩
    by_cases hef : e = f
    · exact hef ▸ (hM.adj e he).1
    · exact (hM.disj he hf hef).2.1
  have hsub : (M.map Prod.fst ++ M.map Prod.snd).toFinset ⊆ Finset.range n := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_append, List.mem_map] at hx
    refine Finset.mem_range.2 (lt_of_covered hE hM ?_)
    rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · exact ⟨e, he, Or.inl rfl⟩
    · exact ⟨e, he, Or.inr rfl⟩
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at this
  simp only [List.length_append, List.length_map] at this
  omega

/-- **Sublist matchings.** Let $E$ be a list of pairs $(u, v)$ of natural numbers with $u < n$,
$v < n$ and $u \ne v$, and let $K$ be a natural number. Some sublist of $E$ with no repeated entry
and at least $K$ entries, any two different entries of which share no endpoint, exists if and only
if $E$ has a matching with at least $K$ entries: a list of at least $K$ pairs, each joining two
vertices adjacent in $E$ (in either orientation), such that entries at different positions share
no vertex. -/
theorem exists_sublist_iff {n K : ℕ} {E : List (ℕ × ℕ)}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (∃ matching : List (ℕ × ℕ), matching.Sublist E ∧ matching.Nodup ∧ matching.length ≥ K ∧
        ∀ e₁ ∈ matching, ∀ e₂ ∈ matching, e₁ ≠ e₂ →
          e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ↔
      ∃ M, IsMatching E M ∧ K ≤ M.length := by
  constructor
  · rintro ⟨m, hsub, hnd, hK, hdisj⟩
    exact ⟨m, ⟨fun e he => ⟨(hE e (hsub.subset he)).2.2, Or.inl (hsub.subset he)⟩,
      List.Nodup.pairwise_of_forall_ne hnd hdisj⟩, hK⟩
  · rintro ⟨M, hM, hK⟩
    -- Orient every entry of `M` as in `E`.
    let g : ℕ × ℕ → ℕ × ℕ := fun e => if e ∈ E then e else e.swap
    have hgE : ∀ e ∈ M, g e ∈ E := by
      intro e he
      by_cases h : e ∈ E
      · simp [g, h]
      · simp only [g, h, ↓reduceIte]
        exact (hM.adj e he).2.resolve_left h
    have hpw : (M.map g).Pairwise Disj := by
      refine List.pairwise_map.2 (hM.pairwise.imp fun {e f} h => ?_)
      obtain ⟨h1, h2, h3, h4⟩ := h
      simp only [g]
      split_ifs <;> simp only [Disj, Prod.fst_swap, Prod.snd_swap] <;> omega
    have hnd : (M.map g).Nodup := hpw.imp fun {a _} h => by
      rintro rfl
      exact not_disj_self a h
    obtain ⟨l, hperm, hsub⟩ := List.subperm_of_subset hnd fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact hgE e he
    refine ⟨l, hsub, hperm.nodup_iff.2 hnd, by rw [hperm.length_eq, List.length_map]; exact hK,
      fun e₁ h₁ e₂ h₂ hne => hpw.forall (hperm.subset h₁) (hperm.subset h₂) hne⟩

/-- **Renumbered edge lists are well formed.** Let $V$ list the endpoints of the pairs of the edge
list $E$ without repetition, in order of first occurrence, and renumber every endpoint $x$ as its
position in $V$ (the least $i$ with $V_i = x$). If no pair of $E$ has equal endpoints, then every
renumbered pair $(i, j)$ has $i < |V|$, $j < |V|$ and $i \ne j$. -/
theorem relabel_wellFormed {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    ∀ e ∈ relabel (vertexList E) E,
      e.1 < (vertexList E).length ∧ e.2 < (vertexList E).length ∧ e.1 ≠ e.2 := by
  intro e he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
  have h1 := mem_vertexList.2 ⟨a, ha, Or.inl rfl⟩
  have h2 := mem_vertexList.2 ⟨a, ha, Or.inr rfl⟩
  exact ⟨(idxOf_lt_of_mem h1).1, (idxOf_lt_of_mem h2).1, fun h => hE a ha (idxOf_inj h1 h2 h)⟩

/-- **Renumbering preserves matching sizes.** Let $V$ list the endpoints of the pairs of the edge
list $E$ without repetition, in order of first occurrence, and let $E'$ be $E$ with every endpoint
$x$ renumbered as its position in $V$. For every natural number $K$, $E$ has a matching with at
least $K$ entries (a list of at least $K$ edges of $E$, entries at different positions sharing no
vertex) if and only if $E'$ has one. -/
theorem exists_isMatching_relabel_iff {K : ℕ} {E : List (ℕ × ℕ)} :
    (∃ M, IsMatching E M ∧ K ≤ M.length) ↔
      ∃ M, IsMatching (relabel (vertexList E) E) M ∧ K ≤ M.length := by
  set V := vertexList E
  have hmem : ∀ {x}, Covered E x → x ∈ V := mem_vertexList.2
  have hinv : ∀ {x}, Covered E x → V.getD (idxOf V x) 0 = x :=
    fun hx => (idxOf_lt_of_mem (hmem hx)).2
  constructor
  · rintro ⟨M, hM, hK⟩
    have hcov : ∀ {x}, Covered M x → x ∈ V := fun hx => hmem (covered_of_isMatching hM hx)
    refine ⟨_, isMatching_map (idxOf V) hM (fun x y hx hy => idxOf_inj (hcov hx) (hcov hy))
      fun e he => ?_, by rw [List.length_map]; exact hK⟩
    obtain ⟨hne, h⟩ := hM.adj e he
    exact ⟨fun h' => hne (idxOf_inj (hcov ⟨e, he, Or.inl rfl⟩) (hcov ⟨e, he, Or.inr rfl⟩) h'),
      h.imp (List.mem_map_of_mem ·) (List.mem_map_of_mem ·)⟩
  · rintro ⟨M, hM, hK⟩
    -- Every vertex of `M` is the new label of a vertex of `E`.
    have hcov : ∀ {x}, Covered M x → ∃ y, Covered E y ∧ idxOf V y = x := by
      intro x hx
      obtain ⟨e, he, hex⟩ := covered_of_isMatching hM hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
      rcases hex with rfl | rfl
      · exact ⟨a.1, ⟨a, ha, Or.inl rfl⟩, rfl⟩
      · exact ⟨a.2, ⟨a, ha, Or.inr rfl⟩, rfl⟩
    refine ⟨_, isMatching_map (fun i => V.getD i 0) hM (fun x y hx hy h => ?_) fun e he => ?_,
      by rw [List.length_map]; exact hK⟩
    · obtain ⟨x', hx', rfl⟩ := hcov hx
      obtain ⟨y', hy', rfl⟩ := hcov hy
      simp only [hinv hx', hinv hy'] at h
      rw [h]
    · -- An edge of the relabelled list comes from an edge of `E`.
      have key : ∀ {x y}, x ≠ y → (x, y) ∈ relabel V E → Adj E (V.getD x 0) (V.getD y 0) := by
        intro x y hne h
        obtain ⟨a, ha, hae⟩ := List.mem_map.1 h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hae
        rw [hinv ⟨a, ha, Or.inl rfl⟩, hinv ⟨a, ha, Or.inr rfl⟩]
        exact ⟨fun h' => hne (by rw [h']), Or.inl ha⟩
      obtain ⟨hne, h | h⟩ := hM.adj e he
      · exact key hne h
      · have := key hne.symm h
        exact ⟨this.1.symm, this.2.symm⟩

end Cslib.Algorithms.Lean.Blossom
