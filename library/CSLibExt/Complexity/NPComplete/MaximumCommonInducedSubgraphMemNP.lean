/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumCommonInducedSubgraphDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# MAXIMUM COMMON INDUCED SUBGRAPH belongs to NP

The vertex counts `n₁`, `n₂` and the bound `K` of an instance `(n₁, E₁, n₂, E₂, K)` are written in
binary, so a common induced subgraph may have exponentially many vertices in the length of the
encoding, while at most `2 |E₁|` vertices of the first graph and `2 |E₂|` of the second are
endpoints of edges. A certificate therefore lists only part of a common induced subgraph. It has a
side `(L_k, X_k, d_k)` for each graph `k`: lists `L₁ = [a₁, …, a_m]` and `L₂ = [b₁, …, b_m]` of
matched pairs `(aⱼ, bⱼ)`, a list `X_k` of vertices and a number `d_k`. The check `check i c` asks
that `L₁` and `L₂` have the same length, that for each graph `k`

* the GRAPH COLORING check `GraphColoring.Verification.ok` accepts the instance `(n_k, E_k, n_k)`
  with the endpoints of each edge as their own colors, which says that `E_k` is well formed;
* the entries of `L_k` are below `n_k`, and both endpoints of every edge of `E_k` are entries of
  `L_k` or of `X_k`;
* `K + d_k = n_k`, and `X_k` has at most `d_k` entries,

and that, for any two matched pairs `(a, b)` and `(a', b')`, `a = a'` exactly when `b = b'`, and
`a, a'` are joined in `E₁` exactly when `b, b'` are joined in `E₂`. Then each graph has at least
`K - m'` vertices that are entries of neither of its lists, where `m'` is the number of distinct
entries of `L₁`, which is also the number of distinct entries of `L₂`. They are endpoints of no
edge, and matching `K - m'` of them in the first graph with `K - m'` of them in the second, in any
order, completes the matched pairs to a common induced subgraph on at least `K` vertices.
Conversely, a common induced subgraph on at least `K` vertices of a well-formed instance gives a
passing certificate: its matched pairs whose first or second vertex is an endpoint of an edge, the
endpoints of the edges of `E_k` that are not entries of `L_k`, and `d_k = n_k - K`.

* `check_sound`, `check_complete`, `length_certificate_le`: a passing certificate gives a
  well-formed feasible instance, and a well-formed feasible instance has a passing certificate of
  at most `100 (|x| + 1)²` bits on an encoding `x`.
* `checkRaw`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` and the polynomial-time GRAPH COLORING
  check `GraphColoring.Verification.gcCheck`; the sums `K + d_k = n_k` are polynomial-time to check
  with the SUBSET-SUM verifier `Cslib.Complexity.Karp.SSVerify.ssCheck` (`polyNatAdd`), and so is
  `checkRaw` (`polyCheckRaw`); `checkRaw_eq` relates it to `check`.
* `maximumCommonInducedSubgraph_mem_NP`: MAXIMUM COMMON INDUCED SUBGRAPH belongs to NP.

The helpers `polyNatAdd` and `size_decodeNat_le` are copies of private lemmas of
`CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP` and
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumCommonInducedSubgraph

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: a side `(L, X, d)` for the first graph and one for the second graph, made of
the list `L` of the matched vertices of the graph, in the order of the matching, a list `X` for the
other endpoints of its edges, and a number `d` for its number of vertices beyond the bound. -/
private abbrev Certificate := (List ℕ × List ℕ × ℕ) × (List ℕ × List ℕ × ℕ)

/-- Some entry `(a, b)` of the edge list `E` has `{a, b} = {u, v}`: `(u, v)` or `(v, u)` is an entry
of `E`. -/
private def linked (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  E.any fun e => decide (s(e.1, e.2) = s(u, v))

/-- The vertex `v` is an entry of the list `s.1` of the side `s` or of its list `s.2.1`. -/
private def listed (s : List ℕ × List ℕ × ℕ) (v : ℕ) : Bool :=
  s.1.any (fun a => decide (a = v)) || s.2.1.any fun a => decide (a = v)

/-- The conditions on the side `s = (L, X, d)` of a graph with `n` vertices and edge list `E`, for
the bound `K`: the GRAPH COLORING check accepts `(n, E, n)` with the endpoints of each edge as their
own colors, the entries of `L` are below `n`, both endpoints of every edge are entries of `L` or of
`X`, `K + d = n`, and `X` has at most `d` entries. -/
private def sideOk (n K : ℕ) (E : List (ℕ × ℕ)) (s : List ℕ × List ℕ × ℕ) : Bool :=
  GraphColoring.Verification.ok n n E E && s.1.all (fun a => decide (a < n)) &&
    E.all (fun e => listed s e.1 && listed s e.2) && decide (K + s.2.2 = n) &&
    decide (s.2.1.length ≤ s.2.2)

/-- The conditions on the matched pairs of `A.zip B`: `A` and `B` have the same length, and any
two pairs have equal first entries exactly when they have equal second entries, and first entries
joined in `E₁` exactly when their second entries are joined in `E₂`. -/
private def matchOk (E₁ E₂ : List (ℕ × ℕ)) (A B : List ℕ) : Bool :=
  decide (A.length = B.length) && (A.zip B).all fun p =>
    decide (A.length = B.length) && (A.zip B).all fun q =>
      (decide (p.1 = q.1) == decide (p.2 = q.2)) && (linked E₁ p.1 q.1 == linked E₂ p.2 q.2)

/-- The check of a certificate against a decoded instance. -/
private def check (i : MaximumCommonInducedSubgraphInstance) (c : Certificate) : Bool :=
  sideOk i.1 i.2.2.2.2 i.2.1 c.1 && sideOk i.2.2.1 i.2.2.2.2 i.2.2.2.1 c.2 &&
    matchOk i.2.1 i.2.2.2.1 c.1.1 c.2.1

/-! ### Well-formed edge lists -/

/-- The GRAPH COLORING check on `(n, E, n)`, with the endpoints of each edge of `E` as their own
colors, accepts exactly the well-formed edge lists. -/
private theorem ok_self_iff (n : ℕ) (E : List (ℕ × ℕ)) :
    GraphColoring.Verification.ok n n E E = true ↔ GraphColoring.WellFormed (n, E, n) := by
  refine ⟨fun h => (GraphColoring.Verification.sound h).1, fun hw => ?_⟩
  obtain ⟨hnd, hwf⟩ := hw
  have hr := GraphColoring.Verification.recs_map E id
  rw [List.map_id] at hr
  simp only [GraphColoring.Verification.ok, Bool.and_eq_true, beq_self_eq_true, true_and,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true, hr, List.mem_map]
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · rintro r ⟨e, he, rfl⟩
    obtain ⟨hu, hv, huv, -⟩ := hwf e he
    exact (GraphColoring.Verification.single_iff n n _).2 ⟨hu, hv, hu, hv, huv, huv⟩
  · rw [GraphColoring.Verification.allPairs_iff, List.pairwise_map]
    refine hnd.imp_of_mem fun {e e'} he he' hne => ?_
    rw [GraphColoring.Verification.pairOk_iff]
    refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => ?_, id, id, id, id⟩
    have hrev : (e'.2, e'.1) = e := Prod.ext h.1.symm h.2.symm
    exact (hwf e' he').2.2.2 (hrev ▸ he)

/-- Well-formedness is the GRAPH COLORING well-formedness of both edge lists. -/
private theorem wellFormed_iff (i : MaximumCommonInducedSubgraphInstance) :
    WellFormed i ↔ GraphColoring.WellFormed (i.1, i.2.1, i.1) ∧
      GraphColoring.WellFormed (i.2.2.1, i.2.2.2.1, i.2.2.1) :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

/-! ### Soundness -/

/-- Adjacency in the graph of an edge list: distinct vertices joined in the list. -/
private theorem adj_edgeGraph_iff {n : ℕ} {E : List (ℕ × ℕ)} {a b : Fin n} :
    (Cslib.Complexity.Karp.edgeGraph n E).Adj a b ↔ (a : ℕ) ≠ b ∧ linked E a b = true := by
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.val_inj, linked,
    List.any_eq_true, decide_eq_true_eq, Sym2.eq_iff]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, _, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hne, _, h, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨hne, ⟨e₁, e₂⟩, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hne, Or.inl he⟩
    · exact ⟨hne, Or.inr he⟩

/-- Let `M` be a list of pairs `(a, b)` with `a < n₁` and `b < n₂` in which any two pairs have
equal first entries exactly when they have equal second entries, and first entries joined in `E₁`
exactly when their second entries are joined in `E₂`. If `M` has at least `K` distinct first
entries, the instance is feasible. -/
private theorem feasible_of_pairs {i : MaximumCommonInducedSubgraphInstance} (M : List (ℕ × ℕ))
    (hr : ∀ p ∈ M, p.1 < i.1 ∧ p.2 < i.2.2.1)
    (hm : ∀ p ∈ M, ∀ q ∈ M, (p.1 = q.1 ↔ p.2 = q.2))
    (hl : ∀ p ∈ M, ∀ q ∈ M, linked i.2.1 p.1 q.1 = linked i.2.2.2.1 p.2 q.2)
    (hK : i.2.2.2.2 ≤ (M.map Prod.fst).toFinset.card) :
    MaximumCommonInducedSubgraphFeasible i := by
  classical
  obtain ⟨n₁, E₁, n₂, E₂, K⟩ := i
  dsimp only at hr hm hl hK ⊢
  -- The second entry of the pair of a first entry.
  let g : ℕ → ℕ := fun a => if h : ∃ p ∈ M, p.1 = a then (Classical.choose h).2 else 0
  have hg : ∀ p ∈ M, g p.1 = p.2 := by
    intro p hp
    have h : ∃ q ∈ M, q.1 = p.1 := ⟨p, hp, rfl⟩
    obtain ⟨hq, hq₁⟩ := Classical.choose_spec h
    simp only [g, h, ↓reduceDIte]
    exact (hm _ hq p hp).1 hq₁
  let A : Finset (Fin n₁) := Finset.univ.filter fun v => ∃ p ∈ M, p.1 = v
  let B : Finset (Fin n₂) := Finset.univ.filter fun v => ∃ p ∈ M, p.2 = v
  have hA : ∀ a : ↥A, ∃ p ∈ M, p.1 = (a : Fin n₁) := fun a => (Finset.mem_filter.1 a.2).2
  have hgA : ∀ a : ↥A, g (a : Fin n₁) < n₂ := fun a => by
    obtain ⟨p, hp, hpa⟩ := hA a
    rw [← hpa, hg p hp]
    exact (hr p hp).2
  have hgB : ∀ a : ↥A, (⟨g (a : Fin n₁), hgA a⟩ : Fin n₂) ∈ B := fun a => by
    obtain ⟨p, hp, hpa⟩ := hA a
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, p, hp, ?_⟩
    change p.2 = g (a : Fin n₁)
    rw [← hpa, hg p hp]
  let f : ↥A → ↥B := fun a => ⟨⟨g (a : Fin n₁), hgA a⟩, hgB a⟩
  -- For a pair `p` of `M`, the vertex `p.1` and its image `p.2`.
  have hf : ∀ (a : ↥A) (p : ℕ × ℕ), p ∈ M → p.1 = (a : Fin n₁) →
      (((f a : Fin n₂)) : ℕ) = p.2 := fun a p hp hpa => by
    change g (a : Fin n₁) = p.2
    rw [← hpa, hg p hp]
  have hinj : Function.Injective f := by
    intro a a' h
    obtain ⟨p, hp, hpa⟩ := hA a
    obtain ⟨p', hp', hpa'⟩ := hA a'
    have h₂ : p.2 = p'.2 := by
      rw [← hf a p hp hpa, ← hf a' p' hp' hpa', h]
    exact Subtype.ext (Fin.ext (hpa.symm.trans (((hm p hp p' hp').2 h₂).trans hpa')))
  have hsurj : Function.Surjective f := by
    rintro ⟨b, hb⟩
    obtain ⟨q, hq, hqb⟩ := (Finset.mem_filter.1 hb).2
    have hqA : (⟨q.1, (hr q hq).1⟩ : Fin n₁) ∈ A :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, q, hq, rfl⟩
    refine ⟨⟨_, hqA⟩, Subtype.ext (Fin.ext ?_)⟩
    rw [hf _ q hq rfl, hqb]
  have hcard : A.card = (M.map Prod.fst).toFinset.card := by
    refine Finset.card_nbij (fun v => (v : ℕ)) (fun v hv => ?_) (fun v _ w _ h => Fin.ext h)
      (fun a ha => ?_)
    · obtain ⟨p, hp, hpv⟩ := (Finset.mem_filter.1 hv).2
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
      exact ⟨p, hp, hpv⟩
    · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at ha
      obtain ⟨p, hp, rfl⟩ := ha
      exact ⟨⟨p.1, (hr p hp).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, p, hp, rfl⟩, rfl⟩
  refine ⟨A, B, hcard ▸ hK, ?_, f, ⟨hinj, hsurj⟩, fun a a' => ?_⟩
  · rw [← Fintype.card_coe A, ← Fintype.card_coe B]
    exact (Fintype.card_of_bijective ⟨hinj, hsurj⟩).symm
  · obtain ⟨p, hp, hpa⟩ := hA a
    obtain ⟨p', hp', hpa'⟩ := hA a'
    simp only [GraphFirst, GraphSecond, adj_edgeGraph_iff, hf a p hp hpa, hf a' p' hp' hpa',
      ← hpa, ← hpa', hl p hp p' hp', ne_eq, hm p hp p' hp']

/-- In the pairs of two lists without repetitions, equal first entries come exactly with equal
second entries. -/
private theorem zip_eq_iff_of_nodup : ∀ {l₁ l₂ : List ℕ}, l₁.Nodup → l₂.Nodup →
    ∀ p ∈ l₁.zip l₂, ∀ q ∈ l₁.zip l₂, (p.1 = q.1 ↔ p.2 = q.2)
  | [], _, _, _, p, hp, _, _ => by simp at hp
  | _ :: _, [], _, _, p, hp, _, _ => by simp at hp
  | a :: l₁, b :: l₂, h₁, h₂, p, hp, q, hq => by
    rw [List.nodup_cons] at h₁ h₂
    simp only [List.zip_cons_cons, List.mem_cons] at hp hq
    have key : ∀ r ∈ l₁.zip l₂, r.1 ≠ a ∧ r.2 ≠ b := fun r hr => by
      obtain ⟨r₁, r₂⟩ := r
      obtain ⟨hr₁, hr₂⟩ := List.of_mem_zip hr
      exact ⟨fun h => h₁.1 (h ▸ hr₁), fun h => h₂.1 (h ▸ hr₂)⟩
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · exact ⟨fun h => absurd h.symm (key q hq).1, fun h => absurd h.symm (key q hq).2⟩
    · exact ⟨fun h => absurd h (key p hp).1, fun h => absurd h (key p hp).2⟩
    · exact zip_eq_iff_of_nodup h₁.2 h₂.2 p hp q hq

/-- When the pairs of `A.zip B` have equal first entries exactly when they have equal second
entries, the lists `A` and `B` of equal length have as many distinct entries. -/
private theorem card_toFinset_eq {A B : List ℕ} (hlen : A.length = B.length)
    (hm : ∀ p ∈ A.zip B, ∀ q ∈ A.zip B, (p.1 = q.1 ↔ p.2 = q.2)) :
    A.toFinset.card = B.toFinset.card := by
  classical
  have h₁ : A.toFinset = (A.zip B).toFinset.image Prod.fst := by
    conv_lhs => rw [← List.map_fst_zip hlen.le]
    ext; simp
  have h₂ : B.toFinset = (A.zip B).toFinset.image Prod.snd := by
    conv_lhs => rw [← List.map_snd_zip hlen.ge]
    ext; simp
  rw [h₁, h₂, Finset.card_image_of_injOn, Finset.card_image_of_injOn]
  · intro p hp q hq h
    simp only [Finset.mem_coe, List.mem_toFinset] at hp hq
    exact Prod.ext ((hm p hp q hq).2 h) h
  · intro p hp q hq h
    simp only [Finset.mem_coe, List.mem_toFinset] at hp hq
    exact Prod.ext h ((hm p hp q hq).1 h)

/-- When `K + d = n` and `X` has at most `d` entries, some `K - m` vertices below `n` lie neither
in `L` nor in `X`, where `m` is the number of distinct entries of `L`. -/
private theorem exists_unlisted {n K d : ℕ} (L X : List ℕ) (hd : K + d = n)
    (hX : X.length ≤ d) :
    ∃ F : List ℕ, F.Nodup ∧ F.length = K - L.toFinset.card ∧
      ∀ v ∈ F, v < n ∧ v ∉ L ∧ v ∉ X := by
  classical
  have hS : K - L.toFinset.card ≤ (Finset.range n \ (L.toFinset ∪ X.toFinset)).card := by
    have h₁ := Finset.le_card_sdiff (L.toFinset ∪ X.toFinset) (Finset.range n)
    have h₂ := Finset.card_union_le L.toFinset X.toFinset
    have h₃ := X.toFinset_card_le
    rw [Finset.card_range] at h₁
    omega
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hS
  refine ⟨T.toList, T.nodup_toList, by rw [Finset.length_toList, hTc], fun v hv => ?_⟩
  have := hT (Finset.mem_toList.1 hv)
  simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_union, List.mem_toFinset,
    not_or] at this
  exact ⟨this.1, this.2.1, this.2.2⟩

/-- If both endpoints of every edge of `E` are entries of a list of the side `s`, a vertex that is
an entry of neither list of `s` is joined in `E` to no vertex. -/
private theorem linked_eq_false {E : List (ℕ × ℕ)} {s : List ℕ × List ℕ × ℕ}
    (hs : ∀ e ∈ E, listed s e.1 = true ∧ listed s e.2 = true) {v : ℕ} (h₁ : v ∉ s.1)
    (h₂ : v ∉ s.2.1) (u : ℕ) : linked E u v = false ∧ linked E v u = false := by
  have hv : ∀ e ∈ E, e.1 ≠ v ∧ e.2 ≠ v := by
    intro e he
    have h := hs e he
    simp only [listed, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
    constructor
    · rintro rfl
      rcases h.1 with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      exacts [h₁ ha, h₂ ha]
    · rintro rfl
      rcases h.2 with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      exacts [h₁ ha, h₂ ha]
  simp only [linked, List.any_eq_false, decide_eq_true_eq, Sym2.eq_iff, not_or, not_and]
  exact ⟨fun e he => ⟨fun _ h => (hv e he).2 h, fun h _ => (hv e he).1 h⟩,
    fun e he => ⟨fun h _ => (hv e he).1 h, fun _ h => (hv e he).2 h⟩⟩

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {i : MaximumCommonInducedSubgraphInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ MaximumCommonInducedSubgraphFeasible i := by
  classical
  obtain ⟨n₁, E₁, n₂, E₂, K⟩ := i
  obtain ⟨⟨A, X₁, d₁⟩, ⟨B, X₂, d₂⟩⟩ := c
  simp only [check, sideOk, matchOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq, decide_eq_decide] at h
  obtain ⟨⟨⟨⟨⟨⟨hok₁, hA⟩, hc₁⟩, hd₁⟩, hx₁⟩, ⟨⟨⟨⟨hok₂, hB⟩, hc₂⟩, hd₂⟩, hx₂⟩⟩, hlen, hpq⟩ := h
  refine ⟨(wellFormed_iff _).2 ⟨(ok_self_iff _ _).1 hok₁, (ok_self_iff _ _).1 hok₂⟩, ?_⟩
  have hm : ∀ p ∈ A.zip B, ∀ q ∈ A.zip B, (p.1 = q.1 ↔ p.2 = q.2) := fun p hp q hq =>
    ((hpq p hp).2 q hq).1
  have hl : ∀ p ∈ A.zip B, ∀ q ∈ A.zip B, linked E₁ p.1 q.1 = linked E₂ p.2 q.2 :=
    fun p hp q hq => ((hpq p hp).2 q hq).2
  obtain ⟨F₁, hF₁, hF₁l, hF₁m⟩ := exists_unlisted A X₁ hd₁ hx₁
  obtain ⟨F₂, hF₂, hF₂l, hF₂m⟩ := exists_unlisted B X₂ hd₂ hx₂
  have hcard := card_toFinset_eq hlen hm
  have hz₁ : ∀ p ∈ A.zip B, p.1 ∈ A ∧ p.2 ∈ B := fun p hp => List.of_mem_zip hp
  have hz₂ : ∀ p ∈ F₁.zip F₂, p.1 ∈ F₁ ∧ p.2 ∈ F₂ := fun p hp => List.of_mem_zip hp
  have hne : ∀ p ∈ A.zip B, ∀ q ∈ F₁.zip F₂, p.1 ≠ q.1 ∧ p.2 ≠ q.2 := fun p hp q hq =>
    ⟨fun h => (hF₁m _ (hz₂ q hq).1).2.1 (h ▸ (hz₁ p hp).1),
      fun h => (hF₂m _ (hz₂ q hq).2).2.1 (h ▸ (hz₁ p hp).2)⟩
  -- An unlisted vertex is joined to no vertex.
  have hu : ∀ p ∈ F₁.zip F₂, ∀ u v : ℕ, linked E₁ u p.1 = false ∧ linked E₁ p.1 u = false ∧
      linked E₂ v p.2 = false ∧ linked E₂ p.2 v = false := fun p hp u v =>
    have h₁ := hF₁m _ (hz₂ p hp).1
    have h₂ := hF₂m _ (hz₂ p hp).2
    ⟨(linked_eq_false (s := (A, X₁, d₁)) hc₁ h₁.2.1 h₁.2.2 u).1,
      (linked_eq_false (s := (A, X₁, d₁)) hc₁ h₁.2.1 h₁.2.2 u).2,
      (linked_eq_false (s := (B, X₂, d₂)) hc₂ h₂.2.1 h₂.2.2 v).1,
      (linked_eq_false (s := (B, X₂, d₂)) hc₂ h₂.2.1 h₂.2.2 v).2⟩
  refine feasible_of_pairs (A.zip B ++ F₁.zip F₂) (fun p hp => ?_) (fun p hp q hq => ?_)
    (fun p hp q hq => ?_) ?_
  · rcases List.mem_append.1 hp with hp | hp
    · exact ⟨hA _ (hz₁ p hp).1, hB _ (hz₁ p hp).2⟩
    · exact ⟨(hF₁m _ (hz₂ p hp).1).1, (hF₂m _ (hz₂ p hp).2).1⟩
  · rcases List.mem_append.1 hp with hp | hp <;> rcases List.mem_append.1 hq with hq | hq
    · exact hm p hp q hq
    · exact ⟨fun h => absurd h (hne p hp q hq).1, fun h => absurd h (hne p hp q hq).2⟩
    · exact ⟨fun h => absurd h.symm (hne q hq p hp).1, fun h => absurd h.symm (hne q hq p hp).2⟩
    · exact zip_eq_iff_of_nodup hF₁ hF₂ p hp q hq
  · rcases List.mem_append.1 hp with hp | hp <;> rcases List.mem_append.1 hq with hq | hq
    · exact hl p hp q hq
    · rw [(hu q hq p.1 p.2).1, (hu q hq p.1 p.2).2.2.1]
    · rw [(hu p hp q.1 q.2).2.1, (hu p hp q.1 q.2).2.2.2]
    · rw [(hu q hq p.1 p.2).1, (hu q hq p.1 p.2).2.2.1]
  · change K ≤ _
    have hl₂ : F₁.length ≤ F₂.length := by omega
    have hdisj : Disjoint A.toFinset F₁.toFinset := Finset.disjoint_left.2 fun v hvA hvF =>
      (hF₁m v (List.mem_toFinset.1 hvF)).2.1 (List.mem_toFinset.1 hvA)
    rw [List.map_append, List.map_fst_zip hlen.le, List.map_fst_zip hl₂, List.toFinset_append,
      Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hF₁, hF₁l]
    omega

/-! ### Completeness -/

/-- The endpoints of the edges of `E`. -/
private def ends (E : List (ℕ × ℕ)) : Finset ℕ := (E.map Prod.fst ++ E.map Prod.snd).toFinset

private theorem mem_ends {E : List (ℕ × ℕ)} {e : ℕ × ℕ} (he : e ∈ E) :
    e.1 ∈ ends E ∧ e.2 ∈ ends E :=
  ⟨List.mem_toFinset.2 (List.mem_append_left _ (List.mem_map_of_mem he)),
    List.mem_toFinset.2 (List.mem_append_right _ (List.mem_map_of_mem he))⟩

private theorem card_ends_le (E : List (ℕ × ℕ)) : (ends E).card ≤ 2 * E.length := by
  refine (List.toFinset_card_le _).trans ?_
  simp only [List.length_append, List.length_map]
  omega

/-- The endpoints of a well-formed edge list on `n` vertices are below `n`. -/
private theorem lt_of_mem_ends {n K : ℕ} {E : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (n, E, K)) {v : ℕ} (hv : v ∈ ends E) : v < n := by
  simp only [ends, List.mem_toFinset, List.mem_append, List.mem_map] at hv
  rcases hv with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
  exacts [(hw.2 e he).1, (hw.2 e he).2.1]

/-- A well-formed edge list joins no vertex to itself. -/
private theorem linked_self {n K : ℕ} {E : List (ℕ × ℕ)} (hw : GraphColoring.WellFormed (n, E, K))
    (v : ℕ) : linked E v v = false := by
  simp only [linked, List.any_eq_false, decide_eq_true_eq, Sym2.eq_iff, or_self, not_and]
  intro e he h₁ h₂
  exact (hw.2 e he).2.2.1 (h₁.trans h₂.symm)

private theorem listed_iff (s : List ℕ × List ℕ × ℕ) (v : ℕ) :
    listed s v = true ↔ v ∈ s.1 ∨ v ∈ s.2.1 := by
  simp [listed]

/-- **Completeness.** A well-formed feasible instance has a passing certificate whose lists have at
most twice as many entries as the edge lists, with entries below the vertex counts, and whose
numbers are at most the vertex counts. -/
private theorem check_complete {i : MaximumCommonInducedSubgraphInstance} (hw : WellFormed i)
    (hf : MaximumCommonInducedSubgraphFeasible i) :
    ∃ c : Certificate, check i c = true ∧ c.1.1.length ≤ 2 * (i.2.1.length + i.2.2.2.1.length) ∧
      c.1.2.1.length ≤ 2 * i.2.1.length ∧ c.2.2.1.length ≤ 2 * i.2.2.2.1.length ∧
      (∀ a ∈ c.1.1, a < i.1) ∧ (∀ b ∈ c.2.1, b < i.2.2.1) ∧ (∀ a ∈ c.1.2.1, a < i.1) ∧
      (∀ b ∈ c.2.2.1, b < i.2.2.1) ∧ c.1.2.2 ≤ i.1 ∧ c.2.2.2 ≤ i.2.2.1 ∧
      c.2.1.length = c.1.1.length := by
  classical
  obtain ⟨n₁, E₁, n₂, E₂, K⟩ := i
  obtain ⟨A, B, hK, hBA, f, hf, hadj⟩ := hf
  obtain ⟨hw₁, hw₂⟩ := (wellFormed_iff _).1 hw
  dsimp only at hK hw₁ hw₂ ⊢
  -- The certificate: the pairs `(a, f a)` with `a` or `f a` an endpoint of an edge, the other
  -- endpoints of the edges, and `n₁ - K`, `n₂ - K`.
  let C : Finset ↥A := Finset.univ.filter fun a : ↥A =>
    ((a : Fin n₁) : ℕ) ∈ ends E₁ ∨ ((f a : Fin n₂) : ℕ) ∈ ends E₂
  let As : List ℕ := C.toList.map fun a : ↥A => ((a : Fin n₁) : ℕ)
  let Bs : List ℕ := C.toList.map fun a : ↥A => ((f a : Fin n₂) : ℕ)
  let X₁ : List ℕ := (ends E₁ \ As.toFinset).toList
  let X₂ : List ℕ := (ends E₂ \ Bs.toFinset).toList
  have hAn : A.card ≤ n₁ := (Finset.card_le_univ A).trans_eq (Fintype.card_fin n₁)
  have hBn : B.card ≤ n₂ := (Finset.card_le_univ B).trans_eq (Fintype.card_fin n₂)
  -- An endpoint of an edge that is a vertex of `A` (of `B`) is matched.
  have hA₁ : ∀ v ∈ ends E₁, ∀ a : ↥A, ((a : Fin n₁) : ℕ) = v → v ∈ As := by
    rintro v hv a rfl
    exact List.mem_map.2 ⟨a, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      Or.inl hv⟩), rfl⟩
  have hB₂ : ∀ v ∈ ends E₂, ∀ b : ↥B, ((b : Fin n₂) : ℕ) = v → v ∈ Bs := by
    rintro v hv b rfl
    obtain ⟨a, rfl⟩ := hf.2 b
    exact List.mem_map.2 ⟨a, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      Or.inr hv⟩), rfl⟩
  -- The vertices of `A` and the other endpoints of the edges of `E₁` are different vertices.
  have hX₁ : A.card + X₁.length ≤ n₁ := by
    have hdisj : Disjoint (A.image fun v : Fin n₁ => (v : ℕ)) (ends E₁ \ As.toFinset) := by
      refine Finset.disjoint_left.2 fun v hv hv' => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
      rw [Finset.mem_sdiff, List.mem_toFinset] at hv'
      exact hv'.2 (hA₁ _ hv'.1 ⟨a, ha⟩ rfl)
    have hsub :
        (A.image fun v : Fin n₁ => (v : ℕ)) ∪ (ends E₁ \ As.toFinset) ⊆ Finset.range n₁ := by
      intro v hv
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_sdiff] at hv
      rw [Finset.mem_range]
      rcases hv with ⟨a, -, rfl⟩ | ⟨hv, -⟩
      exacts [a.isLt, lt_of_mem_ends hw₁ hv]
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Fin.val_injective,
      Finset.card_range] at this
    simpa [X₁, Finset.length_toList] using this
  have hX₂ : B.card + X₂.length ≤ n₂ := by
    have hdisj : Disjoint (B.image fun v : Fin n₂ => (v : ℕ)) (ends E₂ \ Bs.toFinset) := by
      refine Finset.disjoint_left.2 fun v hv hv' => ?_
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
      rw [Finset.mem_sdiff, List.mem_toFinset] at hv'
      exact hv'.2 (hB₂ _ hv'.1 ⟨b, hb⟩ rfl)
    have hsub :
        (B.image fun v : Fin n₂ => (v : ℕ)) ∪ (ends E₂ \ Bs.toFinset) ⊆ Finset.range n₂ := by
      intro v hv
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_sdiff] at hv
      rw [Finset.mem_range]
      rcases hv with ⟨b, -, rfl⟩ | ⟨hv, -⟩
      exacts [b.isLt, lt_of_mem_ends hw₂ hv]
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Fin.val_injective,
      Finset.card_range] at this
    simpa [X₂, Finset.length_toList] using this
  -- Every endpoint of an edge is matched or listed among the other endpoints.
  have hcov₁ : ∀ v ∈ ends E₁, v ∈ As ∨ v ∈ X₁ := fun v hv => by
    by_cases h : v ∈ As
    · exact Or.inl h
    · exact Or.inr (Finset.mem_toList.2 (Finset.mem_sdiff.2 ⟨hv, mt List.mem_toFinset.1 h⟩))
  have hcov₂ : ∀ v ∈ ends E₂, v ∈ Bs ∨ v ∈ X₂ := fun v hv => by
    by_cases h : v ∈ Bs
    · exact Or.inl h
    · exact Or.inr (Finset.mem_toList.2 (Finset.mem_sdiff.2 ⟨hv, mt List.mem_toFinset.1 h⟩))
  -- At most one matched pair for each endpoint of an edge of either graph.
  have hC : C.card ≤ (ends E₁).card + (ends E₂).card := by
    have h₁ : (C.filter fun a : ↥A => ((a : Fin n₁) : ℕ) ∈ ends E₁).card ≤ (ends E₁).card :=
      Finset.card_le_card_of_injOn (fun a : ↥A => ((a : Fin n₁) : ℕ))
        (fun a ha => (Finset.mem_filter.1 ha).2) fun a _ a' _ h => Subtype.ext (Fin.ext h)
    have h₂ : (C.filter fun a : ↥A => ((f a : Fin n₂) : ℕ) ∈ ends E₂).card ≤ (ends E₂).card :=
      Finset.card_le_card_of_injOn (fun a : ↥A => ((f a : Fin n₂) : ℕ))
        (fun a ha => (Finset.mem_filter.1 ha).2) fun a _ a' _ h => hf.1 (Subtype.ext (Fin.ext h))
    have h₃ : C ⊆ (C.filter fun a : ↥A => ((a : Fin n₁) : ℕ) ∈ ends E₁) ∪
        (C.filter fun a : ↥A => ((f a : Fin n₂) : ℕ) ∈ ends E₂) := by
      intro a ha
      rcases (Finset.mem_filter.1 ha).2 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ha, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ha, h⟩)
    exact (Finset.card_le_card h₃).trans ((Finset.card_union_le _ _).trans (by omega))
  have hlen : As.length = C.card := by simp [As, Finset.length_toList]
  refine ⟨((As, X₁, n₁ - K), (Bs, X₂, n₂ - K)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [check, sideOk, matchOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      beq_iff_eq, decide_eq_decide]
    refine ⟨⟨⟨⟨⟨⟨(ok_self_iff _ _).2 hw₁, fun a ha => ?_⟩, fun e he => ?_⟩, by omega⟩, by omega⟩,
      ⟨⟨⟨⟨(ok_self_iff _ _).2 hw₂, fun b hb => ?_⟩, fun e he => ?_⟩, by omega⟩, by omega⟩⟩,
      by simp [As, Bs], fun p hp => ⟨by simp [As, Bs], fun q hq => ?_⟩⟩
    · obtain ⟨a', -, rfl⟩ := List.mem_map.1 ha
      exact (a' : Fin n₁).isLt
    · rw [listed_iff, listed_iff]
      exact ⟨hcov₁ _ (mem_ends he).1, hcov₁ _ (mem_ends he).2⟩
    · obtain ⟨a', -, rfl⟩ := List.mem_map.1 hb
      exact (f a' : Fin n₂).isLt
    · rw [listed_iff, listed_iff]
      exact ⟨hcov₂ _ (mem_ends he).1, hcov₂ _ (mem_ends he).2⟩
    · simp only [As, Bs, List.zip_map', List.mem_map] at hp hq
      obtain ⟨a, -, rfl⟩ := hp
      obtain ⟨a', -, rfl⟩ := hq
      have hval : ((a : Fin n₁) : ℕ) = ((a' : Fin n₁) : ℕ) ↔ a = a' :=
        ⟨fun h => Subtype.ext (Fin.ext h), fun h => h ▸ rfl⟩
      have hfval : ((f a : Fin n₂) : ℕ) = ((f a' : Fin n₂) : ℕ) ↔ a = a' :=
        ⟨fun h => hf.1 (Subtype.ext (Fin.ext h)), fun h => h ▸ rfl⟩
      refine ⟨hval.trans hfval.symm, ?_⟩
      by_cases haa : a = a'
      · subst haa
        rw [linked_self hw₁, linked_self hw₂]
      · have h := hadj a a'
        simp only [GraphFirst, GraphSecond, adj_edgeGraph_iff, ne_eq, hval, hfval, haa,
          not_false_eq_true, true_and] at h
        exact Bool.eq_iff_iff.2 h
  · exact hlen.trans_le (hC.trans (by have := card_ends_le E₁; have := card_ends_le E₂; omega))
  · simpa [X₁, Finset.length_toList] using
      (Finset.card_le_card Finset.sdiff_subset).trans (card_ends_le E₁)
  · simpa [X₂, Finset.length_toList] using
      (Finset.card_le_card Finset.sdiff_subset).trans (card_ends_le E₂)
  · intro a ha
    obtain ⟨a', -, rfl⟩ := List.mem_map.1 ha
    exact (a' : Fin n₁).isLt
  · intro b hb
    obtain ⟨a', -, rfl⟩ := List.mem_map.1 hb
    exact (f a' : Fin n₂).isLt
  · intro v hv
    exact lt_of_mem_ends hw₁ (Finset.mem_sdiff.1 (Finset.mem_toList.1 hv)).1
  · intro v hv
    exact lt_of_mem_ends hw₂ (Finset.mem_sdiff.1 (Finset.mem_toList.1 hv)).1
  · exact Nat.sub_le _ _
  · exact Nat.sub_le _ _
  · simp [As, Bs]

/-! ### Copied helpers -/

-- Copy of the private `polyNatAdd` of `MaximumWeightConnectedSubgraphMemNP.lean`.
private theorem polyNatAdd {a b c : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hin : IsPolyTime fun s => delimit (Cslib.Complexity.FramedCNF.normalizeNat (c s)) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat (a s)) ++
        delimit (Cslib.Complexity.FramedCNF.normalizeNat (b s))) :=
    polyPack (hc.comp hn) (polyPack (ha.comp hn)
      ((hb.comp hn).comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit))
  have h := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hin
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])).comp
      Cslib.Complexity.Karp.isPolyTime_ssCheck
  convert h using 1
  funext s
  have he : delimit (Cslib.Complexity.FramedCNF.normalizeNat (c s)) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat (a s)) ++
        delimit (Cslib.Complexity.FramedCNF.normalizeNat (b s))) =
      Cslib.Complexity.Karp.encodeSS [decodeNat (a s), decodeNat (b s)] (decodeNat (c s)) := by
    simp [Cslib.Complexity.Karp.encodeSS, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  simp only [Function.comp_apply, he]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [Cslib.Complexity.Karp.SSVerify.pick]

-- Copy of the private `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-! ### The check on raw bit strings -/

/-- A raw edge `e = delimit a ++ b` has `{a, b} = {u, v}` on values, read on
`c = delimit u ++ v`. -/
private def linkRaw (c e : List Bool) : Bool :=
  decide (s(decodeNat (firstFrame e), decodeNat (afterFrame e)) =
    s(decodeNat (firstFrame c), decodeNat (afterFrame c)))

/-- The value of the raw vertex `v` is the value of an entry of `L` or of `X`, read on a raw side
`s = delimit L ++ delimit X ++ D`. -/
private def listedRaw (v s : List Bool) : Bool :=
  anyF (fun v a => decide (decodeNat a = decodeNat v)) v (firstFrame s) ||
    anyF (fun v a => decide (decodeNat a = decodeNat v)) v (firstFrame (afterFrame s))

/-- The conditions on a raw side `s`, for the raw vertex count `N`, edge list `E` and bound `K`. -/
private def sideRaw (N E K s : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) E &&
    allF (fun N a => decide (decodeNat a < decodeNat N)) N (firstFrame s) &&
    allF (fun s e => listedRaw (firstFrame e) s && listedRaw (afterFrame e) s) s E &&
    decide (decodeNat K + decodeNat (afterFrame (afterFrame s)) = decodeNat N) &&
    !frameLt (afterFrame (afterFrame s)) (firstFrame (afterFrame s))

/-- The condition on two matched pairs `(a, b)` and `(a', b')`, read on
`c = delimit a ++ delimit b ++ delimit E₁ ++ E₂` and the raw vertices `a'` and `b'`. -/
private def pairRaw (c a' b' : List Bool) : Bool :=
  (decide (decodeNat (firstFrame c) = decodeNat a') ==
      decide (decodeNat (firstFrame (afterFrame c)) = decodeNat b')) &&
    (anyF linkRaw (delimit (firstFrame c) ++ a') (firstFrame (afterFrame (afterFrame c))) ==
      anyF linkRaw (delimit (firstFrame (afterFrame c)) ++ b')
        (afterFrame (afterFrame (afterFrame c))))

/-- The condition on a matched pair `(a, b)` and every matched pair, read on
`c = delimit E₁ ++ delimit E₂ ++ delimit A ++ B` and the raw vertices `a` and `b`. -/
private def rowRaw (c a b : List Bool) : Bool :=
  all2 pairRaw (delimit a ++ (delimit b ++ (delimit (firstFrame c) ++ firstFrame (afterFrame c))))
    (firstFrame (afterFrame (afterFrame c))) (afterFrame (afterFrame (afterFrame c)))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  (bitDecode (α := MaximumCommonInducedSubgraphInstance) x).isSome &&
    (bitDecode (α := Certificate) w).isSome &&
    sideRaw (firstFrame x) (firstFrame (afterFrame x))
      (afterFrame (afterFrame (afterFrame (afterFrame x)))) (firstFrame w) &&
    sideRaw (firstFrame (afterFrame (afterFrame x)))
      (firstFrame (afterFrame (afterFrame (afterFrame x))))
      (afterFrame (afterFrame (afterFrame (afterFrame x)))) (afterFrame w) &&
    all2 rowRaw (delimit (firstFrame (afterFrame x)) ++
        (delimit (firstFrame (afterFrame (afterFrame (afterFrame x)))) ++
          (delimit (firstFrame (firstFrame w)) ++ firstFrame (afterFrame w))))
      (firstFrame (firstFrame w)) (firstFrame (afterFrame w))

/-! ### The raw check reads the decoded instance -/

/-- On a raw edge list that decodes as `E`, the raw test of `u` and `v` is `linked E`. -/
private theorem anyF_linkRaw_eq (u v R : List Bool) {E : List (ℕ × ℕ)}
    (hR : bitDecode R = some E) :
    anyF linkRaw (delimit u ++ v) R = linked E (decodeNat u) (decodeNat v) := by
  refine anyF_decode hR fun e p he => ?_
  obtain ⟨h₁, h₂⟩ := decode_pair_fields (a := p.1) (b := p.2) he
  rw [linkRaw, firstFrame_delimit, afterFrame_delimit, (Option.some.inj h₁ : decodeNat _ = p.1),
    (Option.some.inj h₂ : decodeNat _ = p.2)]

private theorem listedRaw_eq (v s : List Bool) {t : List ℕ × List ℕ × ℕ}
    (hs : bitDecode s = some t) :
    listedRaw v s = listed t (decodeNat v) := by
  obtain ⟨L, X, d⟩ := t
  obtain ⟨hL, hs'⟩ := decode_pair_fields hs
  obtain ⟨hX, -⟩ := decode_pair_fields hs'
  have hP : ∀ b a, bitDecode (α := ℕ) b = some a →
      decide (decodeNat b = decodeNat v) = decide (a = decodeNat v) := fun b a hb => by
    rw [(Option.some.inj hb : decodeNat b = a)]
  rw [listedRaw, listed, anyF_decode hL (hPQ := hP), anyF_decode hX (hPQ := hP)]

private theorem sideRaw_eq (N K E s : List Bool) {Es : List (ℕ × ℕ)} {t : List ℕ × List ℕ × ℕ}
    (hE : bitDecode E = some Es) (hs : bitDecode s = some t) :
    sideRaw N E K s = sideOk (decodeNat N) (decodeNat K) Es t := by
  obtain ⟨L, X, d⟩ := t
  obtain ⟨hL, hs'⟩ := decode_pair_fields hs
  obtain ⟨hX, hd⟩ := decode_pair_fields hs'
  have ed : decodeNat (afterFrame (afterFrame s)) = d := Option.some.inj hd
  have hN : bitDecode (α := ℕ) N = some (decodeNat N) := rfl
  have hi : bitDecode (α := GraphColoring.GraphColoringInstance) (delimit N ++ (delimit E ++ N)) =
      some (decodeNat N, Es, decodeNat N) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hN, hE, Option.map_some]
  have hgc : GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) E =
      GraphColoring.Verification.ok (decodeNat N) (decodeNat N) Es Es := by
    simp only [GraphColoring.Verification.gcCheck, hi, hE]
  have hr : allF (fun N a => decide (decodeNat a < decodeNat N)) N (firstFrame s) =
      L.all fun a => decide (a < decodeNat N) :=
    allF_decode hL fun b a hb => by rw [(Option.some.inj hb : decodeNat b = a)]
  have hc : allF (fun s e => listedRaw (firstFrame e) s && listedRaw (afterFrame e) s) s E =
      Es.all fun e => listed (L, X, d) e.1 && listed (L, X, d) e.2 := by
    refine allF_decode hE fun e p he => ?_
    obtain ⟨h₁, h₂⟩ := decode_pair_fields (a := p.1) (b := p.2) he
    rw [listedRaw_eq _ _ hs, listedRaw_eq _ _ hs, (Option.some.inj h₁ : decodeNat _ = p.1),
      (Option.some.inj h₂ : decodeNat _ = p.2)]
  rw [sideRaw, sideOk, hgc, hr, hc, frameLt_decode hX, ed]
  simp only [← decide_not, Nat.not_lt]

private theorem rowRaw_eq (E₁ E₂ A B a b : List Bool) {Es₁ Es₂ : List (ℕ × ℕ)}
    {As Bs : List ℕ} (h₁ : bitDecode E₁ = some Es₁) (h₂ : bitDecode E₂ = some Es₂)
    (hA : bitDecode A = some As) (hB : bitDecode B = some Bs) :
    rowRaw (delimit E₁ ++ (delimit E₂ ++ (delimit A ++ B))) a b =
      (decide (As.length = Bs.length) && (As.zip Bs).all fun q =>
        (decide (decodeNat a = q.1) == decide (decodeNat b = q.2)) &&
          (linked Es₁ (decodeNat a) q.1 == linked Es₂ (decodeNat b) q.2)) := by
  simp only [rowRaw, firstFrame_delimit, afterFrame_delimit]
  refine all2_decode (Q := fun u v => (decide (decodeNat a = u) == decide (decodeNat b = v)) &&
    (linked Es₁ (decodeNat a) u == linked Es₂ (decodeNat b) v)) hA hB fun a' b' u v ha hb => ?_
  simp only [pairRaw, firstFrame_delimit, afterFrame_delimit, anyF_linkRaw_eq _ _ _ h₁,
    anyF_linkRaw_eq _ _ _ h₂, (Option.some.inj ha : decodeNat a' = u),
    (Option.some.inj hb : decodeNat b' = v)]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MaximumCommonInducedSubgraphInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n₁, E₁, n₂, E₂, K⟩ := i
  obtain ⟨⟨A, X₁, d₁⟩, ⟨B, X₂, d₂⟩⟩ := c
  obtain ⟨hN₁, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE₁, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hN₂, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hE₂, hK⟩ := decode_pair_fields hx₃
  obtain ⟨hs₁, hs₂⟩ := decode_pair_fields hw
  obtain ⟨hA, -⟩ := decode_pair_fields hs₁
  obtain ⟨hB, -⟩ := decode_pair_fields hs₂
  have en₁ : decodeNat (firstFrame x) = n₁ := Option.some.inj hN₁
  have en₂ : decodeNat (firstFrame (afterFrame (afterFrame x))) = n₂ := Option.some.inj hN₂
  have eK : decodeNat (afterFrame (afterFrame (afterFrame (afterFrame x)))) = K :=
    Option.some.inj hK
  rw [checkRaw, hx, hw, sideRaw_eq _ _ _ _ hE₁ hs₁, sideRaw_eq _ _ _ _ hE₂ hs₂,
    all2_decode (Q := fun u v => decide (A.length = B.length) && (A.zip B).all fun q =>
        (decide (u = q.1) == decide (v = q.2)) && (linked E₁ u q.1 == linked E₂ v q.2))
      hA hB fun a b u v ha hb => by
      rw [rowRaw_eq _ _ _ _ _ _ hE₁ hE₂ hA hB, (Option.some.inj ha : decodeNat a = u),
        (Option.some.inj hb : decodeNat b = v)], en₁, en₂, eK]
  simp only [check, matchOk, Option.isSome_some, Bool.true_and]

/-! ### The raw check is polynomial-time -/

private theorem polyLinkRaw : IsPolyTime fun s => linkRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- `s(a, b) = s(u, v)` holds when `a = u` and `b = v`, or when `a = v` and `b = u`.
  have h := combine Bool.or
    (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA)))
    (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA)) (polyNatEq (hA.comp hA) (hF.comp hF)))
  convert h using 2 with s
  simp only [linkRaw, Sym2.eq_iff, Bool.decide_or, Bool.decide_and, Function.comp_apply]

private theorem polyListedRaw {V S : List Bool → List Bool} (hV : IsPolyTime V)
    (hS : IsPolyTime S) : IsPolyTime fun t => listedRaw (V t) (S t) := by
  have hEq : IsPolyTime fun s => decide (decodeNat (afterFrame s) = decodeNat (firstFrame s)) :=
    polyNatEq polyAfterFrame polyFirstFrame
  exact combine Bool.or
    (polyAnyF (P := fun v a => decide (decodeNat a = decodeNat v)) hEq hV (hS.comp polyFirstFrame))
    (polyAnyF (P := fun v a => decide (decodeNat a = decodeNat v)) hEq hV
      ((hS.comp polyAfterFrame).comp polyFirstFrame))

private theorem polySideRaw {N E K S : List Bool → List Bool} (hN : IsPolyTime N)
    (hE : IsPolyTime E) (hK : IsPolyTime K) (hS : IsPolyTime S) :
    IsPolyTime fun t => sideRaw (N t) (E t) (K t) (S t) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hgc : IsPolyTime fun t =>
      GraphColoring.Verification.gcCheck (delimit (N t) ++ (delimit (E t) ++ N t)) (E t) :=
    (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair (polyPack hN (polyPack hE hN))
      hE).comp GraphColoring.Verification.isPolyTime_gcCheck
  have hr := polyAllF (P := fun N a => decide (decodeNat a < decodeNat N)) (polyNatLt hA hF) hN
    (hS.comp hF)
  have hc := polyAllF (P := fun s e => listedRaw (firstFrame e) s && listedRaw (afterFrame e) s)
    (combine Bool.and (polyListedRaw (hA.comp hF) hF) (polyListedRaw (hA.comp hA) hF)) hS hE
  have hs := polyNatAdd hK ((hS.comp hA).comp hA) hN
  have hx := polyNotB (polyFrameLt ((hS.comp hA).comp hA) ((hS.comp hA).comp hF))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hgc hr) hc) hs) hx

private theorem polyPairRaw :
    IsPolyTime fun s => pairRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := hF.comp hF
  have hb := (hF.comp hA).comp hF
  exact combine Bool.and
    (combine (· == ·) (polyNatEq ha (hA.comp hF)) (polyNatEq hb (hA.comp hA)))
    (combine (· == ·) (polyAnyF polyLinkRaw (polyPack ha (hA.comp hF))
        (((hF.comp hA).comp hA).comp hF))
      (polyAnyF polyLinkRaw (polyPack hb (hA.comp hA)) (((hF.comp hA).comp hA).comp hA)))

private theorem polyRowRaw :
    IsPolyTime fun s => rowRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact polyAll2 polyPairRaw
    (polyPack (hA.comp hF) (polyPack (hA.comp hA) (polyPack (hF.comp hF) ((hF.comp hA).comp hF))))
    (((hF.comp hA).comp hA).comp hF) (((hF.comp hA).comp hA).comp hA)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hpair : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hinst : PolyDecodable MaximumCommonInducedSubgraphInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hpair)
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod (polyDecodable_list hpair) polyDecodable_nat)))
  have hside : PolyDecodable (List ℕ × List ℕ × ℕ) :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)
  have hE₁ := (hX.comp hA).comp hF
  have hE₂ := (((hX.comp hA).comp hA).comp hA).comp hF
  have hK := (((hX.comp hA).comp hA).comp hA).comp hA
  have hL₁ := (hW.comp hF).comp hF
  have hL₂ := (hW.comp hA).comp hF
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (hinst _ hX) (polyDecodable_prod hside hside _ hW))
    (polySideRaw (hX.comp hF) hE₁ hK (hW.comp hF)))
    (polySideRaw (((hX.comp hA).comp hA).comp hF) hE₂ hK (hW.comp hA)))
    (polyAll2 polyRowRaw (polyPack hE₁ (polyPack hE₂ (polyPack hL₁ hL₂))) hL₁ hL₂)

/-! ### The certificate is short -/

/-- A certificate whose lists and numbers are bounded as in `check_complete` has at most
`100 (|x| + 1)²` bits on an encoding `x` of the instance. -/
private theorem length_certificate_le {x : List Bool} {i : MaximumCommonInducedSubgraphInstance}
    (hx : bitDecode x = some i) {c : Certificate}
    (hA : c.1.1.length ≤ 2 * (i.2.1.length + i.2.2.2.1.length))
    (hX₁ : c.1.2.1.length ≤ 2 * i.2.1.length) (hX₂ : c.2.2.1.length ≤ 2 * i.2.2.2.1.length)
    (ha : ∀ a ∈ c.1.1, a < i.1) (hb : ∀ b ∈ c.2.1, b < i.2.2.1) (hxa : ∀ a ∈ c.1.2.1, a < i.1)
    (hxb : ∀ b ∈ c.2.2.1, b < i.2.2.1) (hd₁ : c.1.2.2 ≤ i.1) (hd₂ : c.2.2.2 ≤ i.2.2.1)
    (hB : c.2.1.length = c.1.1.length) :
    (bitEncode c).length ≤ 100 * (x.length + 1) ^ 2 := by
  obtain ⟨n₁, E₁, n₂, E₂, K⟩ := i
  obtain ⟨⟨A, X₁, d₁⟩, ⟨B, X₂, d₂⟩⟩ := c
  dsimp only at hA hX₁ hX₂ ha hb hxa hxb hd₁ hd₂ hB
  obtain ⟨p₁, r₁, rfl, hp₁, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨p₂, r₂, rfl, hp₂, hr₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨p₃, r₃, rfl, hp₃, hr₃⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₂
  obtain ⟨p₄, p₅, rfl, hp₄, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₃
  have hm₁ : n₁.size ≤ p₁.length + 1 :=
    (Option.some.inj hp₁ : decodeNat p₁ = n₁) ▸ size_decodeNat_le p₁
  have hm₂ : n₂.size ≤ p₃.length + 1 :=
    (Option.some.inj hp₃ : decodeNat p₃ = n₂) ▸ size_decodeNat_le p₃
  have hl₁ := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hp₂
  have hl₂ := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hp₄
  have eA := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le A n₁.size
    fun a h => Nat.size_le_size (ha a h).le
  have eX₁ := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le X₁ n₁.size
    fun a h => Nat.size_le_size (hxa a h).le
  have eB := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le B n₂.size
    fun b h => Nat.size_le_size (hb b h).le
  have eX₂ := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le X₂ n₂.size
    fun b h => Nat.size_le_size (hxb b h).le
  have ed₁ : d₁.size ≤ n₁.size := Nat.size_le_size hd₁
  have ed₂ : d₂.size ≤ n₂.size := Nat.size_le_size hd₂
  have he : bitEncode ((A, X₁, d₁), (B, X₂, d₂)) =
      delimit (delimit (bitEncode A) ++ (delimit (bitEncode X₁) ++ bitEncode d₁)) ++
        (delimit (bitEncode B) ++ (delimit (bitEncode X₂) ++ bitEncode d₂)) := rfl
  rw [he]
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  set N := 2 * p₁.length + 1 + (2 * p₂.length + 1 + (2 * p₃.length + 1 +
    (2 * p₄.length + 1 + p₅.length))) with hN
  have hbd : ∀ {l m : ℕ}, l ≤ N → m ≤ N + 1 → l * (2 * m + 1) ≤ N * (2 * N + 3) :=
    fun hl hm => Nat.mul_le_mul hl (by omega)
  have h₁ := hbd (l := A.length) (m := n₁.size) (by omega) (by omega)
  have h₂ := hbd (l := X₁.length) (m := n₁.size) (by omega) (by omega)
  have h₃ := hbd (l := B.length) (m := n₂.size) (by omega) (by omega)
  have h₄ := hbd (l := X₂.length) (m := n₂.size) (by omega) (by omega)
  nlinarith

/-- **MAXIMUM COMMON INDUCED SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem maximumCommonInducedSubgraph_mem_NP :
    maximumCommonInducedSubgraphDec ∈ Cslib.Complexity.NP := by
  classical
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 2, fun q => checkRaw q.1 q.2,
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
      (polyCheckRaw (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)) fun q => ?_, fun x => ?_⟩
  · obtain ⟨x, w⟩ := q
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode]
  · cases hx : bitDecode (α := MaximumCommonInducedSubgraphInstance) x with
    | none => simp [maximumCommonInducedSubgraphDec, hx, checkRaw]
    | some i =>
      simp only [maximumCommonInducedSubgraphDec, hx, decide_eq_true_eq]
      constructor
      · rintro ⟨hw, hf⟩
        obtain ⟨c, hc, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := check_complete hw hf
        refine ⟨bitEncode c, ?_, ?_⟩
        · simpa using length_certificate_le hx h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
        · rw [checkRaw_eq hx (bitDecode_bitEncode _)]
          exact hc
      · rintro ⟨w, -, hv⟩
        cases hw : bitDecode (α := Certificate) w with
        | none => simp [checkRaw, hw] at hv
        | some c =>
          rw [checkRaw_eq hx hw] at hv
          exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MaximumCommonInducedSubgraph
