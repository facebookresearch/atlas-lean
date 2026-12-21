/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# METRIC DIMENSION belongs to NP

Source of the problem definition:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT61] METRIC
DIMENSION.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.Metric
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith

/-!
# METRIC DIMENSION belongs to NP

This module proves `metricDimension_mem_NP`.

A certificate for an instance `(n, E, K)` consists of a tag for every position of `E`, the list
`0, 1, …, n - 1` of the vertices, the size `k` of a list `S` of vertices, the list `S` itself and
a matrix `D`. The check asks that the instance is well-formed apart from connectivity (the tags
strictly decrease and equal edges carry equal tags, so that `E` has no repeated edge), that
`k ≤ K`, that the entries of `S` are vertices, that `D` vanishes on the diagonal, that every other
entry of `D` is larger than the entry of some neighbour and at most one more than the entry of
every neighbour, and that every two distinct vertices `u` and `v` have some `w` in `S` with
`D(u, w) ≠ D(w, v)`.

The local distance conditions make `D` the distance matrix of the graph, which is then connected.
Successors of binary numbers are read with the polynomial-time list sum of the
PARTITION-to-SUBSET-SUM map, and the rest of the check with the loops over frames of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MetricDimension

/-!
## The problem

INSTANCE: a connected graph `G = (V, E)` and a positive integer `K ≤ |V|`. QUESTION: is there a
subset `V' ⊆ V` with `|V'| ≤ K` such that for each pair `u, v` of distinct vertices there is a
vertex `w ∈ V'` with `d(u, w) ≠ d(w, v)`? Such a `V'` is a resolving set (a set of landmarks).

The distance `d` is Mathlib's `SimpleGraph.dist`, the length of a shortest walk; it is the
graph distance because `WellFormed` requires `G` to be connected (Mathlib's `dist` is `0` for
unreachable pairs, and the metric dimension is defined for connected graphs).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.
-/

/-- An instance: vertex count `n` (vertices `Fin n`), edge list, bound `K`. -/
abbrev MetricDimensionInstance := ℕ × List (ℕ × ℕ) × ℕ

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : MetricDimensionInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2.1

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range), the graph is
connected, and `0 < K ≤ |V|`. -/
def WellFormed (i : MetricDimensionInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    (Graph i).Connected ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1

/-- Some set of at most `K` vertices resolves every pair of distinct vertices: for distinct `u`
and `v` it contains a vertex `w` with `d(u, w) ≠ d(w, v)`. -/
def MetricDimensionFeasible (i : MetricDimensionInstance) : Prop :=
  ∃ S : Finset (Fin i.1), S.card ≤ i.2.2 ∧
    ∀ u v, u ≠ v → ∃ w ∈ S, (Graph i).dist u w ≠ (Graph i).dist w v

open Classical in
/-- METRIC DIMENSION as a decision problem over bitstrings. -/
noncomputable def metricDimensionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MetricDimensionInstance) x with
  | some i => decide (WellFormed i ∧ MetricDimensionFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

section Helpers

/-! ### The check on decoded instances -/

/-- An edge list. -/
private abbrev Edges := List (ℕ × ℕ)

/-- A certificate: tags of the instance edges, the vertex list, the size of the resolving list,
the resolving list and the distance matrix. -/
private abbrev Certificate := List ℕ × List ℕ × ℕ × List ℕ × List (List ℕ)

/-- The entry of a matrix, `0` outside of it. -/
private def dd (D : List (List ℕ)) (u v : ℕ) : ℕ := (D.getD u []).getD v 0

/-- The conditions of well-formedness on one instance edge. -/
private def edgeWf (n : ℕ) (E : Edges) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) &&
    !E.any (fun f => decide (f.1 = e.2) && decide (f.2 = e.1))

/-- Equal edges carry equal tags. -/
private def tagEq (e : ℕ × ℕ) (t : ℕ) (e' : ℕ × ℕ) (t' : ℕ) : Bool :=
  !(decide (e.1 = e'.1) && decide (e.2 = e'.2)) || decide (t = t')

/-- Equal edges carry equal tags, at every two positions. -/
private def tagPairsOk (E : Edges) (Tg : List ℕ) : Bool :=
  decide (E.length = Tg.length) && (E.zip Tg).all fun p =>
    decide (E.length = Tg.length) && (E.zip Tg).all fun q => tagEq p.1 p.2 q.1 q.2

/-- The tags strictly decrease and the last one is positive. -/
private def chainOk (Tg : List ℕ) : Bool :=
  decide (Tg.length = (Tg ++ [0]).tail.length) &&
    (Tg.zip (Tg ++ [0]).tail).all fun p => decide (p.2 < p.1)

/-- Every entry of `V` is one less than the next one, and the last one is `n - 1`. -/
private def succOk (n : ℕ) (V : List ℕ) : Bool :=
  decide (V.length = (V ++ [n]).tail.length) &&
    (V.zip (V ++ [n]).tail).all fun p => decide (p.1 + 1 = p.2)

/-- The edge `f` leads from `u` to a vertex closer to `v`. -/
private def stepOk (D : List (List ℕ)) (u v : ℕ) (f : ℕ × ℕ) : Bool :=
  (decide (f.1 = u) && decide (dd D f.2 v < dd D u v)) ||
    (decide (f.2 = u) && decide (dd D f.1 v < dd D u v))

/-- The edge `f` at `u` leads to a vertex at most one closer to `v`. -/
private def boundOk (D : List (List ℕ)) (u v : ℕ) (f : ℕ × ℕ) : Bool :=
  (!decide (f.1 = u) || !decide (dd D f.2 v + 1 < dd D u v)) &&
    (!decide (f.2 = u) || !decide (dd D f.1 v + 1 < dd D u v))

/-- The local distance conditions at the entry `(u, v)`. -/
private def distOk (F : Edges) (D : List (List ℕ)) (u v : ℕ) : Bool :=
  (if decide (u = v) then decide (dd D u v = 0) else F.any (stepOk D u v)) &&
    F.all (boundOk D u v)

/-- The pair `(u, v)` is equal or resolved by some vertex of `S`. -/
private def resOk (S : List ℕ) (D : List (List ℕ)) (u v : ℕ) : Bool :=
  decide (u = v) || S.any fun w => !decide (dd D u w = dd D w v)

/-- The check of a certificate against a decoded instance. -/
private def check (n : ℕ) (E : Edges) (K : ℕ) (Tg V : List ℕ) (k : ℕ) (S : List ℕ)
    (D : List (List ℕ)) : Bool :=
  E.all (edgeWf n E) && decide (0 < K) && !decide (n < K) && tagPairsOk E Tg && chainOk Tg &&
    decide (V.length = n) && succOk n V && decide (S.length = k) && !decide (K < k) &&
    S.all (fun w => decide (w < n)) && V.all (fun u => V.all fun v => distOk E D u v) &&
    V.all (fun u => V.all fun v => resOk S D u v)

private theorem edgeWf_iff {n : ℕ} {E : Edges} {e : ℕ × ℕ} :
    edgeWf n E e = true ↔ e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E := by
  obtain ⟨a, b⟩ := e
  simp only [edgeWf, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, List.any_eq_false, and_assoc]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨h₁, h₂, h₃, fun hm => h₄ _ hm ⟨rfl, rfl⟩⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨h₁, h₂, h₃, fun f hf hfe => h₄ ?_⟩
    have : f = (b, a) := Prod.ext hfe.1 hfe.2
    exact this ▸ hf

/-! ### Soundness -/

private theorem nodup_of_chain : ∀ C : List ℕ,
    (C.zip (C ++ [0]).tail).all (fun p => decide (p.2 < p.1)) = true →
      C.Nodup ∧ ∀ c ∈ C, c ≤ C.headD 0
  | [], _ => ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
  | c :: C, h => by
    have hz : (c :: C).zip ((c :: C) ++ [0]).tail =
        (c, (C ++ [0]).headD 0) :: C.zip (C ++ [0]).tail := by
      cases C <;> rfl
    have hhd : (C ++ [0]).headD 0 = C.headD 0 := by cases C <;> rfl
    rw [hz, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, hhd] at h
    obtain ⟨ih₁, ih₂⟩ := nodup_of_chain C h.2
    have hc := h.1
    dsimp only at hc
    refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, ih₁⟩, fun d hd => ?_⟩
    · have := ih₂ c hm
      omega
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact le_refl _
      · have := ih₂ d hd
        simp only [List.headD_cons]
        omega

private theorem nodup_of_tags {E : Edges} {Tg : List ℕ} (h₁ : tagPairsOk E Tg = true)
    (h₂ : chainOk Tg = true) : E.Nodup := by
  simp only [tagPairsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h₁
  simp only [chainOk, Bool.and_eq_true] at h₂
  obtain ⟨hlen, hpair⟩ := h₁
  obtain ⟨hK, -⟩ := nodup_of_chain Tg h₂.2
  have hmap : (E.zip Tg).map Prod.snd = Tg := List.map_snd_zip hlen.symm.le
  have hLK : ((E.zip Tg).map Prod.snd).Nodup := by rw [hmap]; exact hK
  have hinj := List.inj_on_of_nodup_map hLK
  rw [← List.map_fst_zip hlen.le]
  refine List.Nodup.map_on (fun x hx y hy hxy => hinj hx hy ?_) (List.Nodup.of_map _ hLK)
  have h := (hpair x hx).2 y hy
  simpa [tagEq, hxy] using h

private theorem eq_range' : ∀ (V : List ℕ) (n : ℕ),
    (V.zip (V ++ [n]).tail).all (fun p => decide (p.1 + 1 = p.2)) = true →
      V = List.range' (n - V.length) V.length ∧ V.length ≤ n
  | [], _, _ => ⟨rfl, Nat.zero_le _⟩
  | a :: W, n, h => by
    have hz : (a :: W).zip ((a :: W) ++ [n]).tail =
        (a, (W ++ [n]).headD 0) :: W.zip (W ++ [n]).tail := by
      cases W <;> rfl
    rw [hz, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ih₁, ih₂⟩ := eq_range' W n h.2
    have hh : (W ++ [n]).headD 0 = n - W.length := by
      cases W with
      | nil => simp
      | cons b W' =>
        have := congrArg (List.headD · 0) ih₁
        simp only [List.length_cons, List.range'_succ, List.headD_cons] at this
        simp only [List.cons_append, List.headD_cons, List.length_cons]
        exact this
    have ha := h.1
    dsimp only at ha
    rw [hh] at ha
    refine ⟨?_, ?_⟩
    · simp only [List.length_cons, List.range'_succ]
      refine List.cons_eq_cons.mpr ⟨by omega, ?_⟩
      rw [show n - (W.length + 1) + 1 = n - W.length by omega]
      exact ih₁
    · simp only [List.length_cons]
      omega

private theorem card_edgeSet_le (n : ℕ) (L : Edges) :
    Nat.card (Cslib.Complexity.Karp.edgeGraph n L).edgeSet ≤ L.length := by
  classical
  let g : ℕ × ℕ → Option (Sym2 (Fin n)) := fun f =>
    if h : f.1 < n ∧ f.2 < n then some s(⟨f.1, h.1⟩, ⟨f.2, h.2⟩) else none
  have hsub : (Cslib.Complexity.Karp.edgeGraph n L).edgeSet ⊆
      ((L.filterMap g).toFinset : Set (Sym2 (Fin n))) := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeSet] at he
      simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at he
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_filterMap]
      rcases he.2 with h | h
      · exact ⟨_, h, by simp [g]⟩
      · exact ⟨_, h, by simp [g, Sym2.eq_swap]⟩
  calc Nat.card (Cslib.Complexity.Karp.edgeGraph n L).edgeSet
      = (Cslib.Complexity.Karp.edgeGraph n L).edgeSet.ncard := Nat.card_coe_set_eq _
    _ ≤ ((L.filterMap g).toFinset : Set (Sym2 (Fin n))).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (L.filterMap g).toFinset.card := Set.ncard_coe_finset _
    _ ≤ (L.filterMap g).length := List.toFinset_card_le _
    _ ≤ L.length := List.length_filterMap_le _ _

private theorem reach_of_step {n : ℕ} {T : SimpleGraph (Fin n)} {δ : Fin n → Fin n → ℕ}
    (hs : ∀ u v, u ≠ v → ∃ w, T.Adj u w ∧ δ w v < δ u v) :
    ∀ k u v, δ u v ≤ k → T.Reachable u v ∧ T.dist u v ≤ δ u v := by
  intro k
  induction k with
  | zero =>
    intro u v hk
    by_cases huv : u = v
    · subst huv
      exact ⟨SimpleGraph.Reachable.refl u, by rw [SimpleGraph.dist_self]; exact Nat.zero_le _⟩
    · obtain ⟨w, -, hw⟩ := hs u v huv
      omega
  | succ k ih =>
    intro u v hk
    by_cases huv : u = v
    · subst huv
      exact ⟨SimpleGraph.Reachable.refl u, by rw [SimpleGraph.dist_self]; exact Nat.zero_le _⟩
    · obtain ⟨w, hadj, hw⟩ := hs u v huv
      obtain ⟨hr, hd⟩ := ih w v (by omega)
      obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      refine ⟨(SimpleGraph.Walk.cons hadj p).reachable, ?_⟩
      have := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj p)
      rw [SimpleGraph.Walk.length_cons] at this
      omega

private theorem le_walk {n : ℕ} {T : SimpleGraph (Fin n)} {δ : Fin n → Fin n → ℕ}
    (h0 : ∀ v, δ v v = 0) (hb : ∀ u w v, T.Adj u w → δ u v ≤ δ w v + 1) {u v : Fin n}
    (p : T.Walk u v) : δ u v ≤ p.length := by
  induction p with
  | nil => rw [h0]; exact Nat.zero_le _
  | cons hadj p ih =>
    rw [SimpleGraph.Walk.length_cons]
    exact (hb _ _ _ hadj).trans (Nat.add_le_add_right ih 1)

private theorem card_filter_le {n : ℕ} (S : List ℕ) :
    (Finset.univ.filter fun w : Fin n => (w : ℕ) ∈ S).card ≤ S.length := by
  classical
  have hsub : (Finset.univ.filter fun w : Fin n => (w : ℕ) ∈ S).map Fin.valEmbedding ⊆
      S.toFinset := by
    intro x hx
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact List.mem_toFinset.mpr ha
  calc (Finset.univ.filter fun w : Fin n => (w : ℕ) ∈ S).card
      = ((Finset.univ.filter fun w : Fin n => (w : ℕ) ∈ S).map Fin.valEmbedding).card :=
        (Finset.card_map _).symm
    _ ≤ S.toFinset.card := Finset.card_le_card hsub
    _ ≤ S.length := List.toFinset_card_le _

/-- **Soundness.** A passing certificate gives a well-formed instance with a resolving set of at
most `K` vertices. -/
private theorem check_sound {n : ℕ} {E : Edges} {K : ℕ} {Tg V : List ℕ} {k : ℕ} {S : List ℕ}
    {D : List (List ℕ)} (h : check n E K Tg V k S D = true) :
    WellFormed (n, E, K) ∧ MetricDimensionFeasible (n, E, K) := by
  classical
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hE, hK0⟩, hKn⟩, hTag⟩, hChain⟩, hVlen⟩, hSucc⟩, hSk⟩, hkK⟩, hSn⟩,
    hDist⟩, hRes⟩ := h
  rw [List.all_eq_true] at hE hSn
  have hEw : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E :=
    fun e he => edgeWf_iff.mp (hE e he)
  have hnd : E.Nodup := nodup_of_tags hTag hChain
  have hVr : V = List.range n := by
    simp only [succOk, Bool.and_eq_true] at hSucc
    have := (eq_range' V n hSucc.2).1
    rw [hVlen, Nat.sub_self, ← List.range_eq_range'] at this
    exact this
  have hn : 0 < n := by omega
  set T := Cslib.Complexity.Karp.edgeGraph n E with hT
  have hD' : ∀ u v : Fin n, distOk E D u v = true := by
    intro u v
    have h₁ := hDist
    rw [hVr, List.all_eq_true] at h₁
    have h₂ := h₁ u (List.mem_range.mpr u.isLt)
    rw [List.all_eq_true] at h₂
    exact h₂ v (List.mem_range.mpr v.isLt)
  have hR' : ∀ u v : Fin n, resOk S D u v = true := by
    intro u v
    have h₁ := hRes
    rw [hVr, List.all_eq_true] at h₁
    have h₂ := h₁ u (List.mem_range.mpr u.isLt)
    rw [List.all_eq_true] at h₂
    exact h₂ v (List.mem_range.mpr v.isLt)
  have h0 : ∀ v : Fin n, dd D v v = 0 := by
    intro v
    have := hD' v v
    rw [distOk, ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true rfl)),
      Bool.and_eq_true] at this
    exact of_decide_eq_true this.1
  have hs : ∀ u v : Fin n, u ≠ v → ∃ w, T.Adj u w ∧ dd D w v < dd D u v := by
    intro u v huv
    have huv' : ¬ ((u : ℕ) = v) := fun h => huv (Fin.ext h)
    have := hD' u v
    rw [distOk, ite_eq_right_of_eq_false _ _ (eq_false (by simpa using huv')),
      Bool.and_eq_true] at this
    obtain ⟨f, hf, hst⟩ := List.any_eq_true.mp this.1
    obtain ⟨g₁, g₂, g₃, -⟩ := hEw f hf
    simp only [stepOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hst
    rcases hst with ⟨hfu, hlt⟩ | ⟨hfu, hlt⟩
    · refine ⟨⟨f.2, g₂⟩, ?_, hlt⟩
      simp only [hT, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      refine ⟨fun hc => g₃ (hfu.trans (congrArg Fin.val hc)), Or.inl ?_⟩
      rw [← hfu]
      exact hf
    · refine ⟨⟨f.1, g₁⟩, ?_, hlt⟩
      simp only [hT, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      refine ⟨fun hc => g₃ ((congrArg Fin.val hc).symm.trans hfu.symm), Or.inr ?_⟩
      rw [← hfu]
      exact hf
  have hb : ∀ u w v : Fin n, T.Adj u w → dd D u v ≤ dd D w v + 1 := by
    intro u w v hadj
    simp only [hT, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
    have hball := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp (hD' u v)).2
    by_contra hc
    rw [not_le] at hc
    rcases hadj.2 with h | h
    · have := hball _ h
      simp [boundOk, hc] at this
    · have := hball _ h
      simp [boundOk, hc] at this
  have hreach := reach_of_step (δ := fun u v => dd D u v) hs
  have hdist : ∀ u v : Fin n, T.dist u v = dd D u v := by
    intro u v
    obtain ⟨hr, hd⟩ := hreach _ u v le_rfl
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    have := le_walk (δ := fun u v => dd D u v) h0 hb p
    omega
  have hconn : T.Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact ⟨fun u v => (hreach _ u v le_rfl).1⟩
  refine ⟨⟨⟨hnd, hEw⟩, hconn, hK0, by change K ≤ n; omega⟩,
    Finset.univ.filter fun w : Fin n => (w : ℕ) ∈ S, ?_, fun u v huv => ?_⟩
  · have := card_filter_le (n := n) S
    change _ ≤ K
    omega
  · have hr := hR' u v
    simp only [resOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hr
    rcases hr with hr | ⟨w, hwS, hne⟩
    · exact absurd (Fin.ext hr) huv
    · have hw : w < n := of_decide_eq_true (hSn w hwS)
      refine ⟨⟨w, hw⟩, by simpa using hwS, ?_⟩
      change T.dist u ⟨w, hw⟩ ≠ T.dist ⟨w, hw⟩ v
      rw [hdist, hdist]
      exact hne

/-! ### Completeness -/

/-- Tags `|E|, …, 1` for the positions of `E`. -/
private def tagsOf : Edges → List ℕ
  | [] => []
  | _ :: E => (E.length + 1) :: tagsOf E

private theorem length_tagsOf (E : Edges) : (tagsOf E).length = E.length := by
  induction E with
  | nil => rfl
  | cons e E ih => simp [tagsOf, ih]

private theorem mem_tagsOf_le : ∀ {E : Edges} {c : ℕ}, c ∈ tagsOf E → c ≤ E.length
  | [], _, hc => absurd hc List.not_mem_nil
  | _ :: E, c, hc => by
    rw [tagsOf, List.mem_cons] at hc
    rcases hc with rfl | hc
    · simp
    · have := mem_tagsOf_le hc
      simp only [List.length_cons]
      omega

private theorem chain_tagsOf : ∀ E : Edges,
    ((tagsOf E).zip (tagsOf E ++ [0]).tail).all (fun p => decide (p.2 < p.1)) = true
  | [] => rfl
  | e :: E => by
    have hz : (tagsOf (e :: E)).zip (tagsOf (e :: E) ++ [0]).tail =
        ((E.length + 1), (tagsOf E ++ [0]).headD 0) ::
          (tagsOf E).zip (tagsOf E ++ [0]).tail := by
      rw [tagsOf]
      cases tagsOf E <;> rfl
    have hhd : (tagsOf E ++ [0]).headD 0 = E.length := by
      cases E <;> rfl
    rw [hz, List.all_cons, chain_tagsOf E, Bool.and_true, decide_eq_true_eq]
    dsimp only
    omega

private theorem zip_inj {α β : Type} : ∀ {E : List α} {D : List β}, E.Nodup →
    ∀ {p q : α × β}, p ∈ E.zip D → q ∈ E.zip D → p.1 = q.1 → p = q
  | [], _, _, _, _, hp, _, _ => absurd hp (by simp)
  | _ :: _, [], _, _, _, hp, _, _ => absurd hp (by simp)
  | e :: E, d :: D, hn, p, q, hp, hq, h => by
    rw [List.zip_cons_cons, List.mem_cons] at hp hq
    have hn' := List.nodup_cons.mp hn
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · rfl
    · have h' : e = q.1 := h
      exact absurd (h' ▸ (List.of_mem_zip hq).1) hn'.1
    · have h' : e = p.1 := h.symm
      exact absurd (h' ▸ (List.of_mem_zip hp).1) hn'.1
    · exact zip_inj hn'.2 hp hq h

private theorem mem_zip_map {α β : Type} (g : α → β) : ∀ {l : List α} {p : α × β},
    p ∈ l.zip (l.map g) → p.1 ∈ l ∧ p.2 = g p.1
  | [], _, h => absurd h (by simp)
  | a :: l, p, h => by
    rw [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨List.mem_cons_self, rfl⟩
    · obtain ⟨h₁, h₂⟩ := mem_zip_map g h
      exact ⟨List.mem_cons_of_mem _ h₁, h₂⟩

private theorem succOk_range (n : ℕ) : succOk n (List.range n) = true := by
  have ht : (List.range n ++ [n]).tail = (List.range n).map Nat.succ := by
    rw [← List.range_succ, List.range_succ_eq_map]
    rfl
  simp only [succOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨by simp [ht], fun p hp => ?_⟩
  rw [ht] at hp
  obtain ⟨-, h⟩ := mem_zip_map _ hp
  simp [h]

/-- The distance in `T` between `u` and `v`, `0` outside the vertex set. -/
private noncomputable def distN {n : ℕ} (T : SimpleGraph (Fin n)) (u v : ℕ) : ℕ :=
  if h : u < n ∧ v < n then T.dist ⟨u, h.1⟩ ⟨v, h.2⟩ else 0

/-- The distance matrix of `T`. -/
private noncomputable def distMat {n : ℕ} (T : SimpleGraph (Fin n)) : List (List ℕ) :=
  (List.range n).map fun u => (List.range n).map (distN T u)

private theorem getD_map_range {β : Type} (g : ℕ → β) {n i : ℕ} (hi : i < n) (d : β) :
    ((List.range n).map g).getD i d = g i := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem dd_distMat {n : ℕ} (T : SimpleGraph (Fin n)) (u v : Fin n) :
    dd (distMat T) u v = T.dist u v := by
  simp only [dd, distMat, getD_map_range _ u.isLt, getD_map_range _ v.isLt, distN, u.isLt,
    v.isLt, and_self, ↓reduceDIte]

private theorem adj_dist_le {n : ℕ} {T : SimpleGraph (Fin n)} (hconn : T.Connected)
    {a b : Fin n} (hadj : T.Adj a b) (v : Fin n) : T.dist a v ≤ T.dist b v + 1 := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist b v
  have := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj p)
  rw [SimpleGraph.Walk.length_cons, hp] at this
  exact this

private theorem distOk_complete {n : ℕ} {E : Edges}
    (hEw : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hconn : (Cslib.Complexity.Karp.edgeGraph n E).Connected) (u v : Fin n) :
    distOk E (distMat (Cslib.Complexity.Karp.edgeGraph n E)) u v = true := by
  set T := Cslib.Complexity.Karp.edgeGraph n E with hT
  rw [distOk, Bool.and_eq_true]
  refine ⟨?_, List.all_eq_true.mpr fun f hf => ?_⟩
  · by_cases huv : u = v
    · subst huv
      rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true rfl)), dd_distMat,
        SimpleGraph.dist_self]
      rfl
    · have huv' : ¬ ((u : ℕ) = v) := fun h => huv (Fin.ext h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using huv'))]
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
      cases p with
      | nil => exact absurd rfl huv
      | @cons _ w _ hadj q =>
        have hq := SimpleGraph.dist_le q
        rw [SimpleGraph.Walk.length_cons] at hp
        have hlt : T.dist w v < T.dist u v := by omega
        have hadj' := hadj
        simp only [hT, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj'
        rcases hadj'.2 with h | h
        · refine List.any_eq_true.mpr ⟨_, h, ?_⟩
          simp [stepOk, dd_distMat, hlt]
        · refine List.any_eq_true.mpr ⟨_, h, ?_⟩
          simp [stepOk, dd_distMat, hlt]
  · obtain ⟨a, b⟩ := f
    obtain ⟨ha, hb, hab⟩ := hEw _ hf
    have hadj : T.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
      simp only [hT, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun hc => hab (congrArg Fin.val hc), Or.inl hf⟩
    have e₁ : dd (distMat T) a v = T.dist ⟨a, ha⟩ v := dd_distMat T ⟨a, ha⟩ v
    have e₂ : dd (distMat T) b v = T.dist ⟨b, hb⟩ v := dd_distMat T ⟨b, hb⟩ v
    simp only [boundOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt]
    refine ⟨?_, ?_⟩
    · rcases Decidable.em (a = u) with h | h
      · right
        rw [dd_distMat, e₂, show u = ⟨a, ha⟩ from Fin.ext h.symm]
        exact adj_dist_le hconn hadj v
      · exact Or.inl h
    · rcases Decidable.em (b = u) with h | h
      · right
        rw [dd_distMat, e₁, show u = ⟨b, hb⟩ from Fin.ext h.symm]
        exact adj_dist_le hconn hadj.symm v
      · exact Or.inl h

/-- The list of the vertices of `S`. -/
private noncomputable def listOf {n : ℕ} (S : Finset (Fin n)) : List ℕ := S.toList.map Fin.val

/-- **Completeness.** A well-formed instance with a resolving set of at most `K` vertices passes
the certificate built from the set. -/
private theorem check_complete {n : ℕ} {E : Edges} {K : ℕ} (hw : WellFormed (n, E, K))
    (S : Finset (Fin n)) (hS : S.card ≤ K)
    (hres : ∀ u v : Fin n, u ≠ v →
      ∃ w ∈ S, (Graph (n, E, K)).dist u w ≠ (Graph (n, E, K)).dist w v) :
    check n E K (tagsOf E) (List.range n) S.card (listOf S)
      (distMat (Cslib.Complexity.Karp.edgeGraph n E)) = true := by
  obtain ⟨⟨hnd, hEw⟩, hconn, hK0, hKn⟩ := hw
  have hEw' : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hEw e he).1, (hEw e he).2.1, (hEw e he).2.2.1⟩
  have hconn' : (Cslib.Complexity.Karp.edgeGraph n E).Connected := hconn
  have hKn' : K ≤ n := hKn
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, hK0⟩, by omega⟩, ?_⟩, ?_⟩, by simp⟩, succOk_range n⟩,
    by simp [listOf]⟩, by omega⟩, ?_⟩, ?_⟩, ?_⟩
  · exact List.all_eq_true.mpr fun e he => edgeWf_iff.mpr (hEw e he)
  · simp only [tagPairsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨(length_tagsOf E).symm, fun p hp => ⟨(length_tagsOf E).symm, fun q hq => ?_⟩⟩
    rcases Decidable.em (p.1 = q.1) with heq | heq
    · rw [zip_inj hnd hp hq heq]
      simp [tagEq]
    · have : (decide (p.1.1 = q.1.1) && decide (p.1.2 = q.1.2)) = false := by
        rw [Bool.and_eq_false_iff]
        by_contra hc'
        simp only [not_or, decide_eq_false_iff_not, not_not] at hc'
        exact heq (Prod.ext hc'.1 hc'.2)
      simp [tagEq, this]
  · simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by simp, chain_tagsOf E⟩
  · refine List.all_eq_true.mpr fun w hw => ?_
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hw
    exact decide_eq_true x.isLt
  · refine List.all_eq_true.mpr fun u hu => List.all_eq_true.mpr fun v hv => ?_
    exact distOk_complete hEw' hconn' ⟨u, List.mem_range.mp hu⟩ ⟨v, List.mem_range.mp hv⟩
  · refine List.all_eq_true.mpr fun u hu => List.all_eq_true.mpr fun v hv => ?_
    have hu' := List.mem_range.mp hu
    have hv' := List.mem_range.mp hv
    simp only [resOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    by_cases huv : u = v
    · exact Or.inl huv
    · right
      obtain ⟨w, hwS, hne⟩ := hres ⟨u, hu'⟩ ⟨v, hv'⟩ fun h => huv (congrArg Fin.val h)
      refine ⟨w, List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hwS, rfl⟩, ?_⟩
      have e₁ : dd (distMat (Cslib.Complexity.Karp.edgeGraph n E)) u w =
          (Graph (n, E, K)).dist ⟨u, hu'⟩ w := dd_distMat _ ⟨u, hu'⟩ w
      have e₂ : dd (distMat (Cslib.Complexity.Karp.edgeGraph n E)) w v =
          (Graph (n, E, K)).dist w ⟨v, hv'⟩ := dd_distMat _ w ⟨v, hv'⟩
      rw [e₁, e₂]
      exact hne

/-! ### The certificate is short -/

private theorem size_le_of_le {n N : ℕ} (h : n ≤ N) : n.size ≤ N := by
  have hN : N < 2 ^ N := by
    clear h
    induction N with
    | zero => decide
    | succ N ih => rw [pow_succ]; omega
  exact (Nat.size_le_size h).trans (Nat.size_le.mpr hN)

private theorem enc_nat_le {a M : ℕ} (h : a ≤ M) : (bitEncode a).length ≤ M := by
  rw [BinaryNatEncoding.length_bitEncode]
  exact size_le_of_le h

private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (l : List α) (c : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ c) : (bitEncode l).length ≤ l.length * (2 * c + 1) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have h₁ := h a List.mem_cons_self
    have h₂ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem dist_lt {n : ℕ} {T : SimpleGraph (Fin n)} (hconn : T.Connected) (u v : Fin n) :
    T.dist u v < n := by
  obtain ⟨p, hp, hlen⟩ := hconn.exists_path_of_dist u v
  have := hp.length_lt
  simp only [Fintype.card_fin] at this
  omega

private theorem distN_le {n : ℕ} {T : SimpleGraph (Fin n)} (hconn : T.Connected) (u v : ℕ) :
    distN T u v ≤ n := by
  unfold distN
  split_ifs with h
  · exact (dist_lt hconn _ _).le
  · exact Nat.zero_le _

/-- The certificate built from a resolving set `S`. -/
private noncomputable def certOf {n : ℕ} (E : Edges) (S : Finset (Fin n)) : Certificate :=
  (tagsOf E, List.range n, S.card, listOf S, distMat (Cslib.Complexity.Karp.edgeGraph n E))

/-- **The certificate is short.** The certificate of a resolving set is at most `64 (|x| + 1)⁴`
bits long on an encoding `x` of a well-formed instance. -/
private theorem length_certOf_le {x : List Bool} {n : ℕ} {E : Edges} {K : ℕ}
    (hx : bitDecode x = some ((n, E, K) : MetricDimensionInstance)) (hw : WellFormed (n, E, K))
    (S : Finset (Fin n)) :
    (bitEncode (certOf E S)).length ≤ 64 * (x.length + 1) ^ 4 := by
  have hE : E.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  have hconn : (Cslib.Complexity.Karp.edgeGraph n E).Connected := hw.2.1
  have hcard := hconn.card_vert_le_card_edgeSet_add_one
  have hc : Nat.card (Fin n) = n := by simp
  rw [hc] at hcard
  have hGE := card_edgeSet_le n E
  have hSn : S.card ≤ n := by
    have := Finset.card_le_univ S
    simpa using this
  set K := x.length + 1 with hK
  have hn : n ≤ K := by omega
  have hK1 : 1 ≤ K := by omega
  have hTg : (bitEncode (tagsOf E)).length ≤ K * (2 * K + 1) :=
    (length_encode_list_le _ K fun c hc => enc_nat_le (by have := mem_tagsOf_le hc; omega)).trans
      (Nat.mul_le_mul_right _ (by rw [length_tagsOf]; omega))
  have hV : (bitEncode (List.range n)).length ≤ K * (2 * K + 1) :=
    (length_encode_list_le _ K fun c hc =>
      enc_nat_le (by have := List.mem_range.mp hc; omega)).trans
      (Nat.mul_le_mul_right _ (by rw [List.length_range]; omega))
  have hk : (bitEncode S.card).length ≤ K := enc_nat_le (by omega)
  have hL : (bitEncode (listOf S)).length ≤ K * (2 * K + 1) := by
    refine (length_encode_list_le _ K fun c hc => ?_).trans
      (Nat.mul_le_mul_right _ (by simp only [listOf, List.length_map, Finset.length_toList]; omega))
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hc
    exact enc_nat_le (by have := w.isLt; omega)
  have hrow : ∀ r ∈ distMat (Cslib.Complexity.Karp.edgeGraph n E),
      (bitEncode r).length ≤ K * (2 * K + 1) := by
    intro r hr
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
    refine (length_encode_list_le _ K fun c hc => ?_).trans
      (Nat.mul_le_mul_right _ (by rw [List.length_map, List.length_range]; omega))
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hc
    exact enc_nat_le ((distN_le hconn u v).trans hn)
  have hD : (bitEncode (distMat (Cslib.Complexity.Karp.edgeGraph n E))).length ≤
      K * (2 * (K * (2 * K + 1)) + 1) :=
    (length_encode_list_le _ _ hrow).trans
      (Nat.mul_le_mul_right _ (by rw [distMat, List.length_map, List.length_range]; omega))
  have htot : (bitEncode (certOf E S)).length =
      2 * (bitEncode (tagsOf E)).length + 1 + (2 * (bitEncode (List.range n)).length + 1 +
        (2 * (bitEncode S.card).length + 1 + (2 * (bitEncode (listOf S)).length + 1 +
          (bitEncode (distMat (Cslib.Complexity.Karp.edgeGraph n E))).length))) := by
    change (delimit (bitEncode (tagsOf E)) ++ (delimit (bitEncode (List.range n)) ++
      (delimit (bitEncode S.card) ++ (delimit (bitEncode (listOf S)) ++
        bitEncode (distMat (Cslib.Complexity.Karp.edgeGraph n E)))))).length = _
    simp only [List.length_append, length_delimit]
  have h2 : K ^ 2 ≤ K ^ 4 := Nat.pow_le_pow_right hK1 (by norm_num)
  have h3 : K ^ 3 ≤ K ^ 4 := Nat.pow_le_pow_right hK1 (by norm_num)
  have h1 : K ≤ K ^ 4 := by
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ 4 := Nat.pow_le_pow_right hK1 (by norm_num)
  have h0 : 1 ≤ K ^ 4 := Nat.one_le_pow _ _ hK1
  rw [htot]
  nlinarith [hTg, hV, hk, hL, hD, h0, h1, h2, h3]

/-! ### The check on raw bit strings -/

/-- The sum of a raw list of naturals. -/
private def total (x : List Bool) : List Bool := firstFrame (Partition.reduceToSubsetSum x)

/-- The sum of two raw naturals. -/
private def add2 (a b : List Bool) : List Bool := total (delimit a ++ delimit b)

/-- The raw number `1`. -/
private def one : List Bool := encodeNat 1

/-- Equality of raw naturals. -/
private def nEq (a b : List Bool) : Bool := decide (decodeNat a = decodeNat b)

/-- Order of raw naturals. -/
private def nLt (a b : List Bool) : Bool := decide (decodeNat a < decodeNat b)

/-- The raw entry `(u, v)` of a raw matrix. -/
private def ddRaw (D u v : List Bool) : List Bool := frameAt v (frameAt u D)

/-- The reverse of the raw edge `e` is the raw edge `f`. -/
private def revRaw (e f : List Bool) : Bool :=
  nEq (firstFrame f) (afterFrame e) && nEq (afterFrame f) (firstFrame e)

/-- Well-formedness of a raw edge, read on `delimit n ++ E`. -/
private def edgeWfRaw (k e : List Bool) : Bool :=
  nLt (firstFrame e) (firstFrame k) && nLt (afterFrame e) (firstFrame k) &&
    !nEq (firstFrame e) (afterFrame e) && !anyF revRaw e (afterFrame k)

/-- The inner tag loop step, read on `delimit (delimit E ++ Tg) ++ (delimit e ++ t)`. -/
private def tagInnerRaw (k e' t' : List Bool) : Bool :=
  !(nEq (firstFrame (firstFrame (afterFrame k))) (firstFrame e') &&
      nEq (afterFrame (firstFrame (afterFrame k))) (afterFrame e')) ||
    nEq (afterFrame (afterFrame k)) t'

/-- The outer tag loop step, read on `delimit E ++ Tg`. -/
private def tagOuterRaw (k e t : List Bool) : Bool :=
  all2 tagInnerRaw (delimit k ++ (delimit e ++ t)) (firstFrame k) (afterFrame k)

/-- Equal raw edges carry equal raw tags. -/
private def tagPairsRaw (E Tg : List Bool) : Bool := all2 tagOuterRaw (delimit E ++ Tg) E Tg

/-- The raw tag `y` is below the raw tag `x`. -/
private def chainRaw (_k x y : List Bool) : Bool := nLt y x

/-- The raw number `y` follows the raw number `x`. -/
private def succRaw (_k x y : List Bool) : Bool := nEq (add2 x one) y

/-- The raw number `w` is below the raw number `k`. -/
private def ltRaw (k w : List Bool) : Bool := nLt w k

/-- The step condition, read on `delimit D ++ (delimit u ++ v)` and a raw edge. -/
private def stepRaw (c f : List Bool) : Bool :=
  (nEq (firstFrame f) (firstFrame (afterFrame c)) &&
      nLt (ddRaw (firstFrame c) (afterFrame f) (afterFrame (afterFrame c)))
        (ddRaw (firstFrame c) (firstFrame (afterFrame c)) (afterFrame (afterFrame c)))) ||
    (nEq (afterFrame f) (firstFrame (afterFrame c)) &&
      nLt (ddRaw (firstFrame c) (firstFrame f) (afterFrame (afterFrame c)))
        (ddRaw (firstFrame c) (firstFrame (afterFrame c)) (afterFrame (afterFrame c))))

/-- The bound condition, read on `delimit D ++ (delimit u ++ v)` and a raw edge. -/
private def boundRaw (c f : List Bool) : Bool :=
  (!nEq (firstFrame f) (firstFrame (afterFrame c)) ||
      !nLt (add2 (ddRaw (firstFrame c) (afterFrame f) (afterFrame (afterFrame c))) one)
        (ddRaw (firstFrame c) (firstFrame (afterFrame c)) (afterFrame (afterFrame c)))) &&
    (!nEq (afterFrame f) (firstFrame (afterFrame c)) ||
      !nLt (add2 (ddRaw (firstFrame c) (firstFrame f) (afterFrame (afterFrame c))) one)
        (ddRaw (firstFrame c) (firstFrame (afterFrame c)) (afterFrame (afterFrame c))))

/-- The local distance conditions, read on raw parts. -/
private def distOkRaw (F D u v : List Bool) : Bool :=
  (if nEq u v then nEq (ddRaw D u v) [] else anyF stepRaw (delimit D ++ (delimit u ++ v)) F) &&
    allF boundRaw (delimit D ++ (delimit u ++ v)) F

/-- The inner distance loop step, read on `delimit (delimit F ++ (delimit D ++ V)) ++ u`. -/
private def distInnerRaw (k v : List Bool) : Bool :=
  distOkRaw (firstFrame (firstFrame k)) (firstFrame (afterFrame (firstFrame k))) (afterFrame k) v

/-- The outer distance loop step, read on `delimit F ++ (delimit D ++ V)`. -/
private def distOuterRaw (k u : List Bool) : Bool :=
  allF distInnerRaw (delimit k ++ u) (afterFrame (afterFrame k))

/-- The raw vertex `w` separates, read on `delimit D ++ (delimit u ++ v)`. -/
private def sepRaw (c w : List Bool) : Bool :=
  !nEq (ddRaw (firstFrame c) (firstFrame (afterFrame c)) w)
    (ddRaw (firstFrame c) w (afterFrame (afterFrame c)))

/-- The resolving condition, read on raw parts. -/
private def resOkRaw (S D u v : List Bool) : Bool :=
  nEq u v || anyF sepRaw (delimit D ++ (delimit u ++ v)) S

/-- The inner resolving loop step, read on `delimit (delimit S ++ (delimit D ++ V)) ++ u`. -/
private def resInnerRaw (k v : List Bool) : Bool :=
  resOkRaw (firstFrame (firstFrame k)) (firstFrame (afterFrame (firstFrame k))) (afterFrame k) v

/-- The outer resolving loop step, read on `delimit S ++ (delimit D ++ V)`. -/
private def resOuterRaw (k u : List Bool) : Bool :=
  allF resInnerRaw (delimit k ++ u) (afterFrame (afterFrame k))

/-- The check on the raw parts of an instance and a certificate. -/
private def checkParts (nR ER KR TgR VR kR SR DR : List Bool) : Bool :=
  allF edgeWfRaw (delimit nR ++ ER) ER && nLt [] KR && !nLt nR KR && tagPairsRaw ER TgR &&
    all2 chainRaw [] TgR (afterFrame (TgR ++ delimit (bitEncode (0 : ℕ)))) &&
    frameCountEq nR VR && all2 succRaw [] VR (afterFrame (VR ++ delimit nR)) &&
    frameCountEq kR SR && !nLt KR kR && allF ltRaw nR SR &&
    allF distOuterRaw (delimit ER ++ (delimit DR ++ VR)) VR &&
    allF resOuterRaw (delimit SR ++ (delimit DR ++ VR)) VR

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  checkParts (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
    (firstFrame w) (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame w)))
    (firstFrame (afterFrame (afterFrame (afterFrame w))))
    (afterFrame (afterFrame (afterFrame (afterFrame w))))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MetricDimensionInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem nat_of_decode {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    decodeNat p = n :=
  Option.some.inj h

private theorem decodeNat_nil : decodeNat [] = 0 := (decodeNat_eq_zero_iff []).mpr rfl

private theorem edge_fields {e : List Bool} {ε : ℕ × ℕ} (h : bitDecode e = some ε) :
    decodeNat (firstFrame e) = ε.1 ∧ decodeNat (afterFrame e) = ε.2 := by
  obtain ⟨u, w⟩ := ε
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact ⟨nat_of_decode h₁, nat_of_decode h₂⟩

private theorem decode_frameAt {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    {d : α} (h : bitDecode (α := List α) x = some as) (hd : bitDecode (α := α) [] = some d)
    (j : List Bool) : bitDecode (α := α) (frameAt j x) = some (as.getD (decodeNat j) d) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  simp only [frameAt, hb]
  generalize decodeNat j = k
  clear h hb hm
  induction hf generalizing k with
  | nil => simpa using hd
  | cons hba _ ih =>
    cases k with
    | zero => simpa using hba
    | succ k => simpa using ih k

private theorem decode_nil_list : bitDecode (α := List ℕ) [] = some [] :=
  bitDecode_bitEncode ([] : List ℕ)

private theorem dd_raw {DR : List Bool} {D : List (List ℕ)} (hD : bitDecode DR = some D)
    (u v : List Bool) : decodeNat (ddRaw DR u v) = dd D (decodeNat u) (decodeNat v) := by
  have h₁ := decode_frameAt hD decode_nil_list u
  have h₂ := decode_frameAt h₁ (bitDecode_bitEncode (0 : ℕ)) v
  exact Option.some.inj h₂

private theorem total_eq {x : List Bool} {as : List ℕ} (h : bitDecode x = some as) :
    decodeNat (total x) = as.sum := by
  simp [total, Partition.reduceToSubsetSum, h, Cslib.Complexity.Karp.encodeSS]

private theorem add2_eq (a b : List Bool) : decodeNat (add2 a b) = decodeNat a + decodeNat b := by
  have h : bitDecode (α := List ℕ) (delimit a ++ delimit b) = some [decodeNat a, decodeNat b] := by
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [show delimit a ++ delimit b = ([a, b].map delimit).flatten by simp,
      undelimitBlocks_flatten_delimit]
    rfl
  rw [add2, total_eq h]
  simp

private theorem decodeNat_one : decodeNat one = 1 := decode_encodeNat 1

private theorem decode_after_append {α : Type} [BitstringEncoding α] {x p : List Bool}
    {C : List α} {d : α} (hx : bitDecode x = some C) (hp : bitDecode p = some d) :
    bitDecode (α := List α) (afterFrame (x ++ delimit p)) = some (C ++ [d]).tail := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some C at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have ex := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  subst ex
  cases bs with
  | nil =>
    have hC : C = [] := by simpa using hm.symm
    subst hC
    rw [List.map_nil, List.flatten_nil, List.nil_append, ← List.append_nil (delimit p),
      afterFrame_delimit]
    rfl
  | cons b bs =>
    obtain ⟨c, hc, C', hC', rfl⟩ : ∃ c, bitDecode (α := α) b = some c ∧
        ∃ C', bs.mapM (bitDecode (α := α)) = some C' ∧ C = c :: C' := by
      cases h₁ : bitDecode (α := α) b <;>
        cases h₂ : bs.mapM (bitDecode (α := α)) <;> simp_all
    have he : ((b :: bs).map delimit).flatten ++ delimit p =
        delimit b ++ ((bs ++ [p]).map delimit).flatten := by simp
    rw [he, afterFrame_delimit]
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit]
    simp [hC', hp]

private theorem tagOuterRaw_eq {ER TgR eR tR : List Bool} {E : Edges} {Tg : List ℕ}
    {ε : ℕ × ℕ} {τ : ℕ} (hE : bitDecode ER = some E) (hTg : bitDecode TgR = some Tg)
    (he : bitDecode eR = some ε) (ht : bitDecode (α := ℕ) tR = some τ) :
    tagOuterRaw (delimit ER ++ TgR) eR tR =
      (decide (E.length = Tg.length) && (E.zip Tg).all fun q => tagEq ε τ q.1 q.2) := by
  simp only [tagOuterRaw, firstFrame_delimit, afterFrame_delimit]
  exact all2_decode (Q := fun ε' τ' => tagEq ε τ ε' τ') hE hTg fun e' t' ε' τ' he' ht' => by
    obtain ⟨h₁, h₂⟩ := edge_fields he
    obtain ⟨h₁', h₂'⟩ := edge_fields he'
    simp only [tagInnerRaw, firstFrame_delimit, afterFrame_delimit, nEq, h₁, h₂, h₁', h₂',
      nat_of_decode ht, nat_of_decode ht', tagEq]

private theorem tagPairsRaw_eq {ER TgR : List Bool} {E : Edges} {Tg : List ℕ}
    (hE : bitDecode ER = some E) (hTg : bitDecode TgR = some Tg) :
    tagPairsRaw ER TgR = tagPairsOk E Tg := by
  rw [tagPairsRaw, all2_decode hE hTg fun e t ε τ he ht => tagOuterRaw_eq hE hTg he ht]
  rfl

private theorem distOkRaw_eq {FR DR uR vR : List Bool} {F : Edges} {D : List (List ℕ)}
    {u v : ℕ} (hF : bitDecode FR = some F) (hD : bitDecode DR = some D)
    (hu : decodeNat uR = u) (hv : decodeNat vR = v) :
    distOkRaw FR DR uR vR = distOk F D u v := by
  have hdd := dd_raw hD
  have hstep : anyF stepRaw (delimit DR ++ (delimit uR ++ vR)) FR = F.any (stepOk D u v) :=
    anyF_decode hF fun fR f hf => by
      obtain ⟨g₁, g₂⟩ := edge_fields hf
      simp only [stepRaw, firstFrame_delimit, afterFrame_delimit, nEq, nLt, hdd, g₁, g₂, hu, hv,
        stepOk]
  have hbound : allF boundRaw (delimit DR ++ (delimit uR ++ vR)) FR = F.all (boundOk D u v) :=
    allF_decode hF fun fR f hf => by
      obtain ⟨g₁, g₂⟩ := edge_fields hf
      simp only [boundRaw, firstFrame_delimit, afterFrame_delimit, nEq, nLt, add2_eq, hdd, g₁,
        g₂, hu, hv, decodeNat_one, boundOk]
  simp only [distOkRaw, hstep, hbound, distOk, nEq, hdd, hu, hv, decodeNat_nil]

private theorem resOkRaw_eq {SR DR uR vR : List Bool} {S : List ℕ} {D : List (List ℕ)}
    {u v : ℕ} (hS : bitDecode SR = some S) (hD : bitDecode DR = some D)
    (hu : decodeNat uR = u) (hv : decodeNat vR = v) :
    resOkRaw SR DR uR vR = resOk S D u v := by
  have hdd := dd_raw hD
  have hsep : anyF sepRaw (delimit DR ++ (delimit uR ++ vR)) SR =
      S.any fun w => !decide (dd D u w = dd D w v) :=
    anyF_decode hS fun wR w hw => by
      simp only [sepRaw, firstFrame_delimit, afterFrame_delimit, nEq, hdd, nat_of_decode hw, hu,
        hv]
  simp only [resOkRaw, hsep, resOk, nEq, hu, hv]

private theorem checkParts_eq {nR ER KR TgR VR kR SR DR : List Bool} {n : ℕ} {E : Edges}
    {K : ℕ} {Tg V : List ℕ} {k : ℕ} {S : List ℕ} {D : List (List ℕ)}
    (hnR : bitDecode (α := ℕ) nR = some n) (hE : bitDecode ER = some E)
    (hKR : bitDecode (α := ℕ) KR = some K) (hTg : bitDecode TgR = some Tg)
    (hV : bitDecode VR = some V) (hkR : bitDecode (α := ℕ) kR = some k)
    (hS : bitDecode SR = some S) (hD : bitDecode DR = some D) :
    checkParts nR ER KR TgR VR kR SR DR = check n E K Tg V k S D := by
  have hn := nat_of_decode hnR
  have hK := nat_of_decode hKR
  have hk := nat_of_decode hkR
  have c1 : allF edgeWfRaw (delimit nR ++ ER) ER = E.all (edgeWf n E) :=
    allF_decode hE fun eR e he => by
      obtain ⟨h₁, h₂⟩ := edge_fields he
      have hany : anyF revRaw eR ER =
          E.any (fun f => decide (f.1 = e.2) && decide (f.2 = e.1)) :=
        anyF_decode hE fun fR f hf => by
          obtain ⟨g₁, g₂⟩ := edge_fields hf
          simp only [revRaw, nEq, g₁, g₂, h₁, h₂]
      simp only [edgeWfRaw, firstFrame_delimit, afterFrame_delimit, nLt, nEq, h₁, h₂, hn, hany,
        edgeWf]
  have c2 : nLt [] KR = decide (0 < K) := by simp only [nLt, decodeNat_nil, hK]
  have c3 : (!nLt nR KR) = !decide (n < K) := by simp only [nLt, hn, hK]
  have c4 : all2 chainRaw [] TgR (afterFrame (TgR ++ delimit (bitEncode (0 : ℕ)))) =
      chainOk Tg := by
    rw [all2_decode (Q := fun a b => decide (b < a)) hTg
      (decode_after_append hTg (bitDecode_bitEncode (0 : ℕ))) fun x y a b hx hy => by
        simp only [chainRaw, nLt, nat_of_decode hx, nat_of_decode hy]]
    rfl
  have c5 : frameCountEq nR VR = decide (V.length = n) := by rw [frameCountEq_decode hV, hn]
  have c6 : all2 succRaw [] VR (afterFrame (VR ++ delimit nR)) = succOk n V := by
    rw [all2_decode (Q := fun a b => decide (a + 1 = b)) hV (decode_after_append hV hnR)
      fun x y a b hx hy => by
        simp only [succRaw, nEq, add2_eq, decodeNat_one, nat_of_decode hx, nat_of_decode hy]]
    rfl
  have c7 : frameCountEq kR SR = decide (S.length = k) := by rw [frameCountEq_decode hS, hk]
  have c8 : (!nLt KR kR) = !decide (K < k) := by simp only [nLt, hK, hk]
  have c9 : allF ltRaw nR SR = S.all fun w => decide (w < n) :=
    allF_decode hS fun wR w hw => by simp only [ltRaw, nLt, nat_of_decode hw, hn]
  have c10 : allF distOuterRaw (delimit ER ++ (delimit DR ++ VR)) VR =
      V.all fun u => V.all fun v => distOk E D u v :=
    allF_decode hV fun uR u hu => by
      simp only [distOuterRaw, afterFrame_delimit]
      exact allF_decode hV fun vR v hv => by
        simp only [distInnerRaw, firstFrame_delimit, afterFrame_delimit]
        exact distOkRaw_eq hE hD (nat_of_decode hu) (nat_of_decode hv)
  have c11 : allF resOuterRaw (delimit SR ++ (delimit DR ++ VR)) VR =
      V.all fun u => V.all fun v => resOk S D u v :=
    allF_decode hV fun uR u hu => by
      simp only [resOuterRaw, afterFrame_delimit]
      exact allF_decode hV fun vR v hv => by
        simp only [resInnerRaw, firstFrame_delimit, afterFrame_delimit]
        exact resOkRaw_eq hS hD (nat_of_decode hu) (nat_of_decode hv)
  rw [checkParts, c1, c2, c3, tagPairsRaw_eq hE hTg, c4, c5, c6, c7, c8, c9, c10, c11]
  rfl

private theorem checkRaw_eq {x w : List Bool} {n : ℕ} {E : Edges} {K : ℕ} {Tg V : List ℕ}
    {k : ℕ} {S : List ℕ} {D : List (List ℕ)}
    (hx : bitDecode x = some ((n, E, K) : MetricDimensionInstance))
    (hw : bitDecode w = some ((Tg, V, k, S, D) : Certificate)) :
    checkRaw x w = check n E K Tg V k S D := by
  obtain ⟨hn, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hTg, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hV, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hk, hw₃⟩ := decode_pair_fields hw₂
  obtain ⟨hS, hD⟩ := decode_pair_fields hw₃
  exact checkParts_eq hn hE hK hTg hV hk hS hD

private theorem verify_of_decode {x w : List Bool} {n : ℕ} {E : Edges} {K : ℕ} {Tg V : List ℕ}
    {k : ℕ} {S : List ℕ} {D : List (List ℕ)}
    (hx : bitDecode x = some ((n, E, K) : MetricDimensionInstance))
    (hw : bitDecode w = some ((Tg, V, k, S, D) : Certificate)) :
    verify (x, w) = check n E K Tg V k S D := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := MetricDimensionInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyTotal : IsPolyTime total :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame

private theorem polyAdd2 {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => add2 (a s) (b s) :=
  (polyPack ha (hb.comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit)).comp polyTotal

private theorem polyDd {D u v : List Bool → List Bool} (hD : IsPolyTime D) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun s => ddRaw (D s) (u s) (v s) :=
  polyFrameAt hv (polyFrameAt hu hD)

private theorem polyOne : IsPolyTime fun _ : List Bool => one :=
  MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst one

private theorem polyStep : IsPolyTime fun s => stepRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hD := hF.comp hF
  have hu := (hF.comp hA).comp hF
  have hv := (hF.comp hA).comp hA
  exact combine Bool.or
    (combine Bool.and (polyNatEq (hA.comp hF) hu) (polyNatLt (polyDd hD (hA.comp hA) hv)
      (polyDd hD hu hv)))
    (combine Bool.and (polyNatEq (hA.comp hA) hu) (polyNatLt (polyDd hD (hA.comp hF) hv)
      (polyDd hD hu hv)))

private theorem polyBound : IsPolyTime fun s => boundRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hD := hF.comp hF
  have hu := (hF.comp hA).comp hF
  have hv := (hF.comp hA).comp hA
  exact combine Bool.and
    (combine Bool.or (polyNotB (polyNatEq (hA.comp hF) hu))
      (polyNotB (polyNatLt (polyAdd2 (polyDd hD (hA.comp hA) hv) polyOne) (polyDd hD hu hv))))
    (combine Bool.or (polyNotB (polyNatEq (hA.comp hA) hu))
      (polyNotB (polyNatLt (polyAdd2 (polyDd hD (hA.comp hF) hv) polyOne) (polyDd hD hu hv))))

private theorem polyDistOk {F D u v : List Bool → List Bool} (hF : IsPolyTime F)
    (hD : IsPolyTime D) (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => distOkRaw (F s) (D s) (u s) (v s) :=
  combine Bool.and
    (polyIteB (polyNatEq hu hv)
      (polyNatEq (polyDd hD hu hv) (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []))
      (polyAnyF polyStep (polyPack hD (polyPack hu hv)) hF))
    (polyAllF polyBound (polyPack hD (polyPack hu hv)) hF)

private theorem polyDistOuter : IsPolyTime fun s => distOuterRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hInner : IsPolyTime fun s => distInnerRaw (firstFrame s) (afterFrame s) :=
    polyDistOk ((hF.comp hF).comp hF) (((hF.comp hF).comp hA).comp hF) (hF.comp hA) hA
  exact polyAllF hInner (polyPack hF hA) ((hF.comp hA).comp hA)

private theorem polySep : IsPolyTime fun s => sepRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hD := hF.comp hF
  have hu := (hF.comp hA).comp hF
  have hv := (hF.comp hA).comp hA
  exact polyNotB (polyNatEq (polyDd hD hu hA) (polyDd hD hA hv))

private theorem polyResOk {S D u v : List Bool → List Bool} (hS : IsPolyTime S)
    (hD : IsPolyTime D) (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => resOkRaw (S s) (D s) (u s) (v s) :=
  combine Bool.or (polyNatEq hu hv) (polyAnyF polySep (polyPack hD (polyPack hu hv)) hS)

private theorem polyResOuter : IsPolyTime fun s => resOuterRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hInner : IsPolyTime fun s => resInnerRaw (firstFrame s) (afterFrame s) :=
    polyResOk ((hF.comp hF).comp hF) (((hF.comp hF).comp hA).comp hF) (hF.comp hA) hA
  exact polyAllF hInner (polyPack hF hA) ((hF.comp hA).comp hA)

private theorem polyEdgeWf : IsPolyTime fun s => edgeWfRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hRev : IsPolyTime fun s => revRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA)) (polyNatEq (hA.comp hA) (hF.comp hF))
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatLt (hA.comp hF) (hF.comp hF)) (polyNatLt (hA.comp hA) (hF.comp hF)))
    (polyNotB (polyNatEq (hA.comp hF) (hA.comp hA))))
    (polyNotB (polyAnyF hRev hA (hF.comp hA)))

private theorem polyTagPairs {X Y : List Bool → List Bool} (hX : IsPolyTime X)
    (hY : IsPolyTime Y) : IsPolyTime fun s => tagPairsRaw (X s) (Y s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hInner : IsPolyTime fun s => tagInnerRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNotB (combine Bool.and
      (polyNatEq (((hF.comp hA).comp hF).comp hF) ((hA.comp hF).comp hF))
      (polyNatEq (((hF.comp hA).comp hF).comp hA) ((hA.comp hF).comp hA))))
      (polyNatEq ((hF.comp hA).comp hA) (hA.comp hA))
  have hOuter : IsPolyTime fun s => tagOuterRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAll2 hInner (polyPack hF (polyPack (hA.comp hF) (hA.comp hA))) (hF.comp hF)
      (hF.comp hA)
  exact polyAll2 hOuter (polyPack hX hY) hX hY

private theorem polyCheckParts {nR ER KR TgR VR kR SR DR : List Bool → List Bool}
    (hn : IsPolyTime nR) (hE : IsPolyTime ER) (hK : IsPolyTime KR) (hTg : IsPolyTime TgR)
    (hV : IsPolyTime VR) (hk : IsPolyTime kR) (hS : IsPolyTime SR) (hD : IsPolyTime DR) :
    IsPolyTime fun s => checkParts (nR s) (ER s) (KR s) (TgR s) (VR s) (kR s) (SR s) (DR s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hc := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have hChain : IsPolyTime fun s => chainRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt (hA.comp hA) (hA.comp hF)
  have hSucc : IsPolyTime fun s => succRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatEq (polyAdd2 (hA.comp hF) polyOne) (hA.comp hA)
  have hLt : IsPolyTime fun s => ltRaw (firstFrame s) (afterFrame s) :=
    polyNatLt hA hF
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and
    (polyAllF polyEdgeWf (polyPack hn hE) hE)
    (polyNatLt (hc []) hK))
    (polyNotB (polyNatLt hn hK)))
    (polyTagPairs hE hTg))
    (polyAll2 hChain (hc []) hTg
      ((Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend hTg
        (hc (delimit (bitEncode (0 : ℕ))))).comp hA)))
    (polyFrameCountEq hn hV))
    (polyAll2 hSucc (hc []) hV
      ((Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend hV
        (hn.comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit)).comp hA)))
    (polyFrameCountEq hk hS))
    (polyNotB (polyNatLt hK hk)))
    (polyAllF hLt hn hS))
    (polyAllF polyDistOuter (polyPack hE (polyPack hD hV)) hV))
    (polyAllF polyResOuter (polyPack hS (polyPack hD hV)) hV)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hX := hF.comp hu
  have hW := hA.comp hu
  have hinst : PolyDecodable MetricDimensionInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_prod polyDecodable_nat
          (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
            (polyDecodable_list (polyDecodable_list polyDecodable_nat)))))
  have hcheck := polyCheckParts (hX.comp hF) ((hX.comp hA).comp hF) ((hX.comp hA).comp hA)
    (hW.comp hF) ((hW.comp hA).comp hF) (((hW.comp hA).comp hA).comp hF)
    ((((hW.comp hA).comp hA).comp hA).comp hF)
    ((((hW.comp hA).comp hA).comp hA).comp hA)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) hcheck
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify, checkRaw]

end Helpers

/-- **METRIC DIMENSION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem metricDimension_mem_NP :
    metricDimensionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 4, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MetricDimensionInstance) x with
  | none =>
    simp [metricDimensionDec, hx, verify_of_decode_none_left hx]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [metricDimensionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, S, hS, hres⟩
      refine ⟨bitEncode (certOf E S), ?_, ?_⟩
      · simpa using length_certOf_le hx hw S
      · rw [certOf, verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw S hS hres
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some C =>
        obtain ⟨Tg, V, k, S, D⟩ := C
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MetricDimension
