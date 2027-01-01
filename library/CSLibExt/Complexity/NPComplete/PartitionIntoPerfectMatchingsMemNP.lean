/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# PARTITION INTO PERFECT MATCHINGS belongs to NP

An instance `(n, E, K)` has the vertices `0, …, n - 1`. A certificate is a triple `(V, B, P)` of
lists of naturals: `V` lists the vertices in order, `B[v]` gives the block of vertex `v`, and
`P[v]` gives its partner in that block. An entry past the end of `B` or `P` reads as `0`.

The verifier checks that `E` describes a simple graph on these vertices and `0 < K ≤ n`. It
compares `V` with the range of its own length and checks that length against `n`, so it never
has to enumerate a range given only its binary size. Each vertex must have a block index below
`K` and be adjacent to its partner in the same block. Each edge within a block must join mutual
partners. Thus a passing certificate gives a partition into at most `K` blocks, each inducing
a perfect matching (`check_sound`).

Conversely, in a well-formed instance with such a partition every vertex has a neighbour, so
`n ≤ 2 |E|`. For any encoding `x` of this instance, the partition and its unique partners give a
passing certificate of at most `40 (|x| + 1)²` bits (`check_complete`, `length_certificateOf_le`).
`mem_NP_of_polyRaw` handles decoding and turns the polynomial-time check into membership in NP.

The proof follows that of `conjunctiveBooleanQuery_mem_NP` in `ConjunctiveBooleanQueryMemNP.lean`
for soundness, completeness and the certificate bound. Like `MaximumLeafSpanningTreeMemNP.lean`,
the original proof checked the edge list with `GraphColoring.Verification.ok`. Its proof for the
identity coloring was adapted from `GraphColoring.Verification.complete`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchings

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded instances -/

/-- For an instance `(n, E, K)` and certificate `(V, B, P)`, check that every edge in `E` has
distinct endpoints below `n`, no edge occurs twice in either orientation, `0 < K ≤ n`, and `V`
lists `0, …, n - 1` in order. Each `v` in `V` must have `B[v] < K`, an edge to `P[v]` in either
orientation and `B[P[v]] = B[v]`. Each edge within a block must join mutual partners. Missing
entries of `B` or `P` read as `0`. -/
private def check (i : PartitionIntoPerfectMatchingsInstance) (c : List ℕ × List ℕ × List ℕ) :
    Bool :=
  let (n, E, K) := i
  let (V, B, P) := c
  let edgesOk := decide (E.dedup = E) && E.all fun e =>
    decide (e.1 < n) && (decide (e.2 < n) && (!decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ E)))
  let instanceOk := edgesOk && (decide (0 < K) && !decide (n < K))
  let verticesOk := decide (V.length = n) && decide (V = List.range V.length)
  instanceOk && verticesOk &&
    V.all (fun v => decide (B.getD v 0 < K) &&
      (decide ((v, P.getD v 0) ∈ E) || decide ((P.getD v 0, v) ∈ E)) &&
      decide (B.getD (P.getD v 0) 0 = B.getD v 0)) &&
    E.all fun e => !decide (B.getD e.1 0 = B.getD e.2 0) ||
      decide (P.getD e.1 0 = e.2) && decide (P.getD e.2 0 = e.1)

/-- **Soundness.** A passing certificate gives a well-formed instance whose vertices split into at
most `K` blocks, each inducing a perfect matching. -/
private theorem check_sound {i : PartitionIntoPerfectMatchingsInstance}
    {c : List ℕ × List ℕ × List ℕ} (h : check i c = true) :
    WellFormed i ∧ PartitionIntoPerfectMatchingsFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨V, B, P⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true, List.dedup_eq_self, Bool.or_eq_true] at h
  obtain ⟨⟨⟨hw, hVl, hrange⟩, hV⟩, hE⟩ := h
  rw [hVl] at hrange
  subst V
  have hedge := hw.1.2
  refine ⟨hw, K, le_rfl,
    fun v => ⟨B.getD v 0, (hV v (List.mem_range.2 v.isLt)).1.1⟩, fun j u hu => ?_⟩
  simp only [SimpleGraph.Subgraph.induce_verts, Set.mem_ofPred_eq] at hu
  obtain ⟨⟨-, ha⟩, hBP⟩ := hV u (List.mem_range.2 u.isLt)
  have hp : P.getD u 0 < n ∧ (u : ℕ) ≠ P.getD u 0 := by
    rcases ha with h | h
    · exact ⟨(hedge _ h).2.1, (hedge _ h).2.2.1⟩
    · exact ⟨(hedge _ h).1, Ne.symm (hedge _ h).2.2.1⟩
  refine ⟨⟨P.getD u 0, hp.1⟩, ?_, fun y hy => ?_⟩
  · beta_reduce
    rw [SimpleGraph.Subgraph.induce_adj]
    refine ⟨hu, ?_, SimpleGraph.Subgraph.top_adj.2 ((SimpleGraph.fromRel_adj _ _ _).2
      ⟨fun h => hp.2 (congrArg Fin.val h), ha⟩)⟩
    rw [Set.mem_ofPred_eq, ← hu]
    exact Fin.ext hBP
  · beta_reduce at hy
    rw [SimpleGraph.Subgraph.induce_adj] at hy
    obtain ⟨-, hyj, hadj⟩ := hy
    obtain ⟨-, hy⟩ := (SimpleGraph.fromRel_adj _ _ _).1 (SimpleGraph.Subgraph.top_adj.1 hadj)
    have hb : B.getD u 0 = B.getD y 0 := congrArg Fin.val (hu.trans hyj.symm)
    rcases hy with hy | hy
    · rcases hE _ hy with h | h
      · exact absurd hb h
      · exact Fin.ext h.1.symm
    · rcases hE _ hy with h | h
      · exact absurd hb.symm h
      · exact Fin.ext h.2.symm

/-- The certificate made of the vertex list `0, 1, …, n - 1`, the block index `c v` of each vertex
`v` and its partner `p v`. -/
private def certificateOf {n k : ℕ} (c : Fin n → Fin k) (p : Fin n → Fin n) :
    List ℕ × List ℕ × List ℕ :=
  (List.range n, List.ofFn fun v => (c v : ℕ), List.ofFn fun v => (p v : ℕ))

/-- **Completeness.** A well-formed instance with a partition `c` into at most `K` blocks in which
each vertex `v` has the partner `p v` as its only neighbour in its block passes the certificate of
`c` and `p`. -/
private theorem check_complete {i : PartitionIntoPerfectMatchingsInstance} (hw : WellFormed i)
    {k : ℕ} (hk : k ≤ i.2.2) (c : Fin i.1 → Fin k) (p : Fin i.1 → Fin i.1)
    (hp : ∀ v, c (p v) = c v ∧ (Graph i).Adj v (p v))
    (hu : ∀ v y, c y = c v → (Graph i).Adj v y → y = p v) :
    check i (certificateOf c p) = true := by
  obtain ⟨n, E, K⟩ := i
  dsimp only at c p hp hu hk ⊢
  have hB : ∀ v : Fin n, (List.ofFn fun v => (c v : ℕ)).getD v 0 = c v := by
    intro v
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have hP : ∀ v : Fin n, (List.ofFn fun v => (p v : ℕ)).getD v 0 = p v := by
    intro v
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have hadj : ∀ u v : Fin n, (Graph (n, E, K)).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ E ∨ ((v : ℕ), (u : ℕ)) ∈ E) :=
    fun u v => SimpleGraph.fromRel_adj _ _ _
  unfold certificateOf
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true, List.dedup_eq_self, Bool.or_eq_true]
  refine ⟨⟨⟨hw, by simp⟩, ?_⟩, ?_⟩
  · intro v hv
    have hv' : v < n := List.mem_range.1 hv
    obtain ⟨hpc, hpa⟩ := hp ⟨v, hv'⟩
    rw [hadj] at hpa
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hB ⟨v, hv'⟩]
      omega
    · rw [hP ⟨v, hv'⟩]
      exact hpa.2
    · rw [hP ⟨v, hv'⟩, hB, hB ⟨v, hv'⟩, hpc]
  · intro e he
    obtain ⟨h₁, h₂, h₃, -⟩ := hw.1.2 e he
    by_cases hc : c ⟨e.1, h₁⟩ = c ⟨e.2, h₂⟩
    · right
      have ha : (Graph (n, E, K)).Adj ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ :=
        (hadj _ _).2 ⟨fun h => h₃ (congrArg Fin.val h), Or.inl he⟩
      rw [hP ⟨e.1, h₁⟩, hP ⟨e.2, h₂⟩, ← hu _ _ hc.symm ha, ← hu _ _ hc ha.symm]
      exact ⟨rfl, rfl⟩
    · left
      rw [hB ⟨e.1, h₁⟩, hB ⟨e.2, h₂⟩]
      exact fun h => hc (Fin.ext h)

/-! ### Length of the certificate constructed from a partition -/

/-- If every vertex below `n` is an end of an edge of `E`, then `n ≤ 2 |E|`. -/
private theorem le_two_mul_length {n : ℕ} {E : List (ℕ × ℕ)}
    (h : ∀ v < n, ∃ e ∈ E, e.1 = v ∨ e.2 = v) : n ≤ 2 * E.length := by
  have hsub : Finset.range n ⊆ (E.flatMap fun e => [e.1, e.2]).toFinset := by
    intro v hv
    obtain ⟨e, he, hev⟩ := h v (Finset.mem_range.1 hv)
    simp only [List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨e, he, by tauto⟩
  have h₁ := Finset.card_le_card hsub
  rw [Finset.card_range] at h₁
  refine h₁.trans ((List.toFinset_card_le _).trans ?_)
  simp [List.length_flatMap, mul_comm]

/-- On an encoding `x` of an instance `(n, E, K)` with `n ≤ 2 |E|`, the certificate constructed
from block indices `c v < k ≤ n` and partners `p v < n` has at most `40 (|x| + 1)²` bits. -/
private theorem length_certificateOf_le {x : List Bool} {i : PartitionIntoPerfectMatchingsInstance}
    (hx : bitDecode x = some i) (hn : i.1 ≤ 2 * i.2.1.length) {k : ℕ} (hk : k ≤ i.1)
    (c : Fin i.1 → Fin k) (p : Fin i.1 → Fin i.1) :
    (bitEncode (certificateOf c p)).length ≤ 40 * (x.length + 1) ^ 2 := by
  obtain ⟨n, E, K⟩ := i
  have hE := decoded_middle_list_length_le hx
  dsimp only at hn hk c p hE
  have h₁ := bounded_nat_list_encode_length_le
    (List.range n) n (by simp) (fun a ha => List.mem_range.1 ha)
  have h₂ := bounded_nat_list_encode_length_le
    (List.ofFn fun v => (c v : ℕ)) n (by simp) (by
      simp only [List.mem_ofFn, forall_exists_index]
      rintro _ v rfl
      exact (c v).isLt.trans_le hk)
  have h₃ := bounded_nat_list_encode_length_le
    (List.ofFn fun v => (p v : ℕ)) n (by simp) (by
      simp only [List.mem_ofFn, forall_exists_index]
      rintro _ v rfl
      exact (p v).isLt)
  change (delimit (bitEncode (List.range n)) ++ (delimit (bitEncode (List.ofFn fun v => (c v : ℕ)))
    ++ bitEncode (List.ofFn fun v => (p v : ℕ)))).length ≤ _
  simp only [List.length_append, length_delimit]
  have hm : n ≤ 2 * x.length := hn.trans (by omega)
  have h₄ : n * (2 * n + 1) ≤ 2 * x.length * (2 * (2 * x.length) + 1) :=
    Nat.mul_le_mul hm (by omega)
  nlinarith

/-- **PARTITION INTO PERFECT MATCHINGS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem partitionIntoPerfectMatchings_mem_NP :
    partitionIntoPerfectMatchingsDec ∈ Cslib.Complexity.NP := by
  classical
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ PartitionIntoPerfectMatchingsFeasible i)
    (V := fun z => check z.1 z.2)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat))
    (polyCanonical_prod hc (polyCanonical_prod hc hc))
    (polyDecodable_prod hd (polyDecodable_prod hd hd)) ?_ ?_ (fun _ _ => check_sound)
    (Polynomial.C 40 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := PartitionIntoPerfectMatchingsInstance) x <;>
      simp [partitionIntoPerfectMatchingsDec, hx]
  · dsimp only [check]
    fun_prop
  · rintro i ⟨hw, k, hk, c, hmatch⟩
    have hm : ∀ v, ∃! y, ((⊤ : (Graph i).Subgraph).induce {u | c u = c v}).Adj v y :=
      fun v => hmatch (c v) (show v ∈ {u | c u = c v} from rfl)
    choose p hp using fun v => (hm v).exists
    have hp' : ∀ v, c (p v) = c v ∧ (Graph i).Adj v (p v) := by
      intro v
      have := hp v
      simp only [SimpleGraph.Subgraph.induce_adj, Set.mem_ofPred_eq,
        SimpleGraph.Subgraph.top_adj] at this
      exact ⟨this.2.1, this.2.2⟩
    have hu : ∀ v y, c y = c v → (Graph i).Adj v y → y = p v := by
      intro v y hy ha
      refine (hm v).unique ?_ (hp v)
      rw [SimpleGraph.Subgraph.induce_adj]
      exact ⟨rfl, hy, SimpleGraph.Subgraph.top_adj.2 ha⟩
    have hn : i.1 ≤ 2 * i.2.1.length := by
      refine le_two_mul_length fun v hv => ?_
      have ha := (hp' ⟨v, hv⟩).2
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at ha
      rcases ha.2 with h | h
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl⟩
    refine ⟨certificateOf c p, check_complete hw hk c p hp' hu, ?_⟩
    simpa using length_certificateOf_le (bitDecode_bitEncode i) hn (hk.trans hw.2.2) c p

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchings
