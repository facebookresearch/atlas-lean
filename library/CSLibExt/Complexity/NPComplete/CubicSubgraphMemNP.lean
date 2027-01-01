/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CubicSubgraphDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# CUBIC SUBGRAPH belongs to NP

A certificate for an instance `(n, E)` is a list `L` of edges, those of the subgraph. The check
`check n E L` asks that `(n, E)` is well formed, that `L` is nonempty and lists only entries of `E`,
and that each endpoint of an edge of `L` has exactly three distinct neighbours in `L`. Vertices are
only compared, never enumerated, since `n` is written in binary.

* `sound`: an instance with an accepted list is well formed and has a nonempty subgraph in which
  every vertex has degree `0` or `3`, the graph of the list.
* `complete`: for a well-formed instance with such a subgraph, the entries of `E` that are edges of
  the subgraph form an accepted list. This list is a sublist of `E`, so its encoding is no longer
  than that of the instance.
* `cubicSubgraph_mem_NP`: CUBIC SUBGRAPH belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CubicSubgraph

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded values -/

-- The other endpoints of the edges of `L` at `v`, one for each such edge.
private def nbrs (L : List (ℕ × ℕ)) (v : ℕ) : List ℕ :=
  L.flatMap fun e => if e.1 = v then [e.2] else if e.2 = v then [e.1] else []

-- `(n, E)` is well formed, and `L` is a nonempty list of edges of `E` each of whose endpoints has
-- exactly three distinct neighbours in `L`.
private def check (n : ℕ) (E L : List (ℕ × ℕ)) : Bool :=
  decide (E.dedup = E) &&
  (E.all fun e => decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) &&
    !decide ((e.2, e.1) ∈ E)) &&
  !L.isEmpty &&
  L.all fun e => decide (e ∈ E) && decide ((nbrs L e.1).dedup.length = 3) &&
    decide ((nbrs L e.2).dedup.length = 3)

private theorem polyRaw_check : PolyRaw fun z : CubicSubgraphInstance × List (ℕ × ℕ) =>
    check z.1.1 z.1.2 z.2 := by
  unfold check nbrs
  fun_prop

private theorem check_iff {n : ℕ} {E L : List (ℕ × ℕ)} :
    check n E L = true ↔ WellFormed (n, E) ∧ L ≠ [] ∧ ∀ e ∈ L, e ∈ E ∧
      (nbrs L e.1).dedup.length = 3 ∧ (nbrs L e.2).dedup.length = 3 := by
  simp only [check, WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, List.isEmpty_eq_false_iff, List.dedup_eq_self,
    and_assoc, ne_eq]

private theorem mem_nbrs {L : List (ℕ × ℕ)} {v y : ℕ} :
    y ∈ nbrs L v ↔ (v, y) ∈ L ∨ (y, v) ∈ L := by
  simp only [nbrs, List.mem_flatMap]
  constructor
  · rintro ⟨⟨a, b⟩, he, hy⟩
    split_ifs at hy with h₁ h₂ <;> simp_all
  · rintro (h | h)
    · exact ⟨_, h, by simp⟩
    · refine ⟨_, h, ?_⟩
      split_ifs with h₁ <;> simp_all

-- If the entries of `L` have endpoints below `n` and two vertices of `H` are adjacent exactly when
-- `L` lists them in some order, then the degree of `v` in `H` is the number of distinct neighbours
-- of `v` in `L`.
private theorem degree_eq {n : ℕ} {L : List (ℕ × ℕ)} {H : SimpleGraph (Fin n)}
    (hL : ∀ e ∈ L, e.1 < n ∧ e.2 < n)
    (hH : ∀ a b : Fin n, H.Adj a b ↔ (a.val, b.val) ∈ L ∨ (b.val, a.val) ∈ L) (v : Fin n)
    [Fintype (H.neighborSet v)] : H.degree v = (nbrs L v).dedup.length := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map Fin.valEmbedding,
    ← List.card_toFinset]
  congr 1
  ext y
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, hH, List.mem_toFinset, mem_nbrs,
    Fin.valEmbedding_apply]
  constructor
  · rintro ⟨w, h, rfl⟩
    exact h
  · intro h
    exact ⟨⟨y, h.elim (fun h => (hL _ h).2) fun h => (hL _ h).1⟩, h, rfl⟩

/-! ### Soundness and completeness -/

-- An instance with an accepted list is well formed, and the graph of the list is a nonempty
-- subgraph in which every vertex has degree `0` or `3`.
private theorem sound {n : ℕ} {E L : List (ℕ × ℕ)} (h : check n E L = true) :
    WellFormed (n, E) ∧ CubicSubgraphFeasible (n, E) := by
  classical
  obtain ⟨hw, hne, hL⟩ := check_iff.1 h
  have hE := fun e he => hw.2 e (hL e he).1
  have hadj (a b : Fin n) : (Cslib.Complexity.Karp.edgeGraph n L).Adj a b ↔
      (a.val, b.val) ∈ L ∨ (b.val, a.val) ∈ L := by
    rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, and_iff_right_iff_imp]
    rintro (h | h) rfl <;> exact (hE _ h).2.2.1 rfl
  refine ⟨hw, Cslib.Complexity.Karp.edgeGraph n L, fun a b hab => ?_, ?_, fun v => ?_⟩
  · exact (SimpleGraph.fromRel_adj _ _ _).2
      ⟨hab.ne, ((hadj a b).1 hab).imp (fun h => (hL _ h).1) fun h => (hL _ h).1⟩
  · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil L hne
    exact ⟨s(⟨e.1, (hE e he).1⟩, ⟨e.2, (hE e he).2.1⟩), (hadj _ _).2 (Or.inl he)⟩
  · rw [degree_eq (fun e he => ⟨(hE e he).1, (hE e he).2.1⟩) hadj]
    rcases (nbrs L v).eq_nil_or_concat with h | ⟨l, y, h⟩
    · simp [h]
    · have hy : y ∈ nbrs L v := by simp [h]
      exact Or.inr ((mem_nbrs.1 hy).elim (fun h => (hL _ h).2.1) fun h => (hL _ h).2.2)

-- For a well-formed instance with a nonempty subgraph in which every vertex has degree `0` or `3`,
-- the entries of `E` that are edges of the subgraph form an accepted list, a sublist of `E`.
private theorem complete {n : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E))
    (hf : CubicSubgraphFeasible (n, E)) : ∃ L : List (ℕ × ℕ), check n E L = true ∧ L.Sublist E := by
  classical
  obtain ⟨H, hle, ⟨e, he⟩, hdeg⟩ := hf
  let L := E.filter fun e => ∃ (h₁ : e.1 < n) (h₂ : e.2 < n), H.Adj ⟨e.1, h₁⟩ ⟨e.2, h₂⟩
  have hL {e : ℕ × ℕ} : e ∈ L ↔ e ∈ E ∧ ∃ (h₁ : e.1 < n) (h₂ : e.2 < n),
      H.Adj ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ := by simp [L]
  have hadj (a b : Fin n) : H.Adj a b ↔ (a.val, b.val) ∈ L ∨ (b.val, a.val) ∈ L := by
    refine ⟨fun h => ?_, ?_⟩
    · exact ((SimpleGraph.fromRel_adj _ _ _).1 (hle h)).2.imp
        (fun he => hL.2 ⟨he, a.2, b.2, h⟩) fun he => hL.2 ⟨he, b.2, a.2, h.symm⟩
    · rintro (h | h)
      · exact (hL.1 h).2.2.2
      · exact (hL.1 h).2.2.2.symm
  have h3 {a b : Fin n} (h : H.Adj a b) : (nbrs L a).dedup.length = 3 := by
    rw [← degree_eq (fun e he => ⟨(hL.1 he).2.1, (hL.1 he).2.2.1⟩) hadj]
    exact (hdeg a).resolve_left ((H.degree_pos_iff_exists_adj a).2 ⟨b, h⟩).ne'
  refine ⟨L, check_iff.2 ⟨hw, ?_, fun e he => ?_⟩, List.filter_sublist⟩
  · induction e using Sym2.ind with
    | h a b => exact ((hadj a b).1 he).elim List.ne_nil_of_mem List.ne_nil_of_mem
  · obtain ⟨heE, h₁, h₂, h⟩ := hL.1 he
    exact ⟨heE, h3 h, h3 h.symm⟩

/-! ### Membership in NP -/

/-- **CUBIC SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem cubicSubgraph_mem_NP :
    cubicSubgraphDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cE := polyCanonical_list (polyCanonical_prod cn cn)
  have dE := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (polyCanonical_prod cn cE) (polyDecodable_prod dn dE) cE dE
    (P := fun i => WellFormed i ∧ CubicSubgraphFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ h => sound h) Polynomial.X (fun ⟨n, E⟩ hi => ?_)
  · unfold cubicSubgraphDec
    cases bitDecode (α := CubicSubgraphInstance) x <;> simp
  · obtain ⟨L, hL, hs⟩ := complete hi.1 hi.2
    refine ⟨L, hL, ?_⟩
    rw [Polynomial.eval_X, Cslib.Complexity.PolyTimeKit.length_bitEncode_prod]
    have := Cslib.Complexity.PolyTimeKit.length_bitEncode_sublist hs
    dsimp only
    omega

end MetaMathlibExt.Complexity.NPComplete.CubicSubgraph
