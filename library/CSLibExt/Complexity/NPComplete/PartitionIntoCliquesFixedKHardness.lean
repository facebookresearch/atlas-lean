/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesFixedKDefs
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.EmitEdge
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame
import CSLibExt.Computability.Complexity.Host
import Mathlib.Data.Finset.Card

/-!
# SAT reduces to PARTITION INTO CLIQUES for every fixed K ≥ 3

This module proves `satDec_polyManyOneRed_partitionIntoCliquesFixedK`: for every fixed `k ≥ 3`,
SAT (`Cslib.CookLevin.satDec`) has a polynomial-time many-one reduction to
`partitionIntoCliquesFixedKDec k`.

The reduction composes the SAT to 3-COLOR reduction `Cslib.Complexity.Karp.reduceCol` with a
polynomial-time `TM2` transducer parameterized by the fixed bound `k`. Given the unary graph
encoding `(n, es)` produced by `reduceCol` (which satisfies `3 ≤ n` and has loopless edges in
range), the transducer forms the complement graph on `{0, …, n - 1}` together with `k - 3` isolated
vertices, yielding an instance `(n + (k - 3), compEdges n es, k)` in the canonical
`MetaMathlibExt.BitstringEncoding` format.

Every isolated vertex has no incident edges in the complement graph and therefore forms its own
singleton clique in any clique partition, while the remaining `n` vertices partition into at most
`3` cliques of the complement graph if and only if the original graph is `3`-colorable. Thus the
reduction preserves acceptance for every fixed `k ≥ 3` by transforming 3-COLOR directly rather than
going through general GRAPH K-COLORABILITY.

The transducer reuses `Cslib.Complexity.DensestKSubgraph.Internal.EmitEdge` and
`Cslib.Complexity.PolynomialEncoding.UnaryNat`, and adapts the unary reading and triangular
row-walk control structure of `CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness`
(`CliquePrepare`, `CliqueRow`, `CliqueWalk`).

Sources:
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [GT15] PARTITION INTO CLIQUES, comment
  (not read; unverified).
- R. M. Karp, "Reducibility among combinatorial problems", in R. E. Miller and J. W. Thatcher
  (eds.), *Complexity of Computer Computations*, Plenum Press (1972), 85-103,
  doi:10.1007/978-1-4684-2001-2_9 (not read; unverified).
- M. R. Garey, D. S. Johnson and L. Stockmeyer, "Some simplified NP-complete graph problems",
  *Theoretical Computer Science* 1 (1976), 237-267, doi:10.1016/0304-3975(76)90059-1
  (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesFixedK

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.DensestKSubgraph.Internal
open Cslib.Complexity.SatVerifier (Sym)
open Computability (encodeNat)
open PartitionIntoCliques (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)

/-! ### Complement graph and combinatorial correctness -/

private def hasEdge (es : List (ℕ × ℕ)) (i j : ℕ) : Bool :=
  es.any fun e => (e.1 == i && e.2 == j) || (e.1 == j && e.2 == i)

private theorem hasEdge_eq_true_iff (es : List (ℕ × ℕ)) (i j : ℕ) :
    hasEdge es i j = true ↔ (i, j) ∈ es ∨ (j, i) ∈ es := by
  simp only [hasEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨a, b⟩, hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl hmem
    · exact Or.inr hmem
  · rintro (h | h)
    · exact ⟨(i, j), h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(j, i), h, Or.inr ⟨rfl, rfl⟩⟩

private theorem hasEdge_comm (es : List (ℕ × ℕ)) (i j : ℕ) :
    hasEdge es i j = hasEdge es j i := by
  apply Bool.eq_iff_iff.mpr
  rw [hasEdge_eq_true_iff, hasEdge_eq_true_iff, or_comm]

private def compRow (es : List (ℕ × ℕ)) (i : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, 0, acc => acc
  | j, d + 1, acc =>
    compRow es i (j + 1) d (if hasEdge es i j then acc else (i, j) :: acc)

private def compWalk (n : ℕ) (es : List (ℕ × ℕ)) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, acc => acc
  | i + 1, acc => compWalk n es i (compRow es i (i + 1) (n - (i + 1)) acc)

private def compEdges (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  compWalk n es n []

private theorem mem_compRow (es : List (ℕ × ℕ)) (i : ℕ) :
    ∀ (j d : ℕ) (acc : List (ℕ × ℕ)) (e : ℕ × ℕ),
      e ∈ compRow es i j d acc ↔
        e ∈ acc ∨ (e.1 = i ∧ j ≤ e.2 ∧ e.2 < j + d ∧ hasEdge es i e.2 = false)
  | j, 0, acc, e => by
    simp only [compRow, Nat.add_zero]
    exact ⟨Or.inl, fun | Or.inl h => h | Or.inr ⟨_, h1, h2, _⟩ => by omega⟩
  | j, d + 1, acc, e => by
    rw [compRow, mem_compRow es i (j + 1) d]
    by_cases h : hasEdge es i j = true
    · simp only [h, ite_true]
      constructor
      · rintro (he | ⟨rfl, h1, h2, h3⟩)
        · exact Or.inl he
        · exact Or.inr ⟨rfl, by omega, by omega, h3⟩
      · rintro (he | ⟨rfl, h1, h2, h3⟩)
        · exact Or.inl he
        · have hne : e.2 ≠ j := fun hje => by rw [hje, h] at h3; cases h3
          exact Or.inr ⟨rfl, by omega, by omega, h3⟩
    · have hf : hasEdge es i j = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ite_false, List.mem_cons]
      constructor
      · rintro ((rfl | he) | ⟨rfl, h1, h2, h3⟩)
        · exact Or.inr ⟨rfl, le_rfl, by omega, hf⟩
        · exact Or.inl he
        · exact Or.inr ⟨rfl, by omega, by omega, h3⟩
      · rintro (he | ⟨h1, h2, h3, h4⟩)
        · exact Or.inl (Or.inr he)
        · by_cases hje : e.2 = j
          · exact Or.inl (Or.inl (Prod.ext h1 hje))
          · exact Or.inr ⟨h1, by omega, by omega, h4⟩

private theorem mem_compWalk (n : ℕ) (es : List (ℕ × ℕ)) :
    ∀ (m : ℕ), m ≤ n → ∀ (acc : List (ℕ × ℕ)) (e : ℕ × ℕ),
      e ∈ compWalk n es m acc ↔
        e ∈ acc ∨ (e.1 < m ∧ e.1 < e.2 ∧ e.2 < n ∧ hasEdge es e.1 e.2 = false)
  | 0, _, acc, e => by simp [compWalk]
  | m + 1, hm, acc, e => by
    rw [compWalk, mem_compWalk n es m (by omega), mem_compRow]
    constructor
    · rintro ((he | ⟨rfl, h1, h2, h3⟩) | ⟨h1, h2, h3, h4⟩)
      · exact Or.inl he
      · exact Or.inr ⟨by omega, by omega, by omega, h3⟩
      · exact Or.inr ⟨by omega, h2, h3, h4⟩
    · rintro (he | ⟨h1, h2, h3, h4⟩)
      · exact Or.inl (Or.inl he)
      · by_cases hme : e.1 = m
        · exact Or.inl (Or.inr ⟨hme, by omega, by omega, hme ▸ h4⟩)
        · exact Or.inr ⟨by omega, h2, h3, h4⟩

private theorem mem_compEdges (n : ℕ) (es : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    e ∈ compEdges n es ↔ e.1 < e.2 ∧ e.2 < n ∧ hasEdge es e.1 e.2 = false := by
  rw [compEdges, mem_compWalk n es n le_rfl]
  simp only [List.not_mem_nil, false_or]
  exact ⟨fun ⟨_, h2, h3, h4⟩ => ⟨h2, h3, h4⟩, fun ⟨h2, h3, h4⟩ => ⟨h2.trans h3, h2, h3, h4⟩⟩

private theorem nodup_compRow (es : List (ℕ × ℕ)) (i : ℕ) :
    ∀ (j d : ℕ) (acc : List (ℕ × ℕ)),
      acc.Nodup → (∀ e ∈ acc, i < e.1 ∨ (e.1 = i ∧ e.2 < j)) →
        (compRow es i j d acc).Nodup ∧ ∀ e ∈ compRow es i j d acc, i ≤ e.1
  | _, 0, acc, hnd, hgt => ⟨hnd, fun e he => by
      rcases hgt e he with h | ⟨rfl, _⟩ <;> omega⟩
  | j, d + 1, acc, hnd, hgt => by
    rw [compRow]
    by_cases h : hasEdge es i j = true
    · simp only [h, ite_true]
      exact nodup_compRow es i (j + 1) d acc hnd (fun e he => by
        rcases hgt e he with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, by omega⟩)
    · simp only [h]
      have hnot : (i, j) ∉ acc := fun hm => by
        rcases hgt (i, j) hm with h1 | ⟨_, h2⟩ <;> omega
      exact nodup_compRow es i (j + 1) d ((i, j) :: acc) (List.nodup_cons.mpr ⟨hnot, hnd⟩)
        (fun e he => by
          rcases List.mem_cons.mp he with rfl | he
          · exact Or.inr ⟨rfl, by omega⟩
          · rcases hgt e he with h1 | ⟨h1, h2⟩
            · exact Or.inl h1
            · exact Or.inr ⟨h1, by omega⟩)

private theorem nodup_compWalk (n : ℕ) (es : List (ℕ × ℕ)) :
    ∀ (m : ℕ) (acc : List (ℕ × ℕ)),
      acc.Nodup → (∀ e ∈ acc, m ≤ e.1) → (compWalk n es m acc).Nodup
  | 0, acc, hnd, _ => hnd
  | m + 1, acc, hnd, hgt => by
    rw [compWalk]
    obtain ⟨hnd', hgt'⟩ := nodup_compRow es m (m + 1) (n - (m + 1)) acc hnd
      (fun e he => Or.inl (by have := hgt e he; omega))
    exact nodup_compWalk n es m _ hnd' hgt'

private def target (k n : ℕ) (es : List (ℕ × ℕ)) : PartitionIntoCliquesInstance :=
  (n + (k - 3), compEdges n es, k)

private theorem wellFormed_target {k n : ℕ} (hk : 3 ≤ k) (hn : 3 ≤ n) (es : List (ℕ × ℕ)) :
    WellFormed k (target k n es) := by
  refine ⟨⟨⟨nodup_compWalk n es n [] List.nodup_nil (fun _ h => absurd h List.not_mem_nil),
    fun e he => ?_⟩, ?_, ?_⟩, rfl⟩
  · dsimp only [target] at he ⊢
    obtain ⟨h1, h2, _⟩ := (mem_compEdges n es e).mp he
    refine ⟨by omega, by omega, by omega, fun hr => ?_⟩
    obtain ⟨h3, _, _⟩ := (mem_compEdges n es (e.2, e.1)).mp hr
    omega
  · dsimp only [target]; omega
  · dsimp only [target]; omega

private theorem graph_target_adj {k n : ℕ} (es : List (ℕ × ℕ))
    (u v : Fin (n + (k - 3))) :
    (Graph (target k n es)).Adj u v ↔
      u ≠ v ∧ u.val < n ∧ v.val < n ∧ hasEdge es u.val v.val = false := by
  simp only [Graph, target, edgeGraph, SimpleGraph.fromRel_adj, mem_compEdges]
  constructor
  · rintro ⟨hne, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
    · exact ⟨hne, h1.trans h2, h2, h3⟩
    · exact ⟨hne, h2, h1.trans h2, by rw [hasEdge_comm]; exact h3⟩
  · rintro ⟨hne, hu, hv, hedge⟩
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact Or.inl ⟨hlt, hv, hedge⟩
    · exact Or.inr ⟨hgt, hu, by rw [hasEdge_comm]; exact hedge⟩

private theorem feasible_target_iff {k n : ℕ} (hk : 3 ≤ k) (es : List (ℕ × ℕ)) :
    PartitionIntoCliquesFeasible (target k n es) ↔ (edgeGraph n es).Colorable 3 := by
  classical
  constructor
  · rintro ⟨m, hm, c, hc⟩
    change m ≤ k at hm
    change Fin (n + (k - 3)) → Fin m at c
    have hsame : ∀ u v : Fin (n + (k - 3)), u ≠ v → c u = c v →
        u.val < n ∧ v.val < n ∧ hasEdge es u.val v.val = false := fun u v huv heq =>
      ((graph_target_adj es u v).mp (hc (c u) rfl heq.symm huv)).2
    let iso : Fin (k - 3) → Fin m := fun r => c ⟨n + r.val, by have := r.isLt; omega⟩
    have hiso_inj : Function.Injective iso := by
      intro r₁ r₂ h
      by_contra hne
      have hvne : (⟨n + r₁.val, by have := r₁.isLt; omega⟩ : Fin (n + (k - 3))) ≠
          ⟨n + r₂.val, by have := r₂.isLt; omega⟩ := by
        intro he
        have hv := Fin.mk.inj he
        exact hne (Fin.ext (by omega))
      have hlt : n + r₁.val < n := (hsame _ _ hvne h).1
      omega
    let Siso : Finset (Fin m) := Finset.univ.image iso
    let Sorig : Finset (Fin m) :=
      Finset.univ.image (fun v : Fin n => c ⟨v.val, by have := v.isLt; omega⟩)
    have hdisj : Disjoint Sorig Siso := by
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hj₁
      obtain ⟨r, _, hcr⟩ := Finset.mem_image.mp hj₂
      have hvne : (⟨v.val, by have := v.isLt; omega⟩ : Fin (n + (k - 3))) ≠
          ⟨n + r.val, by have := r.isLt; omega⟩ := by
        intro he
        have hv := Fin.mk.inj he
        have := v.isLt
        omega
      have hlt : n + r.val < n := (hsame _ _ hvne hcr.symm).2.1
      omega
    have hcard_iso : Siso.card = k - 3 := by
      rw [Finset.card_image_of_injective _ hiso_inj, Finset.card_fin]
    have hcard_union : (Sorig ∪ Siso).card ≤ m := by
      simpa using Finset.card_le_univ (Sorig ∪ Siso)
    have hcard_orig : Sorig.card ≤ 3 := by
      rw [Finset.card_union_of_disjoint hdisj, hcard_iso] at hcard_union
      omega
    let e : Sorig ≃ Fin (Fintype.card Sorig) := Fintype.equivFin Sorig
    have hcard_coe : Fintype.card Sorig ≤ 3 := by simpa [Fintype.card_coe] using hcard_orig
    let col : Fin n → Fin 3 := fun v =>
      Fin.castLE hcard_coe (e ⟨c ⟨v.val, by have := v.isLt; omega⟩,
        Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩)
    refine ⟨SimpleGraph.Coloring.mk col fun {u v} hadj heq => ?_⟩
    have heq' : c ⟨u.val, by have := u.isLt; omega⟩ = c ⟨v.val, by have := v.isLt; omega⟩ := by
      have h1 := Fin.castLE_injective hcard_coe heq
      have h2 := e.injective h1
      exact congrArg Subtype.val h2
    have huv : (⟨u.val, by have := u.isLt; omega⟩ : Fin (n + (k - 3))) ≠
        ⟨v.val, by have := v.isLt; omega⟩ := fun h => hadj.ne (Fin.ext (Fin.mk.inj h))
    have hno := (hsame _ _ huv heq').2.2
    obtain ⟨-, hmem⟩ := (SimpleGraph.fromRel_adj _ _ _).mp hadj
    have htrue := (hasEdge_eq_true_iff es u.val v.val).mpr hmem
    rw [htrue] at hno
    cases hno
  · rintro ⟨C⟩
    refine ⟨k, le_rfl, fun v : Fin (n + (k - 3)) =>
      if h : v.val < n then ⟨(C ⟨v.val, h⟩).val, by have := (C ⟨v.val, h⟩).isLt; omega⟩
      else ⟨3 + (v.val - n), by have := v.isLt; omega⟩, fun j u hu v hv huv => ?_⟩
    simp only [Set.mem_ofPred_eq] at hu hv
    rw [show (Graph (target k n es)).Adj u v ↔
        u ≠ v ∧ u.val < n ∧ v.val < n ∧ hasEdge es u.val v.val = false from
      graph_target_adj es u v]
    by_cases hun : u.val < n <;> by_cases hvn : v.val < n
    · refine ⟨huv, hun, hvn, ?_⟩
      apply Bool.eq_false_iff.mpr
      intro htrue
      have hmem := (hasEdge_eq_true_iff es u.val v.val).mp htrue
      have hadj : (edgeGraph n es).Adj ⟨u.val, hun⟩ ⟨v.val, hvn⟩ :=
        (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun h => huv (Fin.ext (Fin.mk.inj h)), hmem⟩
      have hcu : C ⟨u.val, hun⟩ = C ⟨v.val, hvn⟩ := by
        have hval := congrArg Fin.val (hu.trans hv.symm)
        simp only [hun, hvn, dite_true] at hval
        exact Fin.ext hval
      exact C.valid hadj hcu
    · have hval := congrArg Fin.val (hu.trans hv.symm)
      simp only [hun, hvn, dite_true, dite_false] at hval
      have := (C ⟨u.val, hun⟩).isLt
      omega
    · have hval := congrArg Fin.val (hu.trans hv.symm)
      simp only [hun, hvn, dite_true, dite_false] at hval
      have := (C ⟨v.val, hvn⟩).isLt
      omega
    · have hval := congrArg Fin.val (hu.trans hv.symm)
      simp only [hun, hvn, dite_false] at hval
      exact absurd (Fin.ext (by omega)) huv

private theorem partitionIntoCliquesFixedKDec_target {k n : ℕ} (hk : 3 ≤ k) (hn : 3 ≤ n)
    {es : List (ℕ × ℕ)} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    partitionIntoCliquesFixedKDec k (bitEncode (target k n es)) = col3Dec (encodeE n es) := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true]
  simp only [partitionIntoCliquesFixedKDec, bitDecode_bitEncode, decide_eq_true_eq,
    wellFormed_target hk hn es, true_and, and_iff_right hb, feasible_target_iff hk es]

private theorem reduceCol_range_three (x : List Bool) :
    ∃ n es, reduceCol x = encodeE n es ∧ 3 ≤ n ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n := by
  unfold reduceCol
  split
  · rename_i φ _
    refine ⟨_, _, rfl, (colGood_colSt φ).three_le, fun e he => ?_⟩
    have h := (colGood_colSt φ).em_lt e (List.mem_reverse.mp he)
    exact ⟨h.1, h.2.1⟩
  · exact ⟨4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], rfl, by decide, by decide⟩

/-! ### Bit-level specification of the transducer -/

private def hasEdgeBits (i j : ℕ) (x : List Bool) : Bool :=
  match h₁ : readUnaryLength x with
  | none => false
  | some (u, r) =>
    match h₂ : readUnaryLength r with
    | none => false
    | some (v, r') =>
      have : r'.length < x.length :=
        (length_lt_of_readUnaryLength h₂).trans (length_lt_of_readUnaryLength h₁)
      if (u == i && v == j) || (u == j && v == i) then true
      else hasEdgeBits i j r'
termination_by x.length

private theorem hasEdgeBits_nil (i j : ℕ) : hasEdgeBits i j [] = false := by
  unfold hasEdgeBits
  simp [readUnaryLength]

private theorem hasEdgeBits_of_none₁ {i j : ℕ} {x : List Bool}
    (h : readUnaryLength x = none) : hasEdgeBits i j x = false := by
  rw [hasEdgeBits]
  split <;> simp_all

private theorem hasEdgeBits_of_none₂ {i j u : ℕ} {x r : List Bool}
    (h₁ : readUnaryLength x = some (u, r)) (h₂ : readUnaryLength r = none) :
    hasEdgeBits i j x = false := by
  rw [hasEdgeBits]
  split
  · simp_all
  · rename_i u' r₁ h₁'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h₁'.symm.trans h₁))
    split <;> simp_all

private theorem hasEdgeBits_of_some {i j u v : ℕ} {x r r' : List Bool}
    (h₁ : readUnaryLength x = some (u, r)) (h₂ : readUnaryLength r = some (v, r')) :
    hasEdgeBits i j x =
      if (u == i && v == j) || (u == j && v == i) then true else hasEdgeBits i j r' := by
  rw [hasEdgeBits]
  split
  · simp_all
  · rename_i u' r₁ h₁'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h₁'.symm.trans h₁))
    split
    · simp_all
    · rename_i v' r₂ h₂'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h₂'.symm.trans h₂))
      rfl

private theorem hasEdgeBits_edgeBits (i j : ℕ) :
    ∀ es : List (ℕ × ℕ), hasEdgeBits i j (edgeBits es) = hasEdge es i j
  | [] => hasEdgeBits_nil i j
  | (u, v) :: es => by
    have hx : edgeBits ((u, v) :: es) =
        List.replicate u true ++ false :: (List.replicate v true ++ false :: edgeBits es) := by
      simp [edgeBits, List.append_assoc]
    rw [hx, hasEdgeBits_of_some (readUnaryLength_replicate u _) (readUnaryLength_replicate v _),
      hasEdgeBits_edgeBits i j es]
    by_cases h : ((u == i && v == j) || (u == j && v == i)) = true <;> simp [hasEdge, h]

private def rowBits (e : List Bool) (i : ℕ) : ℕ → ℕ → List Bool → List Bool
  | _, 0, out => out
  | j, d + 1, out =>
    rowBits e i (j + 1) d (if hasEdgeBits i j e then out else delimit (bitEncode (i, j)) ++ out)

private def walkBits (n : ℕ) (e : List Bool) : ℕ → List Bool → List Bool
  | 0, out => out
  | i + 1, out => walkBits n e i (rowBits e i (i + 1) (n - (i + 1)) out)

private def convF (k : ℕ) (x : List Bool) : List Bool :=
  match readUnaryLength x with
  | none => []
  | some (n, rest) =>
    delimit (encodeNat (n + (k - 3))) ++ (delimit (walkBits n rest n []) ++ encodeNat k)

private theorem rowBits_edgeBits (es : List (ℕ × ℕ)) (i : ℕ) :
    ∀ (j d : ℕ) (acc : List (ℕ × ℕ)),
      rowBits (edgeBits es) i j d (bitEncode acc) = bitEncode (compRow es i j d acc)
  | _, 0, _ => rfl
  | j, d + 1, acc => by
    rw [rowBits, compRow, hasEdgeBits_edgeBits]
    cases hasEdge es i j
    · exact rowBits_edgeBits es i (j + 1) d ((i, j) :: acc)
    · exact rowBits_edgeBits es i (j + 1) d acc

private theorem walkBits_edgeBits (n : ℕ) (es : List (ℕ × ℕ)) :
    ∀ (m : ℕ) (acc : List (ℕ × ℕ)),
      walkBits n (edgeBits es) m (bitEncode acc) = bitEncode (compWalk n es m acc)
  | 0, _ => rfl
  | m + 1, acc => by
    rw [walkBits, compWalk, rowBits_edgeBits, walkBits_edgeBits]

private theorem convF_encodeE (k n : ℕ) (es : List (ℕ × ℕ)) :
    convF k (encodeE n es) = bitEncode (target k n es) := by
  rw [encodeE_eq, convF, readUnaryLength_replicate]
  dsimp only
  have hw : walkBits n (edgeBits es) n [] = bitEncode (compEdges n es) :=
    walkBits_edgeBits n es n []
  rw [hw]
  rfl

private theorem length_delimit_pair_le (i j n : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    (delimit (bitEncode (i, j))).length ≤ 6 * n + 3 := by
  have h1 := (EmitSS.encodeNat_length_le i).trans hi
  have h2 := (EmitSS.encodeNat_length_le j).trans hj
  change (delimit (delimit (encodeNat i) ++ encodeNat j)).length ≤ _
  rw [length_delimit, List.length_append, length_delimit]
  omega

private theorem rowBits_length_le (e : List Bool) (n i : ℕ) (hi : i ≤ n) :
    ∀ (j d : ℕ) (out : List Bool), j + d ≤ n →
      (rowBits e i j d out).length ≤ out.length + d * (6 * n + 3)
  | _, 0, _, _ => by simp [rowBits]
  | j, d + 1, out, hjd => by
    rw [rowBits]
    have hih := rowBits_length_le e n i hi (j + 1) d
      (if hasEdgeBits i j e then out else delimit (bitEncode (i, j)) ++ out) (by omega)
    have hstep : (if hasEdgeBits i j e then out else delimit (bitEncode (i, j)) ++ out).length ≤
        out.length + (6 * n + 3) := by
      split_ifs
      · omega
      · rw [List.length_append]
        have := length_delimit_pair_le i j n hi (by omega)
        omega
    rw [Nat.succ_mul]
    omega

private theorem walkBits_length_le (n : ℕ) (e : List Bool) :
    ∀ (m : ℕ) (out : List Bool), m ≤ n →
      (walkBits n e m out).length ≤ out.length + m * n * (6 * n + 3)
  | 0, _, _ => by simp [walkBits]
  | m + 1, out, hm => by
    rw [walkBits]
    have h1 := rowBits_length_le e n m (by omega) (m + 1) (n - (m + 1)) out (by omega)
    have h2 := walkBits_length_le n e m (rowBits e m (m + 1) (n - (m + 1)) out) (by omega)
    have hsub : (n - (m + 1)) * (6 * n + 3) ≤ n * (6 * n + 3) :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have hmul : (m + 1) * n * (6 * n + 3) = m * n * (6 * n + 3) + n * (6 * n + 3) := by ring
    omega

/-! ### Sub-machine 1: scanning an edge-bit stream for `(i, j)` or `(j, i)` -/

private inductive ScanK | E | E2 | I | J | U | V | t1 | t2
  deriving DecidableEq

private instance instFintypeScanK : Fintype ScanK :=
  Fintype.ofList [.E, .E2, .I, .J, .U, .V, .t1, .t2] (by intro k; cases k <;> decide)

@[reducible] private def ScanΓ : ScanK → Type
  | .E | .E2 => Bool
  | _ => Sym

private instance instFintypeScanΓ (k : ScanK) : Fintype (ScanΓ k) := by
  cases k <;> infer_instance

private inductive CmpPair | ui | vj | uj | vi
  deriving DecidableEq

private inductive ScanExit | cont | hit | miss
  deriving DecidableEq

private inductive ScanLab
  | step | rdU | rdV
  | cmp (c : CmpPair) | cmp1 (c : CmpPair) (o : Ordering) | cmp2 (c : CmpPair) (o : Ordering)
  | clU (ex : ScanExit) | clV (ex : ScanExit)
  | rest (hit : Bool) | done (hit : Bool)
  deriving DecidableEq

private instance instFintypeScanLab : Fintype ScanLab :=
  Fintype.ofList
    ([.step, .rdU, .rdV, .clU .cont, .clU .hit, .clU .miss, .clV .cont, .clV .hit, .clV .miss,
      .rest false, .rest true, .done false, .done true] ++
      ([CmpPair.ui, .vj, .uj, .vi].flatMap fun c =>
        [.cmp c, .cmp1 c .lt, .cmp1 c .eq, .cmp1 c .gt, .cmp2 c .lt, .cmp2 c .eq, .cmp2 c .gt]))
    (by
      intro l
      cases l with
      | cmp c => cases c <;> decide
      | cmp1 c o | cmp2 c o => cases c <;> cases o <;> decide
      | clU ex | clV ex => cases ex <;> decide
      | rest b | done b => cases b <;> decide
      | _ => decide)

private def cmpNext : CmpPair → Ordering → ScanLab
  | .ui, .eq => .cmp .vj
  | .ui, _ => .cmp .uj
  | .vj, .eq => .clU .hit
  | .vj, _ => .cmp .uj
  | .uj, .eq => .cmp .vi
  | .uj, _ => .clU .cont
  | .vi, .eq => .clU .hit
  | .vi, _ => .clU .cont

private def exitNext : ScanExit → ScanLab
  | .cont => .step
  | .hit => .rest true
  | .miss => .rest false

private def readEdgeNum (dst : ScanK) (u : ScanΓ dst) (self next : ScanLab) :
    TM2.Stmt ScanΓ ScanLab Bool :=
  .peek .E (fun _ o => o.isSome) <| .branch id
    (.pop .E (fun _ o => o.getD false) <| .branch id
      (.push .E2 (fun _ => true) <| .push dst (fun _ => u) <| .goto fun _ => self)
      (.push .E2 (fun _ => false) <| .goto fun _ => next))
    (.goto fun _ => .clU .miss)

private def scanProg : ScanLab → TM2.Stmt ScanΓ ScanLab Bool
  | .step => .peek .E (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .rdU) (.goto fun _ => .rest false)
  | .rdU => readEdgeNum .U EmitSS.U .rdU .rdV
  | .rdV => readEdgeNum .V EmitSS.U .rdV (.cmp .ui)
  | .cmp .ui => cmpStep .U .I .t1 .t2 EmitSS.U EmitSS.U (.cmp .ui)
      (.cmp1 .ui .lt) (.cmp1 .ui .eq) (.cmp1 .ui .gt)
  | .cmp .vj => cmpStep .V .J .t1 .t2 EmitSS.U EmitSS.U (.cmp .vj)
      (.cmp1 .vj .lt) (.cmp1 .vj .eq) (.cmp1 .vj .gt)
  | .cmp .uj => cmpStep .U .J .t1 .t2 EmitSS.U EmitSS.U (.cmp .uj)
      (.cmp1 .uj .lt) (.cmp1 .uj .eq) (.cmp1 .uj .gt)
  | .cmp .vi => cmpStep .V .I .t1 .t2 EmitSS.U EmitSS.U (.cmp .vi)
      (.cmp1 .vi .lt) (.cmp1 .vi .eq) (.cmp1 .vi .gt)
  | .cmp1 .ui o => xfer .t1 [⟨.U, EmitSS.U⟩] (.cmp1 .ui o) (.cmp2 .ui o)
  | .cmp1 .vj o => xfer .t1 [⟨.V, EmitSS.U⟩] (.cmp1 .vj o) (.cmp2 .vj o)
  | .cmp1 .uj o => xfer .t1 [⟨.U, EmitSS.U⟩] (.cmp1 .uj o) (.cmp2 .uj o)
  | .cmp1 .vi o => xfer .t1 [⟨.V, EmitSS.U⟩] (.cmp1 .vi o) (.cmp2 .vi o)
  | .cmp2 .ui o => xfer .t2 [⟨.I, EmitSS.U⟩] (.cmp2 .ui o) (cmpNext .ui o)
  | .cmp2 .vj o => xfer .t2 [⟨.J, EmitSS.U⟩] (.cmp2 .vj o) (cmpNext .vj o)
  | .cmp2 .uj o => xfer .t2 [⟨.J, EmitSS.U⟩] (.cmp2 .uj o) (cmpNext .uj o)
  | .cmp2 .vi o => xfer .t2 [⟨.I, EmitSS.U⟩] (.cmp2 .vi o) (cmpNext .vi o)
  | .clU ex => xfer .U [] (.clU ex) (.clV ex)
  | .clV ex => xfer .V [] (.clV ex) (exitNext ex)
  | .rest hit => moveB .E2 .E some id (.rest hit) (.done hit)
  | .done _ => .halt

private def scanSt (x p : List Bool) (i j u v : ℕ) : (k : ScanK) → List (ScanΓ k)
  | .E => x
  | .E2 => p.reverse
  | .I => cnt EmitSS.U i
  | .J => cnt EmitSS.U j
  | .U => cnt EmitSS.U u
  | .V => cnt EmitSS.U v
  | .t1 | .t2 => []

private theorem scan_rdU_some (u : ℕ) (r : List Bool) :
    ∀ (p : List Bool) (acc i j v : ℕ) (w : Bool),
      Run scanProg (u + 1) ⟨some .rdU, w, scanSt (List.replicate u true ++ false :: r) p i j acc v⟩
        ⟨some .rdV, false, scanSt r (p ++ List.replicate u true ++ [false]) i j (acc + u) v⟩ := by
  induction u with
  | zero =>
    intro p acc i j v w
    apply Run.single
    simp only [scanProg, readEdgeNum, TM2.stepAux, scanSt, List.replicate_zero, List.nil_append,
      List.head?_cons, Option.isSome_some, id_eq, Bool.cond_true, List.tail_cons, Option.getD_some,
      Bool.cond_false, Nat.add_zero]
    congr 1
    funext k
    cases k <;> simp [scanSt, List.reverse_append]
  | succ u ih =>
    intro p acc i j v w
    have hstep : TM2.step scanProg
        ⟨some .rdU, w, scanSt (List.replicate (u + 1) true ++ false :: r) p i j acc v⟩ =
        some ⟨some .rdU, true,
          scanSt (List.replicate u true ++ false :: r) (p ++ [true]) i j (acc + 1) v⟩ := by
      simp only [TM2.step, scanProg, readEdgeNum, TM2.stepAux, scanSt, List.replicate_succ,
        List.cons_append, List.head?_cons, Option.isSome_some, id_eq, Bool.cond_true,
        List.tail_cons, Option.getD_some]
      congr 2
      funext k
      cases k <;> simp [scanSt, cnt_succ]
    have hrest := ih (p ++ [true]) (acc + 1) i j v true
    have hEq : p ++ [true] ++ List.replicate u true ++ [false] =
        p ++ List.replicate (u + 1) true ++ [false] := by
      simp [List.replicate_succ, List.append_assoc]
    have hAdd : acc + 1 + u = acc + (u + 1) := by omega
    rw [hEq, hAdd] at hrest
    exact (Run.head hstep hrest).of_eq (by omega)

private theorem scan_rdU_none (x : List Bool) (hx : readUnaryLength x = none) :
    ∀ (p : List Bool) (acc i j v : ℕ) (w : Bool),
      ∃ w', Run scanProg (x.length + 1) ⟨some .rdU, w, scanSt x p i j acc v⟩
        ⟨some (.clU .miss), w', scanSt [] (p ++ x) i j (acc + x.length) v⟩ := by
  induction x with
  | nil =>
    intro p acc i j v w
    refine ⟨false, Run.single ?_⟩
    simp [scanProg, readEdgeNum, TM2.stepAux, scanSt]
  | cons b r ih =>
    intro p acc i j v w
    cases b with
    | false => simp [readUnaryLength] at hx
    | true =>
      have hr : readUnaryLength r = none := by simpa [readUnaryLength] using hx
      have hstep : TM2.step scanProg ⟨some .rdU, w, scanSt (true :: r) p i j acc v⟩ =
          some ⟨some .rdU, true, scanSt r (p ++ [true]) i j (acc + 1) v⟩ := by
        simp only [TM2.step, scanProg, readEdgeNum, TM2.stepAux, scanSt, List.head?_cons,
          Option.isSome_some, id_eq, Bool.cond_true, List.tail_cons, Option.getD_some]
        congr 2
        funext k
        cases k <;> simp [scanSt, cnt_succ]
      obtain ⟨w', hrest⟩ := ih hr (p ++ [true]) (acc + 1) i j v true
      have hEq : p ++ [true] ++ r = p ++ true :: r := by simp [List.append_assoc]
      have hAdd : acc + 1 + r.length = acc + (true :: r).length := by simp; omega
      rw [hEq, hAdd] at hrest
      exact ⟨w', (Run.head hstep hrest).of_eq (by simp)⟩

private theorem scan_rdV_some (v : ℕ) (r : List Bool) :
    ∀ (p : List Bool) (i j u acc : ℕ) (w : Bool),
      Run scanProg (v + 1) ⟨some .rdV, w, scanSt (List.replicate v true ++ false :: r) p i j u acc⟩
        ⟨some (.cmp .ui), false,
          scanSt r (p ++ List.replicate v true ++ [false]) i j u (acc + v)⟩ := by
  induction v with
  | zero =>
    intro p i j u acc w
    apply Run.single
    simp only [scanProg, readEdgeNum, TM2.stepAux, scanSt, List.replicate_zero, List.nil_append,
      List.head?_cons, Option.isSome_some, id_eq, Bool.cond_true, List.tail_cons, Option.getD_some,
      Bool.cond_false, Nat.add_zero]
    congr 1
    funext k
    cases k <;> simp [scanSt, List.reverse_append]
  | succ v ih =>
    intro p i j u acc w
    have hstep : TM2.step scanProg
        ⟨some .rdV, w, scanSt (List.replicate (v + 1) true ++ false :: r) p i j u acc⟩ =
        some ⟨some .rdV, true,
          scanSt (List.replicate v true ++ false :: r) (p ++ [true]) i j u (acc + 1)⟩ := by
      simp only [TM2.step, scanProg, readEdgeNum, TM2.stepAux, scanSt, List.replicate_succ,
        List.cons_append, List.head?_cons, Option.isSome_some, id_eq, Bool.cond_true,
        List.tail_cons, Option.getD_some]
      congr 2
      funext k
      cases k <;> simp [scanSt, cnt_succ]
    have hrest := ih (p ++ [true]) i j u (acc + 1) true
    have hEq : p ++ [true] ++ List.replicate v true ++ [false] =
        p ++ List.replicate (v + 1) true ++ [false] := by
      simp [List.replicate_succ, List.append_assoc]
    have hAdd : acc + 1 + v = acc + (v + 1) := by omega
    rw [hEq, hAdd] at hrest
    exact (Run.head hstep hrest).of_eq (by omega)

private theorem scan_rdV_none (x : List Bool) (hx : readUnaryLength x = none) :
    ∀ (p : List Bool) (i j u acc : ℕ) (w : Bool),
      ∃ w', Run scanProg (x.length + 1) ⟨some .rdV, w, scanSt x p i j u acc⟩
        ⟨some (.clU .miss), w', scanSt [] (p ++ x) i j u (acc + x.length)⟩ := by
  induction x with
  | nil =>
    intro p i j u acc w
    refine ⟨false, Run.single ?_⟩
    simp [scanProg, readEdgeNum, TM2.stepAux, scanSt]
  | cons b r ih =>
    intro p i j u acc w
    cases b with
    | false => simp [readUnaryLength] at hx
    | true =>
      have hr : readUnaryLength r = none := by simpa [readUnaryLength] using hx
      have hstep : TM2.step scanProg ⟨some .rdV, w, scanSt (true :: r) p i j u acc⟩ =
          some ⟨some .rdV, true, scanSt r (p ++ [true]) i j u (acc + 1)⟩ := by
        simp only [TM2.step, scanProg, readEdgeNum, TM2.stepAux, scanSt, List.head?_cons,
          Option.isSome_some, id_eq, Bool.cond_true, List.tail_cons, Option.getD_some]
        congr 2
        funext k
        cases k <;> simp [scanSt, cnt_succ]
      obtain ⟨w', hrest⟩ := ih hr (p ++ [true]) i j u (acc + 1) true
      have hEq : p ++ [true] ++ r = p ++ true :: r := by simp [List.append_assoc]
      have hAdd : acc + 1 + r.length = acc + (true :: r).length := by simp; omega
      rw [hEq, hAdd] at hrest
      exact ⟨w', (Run.head hstep hrest).of_eq (by simp)⟩

private theorem scan_clear_run (ex : ScanExit) (x p : List Bool) (i j u v : ℕ) (w : Bool) :
    Run scanProg (u + v + 2) ⟨some (.clU ex), w, scanSt x p i j u v⟩
      ⟨some (exitNext ex), false, scanSt x p i j 0 0⟩ := by
  have r₁ := xfer_run (M := scanProg) (self := .clU ex) (next := .clV ex)
    rfl (by simp) (by simp) EmitSS.U u w (scanSt x p i j u v) rfl
  have h₁ : addU [] u (update (scanSt x p i j u v) ScanK.U []) = scanSt x p i j 0 v := by
    funext k
    cases k <;> simp [addU, scanSt]
  rw [h₁] at r₁
  have r₂ := xfer_run (M := scanProg) (self := .clV ex) (next := exitNext ex)
    rfl (by simp) (by simp) EmitSS.U v false (scanSt x p i j 0 v) rfl
  have h₂ : addU [] v (update (scanSt x p i j 0 v) ScanK.V []) = scanSt x p i j 0 0 := by
    funext k
    cases k <;> simp [addU, scanSt]
  rw [h₂] at r₂
  exact (r₁.trans r₂).of_eq (by omega)

private theorem scan_rest_run (hit : Bool) (x p : List Bool) (i j : ℕ) (w : Bool) :
    ∃ w', Run scanProg (p.length + 1) ⟨some (.rest hit), w, scanSt x p i j 0 0⟩
      ⟨some (.done hit), w', scanSt (p ++ x) [] i j 0 0⟩ := by
  obtain ⟨w', S', hr, hE2, hE, hfr⟩ := moveB_run (M := scanProg) (self := .rest hit)
    (next := .done hit) (a := .E2) (b := .E) (d := some) (g := id) rfl (by decide)
    p.reverse p.reverse [] w (scanSt x p i j 0 0) (by simp [scanSt]) rfl rfl
  have hS' : S' = scanSt (p ++ x) [] i j 0 0 := by
    funext k
    cases k with
    | E => simpa [scanSt] using hE
    | E2 => exact hE2
    | _ => exact hfr _ (by decide) (by decide)
  rw [hS', List.length_reverse] at hr
  exact ⟨w', hr⟩

private theorem cmp_le (a b : ℕ) :
    3 * min a b + 3 + (if a = b then 0 else 1) ≤ 3 * a + 4 := by
  have := Nat.min_le_left a b
  split_ifs <;> omega

private theorem scan_cmp_run (x p : List Bool) (i j u v : ℕ) (w : Bool) :
    RunLe scanProg (6 * u + 6 * v + 16) ⟨some (.cmp .ui), w, scanSt x p i j u v⟩
      ⟨some (.clU (if (u == i && v == j) || (u == j && v == i) then .hit else .cont)),
        false, scanSt x p i j u v⟩ := by
  let S := scanSt x p i j u v
  have r_ui := (cmp_run (M := scanProg) (self := .cmp .ui) (r := ScanLab.cmp1 .ui)
    (rB := ScanLab.cmp2 .ui) (out := cmpNext .ui)
    rfl (fun _ => rfl) (fun _ => rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) u i w S rfl rfl rfl rfl).le (cmp_le u i)
  have r_vj := fun w' => (cmp_run (M := scanProg) (self := .cmp .vj) (r := ScanLab.cmp1 .vj)
    (rB := ScanLab.cmp2 .vj) (out := cmpNext .vj)
    rfl (fun _ => rfl) (fun _ => rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) v j w' S rfl rfl rfl rfl).le (cmp_le v j)
  have r_uj := fun w' => (cmp_run (M := scanProg) (self := .cmp .uj) (r := ScanLab.cmp1 .uj)
    (rB := ScanLab.cmp2 .uj) (out := cmpNext .uj)
    rfl (fun _ => rfl) (fun _ => rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) u j w' S rfl rfl rfl rfl).le (cmp_le u j)
  have r_vi := fun w' => (cmp_run (M := scanProg) (self := .cmp .vi) (r := ScanLab.cmp1 .vi)
    (rB := ScanLab.cmp2 .vi) (out := cmpNext .vi)
    rfl (fun _ => rfl) (fun _ => rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) v i w' S rfl rfl rfl rfl).le (cmp_le v i)
  have second_check (w' : Bool) :
      RunLe scanProg (3 * u + 3 * v + 8) ⟨some (.cmp .uj), w', S⟩
        ⟨some (.clU (if u == j && v == i then .hit else .cont)), Flag.tag false, S⟩ := by
    cases h_uj : compare u j with
    | eq =>
      have huj : u = j := Nat.compare_eq_eq.mp h_uj
      have r1 := r_uj w'
      rw [h_uj] at r1
      cases h_vi : compare v i with
      | eq =>
        have hvi : v = i := Nat.compare_eq_eq.mp h_vi
        have r2 := r_vi (Flag.tag false)
        rw [h_vi] at r2
        simp only [huj, hvi, beq_self_eq_true, Bool.and_self, ite_true]
        exact (r1.trans r2).mono (by omega)
      | lt =>
        have hvi : v ≠ i := (Nat.compare_eq_lt.mp h_vi).ne
        have r2 := r_vi (Flag.tag false)
        rw [h_vi] at r2
        simp only [huj, beq_self_eq_true, Bool.true_and, beq_iff_eq, hvi, ite_false]
        exact (r1.trans r2).mono (by omega)
      | gt =>
        have hvi : v ≠ i := (Nat.compare_eq_gt.mp h_vi).ne'
        have r2 := r_vi (Flag.tag false)
        rw [h_vi] at r2
        simp only [huj, beq_self_eq_true, Bool.true_and, beq_iff_eq, hvi, ite_false]
        exact (r1.trans r2).mono (by omega)
    | lt =>
      have huj : u ≠ j := (Nat.compare_eq_lt.mp h_uj).ne
      have r1 := r_uj w'
      rw [h_uj] at r1
      simp only [beq_iff_eq, Bool.and_eq_true, huj, false_and, ite_false]
      exact r1.mono (by omega)
    | gt =>
      have huj : u ≠ j := (Nat.compare_eq_gt.mp h_uj).ne'
      have r1 := r_uj w'
      rw [h_uj] at r1
      simp only [beq_iff_eq, Bool.and_eq_true, huj, false_and, ite_false]
      exact r1.mono (by omega)
  change RunLe scanProg (6 * u + 6 * v + 16) ⟨some (.cmp .ui), w, S⟩
    ⟨some (.clU (if (u == i && v == j) || (u == j && v == i) then .hit else .cont)),
      Flag.tag false, S⟩
  cases h_ui : compare u i with
  | eq =>
    have hui : (u == i) = true := beq_iff_eq.mpr (Nat.compare_eq_eq.mp h_ui)
    rw [h_ui] at r_ui
    cases h_vj : compare v j with
    | eq =>
      have hvj : (v == j) = true := beq_iff_eq.mpr (Nat.compare_eq_eq.mp h_vj)
      have r2 := r_vj (Flag.tag false)
      rw [h_vj] at r2
      simp only [hui, hvj, Bool.and_self, Bool.true_or, ite_true]
      exact (r_ui.trans r2).mono (by omega)
    | lt =>
      have hvj : (v == j) = false := beq_eq_false_iff_ne.mpr (Nat.compare_eq_lt.mp h_vj).ne
      have r2 := r_vj (Flag.tag false)
      rw [h_vj] at r2
      simp only [hui, hvj, Bool.true_and, Bool.false_or]
      exact ((r_ui.trans r2).trans (second_check (Flag.tag false))).mono (by omega)
    | gt =>
      have hvj : (v == j) = false := beq_eq_false_iff_ne.mpr (Nat.compare_eq_gt.mp h_vj).ne'
      have r2 := r_vj (Flag.tag false)
      rw [h_vj] at r2
      simp only [hui, hvj, Bool.true_and, Bool.false_or]
      exact ((r_ui.trans r2).trans (second_check (Flag.tag false))).mono (by omega)
  | lt =>
    have hui : u ≠ i := (Nat.compare_eq_lt.mp h_ui).ne
    rw [h_ui] at r_ui
    simp only [beq_eq_false_iff_ne.mpr hui, Bool.false_and, Bool.false_or]
    exact (r_ui.trans (second_check (Flag.tag false))).mono (by omega)
  | gt =>
    have hui : u ≠ i := (Nat.compare_eq_gt.mp h_ui).ne'
    rw [h_ui] at r_ui
    simp only [beq_eq_false_iff_ne.mpr hui, Bool.false_and, Bool.false_or]
    exact (r_ui.trans (second_check (Flag.tag false))).mono (by omega)

private theorem scan_run_aux (i j : ℕ) :
    ∀ (bound : ℕ) (x p : List Bool) (w : Bool), x.length ≤ bound →
      ∃ w', RunLe scanProg (16 * x.length + p.length + 16)
        ⟨some .step, w, scanSt x p i j 0 0⟩
        ⟨some (.done (hasEdgeBits i j x)), w', scanSt (p ++ x) [] i j 0 0⟩
  | bound, [], p, w, _ => by
    have r₁ : Run scanProg 1 ⟨some .step, w, scanSt [] p i j 0 0⟩
        ⟨some (.rest false), false, scanSt [] p i j 0 0⟩ :=
      Run.single (by simp [scanProg, TM2.stepAux, scanSt])
    obtain ⟨w', r₂⟩ := scan_rest_run false [] p i j false
    rw [hasEdgeBits_nil]
    exact ⟨w', (r₁.trans r₂).le (by simp; omega)⟩
  | 0, b :: t, _, _, hbd => by simp at hbd
  | bound + 1, b :: t, p, w, hbd => by
    have r_step : Run scanProg 1 ⟨some .step, w, scanSt (b :: t) p i j 0 0⟩
        ⟨some .rdU, true, scanSt (b :: t) p i j 0 0⟩ :=
      Run.single (by simp [scanProg, TM2.stepAux, scanSt])
    cases h₁ : readUnaryLength (b :: t) with
    | none =>
      obtain ⟨w₁, r_u⟩ := scan_rdU_none (b :: t) h₁ p 0 i j 0 true
      simp only [Nat.zero_add] at r_u
      have r_cl := scan_clear_run .miss [] (p ++ b :: t) i j (b :: t).length 0 w₁
      obtain ⟨w', r_rest⟩ := scan_rest_run false [] (p ++ b :: t) i j false
      rw [List.append_nil] at r_rest
      rw [hasEdgeBits_of_none₁ h₁]
      refine ⟨w', (((r_step.trans r_u).trans r_cl).trans r_rest).le ?_⟩
      simp only [List.length_append]
      omega
    | some q₁ =>
      obtain ⟨u, r⟩ := q₁
      have hx_eq := (readUnaryLength_eq_some_iff (b :: t) u r).mp h₁
      have r_u := scan_rdU_some u r p 0 i j 0 true
      rw [← hx_eq, Nat.zero_add] at r_u
      let p₁ := p ++ List.replicate u true ++ [false]
      cases h₂ : readUnaryLength r with
      | none =>
        obtain ⟨w₁, r_v⟩ := scan_rdV_none r h₂ p₁ i j u 0 false
        simp only [Nat.zero_add] at r_v
        have hpx : p₁ ++ r = p ++ b :: t := by simp [p₁, hx_eq, List.append_assoc]
        have r_cl := scan_clear_run .miss [] (p₁ ++ r) i j u r.length w₁
        obtain ⟨w', r_rest⟩ := scan_rest_run false [] (p₁ ++ r) i j false
        rw [List.append_nil, hpx] at r_rest
        rw [hpx] at r_cl r_v
        rw [hasEdgeBits_of_none₂ h₁ h₂]
        refine ⟨w', ((((r_step.trans r_u).trans r_v).trans r_cl).trans r_rest).le ?_⟩
        have hlen : (b :: t).length = u + 1 + r.length := by
          rw [hx_eq]; simp [List.length_append]; omega
        rw [List.length_append]
        omega
      | some q₂ =>
        obtain ⟨v, r'⟩ := q₂
        have hr_eq := (readUnaryLength_eq_some_iff r v r').mp h₂
        have r_v := scan_rdV_some v r' p₁ i j u 0 false
        rw [← hr_eq, Nat.zero_add] at r_v
        let p₂ := p₁ ++ List.replicate v true ++ [false]
        have hlen : (b :: t).length = u + v + 2 + r'.length := by
          rw [hx_eq, hr_eq]; simp [List.length_append]; omega
        have hp₂_len : p₂.length = p.length + u + v + 2 := by
          simp [p₂, p₁, List.length_append]; omega
        have hpx : p₂ ++ r' = p ++ b :: t := by simp [p₂, p₁, hx_eq, hr_eq, List.append_assoc]
        have r_cmp := scan_cmp_run r' p₂ i j u v false
        rw [hasEdgeBits_of_some h₁ h₂]
        by_cases hmatch : ((u == i && v == j) || (u == j && v == i)) = true
        · simp only [hmatch, ite_true] at r_cmp ⊢
          have r_cl := scan_clear_run .hit r' p₂ i j u v false
          obtain ⟨w', r_rest⟩ := scan_rest_run true r' p₂ i j false
          rw [hpx] at r_rest
          refine ⟨w', (((((r_step.trans r_u).trans r_v).le le_rfl).trans r_cmp).trans
            ((r_cl.trans r_rest).le le_rfl)).mono ?_⟩
          omega
        · have hmf : ((u == i && v == j) || (u == j && v == i)) = false :=
            Bool.eq_false_iff.mpr hmatch
          simp only [hmf, Bool.false_eq_true, ite_false] at r_cmp ⊢
          have r_cl := scan_clear_run .cont r' p₂ i j u v false
          obtain ⟨w', r_rec⟩ := scan_run_aux i j bound r' p₂ false (by omega)
          rw [hpx] at r_rec
          refine ⟨w', (((((r_step.trans r_u).trans r_v).le le_rfl).trans r_cmp).trans
            ((r_cl.le le_rfl).trans r_rec)).mono ?_⟩
          omega

private theorem scan_run (i j : ℕ) (x p : List Bool) (w : Bool) :
    ∃ w', RunLe scanProg (16 * x.length + p.length + 16)
      ⟨some .step, w, scanSt x p i j 0 0⟩
      ⟨some (.done (hasEdgeBits i j x)), w', scanSt (p ++ x) [] i j 0 0⟩ :=
  scan_run_aux i j x.length x p w le_rfl

/-! ### Sub-machine 2: one row of the complement walk -/

private inductive RowK | scan (k : ScanK) | left | temp | edge (k : EmitEdge.K)
  deriving DecidableEq

private instance instFintypeRowK : Fintype RowK where
  elems := {RowK.left, .temp} ∪ Finset.univ.image RowK.scan ∪ Finset.univ.image RowK.edge
  complete k := by cases k <;> simp

@[reducible] private def RowΓ : RowK → Type
  | .scan k => ScanΓ k
  | .edge k => EmitEdge.Γ k
  | .left | .temp => Sym

private instance instFintypeRowΓ (k : RowK) : Fintype (RowΓ k) := by
  cases k with
  | scan k => exact instFintypeScanΓ k
  | edge k =>
    cases k with
    | «local» l => cases l <;> infer_instance
    | _ => infer_instance
  | left | temp => infer_instance

private inductive RowLab
  | head | scan (l : ScanLab) | copyI | restoreI | copyJ | restoreJ
  | emit (l : EmitEdge.Lab) | next | done
  deriving DecidableEq

private instance instFintypeRowLab : Fintype RowLab where
  elems := {RowLab.head, .copyI, .restoreI, .copyJ, .restoreJ, .next, .done} ∪
    Finset.univ.image RowLab.scan ∪ Finset.univ.image RowLab.emit
  complete l := by cases l <;> simp

private def rowScanEmb : SEmb ScanΓ RowΓ where
  e := RowK.scan
  inj _ _ h := RowK.scan.inj h
  ι _ := Equiv.refl _

private def rowScanRedirect : ScanLab → RowLab
  | .done true => .next
  | .done false => .copyI
  | l => .scan l

private def rowEdgeEmb : SEmb EmitEdge.Γ RowΓ where
  e := RowK.edge
  inj _ _ h := RowK.edge.inj h
  ι _ := Equiv.refl _

private def rowEdgeRedirect : EmitEdge.Lab → RowLab
  | .done => .next
  | l => .emit l

private def rowProg : RowLab → TM2.Stmt RowΓ RowLab Bool
  | .head => decr .left .done (.scan .step)
  | .scan l => mapS rowScanEmb rowScanRedirect (scanProg l)
  | .copyI => xfer (.scan .I) [⟨.edge (.local .A), EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .copyI .restoreI
  | .restoreI => xfer .temp [⟨.scan .I, EmitSS.U⟩] .restoreI .copyJ
  | .copyJ => xfer (.scan .J) [⟨.edge .second, EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .copyJ .restoreJ
  | .restoreJ => xfer .temp [⟨.scan .J, EmitSS.U⟩] .restoreJ (.emit (.code false (.emit .hv)))
  | .emit l => mapS rowEdgeEmb rowEdgeRedirect (EmitEdge.prog l)
  | .next => incr (.scan .J) EmitSS.U .head
  | .done => .halt

private theorem rowScan_embeds : Embeds rowScanEmb rowScanRedirect scanProg rowProg := by
  intro l
  cases l with
  | done _ => exact Or.inr rfl
  | _ => exact Or.inl rfl

private theorem rowEdge_embeds : Embeds rowEdgeEmb rowEdgeRedirect EmitEdge.prog rowProg := by
  intro l
  cases l with
  | done => exact Or.inr rfl
  | _ => exact Or.inl rfl

private def rowSt (e : List Bool) (i j left : ℕ) (out : List Bool) : (k : RowK) → List (RowΓ k)
  | .scan k => scanSt e [] i j 0 0 k
  | .left => cnt EmitSS.U left
  | .temp => []
  | .edge k => match k with | .output => out | _ => []

private def inEdge (i j : ℕ) (out : List Bool) : (k : EmitEdge.K) → List (EmitEdge.Γ k)
  | .local .A => cnt EmitSS.U i
  | .second => cnt EmitSS.U j
  | .output => out
  | _ => []

private theorem row_emit_run (e : List Bool) (i j left : ℕ) (out : List Bool) (v : Bool) :
    ∃ w, RunLe rowProg (718 * (i + j) + 620) ⟨some .copyI, v, rowSt e i j left out⟩
      ⟨some .next, w, rowSt e i j left (delimit (bitEncode (i, j)) ++ out)⟩ := by
  let S := rowSt e i j left out
  let S₂ := update S (RowK.edge (.local .A)) (cnt EmitSS.U i)
  let S₃ := update S₂ (RowK.edge .second) (cnt EmitSS.U j)
  have r₁ : Run rowProg (2 * i + 2) ⟨some .copyI, v, S⟩ ⟨some .copyJ, false, S₂⟩ :=
    copy_run (M := rowProg) (l₁ := .copyI) (l₂ := .restoreI) (next := .copyJ)
      rfl rfl (by decide) (by decide) (by decide) i 0 v S rfl rfl rfl
  have r₂ : Run rowProg (2 * j + 2) ⟨some .copyJ, false, S₂⟩
      ⟨some (.emit (.code false (.emit .hv))), false, S₃⟩ :=
    copy_run (M := rowProg) (l₁ := .copyJ) (l₂ := .restoreJ)
      (next := .emit (.code false (.emit .hv)))
      rfl rfl (by decide) (by decide) (by decide) j 0 false S₂ rfl rfl rfl
  obtain ⟨w, T, hr, ho, ha, hs, hh, ht, hx, hO, hb, hf⟩ :=
    EmitEdge.run i j out false (inEdge i j out) rfl rfl rfl rfl rfl rfl rfl rfl
  have hA : Agree rowEdgeEmb (inEdge i j out) S₃ := by
    intro k
    change S₃ (.edge k) = List.map id (inEdge i j out k)
    rw [List.map_id]
    cases k with
    | second | buffer | output => rfl
    | «local» k => cases k <;> rfl
  obtain ⟨R, r₃, hR, hFrame⟩ := runLe_embed rowEdgeRedirect rowEdge_embeds hr hA
  have hfinal : R = rowSt e i j left (delimit (bitEncode (i, j)) ++ out) := by
    funext k
    cases k with
    | scan _ | left | temp => exact hFrame _ (by intro l; simp [rowEdgeEmb])
    | edge k =>
      have he := hR k
      change R (.edge k) = List.map id (T k) at he
      rw [List.map_id] at he
      rw [he]
      cases k with
      | second => exact hs
      | output => exact ho
      | buffer => exact hb
      | «local» k =>
        cases k <;> first | exact ha | exact hh | exact ht | exact hx | exact hO |
          exact hf _ (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨w, hfinal ▸ ((r₁.trans r₂).le le_rfl |>.trans r₃ |>.mono (by omega))⟩

private theorem row_run (e : List Bool) (i : ℕ) :
    ∀ (j d : ℕ) (out : List Bool) (v : Bool),
      ∃ w, RunLe rowProg (d * (718 * (i + j + d) + 16 * e.length + 638) + 1)
        ⟨some .head, v, rowSt e i j d out⟩
        ⟨some .done, w, rowSt e i (j + d) 0 (rowBits e i j d out)⟩
  | j, 0, out, v => by
    refine ⟨Flag.tag false, ?_⟩
    simpa [rowBits] using
      (decr_run_zero (M := rowProg) (self := .head) rfl v (S := rowSt e i j 0 out) rfl).le le_rfl
  | j, d + 1, out, v => by
    have hdecr : Run rowProg 1 ⟨some .head, v, rowSt e i j (d + 1) out⟩
        ⟨some (.scan .step), true, rowSt e i j d out⟩ := by
      have he : update (rowSt e i j (d + 1) out) RowK.left (cnt EmitSS.U d) =
          rowSt e i j d out := by
        funext k; cases k <;> simp [rowSt]
      exact he ▸ decr_run_cnt (M := rowProg) (self := .head) rfl v
        (S := rowSt e i j (d + 1) out) rfl
    obtain ⟨w₁, r_sc⟩ := scan_run i j e [] true
    simp only [List.length_nil, List.nil_append, Nat.add_zero] at r_sc
    have hA : Agree rowScanEmb (scanSt e [] i j 0 0) (rowSt e i j d out) := by
      intro k; exact (List.map_id _).symm
    obtain ⟨S₁, r_sc', hR₁, hF₁⟩ := runLe_embed rowScanRedirect rowScan_embeds r_sc hA
    have hS₁ : S₁ = rowSt e i j d out := by
      funext k
      cases k with
      | scan k => exact (hR₁ k).trans (List.map_id _)
      | left | temp | edge _ => exact hF₁ _ (by intro l; simp [rowScanEmb])
    rw [hS₁] at r_sc'
    let out' := if hasEdgeBits i j e then out else delimit (bitEncode (i, j)) ++ out
    obtain ⟨w₂, r_em⟩ : ∃ w₂, RunLe rowProg (718 * (i + j) + 620)
        ⟨some (rowScanRedirect (.done (hasEdgeBits i j e))), w₁, rowSt e i j d out⟩
        ⟨some .next, w₂, rowSt e i j d out'⟩ := by
      cases hb : hasEdgeBits i j e
      · simpa [rowScanRedirect, out', hb] using row_emit_run e i j d out w₁
      · exact ⟨w₁, by simpa [rowScanRedirect, out', hb] using RunLe.refl _ _⟩
    have hinc : Run rowProg 1 ⟨some .next, w₂, rowSt e i j d out'⟩
        ⟨some .head, w₂, rowSt e i (j + 1) d out'⟩ := by
      have he : update (rowSt e i j d out') (RowK.scan .J) (EmitSS.U :: cnt EmitSS.U j) =
          rowSt e i (j + 1) d out' := by
        funext k
        cases k with
        | scan k => cases k <;> simp [rowSt, scanSt, cnt_succ]
        | _ => rfl
      exact he ▸ incr_run (M := rowProg) (self := .next) rfl w₂ (rowSt e i j d out')
    obtain ⟨w', r_rest⟩ := row_run e i (j + 1) d out' w₂
    have heq : j + 1 + d = j + (d + 1) := by omega
    rw [heq] at r_rest
    rw [rowBits]
    refine ⟨w', ((((hdecr.le le_rfl).trans r_sc').trans r_em).trans (hinc.le le_rfl) |>.trans
      r_rest).mono ?_⟩
    rw [Nat.succ_mul d]
    have hf : 718 * (i + (j + 1) + d) + 16 * e.length + 638 =
        718 * (i + j + (d + 1)) + 16 * e.length + 638 := by omega
    rw [hf]
    omega

/-! ### Sub-machine 3: triangular walk over all pairs `(i, j)` with `i < j < n` -/

private inductive WalkK | r (k : RowK) | d | temp
  deriving DecidableEq

private instance instFintypeWalkK : Fintype WalkK where
  elems := {WalkK.d, .temp} ∪ Finset.univ.image WalkK.r
  complete k := by cases k <;> simp

@[reducible] private def WalkΓ : WalkK → Type
  | .r k => RowΓ k
  | .d | .temp => Sym

private instance instFintypeWalkΓ (k : WalkK) : Fintype (WalkΓ k) := by
  cases k with
  | r k => exact instFintypeRowΓ k
  | d | temp => infer_instance

private inductive WalkLab
  | head | cpJ | restoreJ | incJ | cpD | restoreD | row (l : RowLab) | reset | incD | done
  deriving DecidableEq

private instance instFintypeWalkLab : Fintype WalkLab where
  elems := {WalkLab.head, .cpJ, .restoreJ, .incJ, .cpD, .restoreD, .reset, .incD, .done} ∪
    Finset.univ.image WalkLab.row
  complete l := by cases l <;> simp

private def walkRowEmb : SEmb RowΓ WalkΓ where
  e := WalkK.r
  inj _ _ h := WalkK.r.inj h
  ι _ := Equiv.refl _

private def walkRowRedirect : RowLab → WalkLab
  | .done => .reset
  | l => .row l

private def walkProg : WalkLab → TM2.Stmt WalkΓ WalkLab Bool
  | .head => decr (.r (.scan .I)) .done .cpJ
  | .cpJ => xfer (.r (.scan .I)) [⟨.r (.scan .J), EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .cpJ .restoreJ
  | .restoreJ => xfer .temp [⟨.r (.scan .I), EmitSS.U⟩] .restoreJ .incJ
  | .incJ => incr (.r (.scan .J)) EmitSS.U .cpD
  | .cpD => xfer .d [⟨.r .left, EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .cpD .restoreD
  | .restoreD => xfer .temp [⟨.d, EmitSS.U⟩] .restoreD (.row .head)
  | .row l => mapS walkRowEmb walkRowRedirect (rowProg l)
  | .reset => xfer (.r (.scan .J)) [] .reset .incD
  | .incD => incr .d EmitSS.U .head
  | .done => .halt

private theorem walkRow_embeds : Embeds walkRowEmb walkRowRedirect rowProg walkProg := by
  intro l
  cases l with
  | done => exact Or.inr rfl
  | _ => exact Or.inl rfl

private def walkSt (e : List Bool) (i j l d : ℕ) (out : List Bool) : (k : WalkK) → List (WalkΓ k)
  | .r k => rowSt e i j l out k
  | .d => cnt EmitSS.U d
  | .temp => []

private theorem walkSt_update_i (e out : List Bool) (i i' j l d : ℕ) :
    update (walkSt e i j l d out) (.r (.scan .I)) (cnt EmitSS.U i') =
      walkSt e i' j l d out := by
  funext k
  cases k with
  | r k =>
    cases k with
    | scan k => cases k <;> simp [walkSt, rowSt, scanSt]
    | _ => simp [walkSt, rowSt]
  | d | temp => rfl

private theorem walkSt_update_j (e out : List Bool) (i j j' l d : ℕ) :
    update (walkSt e i j l d out) (.r (.scan .J)) (cnt EmitSS.U j') =
      walkSt e i j' l d out := by
  funext k
  cases k with
  | r k =>
    cases k with
    | scan k => cases k <;> simp [walkSt, rowSt, scanSt]
    | _ => simp [walkSt, rowSt]
  | d | temp => rfl

private theorem walkSt_update_l (e out : List Bool) (i j l l' d : ℕ) :
    update (walkSt e i j l d out) (.r .left) (cnt EmitSS.U l') =
      walkSt e i j l' d out := by
  funext k
  cases k with
  | r k => cases k <;> simp [walkSt, rowSt]
  | d | temp => rfl

private theorem walkSt_update_d (e out : List Bool) (i j l d d' : ℕ) :
    update (walkSt e i j l d out) .d (cnt EmitSS.U d') = walkSt e i j l d' out := by
  funext k
  cases k <;> simp [walkSt]

private theorem walk_step (e out : List Bool) (i d : ℕ) (v : Bool) :
    ∃ w, RunLe walkProg
      (d * (718 * (i + (i + 1) + d) + 16 * e.length + 638) + (3 * i + 3 * d + 10))
      ⟨some .head, v, walkSt e (i + 1) 0 0 d out⟩
      ⟨some .head, w, walkSt e i 0 0 (d + 1) (rowBits e i (i + 1) d out)⟩ := by
  have r₁ : Run walkProg 1 ⟨some .head, v, walkSt e (i + 1) 0 0 d out⟩
      ⟨some .cpJ, true, walkSt e i 0 0 d out⟩ := by
    rw [← walkSt_update_i e out (i + 1) i 0 0 d]
    exact decr_run_cnt (M := walkProg) (self := .head) rfl v rfl
  have r₂ := copy_run (M := walkProg) (l₁ := .cpJ) (l₂ := .restoreJ) (next := .incJ)
    rfl rfl (by decide) (by decide) (by decide) i 0 true (walkSt e i 0 0 d out) rfl rfl rfl
  rw [show i + 0 = i from rfl, walkSt_update_j] at r₂
  have r₃ := incr_run (M := walkProg) (self := .incJ) rfl false (walkSt e i i 0 d out)
  change Run walkProg 1 ⟨some .incJ, false, walkSt e i i 0 d out⟩
    ⟨some .cpD, false, update (walkSt e i i 0 d out) (.r (.scan .J)) (cnt EmitSS.U (i + 1))⟩ at r₃
  rw [walkSt_update_j] at r₃
  have r₄ := copy_run (M := walkProg) (l₁ := .cpD) (l₂ := .restoreD) (next := .row .head)
    rfl rfl (by decide) (by decide) (by decide) d 0 false (walkSt e i (i + 1) 0 d out) rfl rfl rfl
  rw [show d + 0 = d from rfl, walkSt_update_l] at r₄
  obtain ⟨w, r₅_raw⟩ := row_run e i (i + 1) d out false
  obtain ⟨T, r₅, hR, hF⟩ := runLe_embed walkRowRedirect walkRow_embeds r₅_raw
    (S' := walkSt e i (i + 1) d d out) (fun k => (List.map_id _).symm)
  let out' := rowBits e i (i + 1) d out
  have hT : T = walkSt e i (i + 1 + d) 0 d out' := by
    funext k
    cases k with
    | r k => exact (hR k).trans (List.map_id _)
    | d | temp => exact hF _ (by intro l; simp [walkRowEmb])
  rw [hT] at r₅
  have r₆ := xfer_run (M := walkProg) (self := .reset) rfl (by simp) (by simp) EmitSS.U
    (i + 1 + d) w (walkSt e i (i + 1 + d) 0 d out') rfl
  change Run walkProg (i + 1 + d + 1) _
    ⟨some .incD, false, update (walkSt e i (i + 1 + d) 0 d out') (.r (.scan .J)) (cnt EmitSS.U 0)⟩
    at r₆
  rw [walkSt_update_j] at r₆
  have r₇ := incr_run (M := walkProg) (self := .incD) rfl false (walkSt e i 0 0 d out')
  change Run walkProg 1 _
    ⟨some .head, false, update (walkSt e i 0 0 d out') .d (cnt EmitSS.U (d + 1))⟩ at r₇
  rw [walkSt_update_d] at r₇
  exact ⟨false, ((((r₁.trans r₂).trans r₃).trans r₄).le le_rfl |>.trans r₅
    |>.trans ((r₆.trans r₇).le le_rfl)).mono (by omega)⟩

private theorem walk_run (n : ℕ) (e : List Bool) :
    ∀ (m : ℕ), m ≤ n → ∀ (out : List Bool) (v : Bool),
      ∃ w, RunLe walkProg
        (m * (n * (1436 * n + 16 * e.length + 638) + (6 * n + 10)) + 1)
        ⟨some .head, v, walkSt e m 0 0 (n - m) out⟩
        ⟨some .done, w, walkSt e 0 0 0 n (walkBits n e m out)⟩
  | 0, _, out, v => by
    refine ⟨Flag.tag false, ?_⟩
    simpa [walkBits] using
      (decr_run_zero (M := walkProg) (self := .head) rfl v (S := walkSt e 0 0 0 n out) rfl).le
        le_rfl
  | m + 1, hm, out, v => by
    let d := n - (m + 1)
    obtain ⟨w₁, h₁⟩ := walk_step e out m d v
    rw [show d + 1 = n - m by dsimp [d]; omega] at h₁
    obtain ⟨w₂, h₂⟩ := walk_run n e m (by omega) (rowBits e m (m + 1) d out) w₁
    have hd : d ≤ n := Nat.sub_le _ _
    have hf : 718 * (m + (m + 1) + d) + 16 * e.length + 638 ≤
        1436 * n + 16 * e.length + 638 := by dsimp [d]; omega
    have hprod := Nat.mul_le_mul hd hf
    have hlocal := Nat.add_le_add hprod (show 3 * m + 3 * d + 10 ≤ 6 * n + 10 by omega)
    rw [walkBits]
    refine ⟨w₂, (h₁.trans h₂).mono ?_⟩
    rw [Nat.succ_mul m]
    let B := n * (1436 * n + 16 * e.length + 638) + (6 * n + 10)
    exact (Nat.add_le_add_right hlocal (m * B + 1)).trans_eq (by
      change B + (m * B + 1) = m * B + B + 1
      ac_rfl)

/-! ### Top-level transducer for fixed `k` -/

private inductive TransK | walk (w : WalkK) | code (c : EmitSS.K) | buffer
  deriving DecidableEq

private instance instFintypeTransK : Fintype TransK where
  elems := {TransK.buffer} ∪ Finset.univ.image TransK.walk ∪ Finset.univ.image TransK.code
  complete k := by cases k <;> simp

@[reducible] private def TransΓ : TransK → Type
  | .walk k => WalkΓ k
  | .code k => EmitSS.Γ k
  | .buffer => Bool

private instance instFintypeTransΓ (k : TransK) : Fintype (TransΓ k) := by
  cases k with
  | walk k => exact instFintypeWalkΓ k
  | code k => cases k <;> infer_instance
  | buffer => infer_instance

private inductive TransLab
  | rdN | walk (l : WalkLab) | emitK | edges | unreverse | addK | code (l : UnaryNat.Lab) | done
  deriving DecidableEq

private instance instFintypeTransLab : Fintype TransLab where
  elems := {TransLab.rdN, .emitK, .edges, .unreverse, .addK, .done} ∪
    Finset.univ.image TransLab.walk ∪ Finset.univ.image TransLab.code
  complete l := by cases l <;> simp

private def transWalkEmb : SEmb WalkΓ TransΓ where
  e := TransK.walk
  inj _ _ h := TransK.walk.inj h
  ι _ := Equiv.refl _

private def transWalkRedirect : WalkLab → TransLab
  | .done => .emitK
  | l => .walk l

private def codeSlot : EmitSS.K → TransK
  | .A => .walk .d
  | k => .code k

private def transCodeEmb : SEmb EmitSS.Γ TransΓ where
  e := codeSlot
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  ι k := by cases k <;> exact Equiv.refl _

private def transCodeRedirect : UnaryNat.Lab → TransLab
  | .done => .done
  | l => .code l

private def transProg (k : ℕ) : TransLab → TM2.Stmt TransΓ TransLab Bool
  | .rdN => .peek (.walk (.r (.scan .E))) (fun _ o => o.isSome) <| .branch id
      (.pop (.walk (.r (.scan .E))) (fun _ o => o.getD false) <| .branch id
        (.push (.walk (.r (.scan .I))) (fun _ => EmitSS.U) <| .goto fun _ => .rdN)
        (.goto fun _ => .walk .head))
      (.goto fun _ => .done)
  | .walk l => mapS transWalkEmb transWalkRedirect (walkProg l)
  | .emitK => emitR (.code .O) (encodeNat k) .edges
  | .edges => emitFrame (.walk (.r (.edge .output))) .buffer some id .edges .unreverse
  | .unreverse => moveB .buffer (.code .O) some id .unreverse .addK
  | .addK => emitR (.walk .d) (cnt EmitSS.U (k - 3)) (.code (.emit .hv))
  | .code l => mapS transCodeEmb transCodeRedirect (UnaryNat.prog true l)
  | .done => .halt

private theorem transWalk_embeds (k : ℕ) :
    Embeds transWalkEmb transWalkRedirect walkProg (transProg k) := by
  intro l
  cases l with
  | done => exact Or.inr rfl
  | _ => exact Or.inl rfl

private theorem transCode_embeds (k : ℕ) :
    Embeds transCodeEmb transCodeRedirect (UnaryNat.prog true) (transProg k) := by
  intro l
  cases l with
  | done => exact Or.inr rfl
  | _ => exact Or.inl rfl

private def transInit (x : List Bool) (n : ℕ) : (j : TransK) → List (TransΓ j)
  | .walk k => walkSt x n 0 0 0 [] k
  | .code _ => []
  | .buffer => []

private theorem trans_rdN_some (k n : ℕ) (r : List Bool) :
    ∀ (acc : ℕ) (w : Bool),
      Run (transProg k) (n + 1)
        ⟨some .rdN, w, transInit (List.replicate n true ++ false :: r) acc⟩
        ⟨some (.walk .head), false, transInit r (acc + n)⟩ := by
  induction n with
  | zero =>
    intro acc w
    apply Run.single
    simp only [transProg, TM2.stepAux, transInit, walkSt, rowSt, scanSt, List.replicate_zero,
      List.nil_append, List.head?_cons, Option.isSome_some, id_eq, Bool.cond_true, List.tail_cons,
      Option.getD_some, Bool.cond_false, Nat.add_zero]
    congr 1
    funext j
    cases j with
    | walk j =>
      cases j with
      | r j =>
        cases j with
        | scan j => cases j <;> simp [transInit, walkSt, rowSt, scanSt]
        | _ => simp [transInit, walkSt, rowSt]
      | _ => simp [transInit, walkSt]
    | _ => simp [transInit]
  | succ n ih =>
    intro acc w
    have hstep : TM2.step (transProg k)
        ⟨some .rdN, w, transInit (List.replicate (n + 1) true ++ false :: r) acc⟩ =
        some ⟨some .rdN, true, transInit (List.replicate n true ++ false :: r) (acc + 1)⟩ := by
      simp only [TM2.step, transProg, TM2.stepAux, transInit, walkSt, rowSt, scanSt,
        List.replicate_succ, List.cons_append, List.head?_cons, Option.isSome_some, id_eq,
        Bool.cond_true, List.tail_cons, Option.getD_some]
      congr 2
      funext j
      cases j with
      | walk j =>
        cases j with
        | r j =>
          cases j with
          | scan j => cases j <;> simp [transInit, walkSt, rowSt, scanSt, cnt_succ]
          | _ => simp [transInit, walkSt, rowSt]
        | _ => simp [transInit, walkSt]
      | _ => simp [transInit]
    have hrest := ih (acc + 1) true
    rw [show acc + 1 + n = acc + (n + 1) by omega] at hrest
    exact (Run.head hstep hrest).of_eq (by omega)

private theorem trans_rdN_none (k : ℕ) (x : List Bool) (hx : readUnaryLength x = none) :
    ∀ (acc : ℕ) (w : Bool),
      ∃ w' T, Run (transProg k) (x.length + 1) ⟨some .rdN, w, transInit x acc⟩
        ⟨some .done, w', T⟩ ∧ T (.code .O) = [] := by
  induction x with
  | nil =>
    intro acc w
    exact ⟨false, transInit [] acc, Run.single (by simp [transProg, TM2.stepAux, transInit, walkSt,
      rowSt, scanSt]), rfl⟩
  | cons b r ih =>
    intro acc w
    cases b with
    | false => simp [readUnaryLength] at hx
    | true =>
      have hr : readUnaryLength r = none := by simpa [readUnaryLength] using hx
      have hstep : TM2.step (transProg k) ⟨some .rdN, w, transInit (true :: r) acc⟩ =
          some ⟨some .rdN, true, transInit r (acc + 1)⟩ := by
        simp only [TM2.step, transProg, TM2.stepAux, transInit, walkSt, rowSt, scanSt,
          List.head?_cons, Option.isSome_some, id_eq, Bool.cond_true, List.tail_cons,
          Option.getD_some]
        congr 2
        funext j
        cases j with
        | walk j =>
          cases j with
          | r j =>
            cases j with
            | scan j => cases j <;> simp [transInit, walkSt, rowSt, scanSt, cnt_succ]
            | _ => simp [transInit, walkSt, rowSt]
          | _ => simp [transInit, walkSt]
        | _ => simp [transInit]
      obtain ⟨w', T, hrest, hO⟩ := ih hr (acc + 1) true
      exact ⟨w', T, (Run.head hstep hrest).of_eq (by simp), hO⟩

private theorem trans_run (k : ℕ) (x : List Bool) :
    ∃ w T, RunLe (transProg k) ((20000 + 708 * k) * (x.length + 1) ^ 3)
      ⟨some .rdN, false, transInit x 0⟩ ⟨some .done, w, T⟩ ∧ T (.code .O) = convF k x := by
  let L := x.length
  cases h : readUnaryLength x with
  | none =>
    obtain ⟨w, T, hr, hO⟩ := trans_rdN_none k x h 0 false
    refine ⟨w, T, hr.le ?_, ?_⟩
    · have hpow : L + 1 ≤ (L + 1) ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) (L + 1)
      have hcoef : 1 ≤ 20000 + 708 * k := by omega
      nlinarith
    · rw [convF, h, hO]
  | some p =>
    obtain ⟨n, rest⟩ := p
    have hx := (readUnaryLength_eq_some_iff x n rest).mp h
    have hlen : L = n + 1 + rest.length := by dsimp [L]; rw [hx]; simp; omega
    have hn : n ≤ L := by omega
    have hrest : rest.length ≤ L := by omega
    have r₁ := trans_rdN_some k n rest 0 false
    rw [← hx, Nat.zero_add] at r₁
    obtain ⟨w₂, rw_raw⟩ := walk_run n rest n le_rfl [] false
    rw [Nat.sub_self] at rw_raw
    obtain ⟨S₂, r₂, a₂, f₂⟩ := runLe_embed transWalkRedirect (transWalk_embeds k) rw_raw
      (S' := transInit rest n) (fun j => (List.map_id _).symm)
    let ed := walkBits n rest n []
    have hE₂ : S₂ (.walk (.r (.edge .output))) = ed :=
      (a₂ (.r (.edge .output))).trans (List.map_id _)
    have hD₂ : S₂ (.walk .d) = cnt EmitSS.U n := (a₂ .d).trans (List.map_id _)
    have hC₂ : ∀ c, S₂ (.code c) = [] := fun c => f₂ _ (by intro j; simp [transWalkEmb])
    have hB₂ : S₂ .buffer = [] := f₂ _ (by intro j; simp [transWalkEmb])
    have r₃ := emitR_run (M := transProg k) (self := .emitK) (next := .edges)
      (k := TransK.code .O) (ys := encodeNat k) rfl w₂ S₂
    let S₃ := update S₂ (.code .O) (encodeNat k ++ S₂ (.code .O))
    have hO₃ : S₃ (.code .O) = encodeNat k := by simp [S₃, hC₂]
    have hE₃ : S₃ (.walk (.r (.edge .output))) = ed := by simp [S₃, hE₂]
    have hB₃ : S₃ .buffer = [] := by simp [S₃, hB₂]
    obtain ⟨S₄, r₄, -, hB₄, f₄⟩ := emitFrame_run (M := transProg k) (self := .edges)
      (next := .unreverse) rfl (by decide) id (fun _ => rfl) ed [] w₂ S₃ rfl (by simpa using hE₃)
    have hB₄' : S₄ .buffer = (delimit ed).reverse := by simpa [hB₃] using hB₄
    obtain ⟨w₅, S₅, r₅, -, hO₅, f₅⟩ := moveB_run (M := transProg k) (self := .unreverse)
      (next := .addK) rfl (by decide) (delimit ed).reverse (delimit ed).reverse [] false S₄
      (by simpa using hB₄') rfl rfl
    have hO₅' : S₅ (.code .O) = delimit ed ++ encodeNat k := by
      rw [hO₅, f₄ _ (by decide) (by decide), hO₃]
      simp
    have hD₅ : S₅ (.walk .d) = cnt EmitSS.U n := by
      rw [f₅ _ (by decide) (by decide), f₄ _ (by decide) (by decide)]
      simp [S₃, hD₂]
    have hC₅ : ∀ c, c ≠ .O → S₅ (.code c) = [] := fun c hc => by
      rw [f₅ _ (by simp) (by simp [hc]), f₄ _ (by simp) (by simp)]
      simp [S₃, hc, hC₂]
    have r₆ := emitR_run (M := transProg k) (self := .addK) (next := .code (.emit .hv))
      (k := TransK.walk .d) (ys := cnt EmitSS.U (k - 3)) rfl w₅ S₅
    let S₆ := update S₅ (.walk .d) (cnt EmitSS.U (k - 3) ++ S₅ (.walk .d))
    have hD₆ : S₆ (.walk .d) = cnt EmitSS.U (n + (k - 3)) := by
      simp [S₆, hD₅, Nat.add_comm]
    let loc : ∀ c, List (EmitSS.Γ c) :=
      fun c => (S₆ (transCodeEmb.e c)).map (transCodeEmb.ι c).symm
    have hloc_A : loc .A = cnt EmitSS.U (n + (k - 3)) := (List.map_id _).trans hD₆
    have hloc_H : loc .H = [] :=
      (List.map_id _).trans (by simp [S₆, transCodeEmb, codeSlot, hC₅ .H (by decide)])
    have hloc_T : loc .T = [] :=
      (List.map_id _).trans (by simp [S₆, transCodeEmb, codeSlot, hC₅ .T (by decide)])
    have hloc_O : loc .O = delimit ed ++ encodeNat k :=
      (List.map_id _).trans (by simp [S₆, transCodeEmb, codeSlot, hO₅'])
    obtain ⟨U, r₇_raw, hUO, -, -, -, -⟩ := UnaryNat.run_framed (n + (k - 3))
      (delimit ed ++ encodeNat k) w₅ loc hloc_A hloc_H hloc_T hloc_O
    have hAgree : Agree transCodeEmb loc S₆ := fun c => by
      simp [loc, List.map_map, Function.comp_def]
    obtain ⟨T, r₇, a₇, -⟩ := runLe_embed transCodeRedirect (transCode_embeds k) r₇_raw hAgree
    have hTO : T (.code .O) = delimit (encodeNat (n + (k - 3))) ++ (delimit ed ++ encodeNat k) :=
      ((a₇ .O).trans (List.map_id _)).trans hUO
    refine ⟨false, T, ((((((r₁.le le_rfl).trans r₂).trans (r₃.le le_rfl)).trans
      ((r₄.trans r₅).le le_rfl)).trans (r₆.le le_rfl)).trans r₇).mono ?_, ?_⟩
    · have hed : ed.length ≤ L * L * (6 * L + 3) := by
        have h0 := walkBits_length_le n rest n [] le_rfl
        simp only [List.length_nil, Nat.zero_add] at h0
        exact h0.trans (by gcongr)
      have hdel : (delimit ed).length = 2 * ed.length + 1 := length_delimit ed
      have hwalk : n * (n * (1436 * n + 16 * rest.length + 638) + (6 * n + 10)) + 1 ≤
          L * (L * (1436 * L + 16 * L + 638) + (6 * L + 10)) + 1 := by gcongr
      have hnk : n + (k - 3) ≤ L + k := by omega
      have hcube : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow 3 (L + 1) (by omega)
      have hkmul : 708 * k ≤ 708 * k * (L + 1) ^ 3 := Nat.le_mul_of_pos_right _ (by omega)
      have hL3 : (L + 1) ^ 3 = L ^ 3 + 3 * L ^ 2 + 3 * L + 1 := by ring
      rw [List.length_reverse, hdel]
      nlinarith
    · rw [convF, h, hTO]

private theorem isPolyTime_convF (k : ℕ) : IsPolyTime (convF k) := by
  let c : Host.Comp := {
    K := TransK
    Γ := TransΓ
    finΓ := instFintypeTransΓ
    L := TransLab
    prog := transProg k
    ks := Finset.univ.toList
    ks_nodup := Finset.nodup_toList _
    mem_ks := by simp }
  refine Host.isPolyTime_reduction (c := c) (cX := .walk (.r (.scan .E))) (cO := .code .O)
    (gX := id) (start := .rdN) (done := .done) (Equiv.refl Bool)
    (convF k) (Polynomial.C (20000 + 708 * k) * (Polynomial.X + 1) ^ 3) rfl ?_
  intro x
  obtain ⟨w, T, hr, hO⟩ := trans_run k x
  have hin : update (fun j : TransK => ([] : List (TransΓ j)))
      (.walk (.r (.scan .E))) (x.map id) = transInit x 0 := by
    funext j
    cases j with
    | walk j =>
      cases j with
      | r j =>
        cases j with
        | scan j => cases j <;> simp [transInit, walkSt, rowSt, scanSt]
        | edge j => cases j <;> simp [transInit, walkSt, rowSt]
        | left | temp => simp [transInit, walkSt, rowSt]
      | d | temp => simp [transInit, walkSt]
    | code _ | buffer => simp [transInit]
  rw [hin]
  refine ⟨w, T, ?_, ?_⟩
  · simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one] using hr
  · change T (.code .O) = (convF k x).map id
    rw [List.map_id, hO]

/-! ### Main theorem -/

/-- **SAT reduces to PARTITION INTO CLIQUES for every fixed `K ≥ 3`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT15], comment; Karp (1972). -/
public theorem satDec_polyManyOneRed_partitionIntoCliquesFixedK (k : ℕ) (_hk : 3 ≤ k) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (partitionIntoCliquesFixedKDec k) := by
  refine ⟨convF k ∘ reduceCol, isPolyTime_reduceCol.comp (isPolyTime_convF k), fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply]
  obtain ⟨n, es, hx, hn, hb⟩ := reduceCol_range_three x
  rw [hx, convF_encodeE k n es]
  exact (partitionIntoCliquesFixedKDec_target _hk hn hb).symm

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesFixedK
