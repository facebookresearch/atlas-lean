/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinTwoSatDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.SubsetSumCorrect
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Finset.Preimage

/-!
# SAT reduces to MINIMUM 2-SATISFIABILITY

The reduction composes the library's SAT-to-VERTEX-COVER chain
(`Cslib.Complexity.Karp.CliqueComplete`) with a reduction from exact-size VERTEX-COVER to
MINIMUM 2-SATISFIABILITY derived here. For a graph on vertices `0, …, n - 1` with `m` oriented
edges `e₀, …, e_{m-1}` and target size `k ≤ n`, build the 2-CNF formula on `n + m` variables:

* one unit clause `(x_v)` for each vertex `v < n`;
* for each edge `e_j = (u, v)` (`j < m`), with fresh variable `w_j = n + j`, the pair of
  two-literal clauses `(¬x_u ∨ w_j)` and `(¬x_v ∨ ¬w_j)`;
* bound `K = k + m`.

Every assignment satisfies at least one clause of each edge pair, and satisfies both clauses of
an edge pair when both endpoints are set to false. A vertex cover of size `k` sets its vertices
to true and chooses each `w_j` to falsify one clause of its pair, satisfying `k + m` clauses.
Conversely, an assignment satisfying at most `k + m` clauses has `|U| + |B| ≤ k`, where `U` is
the set of true vertices and `B` is the set of edges with both endpoints false; adding one
endpoint per edge of `B` yields a vertex cover of size at most `k`, which extends to size `k`
since `k ≤ n`. Malformed graph strings and instances with `k > n` map to the empty string `[]`,
which fails decoding and is rejected.

To compute the encoded 2-CNF instance in polynomial time, `cliqueToDensest` converts the pair
bits into the framed edge list `es`, a finite-state scan `prepEdges` emits the two framed
clause prefixes per edge, and bounded iteration (`IsPolyTime.iterate`) streams each binary
variable index one bit at a time so every step grows the state by at most a fixed constant.

## References

* [R. Kohli, R. Krishnamurti, and P. Mirchandani, *The Minimum Satisfiability Problem* (§2,
  Theorem 1, pp. 276–277)][kohli1994minsat], which proves 2-MINSAT (clauses of two literals)
  NP-complete by reducing from 2-MAXSAT using the two-clause gadget `(¬q_a ∨ w_d)`, `(¬q_b ∨ ¬w_d)`;
  the reduction here from VERTEX-COVER to MINIMUM 2-SATISFIABILITY (clauses of at most two literals)
  is derived here.
* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness* (1979), MINIMUM 2-SATISFIABILITY (not read; unverified), cited for the
  underlying NP-hardness result.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinTwoSat

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Logic.LegacyPL
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap delimit_eq)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (delimit_append)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize)

/-! ### Combinatorial construction and correctness -/

private def unitClauses (n : ℕ) : CNF :=
  (List.range n).map fun v => [(v, true)]

private def edgeClauses : ℕ → List (ℕ × ℕ) → CNF
  | _, [] => []
  | i, e :: es => [(e.1, false), (i, true)] :: [(e.2, false), (i, false)] :: edgeClauses (i + 1) es

private def target (n k : ℕ) (es : List (ℕ × ℕ)) : MinTwoSatInstance :=
  (n + es.length, unitClauses n ++ edgeClauses n es, k + es.length)

private theorem length_edgeClauses (i : ℕ) (es : List (ℕ × ℕ)) :
    (edgeClauses i es).length = 2 * es.length := by
  induction es generalizing i with
  | nil => simp [edgeClauses]
  | cons e es ih => simp [edgeClauses, ih]; omega

private theorem edgeClauses_getD_even (i : ℕ) (es : List (ℕ × ℕ)) {j : ℕ} (hj : j < es.length) :
    (edgeClauses i es).getD (2 * j) [] = [(es[j].1, false), (i + j, true)] := by
  induction es generalizing i j with
  | nil => simp at hj
  | cons e es ih =>
    cases j with
    | zero => simp [edgeClauses]
    | succ j =>
      have h := ih (i + 1) (by simpa using hj)
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
      simpa [edgeClauses, Nat.add_assoc, Nat.add_comm 1 j] using h

private theorem edgeClauses_getD_odd (i : ℕ) (es : List (ℕ × ℕ)) {j : ℕ} (hj : j < es.length) :
    (edgeClauses i es).getD (2 * j + 1) [] = [(es[j].2, false), (i + j, false)] := by
  induction es generalizing i j with
  | nil => simp at hj
  | cons e es ih =>
    cases j with
    | zero => simp [edgeClauses]
    | succ j =>
      have h := ih (i + 1) (by simpa using hj)
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by omega]
      simpa [edgeClauses, Nat.add_assoc, Nat.add_comm 1 j] using h

private theorem target_wellFormed {n k : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) : WellFormed (target n k es) := by
  have hEdge : ∀ (i : ℕ) (fs : List (ℕ × ℕ)), (∀ e ∈ fs, e.1 < e.2 ∧ e.2 < n) → n ≤ i →
      ∀ c ∈ edgeClauses i fs, c.length ≤ 2 ∧ ∀ l ∈ c, l.1 < i + fs.length := by
    intro i fs
    induction fs generalizing i with
    | nil => simp [edgeClauses]
    | cons e fs ih =>
      intro hfs hni c hc
      obtain ⟨h1, h2⟩ := hfs e (by simp)
      simp only [edgeClauses, List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · refine ⟨by simp, fun l hl => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> simp only [List.length_cons] <;> omega
      · refine ⟨by simp, fun l hl => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> simp only [List.length_cons] <;> omega
      · obtain ⟨hlen, hvar⟩ := ih (i + 1) (fun f hf => hfs f (by simp [hf])) (by omega) c hc
        exact ⟨hlen, fun l hl => by have := hvar l hl; simp; omega⟩
  intro c hc
  rcases List.mem_append.mp hc with hu | hed
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    rw [List.mem_range] at hv
    refine ⟨by simp, fun l hl => ?_⟩
    rw [List.mem_singleton] at hl
    subst hl
    dsimp only [target]
    omega
  · exact hEdge n es he le_rfl c hed

private theorem feasible_of_cover {n k : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) {S : Finset ℕ} (hS : S.card ≤ k)
    (hsub : ∀ v ∈ S, v < n) (hcov : ∀ e ∈ es, e.1 ∈ S ∨ e.2 ∈ S) :
    MinTwoSatFeasible (target n k es) := by
  classical
  let assign : List Bool :=
    (List.range n).map (fun v => decide (v ∈ S)) ++ es.map (fun e => decide (e.1 ∉ S))
  have hσ_lo : ∀ v < n, assign.getD v false = decide (v ∈ S) := fun v hv => by
    simp [assign, List.getD_eq_getElem?_getD, List.getElem?_append_left, hv]
  have hσ_hi : ∀ j (hj : j < es.length),
      assign.getD (n + j) false = decide (es[j].1 ∉ S) := fun j hj => by
    simp [assign, List.getD_eq_getElem?_getD, hj]
  let pick : ℕ → ℕ := fun j => if (es.getD j (0, 0)).1 ∈ S then n + 2 * j + 1 else n + 2 * j
  let T : Finset ℕ := S ∪ (Finset.range es.length).image pick
  refine ⟨assign, by simp [assign, target], T, ?_, ?_, ?_⟩
  · intro idx hidx
    simp only [Finset.mem_range, target, List.length_append, unitClauses, List.length_map,
      List.length_range, length_edgeClauses]
    rcases Finset.mem_union.mp hidx with h1 | h2
    · have := hsub idx h1; omega
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
      rw [Finset.mem_range] at hj
      dsimp only [pick]
      split <;> omega
  · calc
      T.card ≤ S.card + ((Finset.range es.length).image pick).card := Finset.card_union_le _ _
      _ ≤ k + es.length := Nat.add_le_add hS (Finset.card_image_le.trans (by simp))
  · intro idx hidx
    simp only [target, List.length_append, unitClauses, List.length_map, List.length_range,
      length_edgeClauses] at hidx
    by_cases hlt : idx < n
    · have hget : (unitClauses n ++ edgeClauses n es).getD idx [] = [(idx, true)] := by
        simp [unitClauses, List.getD_eq_getElem?_getD, List.getElem?_append_left, hlt]
      rw [show (target n k es).2.1 = unitClauses n ++ edgeClauses n es from rfl, hget]
      simp only [CNFClause.satisfies_cons, CNFLiteral.satisfies_def, CNFClause.satisfies_nil,
        or_false, hσ_lo idx hlt, decide_eq_true_eq, T, Finset.mem_union, Finset.mem_image,
        Finset.mem_range]
      refine ⟨Or.inl, fun h => h.elim id fun ⟨j, _, hj⟩ => ?_⟩
      dsimp only [pick] at hj
      split at hj <;> omega
    · have hge : n ≤ idx := not_lt.mp hlt
      let q := idx - n
      let j := q / 2
      have hj : j < es.length := by omega
      have hnotS : idx ∉ S := fun hm => absurd (hsub idx hm) hlt
      have hmemT : idx ∈ T ↔ pick j = idx := by
        simp only [T, Finset.mem_union, hnotS, false_or, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨j', hj', heq⟩
          have hjj : j' = j := by
            dsimp only [pick] at heq
            split at heq <;> omega
          rwa [← hjj]
        · intro heq
          exact ⟨j, hj, heq⟩
      have hget : (unitClauses n ++ edgeClauses n es).getD idx [] =
          (edgeClauses n es).getD q [] := by
        have hlen : (unitClauses n).length = n := by simp [unitClauses]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (hlen.le.trans hge),
          hlen, q]
      have hej := he _ (List.getElem_mem hj)
      have hcovj := hcov _ (List.getElem_mem hj)
      have hpick : pick j = if es[j].1 ∈ S then n + 2 * j + 1 else n + 2 * j := by
        simp only [pick, List.getD_eq_getElem _ _ hj]
      rw [show (target n k es).2.1 = unitClauses n ++ edgeClauses n es from rfl, hget, hmemT, hpick]
      rcases Nat.even_or_odd' q with ⟨m, hm | hm⟩
      · have hmj : m = j := by omega
        subst hmj
        have hidx_eq : idx = n + 2 * j := by dsimp only [q] at hm; omega
        rw [hm, edgeClauses_getD_even n es hj]
        simp only [CNFClause.satisfies_cons, CNFLiteral.satisfies_def, CNFClause.satisfies_nil,
          or_false, hσ_lo _ (hej.1.trans hej.2), hσ_hi j hj, decide_eq_false_iff_not,
          decide_eq_true_eq, or_self]
        by_cases h1 : es[j].1 ∈ S <;> simp [h1, hidx_eq]
      · have hmj : m = j := by omega
        subst hmj
        have hidx_eq : idx = n + 2 * j + 1 := by dsimp only [q] at hm; omega
        rw [hm, edgeClauses_getD_odd n es hj]
        simp only [CNFClause.satisfies_cons, CNFLiteral.satisfies_def, CNFClause.satisfies_nil,
          or_false, hσ_lo _ hej.2, hσ_hi j hj, decide_eq_false_iff_not, not_not]
        by_cases h1 : es[j].1 ∈ S
        · simp [h1, hidx_eq]
        · have h2 : es[j].2 ∈ S := hcovj.resolve_left h1
          simp [h1, h2, hidx_eq]

private theorem cover_of_feasible {n k : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (hf : MinTwoSatFeasible (target n k es)) :
    ∃ C : Finset ℕ, C.card ≤ k ∧ ∀ e ∈ es, e.1 ∈ C ∨ e.2 ∈ C := by
  classical
  obtain ⟨assign, -, T, -, hTcard, hsat⟩ := hf
  have hlen : (target n k es).2.1.length = n + 2 * es.length := by
    simp [target, unitClauses, length_edgeClauses]
  let U : Finset ℕ := (Finset.range n).filter fun v => assign.getD v false = true
  let B : Finset ℕ := (Finset.range es.length).filter fun j =>
    assign.getD (es.getD j (0, 0)).1 false = false ∧
      assign.getD (es.getD j (0, 0)).2 false = false
  let f1 : ℕ → ℕ := fun j =>
    if assign.getD (n + j) false = true then n + 2 * j else n + 2 * j + 1
  let f2 : ℕ → ℕ := fun j =>
    if assign.getD (n + j) false = true then n + 2 * j + 1 else n + 2 * j
  let P1 : Finset ℕ := (Finset.range es.length).image f1
  let P2 : Finset ℕ := B.image f2
  have hU_sub : U ⊆ T := by
    intro v hv
    obtain ⟨hvn, hσv⟩ := Finset.mem_filter.mp hv
    rw [Finset.mem_range] at hvn
    refine (hsat v (by omega)).mp ?_
    have hget : (target n k es).2.1.getD v [] = [(v, true)] := by
      simp [target, unitClauses, List.getD_eq_getElem?_getD, List.getElem?_append_left, hvn]
    rw [hget]
    simpa using hσv
  have hget_even : ∀ j (hj : j < es.length),
      (target n k es).2.1.getD (n + 2 * j) [] = [(es[j].1, false), (n + j, true)] := by
    intro j hj
    have hlu : (unitClauses n).length = n := by simp [unitClauses]
    have hle : (unitClauses n).length ≤ n + 2 * j := by omega
    change (unitClauses n ++ edgeClauses n es).getD (n + 2 * j) [] = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hle, hlu, Nat.add_sub_cancel_left,
      ← List.getD_eq_getElem?_getD]
    exact edgeClauses_getD_even n es hj
  have hget_odd : ∀ j (hj : j < es.length),
      (target n k es).2.1.getD (n + 2 * j + 1) [] = [(es[j].2, false), (n + j, false)] := by
    intro j hj
    have hlu : (unitClauses n).length = n := by simp [unitClauses]
    have hle : (unitClauses n).length ≤ n + 2 * j + 1 := by omega
    change (unitClauses n ++ edgeClauses n es).getD (n + 2 * j + 1) [] = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hle, hlu,
      show n + 2 * j + 1 - n = 2 * j + 1 by omega, ← List.getD_eq_getElem?_getD]
    exact edgeClauses_getD_odd n es hj
  have hP1_sub : P1 ⊆ T := by
    intro idx hidx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hidx
    rw [Finset.mem_range] at hj
    dsimp only [f1]
    cases hw : assign.getD (n + j) false
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine (hsat (n + 2 * j + 1) (by omega)).mp ?_
      rw [hget_odd j hj]
      simp only [CNFClause.satisfies_cons, CNFLiteral.satisfies_def, CNFClause.satisfies_nil,
        or_false, hw, or_true]
    · simp only [↓reduceIte]
      refine (hsat (n + 2 * j) (by omega)).mp ?_
      rw [hget_even j hj]
      simp only [CNFClause.satisfies_cons, CNFLiteral.satisfies_def, CNFClause.satisfies_nil,
        or_false, hw, or_true]
  have hP2_sub : P2 ⊆ T := by
    intro idx hidx
    obtain ⟨j, hjB, rfl⟩ := Finset.mem_image.mp hidx
    obtain ⟨hj, h1, h2⟩ := Finset.mem_filter.mp hjB
    rw [Finset.mem_range] at hj
    rw [List.getD_eq_getElem _ _ hj] at h1 h2
    dsimp only [f2]
    cases hw : assign.getD (n + j) false
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine (hsat (n + 2 * j) (by omega)).mp ?_
      rw [hget_even j hj]
      simp only [CNFClause.satisfies_cons, CNFLiteral.satisfies_def, CNFClause.satisfies_nil,
        or_false, h1, true_or]
    · simp only [↓reduceIte]
      refine (hsat (n + 2 * j + 1) (by omega)).mp ?_
      rw [hget_odd j hj]
      simp only [CNFClause.satisfies_cons, CNFLiteral.satisfies_def, CNFClause.satisfies_nil,
        or_false, h2, true_or]
  have hf1_inj : Function.Injective f1 := by
    intro a b hab
    dsimp only [f1] at hab
    split at hab <;> split at hab <;> omega
  have hf2_inj : Function.Injective f2 := by
    intro a b hab
    dsimp only [f2] at hab
    split at hab <;> split at hab <;> omega
  have hdisj_P : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro idx h1 h2
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨b, -, heq⟩ := Finset.mem_image.mp h2
    have hab : a = b := by
      dsimp only [f1, f2] at heq
      split at heq <;> split at heq <;> omega
    subst hab
    dsimp only [f1, f2] at heq
    cases hσ : assign.getD (n + a) false <;>
      simp only [hσ, Bool.false_eq_true, ↓reduceIte] at heq <;> omega
  have hdisj_U : Disjoint U (P1 ∪ P2) := by
    rw [Finset.disjoint_left]
    intro idx hU hP
    have hlt : idx < n := Finset.mem_range.mp (Finset.mem_filter.mp hU).1
    rcases Finset.mem_union.mp hP with h1 | h2
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h1
      dsimp only [f1] at hlt; split at hlt <;> omega
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h2
      dsimp only [f2] at hlt; split at hlt <;> omega
  have hsum : U.card + es.length + B.card ≤ k + es.length := by
    have hsubU : U ∪ (P1 ∪ P2) ⊆ T :=
      Finset.union_subset hU_sub (Finset.union_subset hP1_sub hP2_sub)
    have hcard := Finset.card_le_card hsubU
    rw [Finset.card_union_of_disjoint hdisj_U, Finset.card_union_of_disjoint hdisj_P,
      Finset.card_image_of_injective _ hf1_inj, Finset.card_range,
      Finset.card_image_of_injective _ hf2_inj] at hcard
    change T.card ≤ k + es.length at hTcard
    omega
  let C : Finset ℕ := U ∪ B.image fun j => (es.getD j (0, 0)).1
  refine ⟨C, ?_, ?_⟩
  · calc
      C.card ≤ U.card + (B.image fun j => (es.getD j (0, 0)).1).card := Finset.card_union_le _ _
      _ ≤ U.card + B.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ k := by omega
  · intro e hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
    obtain ⟨h1, h2⟩ := he _ (List.getElem_mem hj)
    cases hσ1 : assign.getD es[j].1 false
    · cases hσ2 : assign.getD es[j].2 false
      · refine Or.inl (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, ?_, ?_⟩))
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, by
            rw [List.getD_eq_getElem _ _ hj]; exact ⟨hσ1, hσ2⟩⟩
        · exact congrArg Prod.fst (List.getD_eq_getElem es (0, 0) hj)
      · exact Or.inr (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, hσ2⟩))
    · exact Or.inl (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (h1.trans h2), hσ1⟩))

private theorem accepts_target {k n : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (hk : k ≤ n) :
    vertexCoverDec (encodeKG k n bits) =
      minTwoSatDec (bitEncode (target n k (edgesOfBits n bits))) := by
  classical
  have hsel : edgesOfBits n bits = (((pairs n).zip bits).filter Prod.snd).map Prod.fst := by
    rw [edgesOfBits, markedEdges, ← List.filterMap_eq_filter, List.map_filterMap]
    congr 1
    funext p
    rcases p with ⟨p, _ | _⟩ <;> rfl
  have hsub : (edgesOfBits n bits).Sublist (pairs n) := by
    rw [hsel]
    conv_rhs => rw [← List.map_fst_zip (l₂ := bits) hb.ge]
    exact List.filter_sublist.map _
  have he (e : ℕ × ℕ) (h : e ∈ edgesOfBits n bits) : e.1 < e.2 ∧ e.2 < n :=
    mem_pairs.mp (hsub.subset h)
  have hcov_iff : ∀ {s : Finset (Fin n)} {S : Finset ℕ}, (∀ i : Fin n, i ∈ s ↔ i.val ∈ S) →
      ((toGraph n bits).IsVertexCover (s : Set (Fin n)) ↔
        ∀ e ∈ edgesOfBits n bits, e.1 ∈ S ∨ e.2 ∈ S) := by
    intro s S hs
    rw [isVertexCover_toGraph_iff hb hs, hsel, List.forall_mem_map, List.forall_mem_filter,
      List.forall_mem_iff_getElem]
    simp only [List.length_zip, hb, min_self, List.getElem_zip]
    exact forall_congr' fun q => forall_congr' fun hq => by
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show q < bits.length by omega), Option.getD_some]
  rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  simp only [minTwoSatDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right (target_wellFormed he)]
  constructor
  · rintro ⟨s, rfl, hc⟩
    refine feasible_of_cover he (S := s.image Fin.val) Finset.card_image_le (fun v hv => ?_)
      ((hcov_iff (S := s.image Fin.val) (by simp [Fin.val_inj])).mp hc)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    exact i.isLt
  · intro hf
    obtain ⟨C, hC, hcov⟩ := cover_of_feasible he hf
    let s := C.preimage (Fin.val : Fin n → ℕ) Fin.val_injective.injOn
    have hs : s.card ≤ k := by
      rw [Finset.card_preimage]
      exact (Finset.card_filter_le _ _).trans hC
    obtain ⟨t, hst, -, ht⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hs
      (by simpa using hk)
    have hc := (hcov_iff (s := s) (S := C) (fun _ => Finset.mem_preimage)).mpr hcov
    exact ⟨t, ht, fun _ _ hadj => (hc hadj).imp (@hst _) (@hst _)⟩

/-! ### Bit-string formulas for encoded clauses -/

private def d3Bit (c : Bool) : Bits :=
  [true, true, true, true, true, true, true, c]

private def d3 (p : Bits) : Bits :=
  p.flatMap d3Bit

private def cMid : Bits :=
  (delimit [false, false]).flatMap fun c => [true, c]

private def cEnd (b : Bool) : Bits :=
  delimit (delimit [false, b])

private theorem delimit_unitClause (v : ℕ) :
    delimit (bitEncode ([(v, true)] : CNFClause)) = d3 (encodeNat v) ++ cEnd true := by
  have he : bitEncode ([(v, true)] : CNFClause) = delimit (delimit (encodeNat v) ++ [true]) := by
    rw [bitEncode_cons]
    exact List.append_nil _
  rw [he, delimit_eq (encodeNat v), List.append_assoc, delimit_append, delimit_append,
    List.flatMap_assoc, List.flatMap_assoc]
  rfl

private theorem delimit_edgeClause (u i : ℕ) (pol : Bool) :
    delimit (bitEncode ([(u, false), (i, pol)] : CNFClause)) =
      (d3 (encodeNat u) ++ cMid) ++ (d3 (encodeNat i) ++ cEnd pol) := by
  have he : bitEncode ([(u, false), (i, pol)] : CNFClause) =
      delimit (delimit (encodeNat u) ++ [false]) ++
        delimit (delimit (encodeNat i) ++ [pol]) := by
    rw [bitEncode_cons, bitEncode_cons]
    exact congrArg (_ ++ ·) (List.append_nil _)
  rw [he, delimit_eq (encodeNat u), delimit_eq (encodeNat i), List.append_assoc,
    List.append_assoc, delimit_append, delimit_append, List.append_assoc,
    delimit_append, delimit_append, delimit_append, List.flatMap_append,
    List.flatMap_assoc, List.flatMap_assoc, List.flatMap_assoc, List.flatMap_assoc]
  simp only [List.append_assoc, d3, cMid, cEnd]
  rfl

/-! ### Finite-state preparation of edge-clause prefixes -/

-- States: 0 at outer-frame boundary; 1 expects inner marker of `u`; 2 expects outer `true` before
-- a bit of `u`; 3 expects a bit of `u`; 4 expects outer marker in `v`; 5 expects outer `true`
-- before the next inner marker of `u`; 6 expects a bit of `v`.
private def prepEdgeStep : Fin 7 → Bool → Fin 7 × Bits
  | 0, true => (1, [true, true])
  | 0, false => (0, [])
  | 1, true => (2, [])
  | 1, false => (4, (cMid.flatMap fun b => [true, b]) ++ [false, true, false])
  | 2, true => (3, [])
  | 2, false => (0, [])
  | 3, c => (5, (d3Bit c).flatMap fun b => [true, b])
  | 4, true => (6, [])
  | 4, false => (0, (cMid.flatMap fun b => [true, b]) ++ [false])
  | 5, true => (1, [])
  | 5, false => (0, [])
  | 6, c => (4, (d3Bit c).flatMap fun b => [true, b])

private def prepEdges : Bits → Bits :=
  scan prepEdgeStep (fun _ => []) 0

private theorem prepEdges_frame (u v rest : Bits) :
    prepEdges (delimit (delimit u ++ v) ++ rest) =
      delimit (true :: (d3 u ++ cMid)) ++
        (delimit (false :: (d3 v ++ cMid)) ++ prepEdges rest) := by
  have hv (w : Bits) :
      scan prepEdgeStep (fun _ => []) 4 (delimit w ++ rest) =
        ((d3 w).flatMap fun b => [true, b]) ++ (cMid.flatMap fun b => [true, b]) ++
          [false] ++ prepEdges rest := by
    induction w with
    | nil => simp [delimit, scan, prepEdgeStep, prepEdges, d3, List.append_assoc]
    | cons c w ih =>
      simp only [delimit, List.cons_append, scan, prepEdgeStep, List.nil_append, ih, d3,
        List.flatMap_cons, List.flatMap_append, List.append_assoc]
  have hu (w : Bits) :
      scan prepEdgeStep (fun _ => []) 5 (delimit (delimit w ++ v) ++ rest) =
        ((d3 w).flatMap fun b => [true, b]) ++ (cMid.flatMap fun b => [true, b]) ++
          [false, true, false] ++ ((d3 v).flatMap fun b => [true, b]) ++
          (cMid.flatMap fun b => [true, b]) ++ [false] ++ prepEdges rest := by
    induction w with
    | nil =>
      simp only [delimit, List.nil_append, List.cons_append, scan, prepEdgeStep, hv, d3,
        List.flatMap_nil, List.append_assoc]
    | cons c w ih =>
      simp only [delimit, List.cons_append, scan, prepEdgeStep, List.nil_append, ih, d3,
        List.flatMap_cons, List.flatMap_append, List.append_assoc]
  have hne : ∃ a l, delimit (delimit u ++ v) = true :: a :: l := by
    cases u with
    | nil => exact ⟨false, delimit v, rfl⟩
    | cons c u => exact ⟨true, true :: c :: delimit (delimit u ++ v), rfl⟩
  obtain ⟨a, l, hdl⟩ := hne
  have h05 : prepEdges (delimit (delimit u ++ v) ++ rest) =
      [true, true] ++ scan prepEdgeStep (fun _ => []) 5 (delimit (delimit u ++ v) ++ rest) := by
    rw [hdl]
    simp [prepEdges, scan, prepEdgeStep]
  rw [h05, hu]
  simp only [delimit_eq, List.flatMap_cons, List.flatMap_append, List.cons_append,
    List.nil_append, List.append_assoc]

/-! ### Streaming the variable indices in polynomial time -/

private def state (nEnc mode ys rem done b out : Bits) : Bits :=
  delimit nEnc ++ (delimit mode ++ (delimit ys ++
    (delimit rem ++ (delimit done ++ (delimit b ++ out)))))

private def emitStep (s : Bits) : Bits :=
  let nEnc := firstFrame s
  let s1 := afterFrame s
  let mode := firstFrame s1
  let s2 := afterFrame s1
  let ys := firstFrame s2
  let s3 := afterFrame s2
  let rem := firstFrame s3
  let s4 := afterFrame s3
  let done := firstFrame s4
  let s5 := afterFrame s4
  let b := firstFrame s5
  let out := afterFrame s5
  if mode.isEmpty then
    if decide (decodeNat rem < decodeNat nEnc) then
      state nEnc [false] ys rem [] b out
    else if ys.isEmpty then
      s
    else
      let q := firstFrame ys
      let pol := q.headD false
      state nEnc [true, pol] (afterFrame ys) rem [] b (out ++ q.tail)
  else if !rem.isEmpty then
    let c := rem.headD false
    state nEnc mode ys rem.tail (done ++ [c]) b (out ++ d3Bit c)
  else if !mode.headD false then
    state nEnc [] ys (encodeNat (decodeNat done + 1)) [] b (out ++ cEnd true)
  else if mode.tail.headD false then
    state nEnc [] ys done [] b (out ++ cEnd true)
  else
    state nEnc [] ys (encodeNat (decodeNat done + 1)) []
      (encodeNat (decodeNat b + 1)) (out ++ cEnd false)

private theorem polyEmitStep : IsPolyTime emitStep := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hn := hF
  have hs1 := hA
  have hm := hs1.comp hF
  have hs2 := hs1.comp hA
  have hys := hs2.comp hF
  have hs3 := hs2.comp hA
  have hrem := hs3.comp hF
  have hs4 := hs3.comp hA
  have hdone := hs4.comp hF
  have hs5 := hs4.comp hA
  have hb := hs5.comp hF
  have hout := hs5.comp hA
  have packSt {a1 a2 a3 a4 a5 a6 a7 : Bits → Bits}
      (h1 : IsPolyTime a1) (h2 : IsPolyTime a2) (h3 : IsPolyTime a3) (h4 : IsPolyTime a4)
      (h5 : IsPolyTime a5) (h6 : IsPolyTime a6) (h7 : IsPolyTime a7) :
      IsPolyTime fun s => state (a1 s) (a2 s) (a3 s) (a4 s) (a5 s) (a6 s) (a7 s) :=
    polyPack h1 (polyPack h2 (polyPack h3 (polyPack h4 (polyPack h5 (polyPack h6 h7)))))
  have hq := hys.comp hF
  have hpol := polyHead hq
  have hmodeEdge := polyIte hpol (polyConst [true, true]) (polyConst [true, false])
  have hbit := polyIte (polyHead hrem) (polyConst [true]) (polyConst [false])
  have hd3c := polyIte (polyHead hrem) (polyConst (d3Bit true)) (polyConst (d3Bit false))
  have hincDone := polyEncodeAdd hdone (polyConst (encodeNat 1))
  have hincB := polyEncodeAdd hb (polyConst (encodeNat 1))
  have hIdle :=
    polyIte (polyNatLt hrem hn)
      (packSt hn (polyConst [false]) hys hrem (polyConst []) hb hout)
      (polyIte (hys.comp polyIsEmpty) hid
        (packSt hn hmodeEdge (hys.comp hA) hrem (polyConst []) hb
          (polyAppend hout (hq.comp polyTail))))
  have hStream :=
    packSt hn hm hys (hrem.comp polyTail) (polyAppend hdone hbit) hb (polyAppend hout hd3c)
  have hClose :=
    polyIte (polyNotB (polyHead hm))
      (packSt hn (polyConst []) hys hincDone (polyConst []) hb
        (polyAppend hout (polyConst (cEnd true))))
      (polyIte (polyHead (hm.comp polyTail))
        (packSt hn (polyConst []) hys hdone (polyConst []) hb
          (polyAppend hout (polyConst (cEnd true))))
        (packSt hn (polyConst []) hys hincDone (polyConst []) hincB
          (polyAppend hout (polyConst (cEnd false)))))
  have hAll := polyIte (hm.comp polyIsEmpty) hIdle
    (polyIte (polyNotB (hrem.comp polyIsEmpty)) hStream hClose)
  convert hAll using 2 with s
  have hme (x : Bool) : [true, x] = if x then [true, true] else [true, false] := by
    cases x <;> rfl
  have hsb (x : Bool) : [x] = if x then [true] else [false] := by cases x <;> rfl
  have hd3b (x : Bool) : d3Bit x = if x then d3Bit true else d3Bit false := by cases x <;> rfl
  simp only [emitStep, Function.comp_apply, decode_encodeNat]
  split
  · split
    · rfl
    · split
      · rfl
      · rw [hme]
  · split
    · rw [hsb, hd3b]
    · rfl

private theorem length_emitStep (s : Bits) : (emitStep s).length ≤ s.length + 25 := by
  have hinc (a : Bits) : (encodeNat (decodeNat a + 1)).length ≤ a.length + 2 := by
    rw [BinaryNatEncoding.length_encodeNat]
    have h1 : (decodeNat a + 1).size ≤ (decodeNat a).size + 1 := by
      rw [Nat.size_le, pow_succ]
      have := Nat.lt_size_self (decodeNat a)
      have hpos : 0 < 2 ^ (decodeNat a).size := Nat.two_pow_pos _
      omega
    have h2 : (decodeNat a).size ≤ a.length + 1 := by
      rw [← BinaryNatEncoding.length_encodeNat,
        ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
      exact Cslib.Complexity.FramedCNF.length_normalizeNat_le a
    omega
  have h0 := length_frames s
  have h1 := length_frames (afterFrame s)
  have h2 := length_frames (afterFrame (afterFrame s))
  have h3 := length_frames (afterFrame (afterFrame (afterFrame s)))
  have h4 := length_frames (afterFrame (afterFrame (afterFrame (afterFrame s))))
  have h5 := length_frames (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame s)))))
  have hys := length_frames (firstFrame (afterFrame (afterFrame s)))
  have hd3 (c : Bool) : (d3Bit c).length = 8 := rfl
  have hcE (c : Bool) : (cEnd c).length = 11 := by cases c <;> rfl
  unfold emitStep
  dsimp only
  split
  · split
    · simp only [state, List.length_append, length_delimit, List.length_cons, List.length_nil]
      omega
    · split
      · omega
      · simp only [state, List.length_append, length_delimit, List.length_cons, List.length_nil,
          List.length_tail]
        omega
  · split
    · rename_i hne
      have hpos : 1 ≤ (firstFrame (afterFrame (afterFrame (afterFrame s)))).length := by
        cases h : firstFrame (afterFrame (afterFrame (afterFrame s))) with
        | nil => simp [h] at hne
        | cons _ _ => simp
      simp only [state, List.length_append, length_delimit, List.length_tail, List.length_cons,
        List.length_nil, hd3]
      omega
    · split
      · have := hinc (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame s)))))
        simp only [state, List.length_append, length_delimit, List.length_nil, hcE]
        omega
      · split
        · simp only [state, List.length_append, length_delimit, List.length_nil, hcE]
          omega
        · have := hinc (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame s)))))
          have := hinc (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame
            (afterFrame s))))))
          simp only [state, List.length_append, length_delimit, List.length_nil, hcE]
          omega

private theorem emitStep_stream (nEnc mode ys rem done b out : Bits) (hm : mode.isEmpty = false) :
    emitStep^[rem.length] (state nEnc mode ys rem done b out) =
      state nEnc mode ys [] (done ++ rem) b (out ++ d3 rem) := by
  induction rem generalizing done out with
  | nil => simp [d3]
  | cons c rem ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have h1 : emitStep (state nEnc mode ys (c :: rem) done b out) =
        state nEnc mode ys rem (done ++ [c]) b (out ++ d3Bit c) := by
      simp [emitStep, state, hm]
    rw [h1, ih]
    simp [d3, List.append_assoc]

private theorem emitStep_unit (n i : ℕ) (hi : i < n) (ys b out : Bits) :
    emitStep^[(encodeNat i).length + 2]
        (state (encodeNat n) [] ys (encodeNat i) [] b out) =
      state (encodeNat n) [] ys (encodeNat (i + 1)) [] b
        (out ++ delimit (bitEncode ([(i, true)] : CNFClause))) := by
  rw [show (encodeNat i).length + 2 = 1 + ((encodeNat i).length + 1) by omega,
    Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
  have h1 : emitStep (state (encodeNat n) [] ys (encodeNat i) [] b out) =
      state (encodeNat n) [false] ys (encodeNat i) [] b out := by
    simp [emitStep, state, hi]
  rw [h1, emitStep_stream _ _ _ _ _ _ _ rfl]
  simp only [List.nil_append]
  have h2 : emitStep (state (encodeNat n) [false] ys [] (encodeNat i) b
        (out ++ d3 (encodeNat i))) =
      state (encodeNat n) [] ys (encodeNat (i + 1)) [] b
        (out ++ d3 (encodeNat i) ++ cEnd true) := by
    simp [emitStep, state]
  rw [h2, List.append_assoc, ← delimit_unitClause]

private def unitSteps (m : ℕ) : ℕ :=
  ((List.range m).map fun i => (encodeNat i).length + 2).sum

private theorem emitStep_units (n m : ℕ) (hm : m ≤ n) (ys b : Bits) :
    emitStep^[unitSteps m] (state (encodeNat n) [] ys [] [] b []) =
      state (encodeNat n) [] ys (encodeNat m) [] b (bitEncode (unitClauses m)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hstep : unitSteps (m + 1) = ((encodeNat m).length + 2) + unitSteps m := by
      simp [unitSteps, List.range_succ, Nat.add_comm]
    rw [hstep, Function.iterate_add_apply, ih (by omega), emitStep_unit n m (by omega)]
    have hcl : bitEncode (unitClauses (m + 1)) =
        bitEncode (unitClauses m) ++ delimit (bitEncode ([(m, true)] : CNFClause)) := by
      simp only [unitClauses, List.range_succ, List.map_append, List.map_cons, List.map_nil,
        bitEncode_eq_flatMap, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
    rw [hcl]

private theorem emitStep_edge (n i k : ℕ) (hi : n ≤ i) (e : ℕ × ℕ) (rest out : Bits) :
    emitStep^[2 * ((encodeNat i).length + 2)]
        (state (encodeNat n) [] (prepEdges (delimit (bitEncode e) ++ rest))
          (encodeNat i) [] (encodeNat k) out) =
      state (encodeNat n) [] (prepEdges rest)
        (encodeNat (i + 1)) [] (encodeNat (k + 1))
        (out ++ delimit (bitEncode ([(e.1, false), (i, true)] : CNFClause)) ++
          delimit (bitEncode ([(e.2, false), (i, false)] : CNFClause))) := by
  obtain ⟨u, v⟩ := e
  have hne (p r : Bits) : (delimit p ++ r).isEmpty = false := by cases p <;> simp [delimit]
  have hlt : ¬ i < n := not_lt.mpr hi
  rw [show bitEncode (u, v) = delimit (encodeNat u) ++ encodeNat v from rfl, prepEdges_frame]
  rw [show 2 * ((encodeNat i).length + 2) =
      ((encodeNat i).length + 2) + ((encodeNat i).length + 2) by omega,
    Function.iterate_add_apply]
  have hhalf (pol : Bool) (w : ℕ) (ys' out' : Bits) :
      emitStep^[(encodeNat i).length + 2]
          (state (encodeNat n) [] (delimit (pol :: (d3 (encodeNat w) ++ cMid)) ++ ys')
            (encodeNat i) [] (encodeNat k) out') =
        state (encodeNat n) [] ys'
          (encodeNat (if pol then i else i + 1)) []
          (encodeNat (if pol then k else k + 1))
          (out' ++ delimit (bitEncode ([(w, false), (i, pol)] : CNFClause))) := by
    rw [show (encodeNat i).length + 2 = 1 + ((encodeNat i).length + 1) by omega,
      Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
    have h1 : emitStep (state (encodeNat n) []
          (delimit (pol :: (d3 (encodeNat w) ++ cMid)) ++ ys') (encodeNat i) []
          (encodeNat k) out') =
        state (encodeNat n) [true, pol] ys' (encodeNat i) [] (encodeNat k)
          (out' ++ (d3 (encodeNat w) ++ cMid)) := by
      simp [emitStep, state, hlt, hne]
    rw [h1, emitStep_stream _ _ _ _ _ _ _ rfl]
    simp only [List.nil_append]
    cases pol <;>
      simp [emitStep, state, delimit_edgeClause, List.append_assoc]
  rw [hhalf true u]
  simp only [↓reduceIte]
  rw [hhalf false v]
  simp only [Bool.false_eq_true, ↓reduceIte]

private def edgeSteps : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 0
  | i, _ :: es => 2 * ((encodeNat i).length + 2) + edgeSteps (i + 1) es

private theorem emitStep_edges (n i k : ℕ) (hi : n ≤ i) (es : List (ℕ × ℕ)) (out : Bits) :
    emitStep^[edgeSteps i es]
        (state (encodeNat n) [] (prepEdges (bitEncode es))
          (encodeNat i) [] (encodeNat k) out) =
      state (encodeNat n) [] [] (encodeNat (i + es.length)) [] (encodeNat (k + es.length))
        (out ++ bitEncode (edgeClauses i es)) := by
  induction es generalizing i k out with
  | nil =>
    simp [edgeSteps, edgeClauses, prepEdges, scan,
      show bitEncode ([] : List (ℕ × ℕ)) = [] from rfl,
      show bitEncode ([] : CNF) = [] from rfl]
  | cons e es ih =>
    rw [edgeSteps, Nat.add_comm, Function.iterate_add_apply, bitEncode_cons,
      emitStep_edge n i k hi, ih (i + 1) (k + 1) (by omega)]
    simp only [List.length_cons, edgeClauses, bitEncode_cons, List.append_assoc]
    rw [show i + 1 + es.length = i + (es.length + 1) by omega,
      show k + 1 + es.length = k + (es.length + 1) by omega]

private def stepPadded (s : Bits) : Bits :=
  delimit (firstFrame s) ++ emitStep (afterFrame s)

private theorem polyStepPadded : IsPolyTime stepPadded :=
  polyPack polyFirstFrame (polyAfterFrame.comp polyEmitStep)

private theorem stepPadded_iterate (pad inner : Bits) (t : ℕ) :
    stepPadded^[t] (delimit pad ++ inner) = delimit pad ++ emitStep^[t] inner := by
  induction t generalizing inner with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [stepPadded, firstFrame_delimit, afterFrame_delimit, ih]

private def finish (s : Bits) : Bits :=
  let s1 := afterFrame (afterFrame (afterFrame s))
  let rem := firstFrame s1
  let s2 := afterFrame (afterFrame s1)
  let b := firstFrame s2
  let out := afterFrame s2
  delimit rem ++ (delimit out ++ b)

private def runPadded (s : Bits) : Bits :=
  finish (afterFrame (stepPadded^[(bitEncode s).length + 1] s))

private theorem polyRunPadded : IsPolyTime runPadded := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hloop := polyStepPadded.iterate 78 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have h1 := length_frames s
    have h2 := length_emitStep (afterFrame s)
    simp only [stepPadded, List.length_append, length_delimit]
    omega
  have hfin : IsPolyTime finish := by
    have hs1 := (hA.comp hA).comp hA
    have hrem := hs1.comp hF
    have hs2 := (hs1.comp hA).comp hA
    exact polyPack hrem (polyPack (hs2.comp hA) (hs2.comp hF))
  exact (hloop.comp hA).comp hfin

private def initState (x : Bits) : Bits :=
  let d := cliqueToDensest x
  let nEnc := firstFrame d
  let es := firstFrame (afterFrame d)
  let kEnc := firstFrame (afterFrame (afterFrame d))
  let pad := List.replicate (x.length * (x.length + 2)) false
  delimit pad ++ state nEnc [] (prepEdges es) [] [] kEnc []

private theorem polyInitState : IsPolyTime initState := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hd := CliqueReduction.isPolyTime_cliqueToDensest
  have hn := hd.comp hF
  have hes := (hd.comp hA).comp hF
  have hk := ((hd.comp hA).comp hA).comp hF
  have hprep : IsPolyTime prepEdges := polyScan _ _ _
  have hpad : IsPolyTime fun x : Bits => List.replicate (x.length * (x.length + 2)) false := by
    convert polySize (Polynomial.X * (Polynomial.X + Polynomial.C 2)) using 2 with x
    simp [Polynomial.eval_mul, Polynomial.eval_add]
  have h := polyPack hpad (polyPack hn (polyPack (polyConst [])
    (polyPack (hes.comp hprep) (polyPack (polyConst [])
      (polyPack (polyConst []) (polyPack hk (polyConst [])))))))
  convert h using 2
  rfl

private def reduce (x : Bits) : Bits :=
  let d := cliqueToDensest x
  let nEnc := firstFrame d
  let kEnc := firstFrame (afterFrame (afterFrame d))
  if d.isEmpty then []
  else if decide (decodeNat nEnc < decodeNat kEnc) then []
  else runPadded (initState x)

private theorem polyReduce : IsPolyTime reduce := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hd := CliqueReduction.isPolyTime_cliqueToDensest
  have hn := hd.comp hF
  have hk := ((hd.comp hA).comp hA).comp hF
  have h := polyIte (hd.comp polyIsEmpty) (polyConst [])
    (polyIte (polyNatLt hn hk) (polyConst []) (polyInitState.comp polyRunPadded))
  convert h using 2
  rfl

private theorem reduce_valid (k n : ℕ) (bits : Bits) (hl : bits.length = (pairs n).length) :
    reduce (encodeKG k n bits) =
      if n < k then [] else bitEncode (target n k (edgesOfBits n bits)) := by
  let x := encodeKG k n bits
  let es := edgesOfBits n bits
  let tailBits := delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat (k.choose 2))
  have hd : cliqueToDensest x = delimit (encodeNat n) ++ tailBits := by
    rw [cliqueToDensest, decodeKG_encodeKG]
    simp only [hl, ↓reduceIte]
    rfl
  have hne : (delimit (encodeNat n) ++ tailBits).isEmpty = false := by cases encodeNat n <;> rfl
  simp only [reduce, initState, runPadded, x, hd, hne, Bool.false_eq_true, ↓reduceIte, tailBits,
    firstFrame_delimit, afterFrame_delimit, decode_encodeNat, decide_eq_true_eq]
  split
  · rfl
  · rw [stepPadded_iterate, afterFrame_delimit]
    have hlen_x : n + es.length ≤ x.length := by
      have hes : es.length ≤ bits.length := by
        unfold es edgesOfBits markedEdges
        exact (List.length_filterMap_le _ _).trans (by simp)
      simp only [x, encodeKG, List.length_append, List.length_replicate, List.length_cons]
      omega
    have hu_le : unitSteps n ≤ n * (x.length + 2) := by
      unfold unitSteps
      calc
        ((List.range n).map fun i => (encodeNat i).length + 2).sum
            ≤ ((List.range n).map fun _ => x.length + 2).sum := by
              refine List.sum_le_sum fun i hi => ?_
              rw [List.mem_range] at hi
              have := EmitSS.encodeNat_length_le i
              omega
        _ = n * (x.length + 2) := by simp
    have he_le : ∀ (i : ℕ) (fs : List (ℕ × ℕ)), i + fs.length ≤ x.length →
        edgeSteps i fs ≤ 2 * fs.length * (x.length + 2) := by
      intro i fs
      induction fs generalizing i with
      | nil => simp [edgeSteps]
      | cons e fs ih =>
        intro hif
        have h1 := EmitSS.encodeNat_length_le i
        have h2 := ih (i + 1) (by simp at hif; omega)
        simp only [edgeSteps, List.length_cons] at hif ⊢
        nlinarith
    have he_le' : edgeSteps n es ≤ 2 * es.length * (x.length + 2) := he_le n es hlen_x
    let t0 := unitSteps n + edgeSteps n es
    have ht : t0 ≤ (bitEncode (delimit (List.replicate (x.length * (x.length + 2)) false) ++
        state (encodeNat n) [] (prepEdges (bitEncode es)) [] [] (encodeNat k) [])).length + 1 := by
      rw [length_bitEncode_bits]
      simp only [List.length_append, length_delimit, List.length_replicate]
      have hmul : (n + 2 * es.length) * (x.length + 2) ≤ 2 * x.length * (x.length + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      dsimp only [t0]
      nlinarith
    set t := (bitEncode (delimit (List.replicate (x.length * (x.length + 2)) false) ++
        state (encodeNat n) [] (prepEdges (bitEncode es)) [] [] (encodeNat k) [])).length + 1
    rw [show t = (t - t0) + (edgeSteps n es + unitSteps n) by omega,
      Function.iterate_add_apply, Function.iterate_add_apply,
      emitStep_units n n le_rfl, emitStep_edges n n k le_rfl]
    have hfix : emitStep (state (encodeNat n) [] [] (encodeNat (n + es.length)) []
        (encodeNat (k + es.length))
        (bitEncode (unitClauses n) ++ bitEncode (edgeClauses n es))) =
        state (encodeNat n) [] [] (encodeNat (n + es.length)) []
          (encodeNat (k + es.length))
          (bitEncode (unitClauses n) ++ bitEncode (edgeClauses n es)) := by
      simp [emitStep, state]
    rw [Function.iterate_fixed hfix]
    have happ : bitEncode (unitClauses n) ++ bitEncode (edgeClauses n es) =
        bitEncode (unitClauses n ++ edgeClauses n es) := by
      rw [bitEncode_eq_flatMap, bitEncode_eq_flatMap, bitEncode_eq_flatMap, List.flatMap_append]
    rw [happ]
    simp only [finish, state, firstFrame_delimit, afterFrame_delimit]
    rfl

private theorem reduce_correct (x : Bits) :
    vertexCoverDec x = minTwoSatDec (reduce x) := by
  have reject (hd : cliqueToDensest x = []) : minTwoSatDec (reduce x) = false := by
    rw [reduce, hd]
    rfl
  cases hx : decodeKG x with
  | none =>
    rw [reject (by rw [cliqueToDensest, hx])]
    exact kgDec_of_decodeKG_eq_none hx
  | some v =>
    obtain ⟨k, n, bits⟩ := v
    rw [decodeKG_eq_some_iff] at hx
    subst x
    by_cases hl : bits.length = (pairs n).length
    · rw [reduce_valid k n bits hl]
      split
      · rename_i hk
        have hnil : minTwoSatDec [] = false := rfl
        rw [hnil, Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
        rintro ⟨-, s, rfl, -⟩
        have hcard := Finset.card_le_univ s
        rw [Fintype.card_fin] at hcard
        omega
      · rename_i hk
        exact accepts_target hl (not_lt.mp hk)
    · rw [reject (by simp only [cliqueToDensest, decodeKG_encodeKG, hl, ↓reduceIte])]
      rw [vertexCoverDec, Bool.eq_false_iff, ne_eq, kgDec_encodeKG_eq_true]
      exact fun h => hl h.1

/-- **SAT reduces to MINIMUM 2-SATISFIABILITY.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability: A Guide to the Theory of NP-Completeness* (1979), MINIMUM 2-SATISFIABILITY; R.
Kohli, R. Krishnamurti, and P. Mirchandani, "The minimum satisfiability problem" (1994). -/
public theorem satDec_polyManyOneRed_minTwoSat :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minTwoSatDec :=
  ((satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    indSetDec_polyManyOneRed_vertexCoverDec).trans ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MinTwoSat
