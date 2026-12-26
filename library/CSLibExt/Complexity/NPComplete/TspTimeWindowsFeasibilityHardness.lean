/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TspTimeWindowsFeasibilityMemNP
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedDefs
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# SAT reduces to TRAVELING SALESMAN WITH TIME WINDOWS: FEASIBILITY

This module proves `satDec_polyManyOneRed_tspTimeWindowsFeasibility` by composing the library's
polynomial-time many-one reduction from SAT to undirected Hamiltonian path
(`HamiltonianPathUndirected.satDec_polyManyOneRed_hamiltonianPathUndirected`) with a
polynomial-time many-one reduction from undirected Hamiltonian path to TSPTW feasibility.

Given an undirected Hamiltonian path instance `(n, E)` on vertices `0, ..., n - 1`:

* If the input bit string does not decode, fails `HamiltonianPathUndirected.WellFormed`, or
  satisfies `E.length + 1 < n` (in which case no Hamiltonian path can exist because its `n - 1`
  consecutive edges are distinct elements of `E`), the reduction outputs a fixed well-formed
  no-instance with two vertices, travel time `2` between them, and windows `[0, 0]` and `[0, 1]`.
* Otherwise `1 ≤ n ≤ E.length + 1`. The reduction builds a TSPTW instance on `n + 2` vertices:
  origin `0`, graph vertices `1, ..., n` (representing `0, ..., n - 1`), and destination `n + 1`.
  Travel times are `0` on the diagonal, `1` for distinct pairs incident to `0` or `n + 1` and for
  original edges `{u + 1, v + 1}` with `(u, v) ∈ E` or `(v, u) ∈ E`, and `2` otherwise. Every
  vertex receives the time window `[0, n + 1]`.

The travel-time matrix is symmetric and satisfies the triangle inequality because all off-diagonal
entries lie in `{1, 2}`. A feasible tour has `n + 1` steps whose total travel time is at most
`n + 1`, forcing every step to have travel time `1`; its interior is a Hamiltonian path in the
input graph, and conversely any Hamiltonian path extends to a tour with service time equal to the
step index.

The helper maps on raw bit strings are correct on all inputs accepted by `bitDecode`, including
noncanonical natural-number payloads, as well as on canonical encodings produced by `bitEncode`.

Savelsbergh proves strong NP-completeness of TSPTW feasibility by reducing from the path decision
version of metric TSP with bound `B`, assigning every vertex the uniform time window `[0, B]`
([M. W. P. Savelsbergh, *Computer Aided Routing*, CWI Tract 75
(Section 4.1, pp. 19-20)][savelsbergh1992routing]). The direct reduction from undirected
Hamiltonian path and its bit-level polynomial-time implementation are derived here, reusing the
uniform-window idea `[0, n + 1]`.

## References

* [M. W. P. Savelsbergh, *Computer Aided Routing*, CWI Tract 75
  (Section 4.1, pp. 19-20)][savelsbergh1992routing]
* [M. W. P. Savelsbergh, *Local search in routing problems with time windows*
  (Annals of Operations Research 4, 1985, pp. 285-305)][savelsbergh1985local]
  (not read; unverified)
-/

namespace MetaMathlibExt.Complexity.NPComplete.TspTimeWindowsFeasibility

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode polySize)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedInstance HamiltonianPathUndirectedFeasible
    hamiltonianPathUndirectedDec)

private abbrev Bits := List Bool

/-! ### Combinatorial reduction from undirected Hamiltonian path -/

private def hasEdge (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  E.any fun e => decide ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u))

private def travelEntry (n : ℕ) (E : List (ℕ × ℕ)) (a b : ℕ) : ℕ :=
  if a = b then 0
  else if a = 0 ∨ b = 0 ∨ a = n + 1 ∨ b = n + 1 then 1
  else if hasEdge E (a - 1) (b - 1) then 1
  else 2

private def tspMatrix (n : ℕ) (E : List (ℕ × ℕ)) : List (List ℕ) :=
  (List.range (n + 2)).map fun a => (List.range (n + 2)).map fun b => travelEntry n E a b

private def tspWindows (n : ℕ) : List (ℕ × ℕ) :=
  List.replicate (n + 2) (0, n + 1)

private def tspOfGraph (i : HamiltonianPathUndirectedInstance) :
    TspTimeWindowsFeasibilityInstance :=
  (tspMatrix i.1 i.2, tspWindows i.1)

private def noTsp : TspTimeWindowsFeasibilityInstance :=
  ([[0, 2], [2, 0]], [(0, 0), (0, 1)])

private theorem travelEntry_symm (n : ℕ) (E : List (ℕ × ℕ)) (a b : ℕ) :
    travelEntry n E a b = travelEntry n E b a := by
  have he : hasEdge E (a - 1) (b - 1) = hasEdge E (b - 1) (a - 1) := by
    rw [Bool.eq_iff_iff]
    simp only [hasEdge, List.any_eq_true, decide_eq_true_eq]
    exact exists_congr fun _ => and_congr_right fun _ => or_comm
  unfold travelEntry
  rw [he]
  by_cases hab : a = b
  · simp [hab]
  · have hba : b ≠ a := Ne.symm hab
    simp only [hab, hba, ↓reduceIte]
    by_cases h : a = 0 ∨ b = 0 ∨ a = n + 1 ∨ b = n + 1
    · have h' : b = 0 ∨ a = 0 ∨ b = n + 1 ∨ a = n + 1 := by tauto
      simp [h, h']
    · have h' : ¬(b = 0 ∨ a = 0 ∨ b = n + 1 ∨ a = n + 1) := by tauto
      simp [h, h']

private theorem travelEntry_le_two (n : ℕ) (E : List (ℕ × ℕ)) (a b : ℕ) :
    travelEntry n E a b ≤ 2 := by
  unfold travelEntry
  split_ifs <;> omega

private theorem travelEntry_pos_of_ne (n : ℕ) (E : List (ℕ × ℕ)) {a b : ℕ} (h : a ≠ b) :
    1 ≤ travelEntry n E a b := by
  unfold travelEntry
  simp only [h, ↓reduceIte]
  split_ifs <;> omega

private theorem travelEntry_triangle (n : ℕ) (E : List (ℕ × ℕ)) (a b c : ℕ) :
    travelEntry n E a c ≤ travelEntry n E a b + travelEntry n E b c := by
  by_cases hac : a = c
  · subst hac; simp [travelEntry]
  by_cases hab : a = b
  · subst hab; simp [travelEntry]
  by_cases hbc : b = c
  · subst hbc; simp [travelEntry]
  have h1 := travelEntry_pos_of_ne n E hab
  have h2 := travelEntry_pos_of_ne n E hbc
  have h3 := travelEntry_le_two n E a c
  omega

private theorem numVertices_tspOfGraph (i : HamiltonianPathUndirectedInstance) :
    numVertices (tspOfGraph i) = i.1 + 2 := by
  simp [numVertices, tspOfGraph, tspWindows]

private theorem travelTime_tspOfGraph (i : HamiltonianPathUndirectedInstance)
    {a b : ℕ} (ha : a < i.1 + 2) (hb : b < i.1 + 2) :
    travelTime (tspOfGraph i) a b = travelEntry i.1 i.2 a b := by
  unfold travelTime tspOfGraph tspMatrix
  rw [List.getD_eq_getElem (l := (List.range (i.1 + 2)).map _) _ (by simpa using ha)]
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using hb)]
  simp

private theorem earliest_tspOfGraph (i : HamiltonianPathUndirectedInstance)
    {a : ℕ} (ha : a < i.1 + 2) : earliest (tspOfGraph i) a = 0 := by
  rw [earliest, tspOfGraph, tspWindows,
    List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_replicate]

private theorem latest_tspOfGraph (i : HamiltonianPathUndirectedInstance)
    {a : ℕ} (ha : a < i.1 + 2) : latest (tspOfGraph i) a = i.1 + 1 := by
  rw [latest, tspOfGraph, tspWindows,
    List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_replicate]

private theorem wellFormed_tspOfGraph (i : HamiltonianPathUndirectedInstance) :
    WellFormed (tspOfGraph i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [numVertices_tspOfGraph]; omega
  · rw [numVertices_tspOfGraph]; simp [tspOfGraph, tspMatrix]
  · intro row hrow
    simp only [tspOfGraph, tspMatrix, List.mem_map, List.mem_range] at hrow
    obtain ⟨_, _, rfl⟩ := hrow
    simp [numVertices_tspOfGraph]
  · intro a ha b hb
    rw [numVertices_tspOfGraph] at ha hb
    rw [travelTime_tspOfGraph i ha hb, travelTime_tspOfGraph i hb ha]
    exact travelEntry_symm i.1 i.2 a b
  · intro a ha b hb c hc
    rw [numVertices_tspOfGraph] at ha hb hc
    rw [travelTime_tspOfGraph i ha hc, travelTime_tspOfGraph i ha hb,
      travelTime_tspOfGraph i hb hc]
    exact travelEntry_triangle i.1 i.2 a b c

private theorem noTsp_dec_false : tspTimeWindowsFeasibilityDec (bitEncode noTsp) = false := by
  classical
  simp only [tspTimeWindowsFeasibilityDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, path, hperm, hhead, hlast, D, hwin, hstep⟩
  have hlen : path.length = 2 := by simpa [numVertices, noTsp] using hperm.length_eq
  have hpath : path = [0, 1] := by
    match path, hlen, hhead, hlast with
    | [a, b], _, hh, hl =>
      simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
        List.getLast?_singleton, numVertices, noTsp, List.length_cons, List.length_nil] at hh hl
      subst hh hl
      rfl
  subst hpath
  have h01 : D 0 + 2 ≤ D 1 := by simpa [travelTime, noTsp] using hstep (0, 1) (by simp)
  have h1 : D 1 ≤ 1 := by simpa [latest, noTsp] using (hwin 1 (by decide)).2
  omega

private theorem vertices_le_edges_succ {i : HamiltonianPathUndirectedInstance}
    (hf : HamiltonianPathUndirectedFeasible i) : i.1 ≤ i.2.length + 1 := by
  obtain ⟨p, hnodup, hlen, _, hadj⟩ := hf
  let pick (j : Fin (i.1 - 1)) : ℕ × ℕ :=
    let u : ℕ := (p[j.val]'(by omega)).val
    let v : ℕ := (p[j.val + 1]'(by omega)).val
    if (u, v) ∈ i.2 then (u, v) else (v, u)
  have hmem : ∀ j : Fin (i.1 - 1), pick j ∈ i.2 := by
    intro j
    have h := (SimpleGraph.fromRel_adj _ _ _).mp (hadj j.val (by omega))
    dsimp only [pick]
    split
    · assumption
    · exact h.2.resolve_left ‹_›
  have hinj : Function.Injective pick := by
    intro j k hjk
    have hpair : (p[j.val]'(by omega) = p[k.val]'(by omega) ∧
          p[j.val + 1]'(by omega) = p[k.val + 1]'(by omega)) ∨
        (p[j.val]'(by omega) = p[k.val + 1]'(by omega) ∧
          p[j.val + 1]'(by omega) = p[k.val]'(by omega)) := by
      dsimp only [pick] at hjk
      split at hjk <;> split at hjk <;>
        simp only [Prod.mk.injEq, Fin.ext_iff] at hjk ⊢ <;> tauto
    have inj := List.nodup_iff_injective_getElem.mp hnodup
    rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (by
        have := @inj ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ h1
        simpa using this)
    · have e1 := @inj ⟨j.val, by omega⟩ ⟨k.val + 1, by omega⟩ h1
      have e2 := @inj ⟨j.val + 1, by omega⟩ ⟨k.val, by omega⟩ h2
      simp only [Fin.mk.injEq] at e1 e2
      omega
  have hsub := List.subperm_of_subset (List.Nodup.map hinj (List.nodup_finRange (i.1 - 1)))
    fun e he => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
      exact hmem j
  have hle := hsub.length_le
  simp only [List.length_map, List.length_finRange] at hle
  omega

private theorem feasible_tsp_of_hamPath {i : HamiltonianPathUndirectedInstance}
    (hf : HamiltonianPathUndirectedFeasible i) : TspTimeWindowsFeasible (tspOfGraph i) := by
  obtain ⟨p, hnodup, hlen, hmem, hadj⟩ := hf
  let q : List ℕ := 0 :: (p.map (fun v => v.val + 1) ++ [i.1 + 1])
  have hq_len : q.length = i.1 + 2 := by simp [q, hlen]
  have hq_mem : ∀ a < i.1 + 2, a ∈ q := by
    intro a ha
    by_cases h0 : a = 0
    · subst h0; simp [q]
    by_cases hl : a = i.1 + 1
    · subst hl; simp [q]
    simp only [q, List.mem_cons, List.mem_append, List.mem_map]
    exact Or.inr (Or.inl ⟨⟨a - 1, by omega⟩, hmem _, by dsimp; omega⟩)
  have hq_perm : q.Perm (List.range (i.1 + 2)) :=
    (((List.nodup_range (n := i.1 + 2)).subperm (l₂ := q) fun a ha =>
      hq_mem a (List.mem_range.mp ha)).perm_of_length_le (by simp [hq_len])).symm
  have hq_nodup : q.Nodup := hq_perm.nodup_iff.mpr List.nodup_range
  refine ⟨q, ?_, rfl, ?_, fun a => q.idxOf a, ?_, ?_⟩
  · simpa [numVertices_tspOfGraph] using hq_perm
  · rw [numVertices_tspOfGraph, show i.1 + 2 - 1 = i.1 + 1 by omega]
    change (0 :: (p.map (fun v => v.val + 1) ++ [i.1 + 1])).getLast? = some (i.1 + 1)
    rw [← List.cons_append, List.getLast?_concat]
  · intro a ha
    rw [numVertices_tspOfGraph] at ha
    rw [earliest_tspOfGraph i ha, latest_tspOfGraph i ha]
    have hidx : q.idxOf a < q.length := List.idxOf_lt_length_of_mem (hq_mem a ha)
    dsimp only
    omega
  · intro r hr
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    have hk' : k + 1 < q.length := by
      simp only [List.length_zip, List.length_tail] at hk
      omega
    rw [List.getElem_zip, List.getElem_tail]
    dsimp only
    have hidx1 : q.idxOf (q[k]'(by omega)) = k := hq_nodup.idxOf_getElem k (by omega)
    have hidx2 : q.idxOf (q[k + 1]'hk') = k + 1 := hq_nodup.idxOf_getElem (k + 1) hk'
    rw [hidx1, hidx2]
    have ha_lt : q[k]'(by omega) < i.1 + 2 :=
      List.mem_range.mp (hq_perm.mem_iff.mp (List.getElem_mem (by omega)))
    have hb_lt : q[k + 1]'hk' < i.1 + 2 :=
      List.mem_range.mp (hq_perm.mem_iff.mp (List.getElem_mem hk'))
    rw [travelTime_tspOfGraph i ha_lt hb_lt]
    have hne : q[k]'(by omega) ≠ q[k + 1]'hk' := by
      intro heq
      have inj := List.nodup_iff_injective_getElem.mp hq_nodup
      have := @inj ⟨k, by omega⟩ ⟨k + 1, hk'⟩ heq
      simp at this
    suffices hstep : travelEntry i.1 i.2 (q[k]'(by omega)) (q[k + 1]'hk') = 1 by omega
    by_cases hk0 : k = 0
    · subst hk0
      have hq0 : q[0]'(by omega) = 0 := rfl
      rw [hq0] at hne
      simp [travelEntry, hq0, hne]
    by_cases hkl : k = i.1
    · subst hkl
      have hql : q[i.1 + 1]'hk' = i.1 + 1 := by simp [q, hlen]
      rw [hql] at hne
      simp [travelEntry, hql, hne]
    · have hkm : k - 1 + 1 < p.length := by omega
      have hqk : q[k]'(by omega) = (p[k - 1]'(by omega)).val + 1 := by
        cases k with
        | zero => omega
        | succ m =>
          have hml : m < p.length := by omega
          dsimp only [q]
          rw [List.getElem_cons_succ, List.getElem_append_left (by simpa using hml),
            List.getElem_map]
          rfl
      have hqk1 : q[k + 1]'hk' = (p[k]'(by omega)).val + 1 := by
        have hkl' : k < p.length := by omega
        dsimp only [q]
        rw [List.getElem_cons_succ, List.getElem_append_left (by simpa using hkl'),
          List.getElem_map]
      have hedge := (SimpleGraph.fromRel_adj _ _ _).mp (hadj (k - 1) hkm)
      have hsub : k - 1 + 1 = k := by omega
      have hhe : hasEdge i.2 ((q[k]'(by omega)) - 1) ((q[k + 1]'hk') - 1) = true := by
        rw [hqk, hqk1, Nat.add_sub_cancel, Nat.add_sub_cancel]
        simp only [hasEdge, List.any_eq_true, decide_eq_true_eq]
        rcases hedge.2 with h1 | h2
        · refine ⟨_, h1, Or.inl ⟨rfl, by simp [hsub]⟩⟩
        · refine ⟨_, h2, Or.inr ⟨by simp [hsub], rfl⟩⟩
      unfold travelEntry
      simp only [hne, ↓reduceIte, hhe]
      split_ifs <;> rfl

private theorem hamPath_of_feasible_tsp {i : HamiltonianPathUndirectedInstance}
    (hpos : 0 < i.1) (hf : TspTimeWindowsFeasible (tspOfGraph i)) :
    HamiltonianPathUndirectedFeasible i := by
  obtain ⟨q, hperm, hhead, hlast, D, hwin, hstep⟩ := hf
  rw [numVertices_tspOfGraph] at hperm hlast hwin
  have hq_len : q.length = i.1 + 2 := by simpa using hperm.length_eq
  have hq_nodup : q.Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hinj := List.nodup_iff_injective_getElem.mp hq_nodup
  have hq_lt : ∀ k (hk : k < q.length), q[k]'hk < i.1 + 2 := fun k hk =>
    List.mem_range.mp (hperm.mem_iff.mp (List.getElem_mem hk))
  have hstep_idx : ∀ k (hk : k + 1 < q.length),
      D (q[k]'(by omega)) + travelEntry i.1 i.2 (q[k]'(by omega)) (q[k + 1]'hk) ≤
        D (q[k + 1]'hk) := by
    intro k hk
    have hmem : (q[k]'(by omega), q[k + 1]'hk) ∈ q.zip q.tail := by
      have hz : k < (q.zip q.tail).length := by simp [List.length_zip, List.length_tail]; omega
      have h := List.getElem_mem hz
      simpa only [List.getElem_zip, List.getElem_tail] using h
    have hs := hstep _ hmem
    rwa [travelTime_tspOfGraph i (hq_lt k (by omega)) (hq_lt (k + 1) hk)] at hs
  have hne_idx : ∀ k (hk : k + 1 < q.length), q[k]'(by omega) ≠ q[k + 1]'hk := by
    intro k hk heq
    have := @hinj ⟨k, by omega⟩ ⟨k + 1, hk⟩ heq
    simp at this
  have hD_ge : ∀ k (hk : k < q.length), k ≤ D (q[k]'hk) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hs := hstep_idx k hk
      have ht := travelEntry_pos_of_ne i.1 i.2 (hne_idx k hk)
      have := ih (by omega)
      omega
  have hall_one : ∀ j (hj : j + 1 < q.length),
      travelEntry i.1 i.2 (q[j]'(by omega)) (q[j + 1]'hj) = 1 := by
    intro j hj
    have hpos_t := travelEntry_pos_of_ne i.1 i.2 (hne_idx j hj)
    have hle_t := travelEntry_le_two i.1 i.2 (q[j]'(by omega)) (q[j + 1]'hj)
    by_contra hne1
    have hge2 : 2 ≤ travelEntry i.1 i.2 (q[j]'(by omega)) (q[j + 1]'hj) := by omega
    have hD_gt : ∀ k (hk : k < q.length), j < k → k + 1 ≤ D (q[k]'hk) := by
      intro k
      induction k with
      | zero => intro _ hjk; omega
      | succ k ih =>
        intro hk hjk
        by_cases he : k = j
        · subst he
          have hs := hstep_idx k hk
          have := hD_ge k (by omega)
          omega
        · have hs := hstep_idx k hk
          have ht := travelEntry_pos_of_ne i.1 i.2 (hne_idx k hk)
          have := ih (by omega) (by omega)
          omega
    have hlast_gt := hD_gt (i.1 + 1) (by omega) (by omega)
    have hlast_le := (hwin (q[i.1 + 1]'(by omega)) (hq_lt (i.1 + 1) (by omega))).2
    rw [latest_tspOfGraph i (hq_lt (i.1 + 1) (by omega))] at hlast_le
    omega
  have hq0 : q[0]'(by omega) = 0 := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hhead
    exact hhead
  have hqlast : q[i.1 + 1]'(by omega) = i.1 + 1 := by
    rw [List.getLast?_eq_getElem?, hq_len, show i.1 + 2 - 1 = i.1 + 1 by omega,
      List.getElem?_eq_getElem (by omega), Option.some.injEq] at hlast
    simpa [Nat.add_sub_cancel] using hlast
  have hq_mid : ∀ j : Fin i.1, 1 ≤ q[j.val + 1]'(by omega) ∧ q[j.val + 1]'(by omega) ≤ i.1 := by
    intro j
    have hlt := hq_lt (j.val + 1) (by omega)
    have hne0 : q[j.val + 1]'(by omega) ≠ 0 := by
      rw [← hq0]
      intro heq
      have := @hinj ⟨j.val + 1, by omega⟩ ⟨0, by omega⟩ heq
      simp at this
    have hnel : q[j.val + 1]'(by omega) ≠ i.1 + 1 := by
      rw [← hqlast]
      intro heq
      have := @hinj ⟨j.val + 1, by omega⟩ ⟨i.1 + 1, by omega⟩ heq
      simp only [Fin.mk.injEq] at this
      omega
    omega
  let p : List (Fin i.1) := List.ofFn fun j : Fin i.1 =>
    ⟨q[j.val + 1]'(by omega) - 1, by have := hq_mid j; omega⟩
  refine ⟨p, ?_, by simp [p], ?_, ?_⟩
  · apply List.nodup_ofFn.mpr
    intro j k hjk
    have hj := hq_mid j
    have hk := hq_mid k
    have heq : q[j.val + 1]'(by omega) = q[k.val + 1]'(by omega) := by
      have := congrArg Fin.val hjk
      dsimp only at this
      omega
    have := @hinj ⟨j.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ heq
    exact Fin.ext (by simpa using this)
  · intro v
    have hv : v.val + 1 ∈ q := hperm.mem_iff.mpr (List.mem_range.mpr (by omega))
    obtain ⟨m, hm, hqm⟩ := List.getElem_of_mem hv
    have hm0 : m ≠ 0 := by intro h; subst h; omega
    have hml : m ≠ i.1 + 1 := by intro h; subst h; omega
    have hm_lt : m - 1 < i.1 := by omega
    rw [List.mem_ofFn]
    refine ⟨⟨m - 1, hm_lt⟩, Fin.ext ?_⟩
    dsimp only
    have he : m - 1 + 1 = m := by omega
    simp only [he, hqm, Nat.add_sub_cancel]
  · intro j hj
    have hjl : j + 1 < i.1 := by simpa [p] using hj
    have h1 := hall_one (j + 1) (by omega)
    have hm1 := hq_mid ⟨j, by omega⟩
    have hm2 := hq_mid ⟨j + 1, hjl⟩
    dsimp only at hm1 hm2
    have hne := hne_idx (j + 1) (by omega)
    unfold travelEntry at h1
    have hbound : ¬(q[j + 1]'(by omega) = 0 ∨ q[j + 1 + 1]'(by omega) = 0 ∨
        q[j + 1]'(by omega) = i.1 + 1 ∨ q[j + 1 + 1]'(by omega) = i.1 + 1) := by omega
    simp only [hne, ↓reduceIte, hbound] at h1
    have hhe : hasEdge i.2 ((q[j + 1]'(by omega)) - 1) ((q[j + 1 + 1]'(by omega)) - 1) = true := by
      by_contra hf'
      simp only [Bool.eq_false_iff.mpr hf', Bool.false_eq_true, ↓reduceIte] at h1
      omega
    simp only [hasEdge, List.any_eq_true, decide_eq_true_eq] at hhe
    obtain ⟨e, he_mem, he_eq⟩ := hhe
    apply (SimpleGraph.fromRel_adj _ _ _).mpr
    have hp1 : (p[j]'(Nat.lt_of_succ_lt hj)).val = (q[j + 1]'(by omega)) - 1 := by simp [p]
    have hp2 : (p[j + 1]'hj).val = (q[j + 1 + 1]'(by omega)) - 1 := by simp [p]
    refine ⟨by intro heq; have := congrArg Fin.val heq; rw [hp1, hp2] at this; omega, ?_⟩
    rw [hp1, hp2]
    rcases he_eq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Or.inl (by rw [← h1', ← h2']; exact he_mem)
    · exact Or.inr (by rw [← h1', ← h2']; exact he_mem)

/-! ### Raw bit-string validation and encoding -/

private theorem polyEncodeLength {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun s => encodeNat (f s).length := by
  have h := (hf.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  convert h using 2 with s
  simp only [Function.comp_apply]
  simpa using (firstFrame_delimit (encodeNat (f s).length) []).symm

private theorem marks_false_length_decode {α : Type} [BitstringEncoding α] {x : Bits}
    {as : List α} (hx : bitDecode (α := List α) x = some as) :
    (marks [false] x).length = as.length := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  rw [blocks_decode_sound hb, marks_frames, List.length_flatten, List.map_replicate,
    List.sum_replicate, List.length_singleton, smul_eq_mul, mul_one,
    length_eq_of_mapM_eq_some bitDecode hm]

private theorem undelimitBlocks_replicate_false (m : ℕ) :
    undelimitBlocks (List.replicate m false) = some (List.replicate m []) := by
  have h : ((List.replicate m ([] : Bits)).map delimit).flatten = List.replicate m false := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ, List.map_cons, List.flatten_cons, ih, List.replicate_succ]
      rfl
  rw [← h, undelimitBlocks_flatten_delimit]

private theorem flatMap_range_lt_false (m c : ℕ) :
    (List.range m).flatMap (fun k => if k < c then [false] else []) =
      List.replicate (min m c) false := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    by_cases h : m < c
    · have hm : min (m + 1) c = min m c + 1 := by omega
      rw [ite_eq_left h, hm, List.replicate_succ']
    · have hm : min (m + 1) c = min m c := by omega
      rw [ite_eq_right h, hm, List.append_nil]

private def edgeOk (nBits e : Bits) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat nBits) &&
    decide (decodeNat (afterFrame e) < decodeNat nBits) &&
    !decide (decodeNat (firstFrame e) = decodeNat (afterFrame e))

private def isReverse (e e' : Bits) : Bool :=
  decide (decodeNat (firstFrame e') = decodeNat (afterFrame e)) &&
    decide (decodeNat (afterFrame e') = decodeNat (firstFrame e))

private def edgeEqAt (eBits : Bits) (j k : ℕ) : Bool :=
  let ej := frameAt (encodeNat j) eBits
  let ek := frameAt (encodeNat k) eBits
  decide (decodeNat (firstFrame ej) = decodeNat (firstFrame ek)) &&
    decide (decodeNat (afterFrame ej) = decodeNat (afterFrame ek))

private def dupWitness (x : Bits) : Bits :=
  let eBits := afterFrame x
  (List.range (marks [false] eBits).length).flatMap fun j =>
    (List.range j).flatMap fun k =>
      if edgeEqAt eBits j k then [true] else []

private def validInput (x : Bits) : Bool :=
  let nBits := firstFrame x
  let eBits := afterFrame x
  (bitDecode (α := HamiltonianPathUndirectedInstance) x).isSome &&
    decide (decodeNat [] < decodeNat nBits) &&
    allF edgeOk nBits eBits &&
    allF (fun eb e => !anyF isReverse e eb) eBits eBits &&
    (dupWitness x).isEmpty &&
    frameLt nBits ([false, false] ++ List.replicate (marks [false] eBits).length false)

private theorem validInput_none {x : Bits}
    (hx : bitDecode (α := HamiltonianPathUndirectedInstance) x = none) :
    validInput x = false := by
  simp [validInput, hx]

private theorem validInput_some {x : Bits} {i : HamiltonianPathUndirectedInstance}
    (hx : bitDecode (α := HamiltonianPathUndirectedInstance) x = some i) :
    validInput x = true ↔ HamiltonianPathUndirected.WellFormed i ∧ i.1 ≤ i.2.length + 1 := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  have hn_val : decodeNat (firstFrame x) = i.1 := Option.some.inj hn
  have hlen : (marks [false] (afterFrame x)).length = i.2.length := marks_false_length_decode he
  have hedgeOk : allF edgeOk (firstFrame x) (afterFrame x) =
      i.2.all fun e => decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) := by
    apply allF_decode he
    intro b e hb
    obtain ⟨hu, hv⟩ := decode_pair_fields hb
    have hu' : decodeNat (firstFrame b) = e.1 := Option.some.inj hu
    have hv' : decodeNat (afterFrame b) = e.2 := Option.some.inj hv
    simp [edgeOk, hn_val, hu', hv']
  have hrev : allF (fun eb e => !anyF isReverse e eb) (afterFrame x) (afterFrame x) =
      i.2.all fun e => !i.2.any fun e' => decide (e'.1 = e.2) && decide (e'.2 = e.1) := by
    apply allF_decode he
    intro b e hb
    obtain ⟨hu, hv⟩ := decode_pair_fields hb
    have hu' : decodeNat (firstFrame b) = e.1 := Option.some.inj hu
    have hv' : decodeNat (afterFrame b) = e.2 := Option.some.inj hv
    congr 1
    apply anyF_decode he
    intro b' e' hb'
    obtain ⟨hu2, hv2⟩ := decode_pair_fields hb'
    have hu2' : decodeNat (firstFrame b') = e'.1 := Option.some.inj hu2
    have hv2' : decodeNat (afterFrame b') = e'.2 := Option.some.inj hv2
    simp [isReverse, hu', hv', hu2', hv2']
  have hdup : (dupWitness x).isEmpty = true ↔ i.2.Nodup := by
    have heq_at : ∀ j k (hj : j < i.2.length) (hkj : k < j),
        edgeEqAt (afterFrame x) j k = decide (i.2[j]'hj = i.2[k]'(hkj.trans hj)) := by
      intro j k hj hkj
      have hk : k < i.2.length := hkj.trans hj
      have hj' := frameAt_decode he (j := encodeNat j) (by simpa using hj)
      have hk' := frameAt_decode he (j := encodeNat k) (by simpa using hk)
      simp only [decode_encodeNat] at hj' hk'
      obtain ⟨hju, hjv⟩ := decode_pair_fields hj'
      obtain ⟨hku, hkv⟩ := decode_pair_fields hk'
      have hju' : decodeNat (firstFrame (frameAt (encodeNat j) (afterFrame x))) = i.2[j].1 :=
        Option.some.inj hju
      have hjv' : decodeNat (afterFrame (frameAt (encodeNat j) (afterFrame x))) = i.2[j].2 :=
        Option.some.inj hjv
      have hku' : decodeNat (firstFrame (frameAt (encodeNat k) (afterFrame x))) = i.2[k].1 :=
        Option.some.inj hku
      have hkv' : decodeNat (afterFrame (frameAt (encodeNat k) (afterFrame x))) = i.2[k].2 :=
        Option.some.inj hkv
      rw [Bool.eq_iff_iff]
      simp only [edgeEqAt, hju', hjv', hku', hkv', Bool.and_eq_true, decide_eq_true_eq,
        Prod.ext_iff]
    rw [List.isEmpty_iff, dupWitness]
    dsimp only
    rw [hlen, List.flatMap_eq_nil_iff]
    simp only [List.mem_range, List.flatMap_eq_nil_iff]
    constructor
    · intro h
      refine List.nodup_iff_injective_getElem.mpr fun ⟨j, hj⟩ ⟨k, hk⟩ hjk => ?_
      dsimp only at hjk
      by_contra hne
      rcases lt_or_gt_of_ne (fun heq => hne (Fin.ext heq)) with hlt | hgt
      · have hnil := h k hk j hlt
        rw [heq_at k j hk hlt, hjk.symm] at hnil
        simp at hnil
      · have hnil := h j hj k hgt
        rw [heq_at j k hj hgt, hjk] at hnil
        simp at hnil
    · intro hnod j hj k hkj
      rw [heq_at j k hj hkj]
      have hne : i.2[j] ≠ i.2[k] := fun h => by
        have := List.nodup_iff_injective_getElem.mp hnod (a₁ := ⟨j, hj⟩) (a₂ := ⟨k, hkj.trans hj⟩) h
        simp only [Fin.mk.injEq] at this
        omega
      simp [hne]
  have hflt : frameLt (firstFrame x)
      ([false, false] ++ List.replicate (marks [false] (afterFrame x)).length false) =
      decide (i.1 < i.2.length + 2) := by
    have hrep : [false, false] ++ List.replicate i.2.length false =
        List.replicate (i.2.length + 2) false := by
      simp [List.replicate_succ]
    simp only [hlen, hrep, frameLt, undelimitBlocks_replicate_false, List.length_replicate, hn_val]
  have h0 : decodeNat [] = 0 := rfl
  simp only [validInput, hx, Option.isSome_some, Bool.true_and, hn_val, h0, hedgeOk, hrev, hflt,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, hdup,
    Bool.not_eq_true', List.any_eq_false, decide_eq_false_iff_not,
    HamiltonianPathUndirected.WellFormed]
  constructor
  · rintro ⟨⟨⟨⟨hpos, hok⟩, hnoRev⟩, hnod⟩, hbound⟩
    refine ⟨⟨hpos, hnod, fun e he_mem => ?_⟩, by omega⟩
    obtain ⟨⟨hu, hv⟩, hne⟩ := hok e he_mem
    refine ⟨hu, hv, hne, fun hrev_mem => hnoRev e he_mem (e.2, e.1) hrev_mem ⟨rfl, rfl⟩⟩
  · rintro ⟨⟨hpos, hnod, hall⟩, hbound⟩
    refine ⟨⟨⟨⟨hpos, fun e he_mem => ?_⟩, fun e he_mem e' he'_mem => ?_⟩, hnod⟩, by omega⟩
    · obtain ⟨hu, hv, hne, _⟩ := hall e he_mem
      exact ⟨⟨hu, hv⟩, hne⟩
    · rintro ⟨h1, h2⟩
      exact (hall e he_mem).2.2.2 ((show e' = (e.2, e.1) from Prod.ext h1 h2) ▸ he'_mem)

private theorem polyValidInput : IsPolyTime validInput := by
  have hid : IsPolyTime (fun x : Bits => x) := polyDecode polyEncode
  have hinst : PolyDecodable HamiltonianPathUndirectedInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hdec := hinst _ hid
  have hpos := polyNatLt (polyConst []) polyFirstFrame
  have hok_body : IsPolyTime fun s => edgeOk (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (combine Bool.and
        (polyNatLt (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)
        (polyNatLt (polyAfterFrame.comp polyAfterFrame) polyFirstFrame))
      (polyNotB (polyNatEq (polyAfterFrame.comp polyFirstFrame)
        (polyAfterFrame.comp polyAfterFrame)))
  have hok := polyAllF hok_body polyFirstFrame polyAfterFrame
  have hrev_inner : IsPolyTime fun s => isReverse (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (polyNatEq (polyAfterFrame.comp polyFirstFrame) (polyFirstFrame.comp polyAfterFrame))
      (polyNatEq (polyAfterFrame.comp polyAfterFrame) (polyFirstFrame.comp polyFirstFrame))
  have hrev_body : IsPolyTime fun s => !anyF isReverse (afterFrame s) (firstFrame s) :=
    polyNotB (polyAnyF hrev_inner polyAfterFrame polyFirstFrame)
  have hrev := polyAllF (P := fun eb e => !anyF isReverse e eb) hrev_body
    polyAfterFrame polyAfterFrame
  have hmarks : IsPolyTime fun x => List.replicate (marks [false] (afterFrame x)).length false := by
    simpa only [marks, Function.comp_def, Polynomial.eval_X] using
      (polyAfterFrame.comp (polyBlocks [] (fun _ => []) (fun _ => [false]))).comp
        (polySize Polynomial.X)
  have hdup : IsPolyTime dupWitness := by
    apply polyFlatMapRange hmarks
    have hinner_n : IsPolyTime fun s => List.replicate (firstFrame s).length false := by
      simpa only [Function.comp_def, Polynomial.eval_X] using
        polyFirstFrame.comp (polySize Polynomial.X)
    apply polyFlatMapRange hinner_n
    have heBits := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
    have hej := polyFrameAt (polyEncodeLength (polyAfterFrame.comp polyFirstFrame)) heBits
    have hek := polyFrameAt (polyEncodeLength polyFirstFrame) heBits
    exact polyIte
      (combine Bool.and
        (polyNatEq (hej.comp polyFirstFrame) (hek.comp polyFirstFrame))
        (polyNatEq (hej.comp polyAfterFrame) (hek.comp polyAfterFrame)))
      (polyConst [true]) (polyConst [])
  have hflt := polyFrameLt polyFirstFrame (polyAppend (polyConst [false, false]) hmarks)
  exact combine Bool.and
    (combine Bool.and
      (combine Bool.and (combine Bool.and (combine Bool.and hdec hpos) hok) hrev)
      (hdup.comp polyIsEmpty))
    hflt

/-! ### Emitting the canonical TSPTW encoding -/

private def nPlus2 (x : Bits) : ℕ :=
  min ((marks [false] (afterFrame x)).length + 3) (decodeNat (firstFrame x) + 2)

private def hasEdgeRaw (eBits aPred bPred : Bits) : Bool :=
  anyF (fun ab e =>
    (decide (decodeNat (firstFrame e) = decodeNat (firstFrame ab)) &&
      decide (decodeNat (afterFrame e) = decodeNat (afterFrame ab))) ||
    (decide (decodeNat (firstFrame e) = decodeNat (afterFrame ab)) &&
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame ab))))
    (delimit aPred ++ bPred) eBits

private def emitCell (x : Bits) (a b : ℕ) : Bits :=
  let n1 := encodeNat (decodeNat (firstFrame x) + 1)
  let ea := encodeNat a
  let eb := encodeNat b
  if decide (decodeNat ea = decodeNat eb) then delimit (encodeNat 0)
  else if decide (decodeNat ea = decodeNat []) || decide (decodeNat eb = decodeNat []) ||
      decide (decodeNat ea = decodeNat n1) || decide (decodeNat eb = decodeNat n1) ||
      hasEdgeRaw (afterFrame x) (encodeNat (a - 1)) (encodeNat (b - 1)) then
    delimit (encodeNat 1)
  else delimit (encodeNat 2)

private def emitMatrix (x : Bits) : Bits :=
  (List.range (nPlus2 x)).flatMap fun a =>
    delimit ((List.range (nPlus2 x)).flatMap fun b => emitCell x a b)

private def emitWindows (x : Bits) : Bits :=
  (List.range (nPlus2 x)).flatMap fun _ =>
    delimit (delimit (encodeNat 0) ++ encodeNat (decodeNat (firstFrame x) + 1))

private def reduceRaw (x : Bits) : Bits :=
  if validInput x then delimit (emitMatrix x) ++ emitWindows x
  else bitEncode noTsp

private theorem polyNPlus2Unary : IsPolyTime fun x => List.replicate (nPlus2 x) false := by
  have hbound : IsPolyTime fun x =>
      List.replicate ((marks [false] (afterFrame x)).length + 3) false := by
    have hmarks : IsPolyTime fun x =>
        List.replicate (marks [false] (afterFrame x)).length false := by
      simpa only [marks, Function.comp_def, Polynomial.eval_X] using
        (polyAfterFrame.comp (polyBlocks [] (fun _ => []) (fun _ => [false]))).comp
          (polySize Polynomial.X)
    have h := polyAppend (polyConst [false, false, false]) hmarks
    convert h using 2 with x
    simp [List.replicate_succ]
  have hflat := polyFlatMapRange (n := fun x => (marks [false] (afterFrame x)).length + 3)
    (f := fun x k => if decide (decodeNat (encodeNat k) <
        decodeNat (encodeNat (decodeNat (firstFrame x) + 2))) then [false] else [])
    hbound
    (polyIte
      (polyNatLt (polyEncodeLength polyFirstFrame)
        (polyEncodeAdd (polyAfterFrame.comp polyFirstFrame) (polyConst (encodeNat 2))))
      (polyConst [false]) (polyConst []))
  convert hflat using 2 with x
  simpa [nPlus2, decode_encodeNat] using (flatMap_range_lt_false _ _).symm

private theorem polyReduceRaw : IsPolyTime reduceRaw := by
  have hHasEdge : IsPolyTime fun s =>
      hasEdgeRaw (afterFrame (afterFrame (afterFrame s)))
        (encodeNat (firstFrame (afterFrame s)).tail.length)
        (encodeNat (firstFrame s).tail.length) := by
    have hinner : IsPolyTime fun t =>
        (decide (decodeNat (firstFrame (afterFrame t)) = decodeNat (firstFrame (firstFrame t))) &&
          decide (decodeNat (afterFrame (afterFrame t)) = decodeNat (afterFrame (firstFrame t)))) ||
        (decide (decodeNat (firstFrame (afterFrame t)) = decodeNat (afterFrame (firstFrame t))) &&
          decide (decodeNat (afterFrame (afterFrame t)) = decodeNat (firstFrame (firstFrame t)))) :=
      combine Bool.or
        (combine Bool.and
          (polyNatEq (polyAfterFrame.comp polyFirstFrame) (polyFirstFrame.comp polyFirstFrame))
          (polyNatEq (polyAfterFrame.comp polyAfterFrame) (polyFirstFrame.comp polyAfterFrame)))
        (combine Bool.and
          (polyNatEq (polyAfterFrame.comp polyFirstFrame) (polyFirstFrame.comp polyAfterFrame))
          (polyNatEq (polyAfterFrame.comp polyAfterFrame) (polyFirstFrame.comp polyFirstFrame)))
    exact polyAnyF hinner
      (polyPack (polyEncodeLength ((polyAfterFrame.comp polyFirstFrame).comp polyTail))
        (polyEncodeLength (polyFirstFrame.comp polyTail)))
      ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
  have hCell : IsPolyTime fun s =>
      emitCell (afterFrame (afterFrame s)) (firstFrame (afterFrame s)).length
        (firstFrame s).length := by
    have hn1 := polyEncodeAdd ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
      (polyConst (encodeNat 1))
    have hea := polyEncodeLength (polyAfterFrame.comp polyFirstFrame)
    have heb := polyEncodeLength polyFirstFrame
    have hcond : IsPolyTime fun s =>
        decide (decodeNat (encodeNat (firstFrame (afterFrame s)).length) = decodeNat []) ||
        decide (decodeNat (encodeNat (firstFrame s).length) = decodeNat []) ||
        decide (decodeNat (encodeNat (firstFrame (afterFrame s)).length) =
          decodeNat (encodeNat (decodeNat (firstFrame (afterFrame (afterFrame s))) + 1))) ||
        decide (decodeNat (encodeNat (firstFrame s).length) =
          decodeNat (encodeNat (decodeNat (firstFrame (afterFrame (afterFrame s))) + 1))) ||
        hasEdgeRaw (afterFrame (afterFrame (afterFrame s)))
          (encodeNat ((firstFrame (afterFrame s)).length - 1))
          (encodeNat ((firstFrame s).length - 1)) := by
      have he : IsPolyTime fun s =>
          hasEdgeRaw (afterFrame (afterFrame (afterFrame s)))
            (encodeNat ((firstFrame (afterFrame s)).length - 1))
            (encodeNat ((firstFrame s).length - 1)) := by
        simpa only [List.length_tail] using hHasEdge
      exact combine Bool.or
        (combine Bool.or
          (combine Bool.or
            (combine Bool.or (polyNatEq hea (polyConst [])) (polyNatEq heb (polyConst [])))
            (polyNatEq hea hn1))
          (polyNatEq heb hn1))
        he
    exact polyIte (polyNatEq hea heb) (polyConst (delimit (encodeNat 0)))
      (polyIte hcond (polyConst (delimit (encodeNat 1))) (polyConst (delimit (encodeNat 2))))
  have hMatrix : IsPolyTime emitMatrix := by
    apply polyFlatMapRange polyNPlus2Unary
    exact (polyFlatMapRange (polyAfterFrame.comp polyNPlus2Unary) hCell).comp polyDelimit
  have hWindows : IsPolyTime emitWindows :=
    polyFlatMapRange polyNPlus2Unary
      ((polyPack (polyConst (encodeNat 0))
        (polyEncodeAdd (polyAfterFrame.comp polyFirstFrame) (polyConst (encodeNat 1)))).comp
        polyDelimit)
  exact polyIte polyValidInput (polyPack hMatrix hWindows) (polyConst (bitEncode noTsp))

private theorem reduceRaw_eq_encode {x : Bits} {i : HamiltonianPathUndirectedInstance}
    (hx : bitDecode (α := HamiltonianPathUndirectedInstance) x = some i)
    (hw : HamiltonianPathUndirected.WellFormed i) (hb : i.1 ≤ i.2.length + 1) :
    reduceRaw x = bitEncode (tspOfGraph i) := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  have hn_val : decodeNat (firstFrame x) = i.1 := Option.some.inj hn
  have hlen : (marks [false] (afterFrame x)).length = i.2.length := marks_false_length_decode he
  have hn2 : nPlus2 x = i.1 + 2 := by
    simp only [nPlus2, hlen, hn_val]
    omega
  have hval : validInput x = true := (validInput_some hx).mpr ⟨hw, hb⟩
  have hEdgeRaw : ∀ u v : ℕ, hasEdgeRaw (afterFrame x) (encodeNat u) (encodeNat v) =
      hasEdge i.2 u v := by
    intro u v
    apply anyF_decode he
    intro b e hbe
    obtain ⟨hu, hv⟩ := decode_pair_fields hbe
    have hu' : decodeNat (firstFrame b) = e.1 := Option.some.inj hu
    have hv' : decodeNat (afterFrame b) = e.2 := Option.some.inj hv
    rw [Bool.eq_iff_iff]
    simp only [firstFrame_delimit, afterFrame_delimit, decode_encodeNat, hu', hv',
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  have hCell : ∀ a b : ℕ, emitCell x a b = delimit (encodeNat (travelEntry i.1 i.2 a b)) := by
    intro a b
    have h0 : decodeNat [] = 0 := rfl
    simp only [emitCell, travelEntry, hn_val, decode_encodeNat, h0, hEdgeRaw]
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hbd : a = 0 ∨ b = 0 ∨ a = i.1 + 1 ∨ b = i.1 + 1
      · rcases hbd with rfl | rfl | rfl | rfl <;> simp
      · push Not at hbd
        rcases hbd with ⟨h1, h2, h3, h4⟩
        simp only [h1, h2, h3, h4, decide_false, Bool.false_or, or_self, ↓reduceIte]
        cases hasEdge i.2 (a - 1) (b - 1) <;> rfl
  have hMat : emitMatrix x = bitEncode (tspMatrix i.1 i.2) := by
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, tspMatrix, List.flatMap_map,
      emitMatrix, hn2]
    congr 1
    funext a
    congr 1
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_map]
    congr 1
    funext b
    exact hCell a b
  have hWin : emitWindows x = bitEncode (tspWindows i.1) := by
    rw [emitWindows, hn2, hn_val, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
      tspWindows]
    clear hn he hn_val hlen hn2 hval hEdgeRaw hCell hMat
    generalize i.1 + 2 = m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ', List.flatMap_append]
      rfl
  rw [reduceRaw, hval, ite_eq_left rfl, hMat, hWin]
  rfl

private theorem reduceRaw_correct (x : Bits) :
    hamiltonianPathUndirectedDec x = tspTimeWindowsFeasibilityDec (reduceRaw x) := by
  cases hx : bitDecode (α := HamiltonianPathUndirectedInstance) x with
  | none =>
    rw [hamiltonianPathUndirectedDec, hx, reduceRaw, validInput_none hx]
    simpa using noTsp_dec_false.symm
  | some i =>
    by_cases hok : HamiltonianPathUndirected.WellFormed i ∧ i.1 ≤ i.2.length + 1
    · rw [reduceRaw_eq_encode hx hok.1 hok.2, hamiltonianPathUndirectedDec, hx,
        tspTimeWindowsFeasibilityDec, bitDecode_bitEncode, Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, hok.1, wellFormed_tspOfGraph, true_and]
      exact ⟨feasible_tsp_of_hamPath, hamPath_of_feasible_tsp hok.1.1⟩
    · have hval : validInput x = false := Bool.eq_false_iff.mpr fun h =>
        hok ((validInput_some hx).mp h)
      rw [reduceRaw, hval, ite_eq_right (by decide), noTsp_dec_false,
        hamiltonianPathUndirectedDec, hx, decide_eq_false_iff_not]
      rintro ⟨hw, hf⟩
      exact hok ⟨hw, vertices_le_edges_succ hf⟩

/-- **SAT reduces to TRAVELING SALESMAN WITH TIME WINDOWS: FEASIBILITY.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Savelsbergh (1985); Savelsbergh, CWI Tract 75 (1992),
Section 4.1. -/
public theorem satDec_polyManyOneRed_tspTimeWindowsFeasibility :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec tspTimeWindowsFeasibilityDec :=
  HamiltonianPathUndirected.satDec_polyManyOneRed_hamiltonianPathUndirected.trans
    ⟨reduceRaw, polyReduceRaw, reduceRaw_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TspTimeWindowsFeasibility
