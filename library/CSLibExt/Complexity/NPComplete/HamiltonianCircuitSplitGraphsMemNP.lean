/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitSplitGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# HAMILTONIAN CIRCUIT on split graphs belongs to NP

A certificate for an instance `(n, E)` is a triple `(S, P, C)` of lists of natural numbers: `S`
enumerates the vertices `0, …, n - 1` in strictly increasing order, `P` lists the vertices along a
Hamiltonian cycle, and `C` lists the vertices of a clique whose complement is an independent set.
The check `check (n, E) (S, P, C)` tests that

* `GraphColoring.Verification.ok n n E E` passes (coloring each vertex with itself), which holds
  exactly when `E` has no duplicate or reversed edges, no self-loops and all endpoints below `n`;
* `2 < n`, so `3 ≤ n` and `0 < n`;
* `S` has length `n`, increases strictly and stays below `n`, forcing `S = [0, …, n - 1]`;
* `P` has length `n` and contains every vertex of `S`, making `P` a permutation of `0, …, n - 1`;
* every consecutive cyclic pair in `P` (including the wrap-around from the last entry to the first)
  is joined by an edge in `E`, giving a copy of `SimpleGraph.cycleGraph n` in `Graph (n, E)` and
  hence `SimpleGraph.IsHamiltonian`;
* every pair of distinct entries of `C` is joined by an edge in `E` (so `{v | v.val ∈ C}` is a
  clique), and every edge in `E` has at least one endpoint in `C` (so its complement is an
  independent set).

On a yes-instance `(n, E)` encoded by `x`, the `n` edges of a Hamiltonian cycle are distinct
undirected edges of `E`, so `n ≤ E.length ≤ |x|`; thus the canonical certificate has at most
`15 (|x| + 1)²` bits. The verifier `verify` runs `check` on raw bit strings in polynomial time via
`GraphColoring.Verification.isPolyTime_gcCheck` and the frame loops of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitSplitGraphs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open HamiltonianCycleUndirected
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- A certificate `(S, P, C)`: the sorted vertex list `S`, the cycle ordering `P` and the clique
vertex list `C`. -/
private abbrev Certificate := List ℕ × List ℕ × List ℕ

/-- Whether `L` is nonempty, strictly increasing and bounded above by `n`. -/
private def ascList (L : List ℕ) (n : ℕ) : Bool :=
  decide (L.length = (L.tail ++ [n]).length) &&
    (L.zip (L.tail ++ [n])).all fun p => decide (p.1 < p.2)

/-- Whether every consecutive cyclic pair of `P` is joined by an edge of `E`. -/
private def cycAdj (E : List (ℕ × ℕ)) (P : List ℕ) : Bool :=
  decide (P.length = (P.tail ++ [P.headD 0]).length) &&
    (P.zip (P.tail ++ [P.headD 0])).all fun p => E.contains (p.1, p.2) || E.contains (p.2, p.1)

/-- The certificate check on a decoded instance `(n, E)` and certificate `(S, P, C)`. -/
private def check (i : HamiltonianCycleUndirectedInstance) (c : Certificate) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2 i.2 &&
    decide (2 < i.1) &&
    decide (c.1.length = i.1) &&
    ascList c.1 i.1 &&
    decide (c.2.1.length = i.1) &&
    c.1.all (fun v => c.2.1.contains v) &&
    cycAdj i.2 c.2.1 &&
    c.2.2.all (fun u =>
      c.2.2.all fun v => decide (u = v) || i.2.contains (u, v) || i.2.contains (v, u)) &&
    i.2.all (fun e => c.2.2.contains e.1 || c.2.2.contains e.2)

private theorem mem_of_ascList {S : List ℕ} {n : ℕ} (hS : S.length = n)
    (hasc : ascList S n = true) {v : ℕ} (hv : v < n) : v ∈ S := by
  simp only [ascList, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hasc
  obtain ⟨hlen, hzip⟩ := hasc
  have hstep : ∀ k (hk : k < n), S[k]'(by omega) < (S.tail ++ [n])[k]'(by omega) := by
    intro k hk
    have hmem : (S[k]'(by omega), (S.tail ++ [n])[k]'(by omega)) ∈ S.zip (S.tail ++ [n]) := by
      have hk' : k < (S.zip (S.tail ++ [n])).length := by simp [List.length_zip]; omega
      simpa [List.getElem_zip] using List.getElem_mem hk'
    exact hzip _ hmem
  have htail : ∀ k (hk : k + 1 < n), (S.tail ++ [n])[k]'(by omega) = S[k + 1]'(by omega) := by
    intro k hk
    have ht : k < S.tail.length := by simp [List.length_tail]; omega
    rw [List.getElem_append_left ht, List.getElem_tail]
  have hlast : (S.tail ++ [n])[n - 1]'(by omega) = n := by
    have ht : S.tail.length = n - 1 := by simp [List.length_tail, hS]
    rw [List.getElem_append_right (by omega)]
    simp [ht]
  have hge : ∀ k (hk : k < n), k ≤ S[k]'(by omega) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep k (by omega)
      rw [htail k hk] at h2
      omega
  have hle : ∀ d k (hk : k < n), d = n - 1 - k → S[k]'(by omega) + d < n := by
    intro d
    induction d with
    | zero =>
      intro k hk hd
      have hk' : k = n - 1 := by omega
      subst hk'
      have h2 := hstep (n - 1) hk
      rw [hlast] at h2
      omega
    | succ d ih =>
      intro k hk hd
      have hk1 : k + 1 < n := by omega
      have h1 := ih (k + 1) hk1 (by omega)
      have h2 := hstep k hk
      rw [htail k hk1] at h2
      omega
  have heq : S[v]'(by omega) = v := by
    have h1 := hge v hv
    have h2 := hle (n - 1 - v) v hv rfl
    omega
  rw [← heq]
  exact List.getElem_mem (by omega)

/-- **Soundness.** A passing certificate witnesses a well-formed, feasible instance. -/
private theorem check_sound {i : HamiltonianCycleUndirectedInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  classical
  obtain ⟨n, E⟩ := i
  obtain ⟨S, P, C⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hok, hn2⟩, hSlen⟩, hasc⟩, hPlen⟩, hSP⟩, hcyc⟩, hclq⟩, hind⟩ := h
  have hwfE := (GraphColoring.Verification.sound hok).1
  have hwf0 : HamiltonianCycleUndirected.WellFormed (n, E) := ⟨by omega, hwfE.1, hwfE.2⟩
  -- Every vertex below `n` lies in `P`, and `P` has length `n`, so `P` permutes `0..n-1`.
  have hPall : ∀ v < n, v ∈ P := fun v hv =>
    List.contains_iff_mem.mp (hSP v (mem_of_ascList hSlen hasc hv))
  have hsub : Finset.range n ⊆ P.toFinset := fun v hv =>
    List.mem_toFinset.mpr (hPall v (Finset.mem_range.mp hv))
  have hcard_ge : n ≤ P.toFinset.card := by
    simpa [Finset.card_range] using Finset.card_le_card hsub
  have hcard_eq : P.toFinset.card = P.length :=
    le_antisymm (List.toFinset_card_le P) (by omega)
  have hPnd : P.Nodup :=
    List.dedup_eq_self.mp
      ((List.dedup_sublist P).eq_of_length (by simpa [List.card_toFinset] using hcard_eq))
  have hPrange : Finset.range n = P.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by simp [hcard_eq, hPlen])
  have hPlt : ∀ v ∈ P, v < n := fun v hv =>
    Finset.mem_range.mp (hPrange ▸ List.mem_toFinset.mpr hv)
  -- Split-graph partition given by `C`.
  have hsplit : DominatingSetSplitGraphs.IsSplitGraph (Graph (n, E)) := by
    refine ⟨Finset.univ.filter fun v : Fin n => (v : ℕ) ∈ C, ?_, ?_⟩
    · intro u hu v hv huv
      have huC : (u : ℕ) ∈ C := by simpa using hu
      have hvC : (v : ℕ) ∈ C := by simpa using hv
      have hcell := hclq (u : ℕ) huC (v : ℕ) hvC
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hcell
      have hne : (u : ℕ) ≠ (v : ℕ) := fun heq => huv (Fin.ext heq)
      rcases hcell with (h1 | h1) | h1
      · exact absurd h1 hne
      · exact ⟨huv, Or.inl h1⟩
      · exact ⟨huv, Or.inr h1⟩
    · intro u hu v hv huv hadj
      have huC : (u : ℕ) ∉ C := by simpa using hu
      have hvC : (v : ℕ) ∉ C := by simpa using hv
      rcases hadj.2 with he | he
      · have := hind ((u : ℕ), (v : ℕ)) he
        simp only [Bool.or_eq_true, List.contains_iff_mem] at this
        exact this.elim huC hvC
      · have := hind ((v : ℕ), (u : ℕ)) he
        simp only [Bool.or_eq_true, List.contains_iff_mem] at this
        exact this.elim hvC huC
  -- Hamiltonian cycle from `P`, via `cycleGraph n ⊑ Graph (n, E)`.
  have hham : (Graph (n, E)).IsHamiltonian := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by simp), Fintype.card_fin]
    let f : Fin (m + 3) → Fin (m + 3) := fun k =>
      ⟨P[k.val]'(by omega), hPlt _ (List.getElem_mem (by omega))⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      have hval : P[a.val]'(by omega) = P[b.val]'(by omega) := congrArg Fin.val hab
      exact Fin.ext ((List.Nodup.getElem_inj_iff hPnd).mp hval)
    simp only [cycAdj, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcyc
    have hstep : ∀ k : Fin (m + 3), (Graph (m + 3, E)).Adj (f k) (f (k + 1)) := by
      intro k
      have hk1 : (k + 1 : Fin (m + 3)) ≠ k := by
        intro heq
        have h0 : (1 : Fin (m + 3)) = 0 := by
          have := congrArg (· - k) heq
          simp at this
        have h1 : (1 : Fin (m + 3)).val = 0 := congrArg Fin.val h0
        simp at h1
      have hne : f k ≠ f (k + 1) := fun h => hk1 (hf_inj h).symm
      have hmem : (P[k.val]'(by omega), (P.tail ++ [P.headD 0])[k.val]'(by omega)) ∈
          P.zip (P.tail ++ [P.headD 0]) := by
        have hk' : k.val < (P.zip (P.tail ++ [P.headD 0])).length := by
          simp [List.length_zip]; omega
        simpa [List.getElem_zip] using List.getElem_mem hk'
      have hadj : (P[k.val]'(by omega), (P.tail ++ [P.headD 0])[k.val]'(by omega)) ∈ E ∨
          ((P.tail ++ [P.headD 0])[k.val]'(by omega), P[k.val]'(by omega)) ∈ E := by
        simpa [Bool.or_eq_true, List.contains_iff_mem] using hcyc.2 _ hmem
      have hk1lt : (k + 1 : Fin (m + 3)).val < P.length := by rw [hPlen]; exact (k + 1).isLt
      have hPhead : P.headD 0 = P[0]'(by omega) := by
        cases P with
        | nil => simp at hPlen
        | cons _ _ => rfl
      have hnext : (P.tail ++ [P.headD 0])[k.val]'(by omega) =
          P[(k + 1 : Fin (m + 3)).val]'hk1lt := by
        have hval1 : (k + 1 : Fin (m + 3)).val = (k.val + 1) % (m + 3) := by
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < m + 3 by omega)]
        by_cases hlt : k.val + 1 < m + 3
        · have ht : k.val < P.tail.length := by simp [List.length_tail]; omega
          rw [List.getElem_append_left ht, List.getElem_tail]
          congr 1
          rw [hval1, Nat.mod_eq_of_lt hlt]
        · have hk_last : k.val = m + 2 := by omega
          have ht : P.tail.length = m + 2 := by simp [List.length_tail, hPlen]
          rw [List.getElem_append_right (by omega)]
          simp only [hk_last, ht, Nat.sub_self, List.getElem_cons_zero]
          have hmod : (k + 1 : Fin (m + 3)).val = 0 := by
            rw [hval1, hk_last, show m + 2 + 1 = m + 3 by omega, Nat.mod_self]
          simp only [hmod, hPhead]
      rw [hnext] at hadj
      exact ⟨hne, hadj⟩
    refine ⟨SimpleGraph.Copy.mk ⟨f, ?_⟩ hf_inj⟩
    intro a b hab
    rw [SimpleGraph.cycleGraph_adj] at hab
    rcases hab with h1 | h1
    · have ha : a = b + 1 := sub_eq_iff_eq_add'.mp h1
      subst ha
      exact (hstep b).symm
    · have hb : b = a + 1 := sub_eq_iff_eq_add'.mp h1
      subst hb
      exact hstep a
  exact ⟨⟨hwf0, hsplit⟩, ⟨by omega, hham⟩⟩

/-- Every well-formed edge list passes `GraphColoring.Verification.ok n n E E` when each vertex is
given itself as its color. -/
private theorem ok_self {n : ℕ} {E : List (ℕ × ℕ)}
    (hw : HamiltonianCycleUndirected.WellFormed (n, E)) :
    GraphColoring.Verification.ok n n E E = true := by
  obtain ⟨hn, hnd, hE⟩ := hw
  have hrecs : GraphColoring.Verification.recs E E = E.map fun e => (e.1, e.2, e.1, e.2) := by
    simpa using GraphColoring.Verification.recs_map E id
  simp only [GraphColoring.Verification.ok, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq, List.all_eq_true, true_and]
  refine ⟨⟨Or.inr (by omega), ?_⟩, ?_⟩
  · rw [hrecs]
    intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h1, h2, h3, -⟩ := hE e he
    exact (GraphColoring.Verification.single_iff n n (e.1, e.2, e.1, e.2)).mpr
      ⟨h1, h2, h1, h2, h3, h3⟩
  · rw [GraphColoring.Verification.allPairs_iff, hrecs, List.pairwise_map]
    refine hnd.imp_of_mem ?_
    intro a b ha hb hab
    rw [GraphColoring.Verification.pairOk_iff]
    refine ⟨?_, ?_, id, id, id, id⟩
    · rintro ⟨h1, h2⟩
      exact hab (Prod.ext h1 h2)
    · rintro ⟨h1, h2⟩
      have hrev : (a.2, a.1) = b := Prod.ext h2 h1
      exact (hE a ha).2.2.2 (hrev ▸ hb)

/-- **Completeness and size bound.** Every well-formed feasible instance encoded by `x` has a
passing certificate of length at most `15 (|x| + 1)²`. -/
private theorem check_complete {x : List Bool} {i : HamiltonianCycleUndirectedInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : HamiltonianCycleUndirectedFeasible i) :
    ∃ c : Certificate, (bitEncode c).length ≤ 15 * (x.length + 1) ^ 2 ∧ check i c = true := by
  classical
  obtain ⟨n, E⟩ := i
  obtain ⟨hw0, ⟨C, hC_clq, hC_ind⟩⟩ := hw
  obtain ⟨hn3, hham⟩ := hf
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hcopy : SimpleGraph.IsContained (SimpleGraph.cycleGraph (m + 3)) (Graph (m + 3, E)) := by
    have h := (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by simp)).mp hham
    rw [Fintype.card_fin] at h
    exact h
  obtain ⟨φ⟩ := hcopy
  let S : List ℕ := List.range (m + 3)
  let P : List ℕ := (List.finRange (m + 3)).map fun k => (φ k : ℕ)
  let Cl : List ℕ := C.toList.map Fin.val
  -- Each of the `m + 3` cycle edges is a distinct undirected edge of `E`, so `m + 3 ≤ E.length`.
  have hn_le_E : m + 3 ≤ E.length := by
    let g : Fin (m + 3) → Sym2 (Fin (m + 3)) := fun k => s(φ k, φ (k + 1))
    have hg_inj : Function.Injective g := by
      intro a b hab
      have hsym : (φ a = φ b ∧ φ (a + 1) = φ (b + 1)) ∨
          (φ a = φ (b + 1) ∧ φ (a + 1) = φ b) := Sym2.eq_iff.mp hab
      rcases hsym with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact φ.injective h1
      · have ha : a = b + 1 := φ.injective h1
        have hb : a + 1 = b := φ.injective h2
        have h20 : (1 + 1 : Fin (m + 3)) = 0 := by
          have : b + (1 + 1) = b := by rw [← add_assoc, ← ha, hb]
          have := congrArg (· - b) this
          simpa using this
        have hval : ((1 + 1 : Fin (m + 3)) : ℕ) = 0 := congrArg Fin.val h20
        simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < m + 3 by omega),
          Nat.mod_eq_of_lt (show 2 < m + 3 by omega)] at hval
    let toEdge : ℕ × ℕ → Sym2 (Fin (m + 3)) := fun e =>
      if h : e.1 < m + 3 ∧ e.2 < m + 3 then s(⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else s(0, 0)
    have hsub : Finset.univ.image g ⊆ (E.map toEdge).toFinset := by
      intro e he
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp he
      have hcyc_adj : (SimpleGraph.cycleGraph (m + 3)).Adj k (k + 1) := by
        rw [SimpleGraph.cycleGraph_adj]
        exact Or.inr (by simp)
      have hadj : (Graph (m + 3, E)).Adj (φ k) (φ (k + 1)) := φ.toHom.map_rel hcyc_adj
      rw [List.mem_toFinset, List.mem_map]
      rcases hadj.2 with h1 | h1
      · refine ⟨((φ k).val, (φ (k + 1)).val), h1, ?_⟩
        simp [toEdge, (φ k).isLt, (φ (k + 1)).isLt, g]
      · refine ⟨((φ (k + 1)).val, (φ k).val), h1, ?_⟩
        simp [toEdge, (φ k).isLt, (φ (k + 1)).isLt, g, Sym2.eq_swap]
    have hcard1 : (Finset.univ.image g).card = m + 3 := by
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
    have hcard2 : (E.map toEdge).toFinset.card ≤ E.length := by
      calc (E.map toEdge).toFinset.card ≤ (E.map toEdge).length := List.toFinset_card_le _
        _ = E.length := List.length_map _
    exact hcard1 ▸ (Finset.card_le_card hsub).trans hcard2
  have hn_le_x : m + 3 ≤ x.length :=
    hn_le_E.trans (Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le hx)
  have hsize : ∀ a < m + 3, a.size ≤ x.length := fun a ha =>
    Nat.size_le.mpr (lt_trans (lt_of_lt_of_le ha hn_le_x) Nat.lt_two_pow_self)
  have hS_enc : (bitEncode S).length ≤ x.length * (2 * x.length + 1) := by
    have h1 := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le S x.length fun a ha =>
      hsize a (List.mem_range.mp ha)
    have h2 : S.length ≤ x.length := by simpa [S] using hn_le_x
    exact h1.trans (Nat.mul_le_mul_right _ h2)
  have hP_enc : (bitEncode P).length ≤ x.length * (2 * x.length + 1) := by
    have h1 := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le P x.length
      fun a ha => by
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp ha
        exact hsize (φ k).val (φ k).isLt
    have h2 : P.length ≤ x.length := by simpa [P] using hn_le_x
    exact h1.trans (Nat.mul_le_mul_right _ h2)
  have hC_enc : (bitEncode Cl).length ≤ x.length * (2 * x.length + 1) := by
    have h1 := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le Cl x.length
      fun a ha => by
        obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
        exact hsize v.val v.isLt
    have h2 : Cl.length ≤ x.length := by
      have : C.card ≤ m + 3 := by simpa using C.card_le_univ
      simpa [Cl] using this.trans hn_le_x
    exact h1.trans (Nat.mul_le_mul_right _ h2)
  refine ⟨(S, P, Cl), ?_, ?_⟩
  · change (delimit (bitEncode S) ++ (delimit (bitEncode P) ++ bitEncode Cl)).length ≤ _
    simp only [List.length_append, length_delimit]
    nlinarith
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨ok_self hw0, by omega⟩, by simp [S]⟩, ?_⟩, by simp [P]⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · -- `ascList S (m + 3) = true`
      simp only [ascList, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨by simp [S], ?_⟩
      intro p hp
      obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
      have hk' : k < m + 3 := by
        simp only [List.length_zip, S, List.length_range, List.length_append, List.length_tail,
          List.length_singleton] at hk
        omega
      rw [← hpk, List.getElem_zip]
      simp only [S, List.getElem_range]
      by_cases hlt : k + 1 < m + 3
      · have ht : k < (List.range (m + 3)).tail.length := by simp; omega
        rw [List.getElem_append_left ht, List.getElem_tail, List.getElem_range]
        omega
      · have hk_last : k = m + 2 := by omega
        have ht : (List.range (m + 3)).tail.length = m + 2 := by simp
        rw [List.getElem_append_right (by omega)]
        simp [hk_last]
    · -- `S.all (fun v => P.contains v) = true`
      intro v hv
      have hvn : v < m + 3 := List.mem_range.mp hv
      have hsurj : Function.Surjective φ := Finite.injective_iff_surjective.mp φ.injective
      obtain ⟨k, hk⟩ := hsurj ⟨v, hvn⟩
      rw [List.contains_iff_mem]
      exact List.mem_map.mpr ⟨k, List.mem_finRange k, congrArg Fin.val hk⟩
    · -- `cycAdj E P = true`
      simp only [cycAdj, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨by simp [P], ?_⟩
      intro p hp
      obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
      have hk' : k < m + 3 := by
        simp only [List.length_zip, P, List.length_map, List.length_finRange, List.length_append,
          List.length_tail, List.length_singleton] at hk
        omega
      rw [← hpk, List.getElem_zip, Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem]
      let kf : Fin (m + 3) := ⟨k, hk'⟩
      have hP_get : ∀ j : Fin (m + 3), P[j.val]'(by simp [P]) = (φ j : ℕ) := fun j => by
        simp [P]
      have hPhead : P.headD 0 = (φ 0 : ℕ) := by
        simp [P, List.finRange_succ]
      have hnext : (P.tail ++ [P.headD 0])[k]'(by simp [P]; omega) = (φ (kf + 1) : ℕ) := by
        have hval1 : (kf + 1 : Fin (m + 3)).val = (k + 1) % (m + 3) := by
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < m + 3 by omega)]
        by_cases hlt : k + 1 < m + 3
        · have ht : k < P.tail.length := by simp [P]; omega
          rw [List.getElem_append_left ht, List.getElem_tail]
          have hidx : (kf + 1 : Fin (m + 3)).val = k + 1 := by
            rw [hval1, Nat.mod_eq_of_lt hlt]
          simpa [hidx] using hP_get (kf + 1)
        · have hk_last : k = m + 2 := by omega
          have ht : P.tail.length = m + 2 := by simp [P]
          rw [List.getElem_append_right (by omega)]
          simp only [hk_last, ht, Nat.sub_self, List.getElem_cons_zero, hPhead]
          have hidx : (kf + 1 : Fin (m + 3)) = 0 := Fin.ext (by
            rw [hval1, show k + 1 = m + 3 by omega, Nat.mod_self]; rfl)
          rw [hidx]
      rw [hP_get kf, hnext]
      have hcyc_adj : (SimpleGraph.cycleGraph (m + 3)).Adj kf (kf + 1) := by
        rw [SimpleGraph.cycleGraph_adj]
        exact Or.inr (by simp)
      exact (φ.toHom.map_rel hcyc_adj).2
    · -- Clique condition on `Cl`
      intro u hu v hv
      obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
      obtain ⟨v', hv', rfl⟩ := List.mem_map.mp hv
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem]
      by_cases huv : u' = v'
      · exact Or.inl (Or.inl (congrArg Fin.val huv))
      · rcases (hC_clq (Finset.mem_toList.mp hu') (Finset.mem_toList.mp hv') huv).2 with h1 | h1
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1
    · -- Independent set condition on `Cᶜ`
      intro e he
      obtain ⟨h1, h2, h3, -⟩ := hw0.2.2 e he
      let u : Fin (m + 3) := ⟨e.1, h1⟩
      let v : Fin (m + 3) := ⟨e.2, h2⟩
      have hadj : (Graph (m + 3, E)).Adj u v := ⟨fun h => h3 (congrArg Fin.val h), Or.inl he⟩
      simp only [Bool.or_eq_true, List.contains_iff_mem]
      by_cases hu : u ∈ C
      · exact Or.inl (List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu, rfl⟩)
      · by_cases hv : v ∈ C
        · exact Or.inr (List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩)
        · exfalso
          exact hC_ind (by simpa using hu) (by simpa using hv)
            (fun h => h3 (congrArg Fin.val h)) hadj

/-! ### The check on raw bit strings -/

private def natEqRaw (a b : List Bool) : Bool :=
  decide (decodeNat b = decodeNat a)

private def natLtRaw (_ a b : List Bool) : Bool :=
  decide (decodeNat a < decodeNat b)

private def edgeMatchRaw (uv e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame uv)) &&
      decide (decodeNat (afterFrame e) = decodeNat (afterFrame uv))) ||
    (decide (decodeNat (firstFrame e) = decodeNat (afterFrame uv)) &&
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame uv)))

private def adjRaw (E a b : List Bool) : Bool :=
  anyF edgeMatchRaw (delimit a ++ b) E

private def inListRaw (L v : List Bool) : Bool :=
  anyF natEqRaw v L

private def cliqueCellRaw (c v : List Bool) : Bool :=
  decide (decodeNat (afterFrame c) = decodeNat v) ||
    adjRaw (firstFrame c) (afterFrame c) v

private def cliqueRowRaw (c u : List Bool) : Bool :=
  allF cliqueCellRaw (delimit (firstFrame c) ++ u) (afterFrame c)

private def indepEdgeRaw (C e : List Bool) : Bool :=
  inListRaw C (firstFrame e) || inListRaw C (afterFrame e)

private def checkFields (N E S P C : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) E &&
    decide (decodeNat (encodeNat 2) < decodeNat N) &&
    frameCountEq N S &&
    all2 natLtRaw [] S (afterFrame S ++ delimit N) &&
    frameCountEq N P &&
    allF inListRaw P S &&
    all2 adjRaw E P (afterFrame P ++ delimit (firstFrame P)) &&
    allF cliqueRowRaw (delimit E ++ C) C &&
    allF indepEdgeRaw C E

private def checkRaw (x w : List Bool) : Bool :=
  checkFields (firstFrame x) (afterFrame x) (firstFrame w) (firstFrame (afterFrame w))
    (afterFrame (afterFrame w))

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := HamiltonianCycleUndirectedInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check agrees with the decoded check -/

private theorem all2_shift_nat {P : List Bool → List Bool → List Bool → Bool} {Q : ℕ → ℕ → Bool}
    {c x s : List Bool} {as : List ℕ} (hx : bitDecode (α := List ℕ) x = some as)
    (hPQ : ∀ a b, P c a b = Q (decodeNat a) (decodeNat b)) :
    all2 P c x (afterFrame x ++ delimit s) =
      (decide (as.length = (as.tail ++ [decodeNat s]).length) &&
        (as.zip (as.tail ++ [decodeNat s])).all fun p => Q p.1 p.2) := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at hx
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hx
  have hxe : x = (bs.map delimit).flatten :=
    Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have hshift : afterFrame x ++ delimit s = ((bs.tail ++ [s]).map delimit).flatten := by
    subst hxe
    cases bs with
    | nil => simp
    | cons b₀ bs => simp [afterFrame_delimit]
  have hmap : (bs.tail ++ [s]).map decodeNat = (bs.map decodeNat).tail ++ [decodeNat s] := by
    cases bs <;> simp
  rw [hshift, hxe, all2_frames, ← hmap]
  simp only [List.length_map, List.zip_map, List.all_map, Function.comp_def, hPQ,
    Prod.map_fst, Prod.map_snd]

private theorem adjRaw_eq {E : List Bool} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es)
    (a b : List Bool) :
    adjRaw E a b =
      (es.contains (decodeNat a, decodeNat b) || es.contains (decodeNat b, decodeNat a)) := by
  unfold adjRaw
  rw [anyF_decode (Q := fun p =>
      (decide (p.1 = decodeNat a) && decide (p.2 = decodeNat b)) ||
        (decide (p.1 = decodeNat b) && decide (p.2 = decodeNat a))) hE fun e p he => by
    obtain ⟨he1, he2⟩ := decode_pair_fields he
    simp [edgeMatchRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj he1,
      Option.some.inj he2]]
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.contains_iff_mem]
  constructor
  · rintro ⟨⟨u, v⟩, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl he
    · exact Or.inr he
  · rintro (h | h)
    · exact ⟨(decodeNat a, decodeNat b), h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(decodeNat b, decodeNat a), h, Or.inr ⟨rfl, rfl⟩⟩

private theorem inListRaw_eq {L : List Bool} {ls : List ℕ} (hL : bitDecode L = some ls)
    (v : List Bool) : inListRaw L v = ls.contains (decodeNat v) := by
  unfold inListRaw
  rw [anyF_decode (Q := fun u => decide (u = decodeNat v)) hL fun u a hu => by
    simp [natEqRaw, Option.some.inj hu]]
  rw [Bool.eq_iff_iff]
  simp

private theorem checkRaw_eq {x w : List Bool} {i : HamiltonianCycleUndirectedInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n, E⟩ := i
  obtain ⟨S, P, C⟩ := c
  obtain ⟨hN, hE⟩ := decode_pair_fields hx
  obtain ⟨hS, hw1⟩ := decode_pair_fields hw
  obtain ⟨hP, hC⟩ := decode_pair_fields hw1
  have hn : decodeNat (firstFrame x) = n := Option.some.inj hN
  have hgc : GraphColoring.Verification.gcCheck
      (delimit (firstFrame x) ++ (delimit (afterFrame x) ++ firstFrame x)) (afterFrame x) =
      GraphColoring.Verification.ok n n E E := by
    have hinst : bitDecode (α := GraphColoring.GraphColoringInstance)
        (delimit (firstFrame x) ++ (delimit (afterFrame x) ++ firstFrame x)) = some (n, E, n) := by
      simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
        Option.bind_some, hN, hE, Option.map_some]
    rw [GraphColoring.Verification.gcCheck, hinst, hE]
  have h2 : decodeNat (encodeNat 2) = 2 := decode_encodeNat 2
  have hasc : all2 natLtRaw [] (firstFrame w)
      (afterFrame (firstFrame w) ++ delimit (firstFrame x)) = ascList S n := by
    rw [all2_shift_nat (Q := fun a b => decide (a < b)) hS (fun _ _ => rfl), hn]
    rfl
  have hSP : allF inListRaw (firstFrame (afterFrame w)) (firstFrame w) =
      S.all (fun v => P.contains v) := by
    refine allF_decode hS fun v a hv => ?_
    rw [inListRaw_eq hP, Option.some.inj hv]
  have hP0 : decodeNat (firstFrame (firstFrame (afterFrame w))) = P.headD 0 := by
    rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at hP
    obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hP
    rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
    cases bs with
    | nil => rfl
    | cons b₀ bs => simp [firstFrame_delimit]
  have hcyc : all2 adjRaw (afterFrame x) (firstFrame (afterFrame w))
      (afterFrame (firstFrame (afterFrame w)) ++ delimit (firstFrame (firstFrame (afterFrame w)))) =
      cycAdj E P := by
    rw [all2_shift_nat (Q := fun a b => E.contains (a, b) || E.contains (b, a)) hP (adjRaw_eq hE),
      hP0]
    rfl
  have hclq : allF cliqueRowRaw (delimit (afterFrame x) ++ afterFrame (afterFrame w))
      (afterFrame (afterFrame w)) =
      C.all (fun u => C.all fun v => decide (u = v) || E.contains (u, v) || E.contains (v, u)) := by
    refine allF_decode hC fun u a hu => ?_
    simp only [cliqueRowRaw, firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hC fun v b hv => ?_
    simp only [cliqueCellRaw, firstFrame_delimit, afterFrame_delimit, adjRaw_eq hE,
      Option.some.inj hu, Option.some.inj hv, Bool.or_assoc]
  have hind : allF indepEdgeRaw (afterFrame (afterFrame w)) (afterFrame x) =
      E.all (fun e => C.contains e.1 || C.contains e.2) := by
    refine allF_decode hE fun e p he => ?_
    obtain ⟨he1, he2⟩ := decode_pair_fields he
    simp [indepEdgeRaw, inListRaw_eq hC, Option.some.inj he1, Option.some.inj he2]
  simp only [checkRaw, checkFields, check, hgc, h2, hn, frameCountEq_decode hS, hasc,
    frameCountEq_decode hP, hSP, hcyc, hclq, hind]

private theorem verify_of_decode {x w : List Bool} {i : HamiltonianCycleUndirectedInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

/-! ### The verifier is polynomial-time -/

private theorem polyAdjRaw {e a b : List Bool → List Bool} (he : IsPolyTime e)
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime fun s => adjRaw (e s) (a s) (b s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hEM : IsPolyTime fun s => edgeMatchRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA)))
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA)) (polyNatEq (hA.comp hA) (hF.comp hF)))
  exact polyAnyF hEM (polyPack ha hb) he

private theorem polyInListRaw {l v : List Bool → List Bool} (hl : IsPolyTime l)
    (hv : IsPolyTime v) : IsPolyTime fun s => inListRaw (l s) (v s) :=
  polyAnyF (polyNatEq polyAfterFrame polyFirstFrame) hv hl

private theorem polyCheckFields {N E S P C : List Bool → List Bool}
    (hN : IsPolyTime N) (hE : IsPolyTime E) (hS : IsPolyTime S) (hP : IsPolyTime P)
    (hC : IsPolyTime C) :
    IsPolyTime fun s => checkFields (N s) (E s) (S s) (P s) (C s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hApp := @Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
  have hD := Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit
  have hConst := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have hgc : IsPolyTime fun s =>
      GraphColoring.Verification.gcCheck (delimit (N s) ++ (delimit (E s) ++ N s)) (E s) :=
    (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair (polyPack hN (polyPack hE hN)) hE).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  have h2 : IsPolyTime fun s => decide (decodeNat (encodeNat 2) < decodeNat (N s)) :=
    polyNatLt (hConst (encodeNat 2)) hN
  have hSlen := polyFrameCountEq hN hS
  have hNatLt : IsPolyTime fun s =>
      natLtRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatLt (hA.comp hF) (hA.comp hA)
  have hasc := polyAll2 hNatLt (hConst []) hS (hApp (hS.comp hA) (hN.comp hD))
  have hPlen := polyFrameCountEq hN hP
  have hIn : IsPolyTime fun s => inListRaw (firstFrame s) (afterFrame s) :=
    polyInListRaw hF hA
  have hSP := polyAllF hIn hP hS
  have hAdj : IsPolyTime fun s =>
      adjRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAdjRaw hF (hA.comp hF) (hA.comp hA)
  have hcyc := polyAll2 hAdj hE hP (hApp (hP.comp hA) ((hP.comp hF).comp hD))
  have hCell : IsPolyTime fun s => cliqueCellRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (hF.comp hA) hA) (polyAdjRaw (hF.comp hF) (hF.comp hA) hA)
  have hRow : IsPolyTime fun s => cliqueRowRaw (firstFrame s) (afterFrame s) :=
    polyAllF hCell (polyPack (hF.comp hF) hA) (hF.comp hA)
  have hclq := polyAllF hRow (polyPack hE hC) hC
  have hInd : IsPolyTime fun s => indepEdgeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyInListRaw hF (hA.comp hF)) (polyInListRaw hF (hA.comp hA))
  have hind := polyAllF hInd hC hE
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      hgc h2) hSlen) hasc) hPlen) hSP) hcyc) hclq) hind

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hinst : PolyDecodable HamiltonianCycleUndirectedInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_list polyDecodable_nat))
  have hchk : IsPolyTime fun s =>
      checkRaw (Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits (firstFrame s))
        (Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits (afterFrame s)) :=
    polyCheckFields (hX.comp hF) (hX.comp hA) (hW.comp hF) ((hW.comp hA).comp hF)
      ((hW.comp hA).comp hA)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) hchk
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### Membership -/

/-- **HAMILTONIAN CIRCUIT on split graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitSplitGraphs_mem_NP :
    hamiltonianCircuitSplitGraphsDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 15 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x with
  | none =>
    simp [hamiltonianCircuitSplitGraphsDec, hx, verify]
  | some i =>
    simp only [hamiltonianCircuitSplitGraphsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hlen, hok⟩ := check_complete hx hw hf
      refine ⟨bitEncode c, ?_, ?_⟩
      · simpa using hlen
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact hok
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitSplitGraphs
