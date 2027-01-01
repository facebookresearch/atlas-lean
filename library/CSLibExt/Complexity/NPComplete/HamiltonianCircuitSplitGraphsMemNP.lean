/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitSplitGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle

/-!
# HAMILTONIAN CIRCUIT on split graphs belongs to NP

A certificate for an instance `(n, E)` is a pair `(L, C)` of lists of natural numbers: `L` lists the
vertices along a closed Hamiltonian tour, the first vertex again at the end, and `C` lists the
vertices of a clique whose complement is an independent set. The check `Check (n, E) (L, C)` asks
that

* `(n, E)` is well formed: `0 < n`, and `E` has no duplicate or reversed edges, no self-loops and
  all endpoints below `n`;
* `3 ≤ n`;
* `L` has length `n + 1`, its first and last entries agree, its entries are below `n`, and the
  entries after the first are distinct, so that they are the vertices `0, …, n - 1` in some order;
* every two consecutive entries of `L` are joined by an edge in `E`, so that
  `SimpleGraph.IsHamiltonian.of_cyclic_list` gives a Hamiltonian cycle;
* every pair of distinct entries of `C` is joined by an edge in `E` (so `{v | v.val ∈ C}` is a
  clique), and every edge in `E` has at least one endpoint in `C` (so its complement is an
  independent set).

On a yes-instance `(n, E)`, the `n` edges of a Hamiltonian cycle are distinct undirected edges of
`E`, so `n ≤ E.length ≤ m` for the encoded length `m` of the instance; thus a yes-instance has an
accepted certificate of encoded length at most `15 (m + 1)²`. The check on decoded values runs in
polynomial time, and `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` turns it into
membership in NP.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitSplitGraphs

open BitstringEncoding HamiltonianCycleUndirected
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded instances -/

/-- A certificate `(L, C)`: the closed tour `L` and the clique vertex list `C`. -/
private abbrev Certificate := List ℕ × List ℕ

/-- Whether `(u, v)` or `(v, u)` is an entry of `E`. -/
private def Joined (E : List (ℕ × ℕ)) (u v : ℕ) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E

/-- The certificate check on a decoded instance `(n, E)` and certificate `(L, C)`. -/
private def Check (i : HamiltonianCycleUndirectedInstance) (c : Certificate) : Prop :=
  HamiltonianCycleUndirected.WellFormed i ∧ 2 < i.1 ∧
    c.1.length = i.1 + 1 ∧ c.1.getD 0 0 = c.1.getD i.1 0 ∧ (∀ v ∈ c.1, v < i.1) ∧
    (c.1.drop 1).Nodup ∧
    (∀ k ∈ List.range (c.1.drop 1).length, Joined i.2 (c.1.getD k 0) (c.1.getD (k + 1) 0)) ∧
    (∀ u ∈ c.2, ∀ v ∈ c.2, u = v ∨ Joined i.2 u v) ∧ ∀ e ∈ i.2, e.1 ∈ c.2 ∨ e.2 ∈ c.2

/-- In a well-formed instance `(n, E)`, vertices `u` and `v` are adjacent exactly when `(u, v)` or
`(v, u)` is an entry of `E`. -/
private theorem adj_iff {n : ℕ} {E : List (ℕ × ℕ)}
    (hw : HamiltonianCycleUndirected.WellFormed (n, E)) (u v : Fin n) :
    (Graph (n, E)).Adj u v ↔ Joined E u v := by
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  exact h.elim (fun h => (hw.2.2 _ h).2.2.1 rfl) fun h => (hw.2.2 _ h).2.2.1 rfl

/-- **Soundness.** A passing certificate witnesses a well-formed, feasible instance. -/
private theorem check_sound {i : HamiltonianCycleUndirectedInstance} {c : Certificate}
    (h : Check i c) : WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  classical
  obtain ⟨n, E⟩ := i
  obtain ⟨L, C⟩ := c
  obtain ⟨hw, hn, hlen, hcl, hlt, hnd, hch, hcq, hin⟩ := h
  dsimp only at hn hlen hcl hlt hnd hch hcq hin
  lift L to List (Fin n) using hlt
  simp only [List.length_map, ← List.map_drop, List.drop_one, List.length_tail,
    List.mem_range] at hlen hnd hch
  have hget (k : ℕ) (hk : k < L.length) : (L.map Fin.val).getD k 0 = L[k] := by
    simp [List.getD_eq_getElem?_getD, hk]
  refine ⟨⟨hw, Finset.univ.filter fun v : Fin n => (v : ℕ) ∈ C, ?_, ?_⟩, hn,
    .of_cyclic_list _ L (List.ne_nil_of_length_pos (by omega)) ?_ ?_ (hnd.of_map _) ?_
      (by omega)⟩
  · intro u hu v hv huv
    exact (adj_iff hw u v).2 ((hcq u (by simpa using hu) v (by simpa using hv)).resolve_left
      fun h => huv (Fin.ext h))
  · intro u hu v hv _ huv
    simp only [Finset.mem_coe, Finset.mem_compl, Finset.mem_filter_univ] at hu hv
    rcases (adj_iff hw u v).1 huv with h | h
    · exact (hin _ h).elim hu hv
    · exact (hin _ h).elim hv hu
  · rw [hget 0 (by omega), hget n (by omega)] at hcl
    rw [List.head_eq_getElem, List.getLast_eq_getElem]
    simpa [hlen] using Fin.ext hcl
  · refine List.isChain_iff_getElem.2 fun k hk => (adj_iff hw _ _).2 ?_
    have := hch k (by omega)
    rwa [hget k (by omega), hget (k + 1) hk] at this
  · have := Finset.eq_univ_of_card L.tail.toFinset
      (by rw [List.toFinset_card_of_nodup (hnd.of_map _)]; simp [hlen])
    exact fun v => List.mem_toFinset.1 (this ▸ Finset.mem_univ v)

/-- **Completeness and size bound.** Every well-formed feasible instance has a passing certificate
of encoded length at most `15 (m + 1)²`, where `m` is the encoded length of the instance. -/
private theorem check_complete {i : HamiltonianCycleUndirectedInstance} (hw : WellFormed i)
    (hf : HamiltonianCycleUndirectedFeasible i) :
    ∃ c : Certificate, Check i c ∧
      (bitEncode c).length ≤ 15 * ((bitEncode i).length + 1) ^ 2 := by
  classical
  obtain ⟨n, E⟩ := i
  obtain ⟨hw, C, hcq, hin⟩ := hw
  obtain ⟨hn, hham⟩ := hf
  dsimp only at hn hham
  obtain ⟨a, p, hp⟩ := hham (by simp; omega)
  have hlen : p.length = n := by simpa using hp.length_eq
  have hget (k : ℕ) (hk : k ≤ n) : (p.support.map Fin.val).getD k 0 = p.getVert k := by
    rw [p.getVert_eq_support_getElem (by omega)]
    simp [List.getD_eq_getElem?_getD, hlen, Nat.lt_succ_of_le hk]
  -- The cycle has `n` distinct edges, each listed in `E`.
  have hE : n ≤ E.length := by
    have hsub : p.edges.map (Sym2.map Fin.val) ⊆ E.map fun e => s(e.1, e.2) := by
      rintro _ h
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
      clear h
      induction e using Sym2.ind with | h u v => ?_
      rcases (adj_iff hw u v).1 (p.adj_of_mem_edges he) with h | h
      · exact List.mem_map.2 ⟨_, h, rfl⟩
      · exact List.mem_map.2 ⟨_, h, Sym2.eq_swap⟩
    simpa [hlen] using ((hp.isCycle.edges_nodup.map
      (Sym2.map.injective Fin.val_injective)).subperm hsub).length_le
  refine ⟨(p.support.map Fin.val, C.toList.map Fin.val),
    ⟨hw, hn, by simp [hlen], ?_, by simp, ?_, ?_, ?_, ?_⟩, ?_⟩
  · dsimp only
    rw [hget 0 n.zero_le, hget n le_rfl, p.getVert_zero, p.getVert_of_length_le hlen.le]
  · simpa [← List.map_tail] using hp.isCycle.support_nodup.map Fin.val_injective
  · intro k hk
    have hk : k < n := by simpa [hlen] using hk
    simp only [hget k hk.le, hget (k + 1) hk]
    exact (adj_iff hw _ _).1 (p.adj_getVert_succ (by omega))
  · simp only [List.mem_map, Finset.mem_toList]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact or_iff_not_imp_left.2 fun h =>
      (adj_iff hw u v).1 (hcq hu hv fun e => h (congrArg Fin.val e))
  · intro e he
    obtain ⟨h₁, h₂, hne, -⟩ := hw.2.2 e he
    simp only [List.mem_map, Finset.mem_toList]
    by_contra! h
    exact hin (x := ⟨e.1, h₁⟩) (by simpa using fun h' => h.1 _ h' rfl) (y := ⟨e.2, h₂⟩)
      (by simpa using fun h' => h.2 _ h' rfl) (fun h => hne (congrArg Fin.val h))
      ((adj_iff hw _ _).2 (.inl he))
  · set m := (bitEncode (n, E)).length
    have hm : n ≤ m := hE.trans (decoded_snd_list_length_le (bitDecode_bitEncode (n, E)))
    have h₁ := bounded_nat_list_encode_length_le (p.support.map Fin.val) (m + 1)
      (by simp; omega) (by simp; omega)
    have h₂ := bounded_nat_list_encode_length_le (C.toList.map Fin.val) (m + 1)
      (by have := C.card_le_univ; simp at this ⊢; omega) (by simp; omega)
    simp only [PolyRaw.encode_pair, List.length_append, length_delimit]
    nlinarith

/-! ### Membership -/

/-- **HAMILTONIAN CIRCUIT on split graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitSplitGraphs_mem_NP :
    hamiltonianCircuitSplitGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  have hV : PolyRaw fun z : HamiltonianCycleUndirectedInstance × Certificate =>
      decide (Check z.1 z.2) := by
    unfold Check HamiltonianCycleUndirected.WellFormed Joined
    simp only [← List.dedup_eq_self, ↓List.decide_forall_mem, Bool.decide_and, Bool.decide_or,
      decide_not, ne_eq]
    fun_prop
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ HamiltonianCycleUndirectedFeasible i)
    (polyCanonical_prod hc (polyCanonical_list (polyCanonical_prod hc hc)))
    (polyDecodable_prod hd (polyDecodable_list (polyDecodable_prod hd hd)))
    (polyCanonical_prod (polyCanonical_list hc) (polyCanonical_list hc))
    (polyDecodable_prod (polyDecodable_list hd) (polyDecodable_list hd)) (fun x => ?_) hV
    (fun _ _ h => check_sound (of_decide_eq_true h))
    (Polynomial.C 15 * (Polynomial.X + 1) ^ 2) fun i hi => ?_
  · cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x <;>
      simp [hamiltonianCircuitSplitGraphsDec, hx]
  · simpa using check_complete hi.1 hi.2

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitSplitGraphs
