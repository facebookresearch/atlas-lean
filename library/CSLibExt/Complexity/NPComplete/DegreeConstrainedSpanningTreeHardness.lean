/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DegreeConstrainedSpanningTreeDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DegreeConstrainedSpanningTreeFixedKDefs
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to DEGREE-CONSTRAINED SPANNING TREE

The reduction goes through undirected Hamiltonian path with degree bound two.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSpanningTree

open SimpleGraph BitstringEncoding Cslib.Complexity.Karp
open HamiltonianPathUndirected (HamiltonianPathUndirectedFeasible hamiltonianPathUndirectedDec
  satDec_polyManyOneRed_hamiltonianPathUndirected)

private abbrev Edges := List (ℕ × ℕ)

variable {n : ℕ} {E T : Edges}

private theorem edgeGraph_mono (h : T ⊆ E) : edgeGraph n T ≤ edgeGraph n E := by
  intro u v
  simp only [edgeGraph, fromRel_adj]
  exact fun ⟨hne, he⟩ => ⟨hne, he.imp (fun h' => h h') (fun h' => h h')⟩

private def incident (v : Fin n) (e : ℕ × ℕ) : Bool := decide (e.1 = v.val ∨ e.2 = v.val)

-- Keep the input orientation of each edge. The first vertex has room for one more edge.
private theorem exists_path_edges {x : Fin n} {p : List (Fin n)} (hd : (x :: p).Nodup)
    (ha : (x :: p).IsChain (edgeGraph n E).Adj) :
    ∃ T : Edges, T ⊆ E ∧ T.Nodup ∧ T.length = p.length ∧
      (∀ z ∈ x :: p, (edgeGraph n T).Reachable x z) ∧
      ∀ z : Fin n, (T.filter (incident z)).length ≤
        if z = x then 1 else if z ∈ p then 2 else 0 := by
  induction p generalizing x with
  | nil => exact ⟨[], by simp, by simp, rfl, by simp, fun z => Nat.zero_le _⟩
  | cons y p ih =>
    obtain ⟨hx, hd⟩ := List.nodup_cons.mp hd
    obtain ⟨hxy, ha⟩ := List.isChain_cons_cons.mp ha
    obtain ⟨T, ht, hnd, hl, hr, hb⟩ := ih hd ha
    obtain ⟨e, he, hor⟩ : ∃ e ∈ E, e = (x.val, y.val) ∨ e = (y.val, x.val) := by
      rcases ((fromRel_adj _ _ _).mp hxy).2 with h | h
      · exact ⟨_, h, .inl rfl⟩
      · exact ⟨_, h, .inr rfl⟩
    have hi (z : Fin n) : incident z e = true ↔ z = x ∨ z = y := by
      rcases hor with rfl | rfl <;> simp only [incident, decide_eq_true_eq] <;> omega
    have hzero : T.filter (incident x) = [] := by
      simp only [List.mem_cons, not_or] at hx
      simpa [hx.1, hx.2] using hb x
    have hnew : e ∉ T := fun h => List.filter_eq_nil_iff.mp hzero e h ((hi x).mpr (.inl rfl))
    refine ⟨e :: T, List.cons_subset.mpr ⟨he, ht⟩, List.nodup_cons.mpr ⟨hnew, hnd⟩,
      by simp [hl], ?_, ?_⟩
    · have hstep : (edgeGraph n (e :: T)).Adj x y := by
        apply (fromRel_adj _ _ _).mpr
        exact ⟨hxy.ne, hor.imp (fun h => List.mem_cons.mpr (.inl h.symm))
          (fun h => List.mem_cons.mpr (.inl h.symm))⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact .rfl
      · exact hstep.reachable.trans ((hr z hz).mono (edgeGraph_mono (List.subset_cons_self ..)))
    · intro z
      simp only [List.filter_cons, hi, List.mem_cons]
      by_cases h : z = x
      · simp [h, hzero]
      · simp only [h, false_or, ite_false]
        by_cases hy : z = y <;> simpa [hy] using hb z

-- Distinct neighbours give distinct entries even when the edge orientations differ.
private theorem three_incident {v a b c : Fin n} (ha : (edgeGraph n T).Adj v a)
    (hb : (edgeGraph n T).Adj v b) (hc : (edgeGraph n T).Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ D : Edges, D.Sublist T ∧ D.length = 3 ∧ ∀ e ∈ D, e.1 = v.val ∨ e.2 = v.val := by
  have spoke {w : Fin n} (h : (edgeGraph n T).Adj v w) :
      ∃ e ∈ T, (e.1 = v.val ∨ e.2 = v.val) ∧ e.1 + e.2 = v.val + w.val := by
    rcases ((fromRel_adj _ _ _).mp h).2 with he | he
    · exact ⟨_, he, .inl rfl, rfl⟩
    · exact ⟨_, he, .inr rfl, Nat.add_comm _ _⟩
  obtain ⟨e, he, hve, se⟩ := spoke ha
  obtain ⟨f, hf, hvf, sf⟩ := spoke hb
  obtain ⟨g, hg, hvg, sg⟩ := spoke hc
  have hd : [e, f, g].Nodup := by
    apply List.Nodup.of_map (fun d => d.1 + d.2)
    simp [se, sf, sg, Fin.val_ne_of_ne hab, Fin.val_ne_of_ne hac, Fin.val_ne_of_ne hbc]
  obtain ⟨D, hp, hs⟩ := hd.subperm (l₂ := T) (by simp [he, hf, hg])
  refine ⟨D, hs, hp.length_eq, fun d hd => ?_⟩
  have hm := hp.mem_iff.mp hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> assumption

-- A longest path cannot have a neighbour outside it: an endpoint would extend the path,
-- and an interior vertex would have three incident edges.
private theorem path_of_connected_degree_le_two (ht : T ⊆ E) (hc : (edgeGraph n T).Connected)
    (hb : ∀ v < n, ¬ ∃ D : Edges, D.Sublist T ∧ D.length = 3 ∧ ∀ e ∈ D, e.1 = v ∨ e.2 = v) :
    HamiltonianPathUndirectedFeasible (n, E) := by
  have := hc.nonempty
  obtain ⟨s, t, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length (edgeGraph n T)
  have hall (z : Fin n) : z ∈ p.support := by
    have hz := (reachable_iff_reflTransGen s z).mp (hc s z)
    induction hz with
    | refl => exact p.start_mem_support
    | @tail v w _ hvw hv =>
      by_contra hw
      by_cases hs : v = s
      · subst v
        have := hmax _ _ _ ((Walk.cons_isPath_iff hvw.symm p).mpr ⟨hp, hw⟩)
        simp at this
      by_cases ht : v = t
      · subst v
        have := hmax _ _ _ ((Walk.cons_isPath_iff hvw.symm p.reverse).mpr
          ⟨hp.reverse, by simpa using hw⟩)
        simp at this
      obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
      have h₀ : i ≠ 0 := by rintro rfl; exact hs p.getVert_zero
      have h₁ : i ≠ p.length := by rintro rfl; exact ht p.getVert_length
      have hprev := (p.adj_getVert_succ (i := i - 1) (by omega)).symm
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hprev
      have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := by
        intro he
        have := hp.getVert_injOn (show i - 1 ≤ p.length by omega)
          (show i + 1 ≤ p.length by omega) he
        omega
      have hnot (j : ℕ) : p.getVert j ≠ w := fun he => hw (he ▸ p.getVert_mem_support j)
      exact hb _ (p.getVert i).isLt (three_incident hprev (p.adj_getVert_succ (by omega))
        hvw hne (hnot _) (hnot _))
  refine ⟨p.support, hp.support_nodup, ?_, hall, List.isChain_iff_getElem.mp ?_⟩
  · simpa using (hp.isHamiltonian_of_mem hall).length_support
  · exact p.isChain_adj_support.imp (fun _ _ h => edgeGraph_mono ht h)

private theorem feasible_iff (hn : 0 < n) : HamiltonianPathUndirectedFeasible (n, E) ↔
    DegreeConstrainedSpanningTreeFeasible (n, E, 2) := by
  constructor
  · rintro ⟨p, hd, hl, hm, ha⟩
    obtain _ | ⟨x, p⟩ := p
    · exact (Nat.ne_of_gt hn hl.symm).elim
    obtain ⟨T, ht, hnd, hlen, hr, hb⟩ :=
      exists_path_edges (E := E) hd (List.isChain_iff_getElem.mpr ha)
    obtain ⟨S, hp, hs⟩ := hnd.subperm ht
    refine ⟨S, hs, hp.symm.nodup hnd, hp.length_eq.trans (hlen.trans ?_), ?_, ?_⟩
    · exact (Nat.add_sub_cancel p.length 1).symm.trans (congrArg (· - 1) hl)
    · exact (connected_iff_exists_forall_reachable _).mpr
        ⟨x, fun z => (hr z (hm z)).mono (edgeGraph_mono hp.symm.subset)⟩
    · rintro v hv ⟨D, hD, hlenD, hi⟩
      let z : Fin n := ⟨v, hv⟩
      have h := (hD.filter (incident z)).length_le
      have hfilter : D.filter (incident z) = D :=
        List.filter_eq_self.mpr fun e he => decide_eq_true (hi e he)
      rw [hfilter, (hp.filter (incident z)).length_eq] at h
      change D.length = 3 at hlenD
      have := hb z
      split_ifs at this <;> omega
  · rintro ⟨T, ht, _, _, hc, hb⟩
    exact path_of_connected_degree_le_two ht.subset hc hb

open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open DegreeConstrainedSpanningTreeFixedK (withBound)

/-- **SAT reduces to DEGREE-CONSTRAINED SPANNING TREE.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), DEGREE-CONSTRAINED SPANNING TREE (the `K = 2` slice is Hamiltonian path).
-/
public theorem satDec_polyManyOneRed_degreeConstrainedSpanningTree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec degreeConstrainedSpanningTreeDec := by
  apply Cslib.Complexity.PolyManyOneRed.trans satDec_polyManyOneRed_hamiltonianPathUndirected
  have hbound : PolyRaw (withBound 2) := PolyRaw.fst.pair (PolyRaw.snd.pair (PolyRaw.const 2))
  -- Failed parses go to a graph with no vertices, which is not well formed.
  have h := PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    hbound (0, [], 2)
  refine ⟨_, h.comp polyEncode, fun x => ?_⟩
  rw [Function.comp_apply, degreeConstrainedSpanningTreeDec, bitDecode_bitEncode,
    hamiltonianPathUndirectedDec, Bool.eq_iff_iff]
  cases bitDecode (α := ℕ × Edges) x with
  | none => simp [WellFormed]
  | some i =>
    simp only [decide_eq_true_eq]
    exact and_congr_right fun hw => feasible_iff hw.1

end MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSpanningTree
