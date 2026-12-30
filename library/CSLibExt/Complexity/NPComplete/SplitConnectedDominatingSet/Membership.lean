/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SplitConnectedDominatingSetDefs
public import CSLibExt.Computability.Complexity.Defs

import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# CONNECTED DOMINATING SET ON SPLIT GRAPHS belongs to NP

For a decoded instance `(n, E, K)`, the verifier checks that `E` describes a simple graph on
`Fin n` without duplicates in either orientation and that `K` is positive. Two masks of length `n`
mark a clique `C` whose complement is independent and a nonempty set `S` of at most `K` vertices.

The verifier checks that each vertex `v` has a neighbor in `S` unless `S = {v}`. This tests both
domination and connectivity: if `S` has at least two vertices, each vertex of `S` outside `C` has
a neighbor in `S ∩ C`, and the vertices of `S ∩ C` form a clique.

The vertex loops range over mask positions, not the binary vertex count `n`. In a yes-instance,
all vertices except possibly one are edge endpoints, so `n ≤ 2 |E| + 1`. Hence a yes-instance has
an accepted certificate of encoded length at most nine times the canonical instance length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SplitConnectedDominatingSet

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private def covers {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Nonempty ∧ ∀ v, (∀ u ∈ S, u = v) ∨ ∃ u ∈ S, G.Adj u v

private theorem covers_of_connected {V : Type} {G : SimpleGraph V} {S : Set V}
    (hd : G.IsDominating S) (hc : (G.induce S).Connected) : covers G S := by
  refine ⟨Set.nonempty_coe_sort.mp hc.nonempty, fun v => ?_⟩
  rcases hd v with hv | h
  · by_cases h : ∀ u ∈ S, u = v
    · exact .inl h
    push Not at h
    obtain ⟨u, hu, huv⟩ := h
    obtain ⟨w, hw⟩ := (hc.preconnected ⟨u, hu⟩ ⟨v, hv⟩).nonempty_neighborSet_right
      (fun e => huv (congrArg Subtype.val e))
    change G.Adj v w.val at hw
    exact .inr ⟨w, w.property, hw.symm⟩
  · exact .inr h

private theorem connected_of_covers {V : Type} {G : SimpleGraph V} {C S : Set V}
    (hc : G.IsClique C) (hi : G.IsIndepSet Cᶜ) (h : covers G S) :
    G.IsDominating S ∧ (G.induce S).Connected := by
  obtain ⟨⟨r, hr⟩, h⟩ := h
  have : Nonempty S := ⟨⟨r, hr⟩⟩
  refine ⟨?_, ⟨fun u v => ?_⟩⟩
  · intro v
    rcases h v with he | ha
    · exact .inl (he r hr ▸ hr)
    · exact .inr ha
  by_cases huv : u = v
  · subst v
    exact .refl _
  -- Each endpoint reaches a selected clique vertex in at most one step.
  have reach (x y : S) (hne : x ≠ y) : ∃ a : S, a.val ∈ C ∧ (G.induce S).Reachable a x := by
    by_cases hx : x.val ∈ C
    · exact ⟨x, hx, .refl _⟩
    obtain ⟨a, ha, hax⟩ := (h x).resolve_left fun he => hne (Subtype.ext (he y y.property).symm)
    have hac : a ∈ C := by
      by_contra hn
      exact hi hn hx hax.ne hax
    exact ⟨⟨a, ha⟩, hac, SimpleGraph.Adj.reachable hax⟩
  obtain ⟨a, ha, hau⟩ := reach u v huv
  obtain ⟨b, hb, hbv⟩ := reach v u (Ne.symm huv)
  have hab : (G.induce S).Reachable a b := by
    by_cases e : a = b
    · subst b
      exact .refl _
    exact SimpleGraph.Adj.reachable (hc ha hb (fun h => e (Subtype.ext h)))
  exact hau.symm.trans (hab.trans hbv)

private def adjacent (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  decide (u ≠ v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E))

private def check (i : SplitConnectedDominatingSetInstance) (b : List Bool × List Bool) : Bool :=
  let E := i.2.1
  let c := b.1
  let s := b.2
  let vs := List.range s.length
  let clique := vs.filter fun u => c.getD u false
  let rest := vs.filter fun u => !c.getD u false
  let chosen := vs.filter fun u => s.getD u false
  decide (c.length = i.1 ∧ s.length = i.1) && decide E.Nodup &&
    (E.all fun e => decide (e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E)) &&
    decide (0 < i.2.2) &&
    (clique.all fun u => clique.all fun v => decide (u ≠ v → adjacent E u v = true)) &&
    (rest.all fun u => rest.all fun v => decide (u ≠ v → ¬adjacent E u v = true)) &&
    decide (s.count true ≤ i.2.2 ∧ 0 < s.count true) &&
    vs.all fun v => (chosen.all fun u => decide (u = v)) || chosen.any fun u => adjacent E u v

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw (fun z : SplitConnectedDominatingSetInstance ×
    (List Bool × List Bool) => check z.1 z.2) := by
  simp only [check, adjacent, ← List.dedup_eq_self, List.count_eq_countP,
    List.countP_eq_length_filter, Bool.beq_eq_decide_eq, imp_iff_not_or, ne_eq,
    Bool.decide_and, Bool.decide_or, decide_not, Bool.decide_eq_true]
  fun_prop

private def selected (n : ℕ) (bs : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun v => bs.getD v.val false = true

private theorem card_filter_getD {n : ℕ} {bs : List Bool} (hlen : bs.length = n) :
    (Finset.univ.filter fun v : Fin n => bs.getD v.val false = true).card = bs.count true := by
  induction bs generalizing n with
  | nil =>
    subst hlen
    simp
  | cons b bs ih =>
    subst hlen
    rw [List.length_cons, Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter,
      List.count_cons]
    have hrest : (Finset.univ.filter fun v : Fin bs.length =>
        (b :: bs).getD v.succ.val false = true).card = bs.count true := by
      simpa using ih rfl
    rw [hrest]
    cases b <;> simp [Nat.add_comm]

private theorem check_iff (n : ℕ) (E : List (ℕ × ℕ)) (K : ℕ) (c s : List Bool) :
    check (n, E, K) (c, s) = true ↔
      c.length = n ∧ s.length = n ∧
      (E.Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) ∧ 0 < K ∧
      (Graph (n, E, K)).IsClique ↑(selected n c) ∧
      (Graph (n, E, K)).IsIndepSet (↑(selected n c))ᶜ ∧
      (selected n s).card ≤ K ∧ covers (Graph (n, E, K)) ↑(selected n s) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun hs => ?_
  simp only [List.all_eq_true, List.any_eq_true, List.mem_filter, List.mem_range, hs,
    adjacent, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq,
    covers, Finset.coe_nonempty, ← Finset.card_pos, selected, card_filter_getD hs,
    Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Graph,
    SimpleGraph.isClique_iff, SimpleGraph.isIndepSet_iff, Set.Pairwise, Set.mem_compl_iff,
    Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, Fin.forall_iff, Fin.exists_iff,
    ne_eq, Fin.ext_iff, and_imp, exists_prop, and_assoc]

private theorem sound (i : SplitConnectedDominatingSetInstance) (b : List Bool × List Bool)
    (h : check i b = true) : WellFormed i ∧ SplitConnectedDominatingSetFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨c, s⟩ := b
  obtain ⟨-, -, he, hk, hc, hi, hcard, hcov⟩ := (check_iff n E K c s).mp h
  exact ⟨⟨he, ⟨_, hc, hi⟩, hk⟩, selected n s, hcard, connected_of_covers hc hi hcov⟩

private theorem n_le_two_mul_edges {n K : ℕ} {E : List (ℕ × ℕ)} {S : Set (Fin n)}
    (h : covers (Graph (n, E, K)) S) : n ≤ 2 * E.length + 1 := by
  obtain ⟨⟨r, hr⟩, h⟩ := h
  let ends := r.val :: E.flatMap fun e => [e.1, e.2]
  have hsub : Finset.range n ⊆ ends.toFinset := by
    intro k hk
    rw [Finset.mem_range] at hk
    simp only [ends, List.mem_toFinset, List.mem_cons, List.mem_flatMap]
    rcases h ⟨k, hk⟩ with he | ⟨u, _, hadj⟩
    · exact .inl (congrArg Fin.val (he r hr).symm)
    · rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
      rcases hadj.2 with he | he
      · exact .inr ⟨(u.val, k), he, by simp⟩
      · exact .inr ⟨(k, u.val), he, by simp⟩
  simpa [ends, List.length_flatMap, Nat.mul_comm] using
    (Finset.card_le_card hsub).trans (List.toFinset_card_le ends)

private theorem complete (i : SplitConnectedDominatingSetInstance)
    (h : WellFormed i ∧ SplitConnectedDominatingSetFeasible i) :
    ∃ b, check i b = true ∧ (bitEncode b).length ≤ 9 * (bitEncode i).length := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨⟨he, ⟨C, hc, hi⟩, hk⟩, S, hcard, hd, hconn⟩ := h
  let c := List.ofFn fun v : Fin n => decide (v ∈ C)
  let s := List.ofFn fun v : Fin n => decide (v ∈ S)
  have hcov := covers_of_connected hd hconn
  refine ⟨(c, s), (check_iff n E K c s).mpr ?_, ?_⟩
  · have hC : (↑(selected n c) : Set (Fin n)) = C := by
      ext v
      simp [selected, c, List.getD_eq_getElem?_getD]
    have hS : selected n s = S := by
      ext v
      simp [selected, s, List.getD_eq_getElem?_getD]
    rw [hC, hS]
    exact ⟨List.length_ofFn, List.length_ofFn, he, hk, hc, hi, hcard, hcov⟩
  · have := n_le_two_mul_edges hcov
    have := PolyRaw.length_le_encode_list E
    simp only [PolyRaw.encode_pair, List.length_append, length_delimit, length_bitEncode_bits,
      c, s, List.length_ofFn]
    omega

/-- **CONNECTED DOMINATING SET ON SPLIT GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem splitConnectedDominatingSet_mem_NP :
    splitConnectedDominatingSetDec ∈ Cslib.Complexity.NP := by
  have ce := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have de := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have cm := polyCanonical_list polyCanonical_bool
  have dm := polyDecodable_list polyDecodable_bool
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ SplitConnectedDominatingSetFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod ce polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod de polyDecodable_nat))
    (polyCanonical_prod cm cm) (polyDecodable_prod dm dm)
    ?_ polyCheck sound (Polynomial.C 9 * Polynomial.X) ?_
  · intro x
    unfold splitConnectedDominatingSetDec
    cases bitDecode (α := SplitConnectedDominatingSetInstance) x <;> simp
  · intro i h
    simpa using complete i h

end MetaMathlibExt.Complexity.NPComplete.SplitConnectedDominatingSet
