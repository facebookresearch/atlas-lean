/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentDominatingSetDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# INDEPENDENT DOMINATING SET belongs to NP

This module proves `independentDominatingSet_mem_NP`. A certificate for an instance `(n, E, K)` is a
list `D` of the vertices outside the set. The check `Accept` asks that the instance is well formed,
that `D` has no repeated entries, that each entry of `D` is an endpoint of an edge whose other
endpoint is not in `D`, that every edge has an endpoint in `D`, and that `n ≤ K + |D|`. The vertices
outside `D` then form an independent dominating set of at most `K` vertices (`accept_sound`).

A vertex outside a dominating set lies on an edge, so the list that `accept_complete` builds for a
well-formed and feasible instance has at most `2 |E|` entries, and its encoded length is at most the
square of the length of the canonical encoding of the instance. The vertex count and the bound are
only compared, never unrolled, so this holds however many vertices are isolated.

`mem_NP_of_polyRaw` turns the check on decoded values into membership in NP.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSet

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding PolyRaw FrameLoop

-- The check of the list `D` of the vertices outside the set, against a decoded instance.
private def Accept (i : IndependentDominatingSetInstance) (D : List ℕ) : Prop :=
  WellFormed i ∧ D.Nodup ∧
    (∀ d ∈ D, ∃ e ∈ i.2.1, e.1 = d ∧ e.2 ∉ D ∨ e.2 = d ∧ e.1 ∉ D) ∧
    (∀ e ∈ i.2.1, e.1 ∈ D ∨ e.2 ∈ D) ∧ i.1 ≤ i.2.2 + D.length

open Classical in
attribute [local fun_prop] PolyRaw.le in
private theorem polyAccept :
    PolyRaw fun z : IndependentDominatingSetInstance × List ℕ => decide (Accept z.1 z.2) := by
  simp only [Accept, WellFormed, ← List.dedup_eq_self, ne_eq, Bool.decide_and, Bool.decide_or,
    decide_not, List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

private theorem adj_iff {i : IndependentDominatingSetInstance} {u v : Fin i.1} :
    (Graph i).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ i.2.1 ∨ (v.val, u.val) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

-- **Soundness.** The vertices outside an accepted list form an independent dominating set of at
-- most `K` vertices.
private theorem accept_sound {i : IndependentDominatingSetInstance} {D : List ℕ}
    (h : Accept i D) : IndependentDominatingSetFeasible i := by
  obtain ⟨hw, hnd, hdom, hcov, hK⟩ := h
  have hlt : ∀ d ∈ D, d < i.1 := by
    intro d hd
    obtain ⟨e, he, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := hdom d hd
    exacts [(hw.2 e he).1, (hw.2 e he).2.1]
  refine ⟨Finset.univ.filter fun v => v.val ∉ D, ?_, fun v => ?_, fun u hu v hv _ hadj => ?_⟩
  · have h₁ := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      fun v : Fin i.1 => v.val ∈ D
    have h₂ : D.toFinset.card ≤ (Finset.univ.filter fun v : Fin i.1 => v.val ∈ D).card :=
      Finset.card_le_card_of_surjOn Fin.val fun d hd =>
        ⟨⟨d, hlt d (by simpa using hd)⟩, by simpa using hd, rfl⟩
    rw [List.toFinset_card_of_nodup hnd] at h₂
    rw [Finset.card_univ, Fintype.card_fin] at h₁
    omega
  · by_cases hv : v.val ∈ D
    · obtain ⟨⟨a, b⟩, he, ⟨rfl, hb⟩ | ⟨rfl, ha⟩⟩ := hdom v hv
      · exact .inr ⟨⟨b, (hw.2 _ he).2.1⟩, by simpa using hb,
          adj_iff.2 ⟨fun h => (hw.2 _ he).2.2.1 (congrArg Fin.val h).symm, .inr he⟩⟩
      · exact .inr ⟨⟨a, (hw.2 _ he).1⟩, by simpa using ha,
          adj_iff.2 ⟨fun h => (hw.2 _ he).2.2.1 (congrArg Fin.val h), .inl he⟩⟩
    · exact .inl (by simpa using hv)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rcases (adj_iff.1 hadj).2 with he | he
    exacts [(hcov _ he).elim hu hv, (hcov _ he).elim hv hu]

-- **Completeness.** For a well-formed instance with an independent dominating set of at most `K`
-- vertices, the vertices outside that set form an accepted list. Each of them lies on an edge, so
-- there are at most `2 |E|` of them, and the encoded length of the list is at most the square of
-- that of the instance.
private theorem accept_complete {i : IndependentDominatingSetInstance} (hw : WellFormed i)
    (hf : IndependentDominatingSetFeasible i) :
    ∃ D, Accept i D ∧ (bitEncode D).length ≤ (bitEncode i).length ^ 2 := by
  classical
  obtain ⟨S, hK, hdom, hind⟩ := hf
  let D := Sᶜ.toList.map Fin.val
  have hD (v : Fin i.1) : v.val ∈ D ↔ v ∉ S := by simp [D, Fin.val_inj]
  have hlt : ∀ d ∈ D, d < i.1 := List.forall_mem_map.2 fun v _ => v.isLt
  have hnd : D.Nodup := (Finset.nodup_toList _).map Fin.val_injective
  have hedge : ∀ d ∈ D, ∃ e ∈ i.2.1, e.1 = d ∧ e.2 ∉ D ∨ e.2 = d ∧ e.1 ∉ D := by
    intro d hd
    obtain ⟨v, rfl⟩ : ∃ v : Fin i.1, v.val = d := ⟨⟨d, hlt d hd⟩, rfl⟩
    obtain ⟨u, hu, hadj⟩ := (hdom v).resolve_left ((hD v).1 hd)
    rcases (adj_iff.1 hadj).2 with he | he
    · exact ⟨_, he, .inr ⟨rfl, fun h => (hD u).1 h hu⟩⟩
    · exact ⟨_, he, .inl ⟨rfl, fun h => (hD u).1 h hu⟩⟩
  refine ⟨D, ⟨hw, hnd, hedge, fun e he => ?_, ?_⟩, ?_⟩
  · obtain ⟨h₁, h₂, hne, -⟩ := hw.2 e he
    by_contra! hc
    have m₁ := not_not.1 (mt (hD ⟨e.1, h₁⟩).2 hc.1)
    have m₂ := not_not.1 (mt (hD ⟨e.2, h₂⟩).2 hc.2)
    have hn : (⟨e.1, h₁⟩ : Fin i.1) ≠ ⟨e.2, h₂⟩ := fun h => hne (congrArg Fin.val h)
    exact hind _ m₁ _ m₂ hn (adj_iff.2 ⟨hn, .inl he⟩)
  · have hc := Finset.card_add_card_compl S
    simp only [Fintype.card_fin] at hc
    simp only [D, List.length_map, Finset.length_toList]
    omega
  · have hsub : D ⊆ i.2.1.map Prod.fst ++ i.2.1.map Prod.snd := by
      intro d hd
      obtain ⟨e, he, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := hedge d hd
      exacts [List.mem_append_left _ (List.mem_map_of_mem he),
        List.mem_append_right _ (List.mem_map_of_mem he)]
    have h₁ := (hnd.subperm hsub).length_le
    have h₂ := length_encode_list_le D _ fun d hd => length_encode_nat_mono (hlt d hd).le
    have h₃ := length_le_encode_list i.2.1
    have h₄ := length_encode_prod i
    have h₅ := length_encode_prod i.2
    simp only [List.length_append, List.length_map] at h₁
    rw [pow_two]
    exact h₂.trans (Nat.mul_le_mul (by omega) (by omega))

/-- **INDEPENDENT DOMINATING SET belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem independentDominatingSet_mem_NP :
    independentDominatingSetDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ IndependentDominatingSetFeasible i) (fun x => ?_) polyAccept
    (fun i D h => ⟨(of_decide_eq_true h).1, accept_sound (of_decide_eq_true h)⟩)
    (Polynomial.X ^ 2) fun i h => ?_
  · cases h : bitDecode (α := IndependentDominatingSetInstance) x <;>
      simp [independentDominatingSetDec, h]
  · simpa using accept_complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSet
