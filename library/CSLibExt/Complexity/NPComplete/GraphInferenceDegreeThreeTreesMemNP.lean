/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphInferenceDegreeThreeTreesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Order.Sym2

/-!
# GRAPH INFERENCE FROM A WALK FOR TREES OF DEGREE AT MOST 3 belongs to NP

The certificate for an instance `(X, K)` is the list of the vertices of the walk, in order. The
graph is built from the unordered pairs of consecutive entries alone. The verifier checks that `K`
is positive, that consecutive entries differ, that every entry is less than the number of distinct
entries, that this number is one more than the number of distinct pairs, that there are at most `K`
distinct pairs, and that every entry lies in at most three of them. The walk visits every vertex,
so the graph is connected, and the count of the pairs makes it a tree. The coloring is not part of
the certificate: `X` must have one color for each step, equal to the color that it gives to the
first step on the same unordered pair.

The verifier is a decidable check on the decoded instance and certificate. Membership in NP comes
from `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphInferenceDegreeThreeTrees

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The pairs of consecutive entries of `P`, each with its smaller entry first. -/
private def edges (P : List ℕ) : List (ℕ × ℕ) :=
  (P.zip P.tail).map fun e => (min e.1 e.2, max e.1 e.2)

/-- The test of the vertex list `P` for the instance `i`: the conditions of the module overview,
with the unordered pairs of consecutive entries listed by `edges P`. -/
private def Check (i : GraphInferenceInstance) (P : List ℕ) : Prop :=
  0 < i.2 ∧ P.dedup.length = (edges P).dedup.length + 1 ∧ (edges P).dedup.length ≤ i.2 ∧
    (∀ v ∈ P, v < P.dedup.length ∧
      ((edges P).dedup.filter fun e => e.1 = v ∨ e.2 = v).length ≤ 3) ∧
    (∀ e ∈ edges P, e.1 ≠ e.2) ∧
    (edges P).map (fun e => i.1.getD ((edges P).idxOf e) 0) = i.1

private instance instDecidableCheck (i : GraphInferenceInstance) (P : List ℕ) :
    Decidable (Check i P) := by
  unfold Check
  infer_instance

/-! ### The check on the vertices of a walk -/

/-- The two entries of an unordered pair, the smaller one first. -/
private def ends {m : ℕ} (e : Sym2 (Fin m)) : ℕ × ℕ := (e.inf.val, e.sup.val)

private theorem ends_injective {m : ℕ} : Function.Injective (ends (m := m)) := fun e f h =>
  Sym2.inf_eq_inf_and_sup_eq_sup.mp (by simpa [ends, Fin.ext_iff] using h)

private theorem mem_iff_ends {m : ℕ} (v : Fin m) (e : Sym2 (Fin m)) :
    v ∈ e ↔ (ends e).1 = v ∨ (ends e).2 = v := by
  induction e using Sym2.ind with
  | _ x y => rcases le_total x y with h | h <;> simp [ends, h, Fin.ext_iff, eq_comm, or_comm]

private theorem edges_support {m : ℕ} {G : SimpleGraph (Fin m)} {a b : Fin m} (w : G.Walk a b) :
    edges (w.support.map Fin.val) = w.edges.map ends := by
  induction w with
  | nil => rfl
  | cons h w ih => cases w <;> simp_all [edges, ends]

open Classical in
/-- Let the walk `w` traverse every edge of `G` and visit every vertex. Its vertex list passes the
check for `i` exactly when the edge bound `i.2` is positive, `G` is a tree with all degrees at most
`3` and at most `i.2` edges, and `w` has the trace `i.1` for some coloring. -/
private theorem check_support_iff {m : ℕ} {G : SimpleGraph (Fin m)} {a b : Fin m} (w : G.Walk a b)
    (hw : ∀ e ∈ G.edgeSet, e ∈ w.edges) (hs : ∀ v, v ∈ w.support) (i : GraphInferenceInstance) :
    Check i (w.support.map Fin.val) ↔ 0 < i.2 ∧ G.IsTree ∧ (∀ v, G.degree v ≤ 3) ∧
      G.edgeSet.ncard ≤ i.2 ∧ ∃ c, w.edges.map c = i.1 := by
  have hE : (w.edges.map ends).dedup = w.edges.dedup.map ends :=
    List.dedup_map_of_injective ends_injective _
  have hF : w.edges.toFinset = G.edgeFinset := by
    ext e
    simpa using ⟨fun h => w.edges_subset_edgeSet h, hw e⟩
  have hn : w.edges.dedup.length = G.edgeSet.ncard := by
    rw [← List.card_toFinset, hF, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  have hm : (w.support.map Fin.val).dedup.length = m := by
    rw [List.dedup_map_of_injective Fin.val_injective, List.length_map, ← List.card_toFinset,
      Finset.eq_univ_of_forall fun v => List.mem_toFinset.mpr (hs v), Finset.card_fin]
  have hd (v : Fin m) : ((w.edges.dedup.map ends).filter
      fun e => e.1 = v.val ∨ e.2 = v.val).length = G.degree v := by
    rw [List.filter_map, List.length_map, ← SimpleGraph.card_incidenceFinset_eq_degree,
      SimpleGraph.incidenceFinset_eq_filter, ← hF,
      ← List.toFinset_card_of_nodup ((List.nodup_dedup _).filter _)]
    simp [List.toFinset_filter, mem_iff_ends]
  have ht : G.IsTree ↔ m = G.edgeSet.ncard + 1 := by
    have : Nonempty (Fin m) := ⟨a⟩
    rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_fin]
    exact ⟨fun h => h.2.symm, fun h => ⟨⟨fun u v => w.reachable_of_mem_support (hs u) (hs v)⟩,
      h.symm⟩⟩
  have hl : ∀ e ∈ w.edges, (ends e).1 ≠ (ends e).2 := fun e he h => by
    have := G.not_isDiag_of_mem_edgeSet (w.edges_subset_edgeSet he)
    induction e using Sym2.ind with
    | _ x y => simp_all [ends, Fin.ext_iff]
  have hc : (w.edges.map ends).map (fun e => i.1.getD ((w.edges.map ends).idxOf e) 0) = i.1 ↔
      ∃ c, w.edges.map c = i.1 := by
    refine ⟨fun h => ⟨_, List.map_map.symm.trans h⟩, fun ⟨c, h⟩ => ?_⟩
    rw [← h, List.map_map]
    refine List.map_congr_left fun e he => ?_
    have hi := List.idxOf_lt_length_iff.mpr (List.mem_map_of_mem (f := ends) he)
    have hg := ends_injective ((List.getElem_map ends).symm.trans (List.getElem_idxOf hi))
    rw [Function.comp_apply, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, hg]
  simp only [Check, edges_support, hE, hm, List.length_map, hn, List.forall_mem_map, hd, hc, ht]
  grind

/-! ### Soundness and completeness -/

private theorem sound {i : GraphInferenceInstance} {P : List ℕ} (h : Check i P) :
    WellFormed i ∧ GraphInferenceFeasible i := by
  obtain ⟨m, hm⟩ : ∃ m, P.dedup.length = m := ⟨_, rfl⟩
  lift P to List (Fin m) using fun v hv => hm ▸ (h.2.2.2.1 v hv).1
  have hs (v : Fin m) : v ∈ P := by
    rw [List.dedup_map_of_injective Fin.val_injective, List.length_map, ← List.card_toFinset] at hm
    exact List.mem_toFinset.mp (Finset.eq_univ_of_card _ (hm.trans (Fintype.card_fin m).symm) ▸
      Finset.mem_univ v)
  have hne : P ≠ [] := by
    rintro rfl
    simp [Check] at h
  have hP : P.IsChain (⊤ : SimpleGraph (Fin m)).Adj := List.isChain_iff_getElem.mpr fun k hk he =>
    h.2.2.2.2.1 (P[k].val, P[k].val) (List.mem_map.mpr ⟨(P[k].val, P[k].val),
      List.mem_iff_getElem.mpr ⟨k, by simp; omega, by simp [← he]⟩, by simp⟩) rfl
  let w := SimpleGraph.Walk.ofSupport P hne hP
  let G := SimpleGraph.fromEdgeSet {e | e ∈ w.edges}
  have hG : ∀ e ∈ w.edges, e ∈ G.edgeSet := fun e he => by
    simpa [G, he] using w.edges_subset_edgeSet he
  have hw : ∀ e ∈ G.edgeSet, e ∈ (w.transfer G hG).edges := fun e he => by
    simpa using (by simpa [G] using he : e ∈ w.edges ∧ _).1
  obtain ⟨hK, ht, hd, hk, c, hc⟩ := (check_support_iff (w.transfer G hG) hw
    (by simpa [w] using hs) i).mp (by simpa [w] using h)
  exact ⟨hK, m, G, c, ht, hd, hk, _, _, _, hw, hc⟩

private theorem complete {i : GraphInferenceInstance} (hK : WellFormed i)
    (h : GraphInferenceFeasible i) : ∃ P, Check i P := by
  obtain ⟨m, G, c, ht, hd, hk, a, b, w, hw, hc⟩ := h
  refine ⟨_, (check_support_iff w hw (fun v => ?_) i).mpr ⟨hK, ht, hd, hk, c, hc⟩⟩
  by_cases h : v = b
  · exact h ▸ w.end_mem_support
  · obtain ⟨p⟩ := ht.connected v b
    exact w.fst_mem_support_of_mem_edges (hw _ (p.adj_snd (p.not_nil_of_ne h)))

/-- If the vertex list `P` passes the check for `i`, and the encoding of `i` has length `n`, then
the encoding of `P` has length at most `(n + 1) * (2 * n + 1)`: `P` has one entry more than `i.1`,
and its entries are less than its length. -/
private theorem length_encode_le {i : GraphInferenceInstance} {P : List ℕ} (h : Check i P) :
    (bitEncode P).length ≤ ((bitEncode i).length + 1) * (2 * (bitEncode i).length + 1) := by
  have hl : (edges P).length = i.1.length := by simpa using congrArg List.length h.2.2.2.2.2
  simp only [edges, List.length_map, List.length_zip, List.length_tail] at hl
  have hi := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
  have hd := (List.dedup_sublist P).length_le
  have hp := h.2.1
  refine (list_nat_encode_length_le P (bitEncode i).length fun v hv => ?_).trans
    (Nat.mul_le_mul_right _ (by omega))
  have := (h.2.2.2.1 v hv).1
  exact Nat.size_le.mpr (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega)))

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le PolyRaw.zip PolyRaw.tail in
private theorem polyCheck : PolyRaw fun q : GraphInferenceInstance × List ℕ =>
    decide (Check q.1 q.2) := by
  simp only [Check, edges, min_def, max_def, ne_eq, Bool.decide_and, Bool.decide_or, decide_not,
    List.decide_forall_mem]
  fun_prop

/-- **GRAPH INFERENCE FROM A WALK FOR TREES OF DEGREE AT MOST 3 belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem graphInferenceDegreeThreeTrees_mem_NP :
    graphInferenceDegreeThreeTreesDec ∈ Cslib.Complexity.NP := by
  have cl := polyCanonical_list polyCanonical_nat
  have dl := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (polyCanonical_prod cl polyCanonical_nat)
    (polyDecodable_prod dl polyDecodable_nat) cl dl
    (P := fun i => WellFormed i ∧ GraphInferenceFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h))
    ((Polynomial.X + 1) * (2 * Polynomial.X + 1)) fun i h => ?_
  · cases h : bitDecode (α := GraphInferenceInstance) x <;>
      simp [graphInferenceDegreeThreeTreesDec, h]
  · obtain ⟨P, hP⟩ := complete h.1 h.2
    exact ⟨P, decide_eq_true hP, by simpa using length_encode_le hP⟩

end MetaMathlibExt.Complexity.NPComplete.GraphInferenceDegreeThreeTrees
