/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TotalColoringRegularBipartiteDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TotalColoringMemNP
import CSLibExt.Computability.Complexity.PairedCertificates
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Checking the restriction to nonempty regular bipartite graphs

Use the total-coloring verifier and a check on the decoded graph, whose certificate lists the
vertices on one side of the bipartition.
Positive regular degree bounds the vertex count by twice the length of the edge list.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalColoringRegularBipartite

open TotalColoring MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Inst := TotalColoringInstance

-- The vertices, provided that there are at most twice as many of them as listed edges.
private def verts (i : Inst) := (List.range (i.2.1 ++ i.2.1).length).take i.1

private def neighbors (i : Inst) (v : ℕ) :=
  (verts i).filter fun w => !decide (v = w) &&
    (decide ((v, w) ∈ i.2.1) || decide ((w, v) ∈ i.2.1))

-- The list `z.2` holds the vertices on one side of the bipartition.
private def check (k : ℕ) (z : Inst × List ℕ) : Bool :=
  decide (z.1.2.2 = k + 1) && decide (0 < z.1.1) &&
    !decide ((z.1.2.1 ++ z.1.2.1).length < z.1.1) && (verts z.1).all fun v =>
      decide ((neighbors z.1 v).length = k) &&
        (neighbors z.1 v).all fun w => !decide (decide (v ∈ z.2) = decide (w ∈ z.2))

private theorem polyRaw_check (k : ℕ) : PolyRaw (check k) := by
  unfold check neighbors verts
  fun_prop

open Classical in
private theorem check_iff {k : ℕ} {i : Inst} {S : List ℕ} : check k (i, S) = true ↔
    i.2.2 = k + 1 ∧ 0 < i.1 ∧ i.1 ≤ (i.2.1 ++ i.2.1).length ∧ (Graph i).IsRegularOfDegree k ∧
      ∀ v w, (Graph i).Adj v w → ¬(v.val ∈ S ↔ w.val ∈ S) := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, not_lt, and_assoc, decide_eq_decide]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h => ?_
  have hv : verts i = List.range i.1 := by rw [verts, List.take_range, min_eq_left h]
  have mem (v : Fin i.1) (w : ℕ) : w ∈ neighbors i v ↔ ∃ u, (Graph i).Adj v u ∧ u.val = w := by
    simp [neighbors, hv, Graph, Cslib.Complexity.Karp.edgeGraph, Fin.exists_iff, Fin.ext_iff,
      and_assoc, and_comm (a := w < i.1)]
  have count (v : Fin i.1) : (neighbors i v).length = (Graph i).degree v := by
    have he : (neighbors i v).toFinset = ((Graph i).neighborFinset v).map Fin.valEmbedding :=
      Finset.ext fun w => by simp [mem]
    have hn : (neighbors i v).Nodup := (hv ▸ List.nodup_range).filter _
    rw [← List.toFinset_card_of_nodup hn, he, Finset.card_map,
      SimpleGraph.card_neighborFinset_eq_degree]
  simp only [hv, List.mem_range]
  refine (Fin.forall_iff (p := fun v => (neighbors i v).length = k ∧
    ∀ w ∈ neighbors i v, ¬(v.val ∈ S ↔ w ∈ S))).symm.trans ?_
  simp only [forall_and, count, mem]
  exact and_congr_right fun _ => ⟨fun h v w hw => h v _ ⟨w, hw, rfl⟩,
    fun h v _ ⟨w, hw, e⟩ => e ▸ h v w hw⟩

open Classical in
private theorem card_le {k : ℕ} (hk : 0 < k) {i : Inst} (hr : (Graph i).IsRegularOfDegree k) :
    i.1 ≤ (i.2.1 ++ i.2.1).length := by
  have sub : Finset.range i.1 ⊆ (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd).toFinset := by
    intro v hv
    obtain ⟨w, hw⟩ := ((Graph i).degree_pos_iff_exists_adj ⟨v, Finset.mem_range.mp hv⟩).mp
      (hk.trans_eq (hr _).symm)
    simp only [List.mem_toFinset, List.mem_append, List.mem_map]
    exact ((SimpleGraph.fromRel_adj _ _ _).mp hw).2.imp (⟨_, ·, rfl⟩) (⟨_, ·, rfl⟩)
  simpa using (Finset.card_le_card sub).trans (List.toFinset_card_le _)

/-- For positive fixed `k`, total coloring of nonempty `k`-regular bipartite graphs with
`k + 1` colors is in NP, including the checks on the input graph. -/
public theorem regularBipartite_mem_NP (k : ℕ) (hk : 0 < k) :
    totalColoringRegularBipartiteDec k ∈ NP := by
  classical
  let P (i : Inst) := i.2.2 = k + 1 ∧ 0 < i.1 ∧ (Graph i).IsRegularOfDegree k ∧
    (Graph i).IsBipartite
  have hP : (fun x => (bitDecode x).elim false fun i : Inst => decide (P i)) ∈ NP := by
    refine mem_NP_of_polyRaw (α := Inst) (β := List ℕ) (P := P)
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list
        (polyCanonical_prod polyCanonical_nat polyCanonical_nat)) polyCanonical_nat))
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat))
      (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
      (fun x => by cases h : bitDecode (α := Inst) x <;> simp) (polyRaw_check k)
      (fun i S h => ?_) (2 * .X * (2 * (2 * .X) + 1)) fun i ⟨hc, hn, hr, ⟨C⟩⟩ => ?_
    · obtain ⟨hc, hn, -, hr, hs⟩ := check_iff.mp h
      exact ⟨hc, hn, hr, (SimpleGraph.Coloring.mk (fun v => decide (v.val ∈ S))
        fun {v w} hvw => by simpa using hs v w hvw).colorable⟩
    · have hb := card_le hk hr
      let S := (List.range i.1).filter fun v => ∃ h : v < i.1, C ⟨v, h⟩ = 0
      have hS (v : Fin i.1) : v.val ∈ S ↔ C v = 0 := by simp [S]
      refine ⟨S, check_iff.mpr ⟨hc, hn, hb, hr, fun v w hvw => ?_⟩, ?_⟩
      · rw [hS, hS]
        have := C.valid hvw
        omega
      have hl : S.length ≤ i.1 := (List.length_filter_le _ _).trans_eq List.length_range
      have he := (PolyRaw.length_le_encode_list i.2.1).trans
        ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
      rw [List.length_append] at hb
      have hm : i.1 ≤ 2 * (bitEncode i).length := by omega
      refine (PolyRaw.length_encode_list_le S (2 * (bitEncode i).length) fun v hv => ?_).trans ?_
      · rw [BinaryNatEncoding.length_bitEncode]
        exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans
          ((List.mem_range.mp (List.mem_of_mem_filter hv)).le.trans hm)
      · simpa only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_ofNat, Polynomial.eval_one] using Nat.mul_le_mul_right _ (hl.trans hm)
  refine Eq.mpr (congrArg (· ∈ NP) (funext fun x => Bool.eq_iff_iff.mpr ?_))
    (Cslib.Complexity.and_mem_NP totalColoring_mem_NP hP)
  cases hx : bitDecode (α := Inst) x with
  | none => simp [totalColoringRegularBipartiteDec, totalColoringDec, hx]
  | some i =>
    simp only [totalColoringRegularBipartiteDec, totalColoringDec, hx, Option.elim_some,
      Bool.and_eq_true, decide_eq_true_eq, P]
    exact and_right_comm

end MetaMathlibExt.Complexity.NPComplete.TotalColoringRegularBipartite
