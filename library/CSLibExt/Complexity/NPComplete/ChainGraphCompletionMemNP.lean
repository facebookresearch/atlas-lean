/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChainGraphCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.InternalMacroDataCompressionFixedPointerCost
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Finset.Prod

/-!
# CHAIN GRAPH COMPLETION belongs to NP

The certificate lists added edges. The verifier checks the original instance, compares the
certificate's length in edges with the budget, then looks for a cross edge for each pair of edges
in the concatenated list. Repeated or out-of-range certificate entries cannot help: they cost a
slot, and crossing two in-range edges gives only in-range pairs.

The binary side sizes need not be polynomial in the input length. Restricting a completion to the
product of the two sets of original endpoints preserves all required cross edges and leaves at
most the square of the original number of edges. This gives a cubic bound in bits.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChainGraphCompletion

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le)
open MinimumEquivalentDigraph (exists_polyNodupPairs size_decodeNat_le)
open DecodedInputTests

/-- A bipartite graph has comparable left neighborhoods exactly when for every two edges
`(u, a)` and `(v, b)` at least one of `(u, b)` and `(v, a)` is an edge. -/
theorem isChainGraph_iff_cross {P Q : Type*} {F : Finset (P × Q)} :
    IsChainGraph F ↔ ∀ u v a b, (u, a) ∈ F → (v, b) ∈ F → (u, b) ∈ F ∨ (v, a) ∈ F := by
  constructor
  · intro h u v a b hua hvb
    exact (h u v).elim (fun huv => .inr (huv a hua)) (fun hvu => .inl (hvu b hvb))
  · intro h u v
    by_cases huv : ∀ a, (u, a) ∈ F → (v, a) ∈ F
    · exact .inl huv
    push Not at huv
    obtain ⟨a, hua, hva⟩ := huv
    exact .inr fun b hvb => (h u v a b hua hvb).resolve_right hva

private def crosses (L : List (ℕ × ℕ)) : Bool :=
  L.all fun e => L.all fun f => decide ((e.1, f.2) ∈ L) || decide ((f.1, e.2) ∈ L)

private theorem crosses_iff {L : List (ℕ × ℕ)} :
    crosses L = true ↔ ∀ e ∈ L, ∀ f ∈ L, (e.1, f.2) ∈ L ∨ (f.1, e.2) ∈ L := by
  simp only [crosses, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]

/-- Keep just the in-range entries of a passing list. Each new edge injects into the set of
certificate entries, even if the certificate contains duplicates. -/
private theorem feasible_of_crosses {i : ChainGraphCompletionInstance} {C : List (ℕ × ℕ)}
    (hk : C.length ≤ i.2.2.2) (hc : crosses (i.2.2.1 ++ C) = true) :
    ChainGraphCompletionFeasible i := by
  let val : Fin i.1 × Fin i.2.1 → ℕ × ℕ := fun e => (e.1.val, e.2.val)
  let F := Edges (i.1, i.2.1, i.2.2.1 ++ C, i.2.2.2)
  have hm (e : Fin i.1 × Fin i.2.1) : e ∈ F ↔ val e ∈ i.2.2.1 ++ C := by
    simp [F, Edges, val]
  have he (e : Fin i.1 × Fin i.2.1) : e ∈ Edges i ↔ val e ∈ i.2.2.1 := by
    simp [Edges, val]
  refine ⟨F, fun e h => (hm e).2 (List.mem_append_left _ ((he e).1 h)), ?_, ?_⟩
  · refine le_trans ?_ ((List.toFinset_card_le C).trans hk)
    apply Finset.card_le_card_of_injOn val
    · intro e h
      obtain ⟨hF, hE⟩ := Finset.mem_sdiff.mp h
      exact List.mem_toFinset.mpr ((List.mem_append.mp ((hm e).mp hF)).resolve_left
        (mt (he e).mpr hE))
    · intro e _ f _ h
      exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  · apply isChainGraph_iff_cross.mpr
    intro u v a b hua hvb
    exact (crosses_iff.mp hc _ ((hm _).mp hua) _ ((hm _).mp hvb)).imp
      (hm _).mpr (hm _).mpr

/-- Restrict a completion to rows and columns already met by input edges. -/
private theorem short_completion {i : ChainGraphCompletionInstance} (hw : WellFormed i)
    (hf : ChainGraphCompletionFeasible i) :
    ∃ C : List (ℕ × ℕ), C.length ≤ i.2.2.2 ∧ crosses (i.2.2.1 ++ C) = true ∧
      C.length ≤ i.2.2.1.length ^ 2 ∧ ∀ e ∈ C, e.1 < i.1 ∧ e.2 < i.2.1 := by
  classical
  obtain ⟨F, hsub, hk, hc⟩ := hf
  let E := i.2.2.1
  let S := (E.map Prod.fst).toFinset ×ˢ (E.map Prod.snd).toFinset
  let val : Fin i.1 × Fin i.2.1 → ℕ × ℕ := fun e => (e.1.val, e.2.val)
  let A := (F \ Edges i).filter fun e => val e ∈ S
  let C := A.toList.map val
  have hC (z : ℕ × ℕ) : z ∈ C ↔ ∃ e ∈ A, val e = z := by simp [C]
  have hlen : C.length = A.card := by simp [C]
  have hA (e : Fin i.1 × Fin i.2.1) : e ∈ A ↔ (e ∈ F ∧ e ∉ Edges i) ∧ val e ∈ S := by
    simp [A]
  have he (e : Fin i.1 × Fin i.2.1) : e ∈ Edges i ↔ val e ∈ E := by
    simp [Edges, val, E]
  refine ⟨C, hlen.le.trans ((Finset.card_le_card (Finset.filter_subset _ _)).trans hk),
    crosses_iff.mpr ?_, ?_, ?_⟩
  · have back (z : ℕ × ℕ) (hz : z ∈ E ++ C) : ∃ e ∈ F, val e = z ∧ val e ∈ S := by
      rcases List.mem_append.mp hz with h | h
      · obtain ⟨ha, hb⟩ := hw.2 z h
        let e : Fin i.1 × Fin i.2.1 := (⟨z.1, ha⟩, ⟨z.2, hb⟩)
        exact ⟨e, hsub ((he e).mpr h), rfl, Finset.mem_product.mpr
          ⟨List.mem_toFinset.mpr (List.mem_map_of_mem h),
            List.mem_toFinset.mpr (List.mem_map_of_mem h)⟩⟩
      · obtain ⟨e, ha, rfl⟩ := (hC z).mp h
        exact ⟨e, ((hA e).mp ha).1.1, rfl, ((hA e).mp ha).2⟩
    have forth (e : Fin i.1 × Fin i.2.1) (h : e ∈ F) (hs : val e ∈ S) : val e ∈ E ++ C := by
      apply List.mem_append.mpr
      by_cases ho : e ∈ Edges i
      · exact .inl ((he e).mp ho)
      · exact .inr ((hC _).mpr ⟨e, (hA e).mpr ⟨⟨h, ho⟩, hs⟩, rfl⟩)
    intro e he' f hf'
    obtain ⟨⟨u, a⟩, hua, rfl, hs⟩ := back e he'
    obtain ⟨⟨v, b⟩, hvb, rfl, ht⟩ := back f hf'
    obtain ⟨hu, ha⟩ := Finset.mem_product.mp hs
    obtain ⟨hv, hb⟩ := Finset.mem_product.mp ht
    exact (isChainGraph_iff_cross.mp hc u v a b hua hvb).imp
      (fun h => forth (u, b) h (Finset.mem_product.mpr ⟨hu, hb⟩))
      (fun h => forth (v, a) h (Finset.mem_product.mpr ⟨hv, ha⟩))
  · rw [hlen, sq]
    refine le_trans (b := S.card) (Finset.card_le_card_of_injOn val
      (fun e h => ((hA e).mp h).2) ?_) ?_
    · intro e _ f _ h
      exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
    · rw [Finset.card_product]
      exact Nat.mul_le_mul ((List.toFinset_card_le _).trans (List.length_map _).le)
        ((List.toFinset_card_le _).trans (List.length_map _).le)
  · intro z hz
    obtain ⟨e, _, rfl⟩ := (hC z).mp hz
    exact ⟨e.1.isLt, e.2.isLt⟩

/-- The bound uses the lengths of the raw fields, not a canonical-encoding assumption. -/
private theorem certificate_length {x : List Bool} {i : ChainGraphCompletionInstance}
    (hx : bitDecode x = some i) {C : List (ℕ × ℕ)} (hlen : C.length ≤ i.2.2.1.length ^ 2)
    (he : ∀ e ∈ C, e.1 < i.1 ∧ e.2 < i.2.1) :
    (bitEncode C).length ≤ x.length ^ 2 * (6 * x.length + 3) := by
  obtain ⟨p, q, E, K⟩ := i
  dsimp only at hlen he
  obtain ⟨u, r, rfl, hu, hr⟩ := decoded_pair_parts hx
  have hE := decoded_middle_list_length_le hr
  obtain ⟨v, s, rfl, hv, _⟩ := decoded_pair_parts hr
  have hp : p.size ≤ u.length + 1 := (Option.some.inj hu : decodeNat u = p) ▸ size_decodeNat_le u
  have hq : q.size ≤ v.length + 1 := (Option.some.inj hv : decodeNat v = q) ▸ size_decodeNat_le v
  simp only [List.length_append, length_delimit] at hE ⊢
  set n := 2 * u.length + 1 + (2 * v.length + 1 + s.length)
  have hpair (e) (h : e ∈ C) : (bitEncode e).length ≤ 3 * n + 1 := by
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := Nat.size_le_size (he e h).1.le
    have := Nat.size_le_size (he e h).2.le
    omega
  exact (length_bitEncode_list_le hpair).trans
    (Nat.mul_le_mul (hlen.trans (Nat.pow_le_pow_left (by omega) 2)) (by omega))

/-! ### Polynomial-time checks on decoded edges -/

private def check (i : ChainGraphCompletionInstance) (C : List (ℕ × ℕ)) : Prop :=
  WellFormed i ∧ C.length ≤ i.2.2.2 ∧ crosses (i.2.2.1 ++ C) = true

private theorem checkPoly : Checks (fun z : ChainGraphCompletionInstance × List (ℕ × ℕ) =>
    check z.1 z.2) := by
  have h : Reads (fun z : ChainGraphCompletionInstance × List (ℕ × ℕ) => z) := Reads.self
  have he := h.fst.snd.snd.fst
  unfold check WellFormed
  apply Checks.and
  · apply Checks.and
    · obtain ⟨E, hE, hdec⟩ := he
      obtain ⟨P, hP, hp⟩ := exists_polyNodupPairs
      exact ⟨_, hE.comp hP, fun hx => hp _ _ (hdec hx)⟩
    · apply Checks.all he
      exact (Checks.lt Reads.self.snd.fst h.fst.fst.lift).and
        (Checks.lt Reads.self.snd.snd h.fst.snd.fst.lift)
  apply Checks.and (Checks.lengthLe h.snd h.fst.snd.snd.snd)
  have hl : Reads (fun z : ChainGraphCompletionInstance × List (ℕ × ℕ) => z.1.2.2.1 ++ z.2) := by
    obtain ⟨E, hE, h₁⟩ := he
    obtain ⟨C, hC, h₂⟩ := h.snd
    exact ⟨_, StreamScan.polyAppend hE hC, fun hx =>
      InternalMacroDataCompressionFixedPointerCost.decoded_append (h₁ hx) (h₂ hx)⟩
  simp only [crosses_iff]
  apply Checks.all hl
  apply Checks.all hl.lift
  exact (Checks.edge hl.lift.lift Reads.self.fst.snd.fst Reads.self.snd.snd).or
    (Checks.edge hl.lift.lift Reads.self.snd.fst Reads.self.fst.snd.snd)

/-- **CHAIN GRAPH COMPLETION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem chainGraphCompletion_mem_NP :
    chainGraphCompletionDec ∈ Cslib.Complexity.NP := by
  have hn := polyDecodable_nat
  have hc := polyDecodable_list (polyDecodable_prod hn hn)
  have hi := polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hc hn))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ ChainGraphCompletionFeasible i)
    hi hc (Polynomial.X ^ 2 * (Polynomial.C 6 * Polynomial.X + Polynomial.C 3))
    (fun x => ?_) checkPoly (fun _ _ h => ⟨h.1, feasible_of_crosses h.2.1 h.2.2⟩)
    (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := ChainGraphCompletionInstance) x <;>
      simp [chainGraphCompletionDec, hx]
  · obtain ⟨C, hk, hcross, hlen, he⟩ := short_completion hg.1 hg.2
    exact ⟨C, ⟨hg.1, hk, hcross⟩, by simpa using certificate_length hx hlen he⟩

end MetaMathlibExt.Complexity.NPComplete.ChainGraphCompletion
