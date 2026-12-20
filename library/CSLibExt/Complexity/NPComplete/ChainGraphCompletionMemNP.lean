/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChainGraphCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Prod
import MathlibExt.Computability.TuringMachine.Iteration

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

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MinimumEquivalentDigraph (list_frames length_encode_list_le size_decodeNat_le)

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
  exact (length_encode_list_le C _ hpair).trans
    (Nat.mul_le_mul (hlen.trans (Nat.pow_le_pow_left (by omega) 2)) (by omega))

/-! ### Checks on raw lists of framed pairs -/

private theorem decode_frames {ps : List (List Bool)} {L : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun p e => bitDecode p = some e) ps L) :
    bitDecode (ps.map delimit).flatten = some L := by
  change (undelimitBlocks (ps.map delimit).flatten).bind (List.mapM bitDecode) = some L
  rw [undelimitBlocks_flatten_delimit, Option.bind_some]
  exact List.mapM_eq_some_iff_forall₂.mpr h

private theorem decode_join {r s : List Bool} {E C : List (ℕ × ℕ)}
    (hr : bitDecode r = some E) (hs : bitDecode s = some C) :
    bitDecode (r ++ s) = some (E ++ C) := by
  obtain ⟨ps, rfl, hp⟩ := list_frames hr
  obtain ⟨qs, rfl, hq⟩ := list_frames hs
  rw [← List.flatten_append, ← List.map_append]
  exact decode_frames (List.rel_append hp hq)

/-- Search `r` for the row of `e` paired with the column of `f`. With `e = f` this is an
ordinary membership test. In both uses the comparisons are on decoded values. -/
private def hasCross (r e f : List Bool) : Bool :=
  anyF (fun key z => decide (decodeNat (firstFrame key) = decodeNat (firstFrame z)) &&
    decide (decodeNat (afterFrame key) = decodeNat (afterFrame z)))
    (delimit (firstFrame e) ++ afterFrame f) r

private theorem hasCross_eq {r e f : List Bool} {L : List (ℕ × ℕ)} {a b : ℕ × ℕ}
    (hr : bitDecode r = some L) (he : bitDecode e = some a) (hf : bitDecode f = some b) :
    hasCross r e f = decide ((a.1, b.2) ∈ L) := by
  obtain ⟨h₁, _⟩ := decode_pair_fields he
  obtain ⟨_, h₂⟩ := decode_pair_fields hf
  rw [hasCross, anyF_decode hr (Q := fun z => decide ((a.1, b.2) = z))]
  · rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
    simp
  · intro z p hz
    obtain ⟨hu, hv⟩ := decode_pair_fields hz
    simp only [firstFrame_delimit, afterFrame_delimit, Option.some.inj h₁, Option.some.inj h₂,
      Option.some.inj hu, Option.some.inj hv, Prod.ext_iff, Bool.decide_and]

/-- Drop a head that does not occur again. A repeated head freezes the list permanently. -/
private def peel (r : List Bool) : List Bool :=
  if hasCross (afterFrame r) (firstFrame r) (firstFrame r) then r else afterFrame r

private theorem peel_frames {ps : List (List Bool)} {L : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun p e => bitDecode p = some e) ps L) (n : ℕ) (hn : L.length ≤ n) :
    (peel^[n] (ps.map delimit).flatten).isEmpty = true ↔ L.Nodup := by
  induction h generalizing n with
  | nil =>
    have hnil : peel [] = [] := rfl
    simp [Function.iterate_fixed hnil]
  | @cons p a ps L hp h ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hr := decode_frames h
      have step : peel (delimit p ++ (ps.map delimit).flatten) =
          if a ∈ L then delimit p ++ (ps.map delimit).flatten else (ps.map delimit).flatten := by
        simp only [peel, firstFrame_delimit, afterFrame_delimit, hasCross_eq hr hp hp,
          Prod.mk.eta, decide_eq_true_eq]
      simp only [List.map_cons, List.flatten_cons, List.nodup_cons]
      by_cases ha : a ∈ L
      · rw [ite_eq_left ha] at step
        rw [Function.iterate_fixed step]
        have hne : delimit p ≠ [] := fun h => by
          have hl := length_delimit p
          rw [h, List.length_nil] at hl
          omega
        simp [ha, hne]
      · rw [Function.iterate_succ_apply, step, ite_eq_right ha, ih n (by simpa using hn)]
        simp [ha]

private def distinctEdges (r : List Bool) : Bool :=
  (peel^[(bitEncode r).length + 1] r).isEmpty

private theorem distinctEdges_iff {r : List Bool} {E : List (ℕ × ℕ)} (hr : bitDecode r = some E) :
    distinctEdges r = true ↔ E.Nodup := by
  have hlen := decoded_list_length_le hr
  obtain ⟨ps, rfl, hp⟩ := list_frames hr
  apply peel_frames hp
  rw [length_bitEncode_bits]
  omega

private def crossPair (ctx f : List Bool) : Bool :=
  hasCross (afterFrame ctx) (firstFrame ctx) f || hasCross (afterFrame ctx) f (firstFrame ctx)

private def crossRow (r e : List Bool) : Bool := allF crossPair (delimit e ++ r) r

private theorem crossRows_eq {r : List Bool} {L : List (ℕ × ℕ)} (hr : bitDecode r = some L) :
    allF crossRow r r = crosses L := by
  unfold crosses
  apply allF_decode hr
  intro e a he
  unfold crossRow
  apply allF_decode hr
  intro f b hf
  rw [crossPair, firstFrame_delimit, afterFrame_delimit, hasCross_eq hr he hf, hasCross_eq hr hf he]

private def inSides (x e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat (firstFrame x)) &&
    decide (decodeNat (afterFrame e) < decodeNat (firstFrame (afterFrame x)))

private def checkEdges (x r k w : List Bool) : Bool :=
  distinctEdges r && allF inSides x r && !frameLt k w && allF crossRow (r ++ w) (r ++ w)

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := ChainGraphCompletionInstance) q.1).isSome &&
    (bitDecode (α := List (ℕ × ℕ)) q.2).isSome &&
    checkEdges q.1 (firstFrame (afterFrame (afterFrame q.1)))
      (afterFrame (afterFrame (afterFrame q.1))) q.2

private theorem verify_iff {x w : List Bool} {i : ChainGraphCompletionInstance} {C : List (ℕ × ℕ)}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    verify (x, w) = true ↔ WellFormed i ∧ C.length ≤ i.2.2.2 ∧ crosses (i.2.2.1 ++ C) = true := by
  obtain ⟨p, q, E, k⟩ := i
  obtain ⟨hp, ht⟩ := decode_pair_fields hx
  obtain ⟨hq, hu⟩ := decode_pair_fields ht
  obtain ⟨hr, hk⟩ := decode_pair_fields hu
  have hside : allF inSides x (firstFrame (afterFrame (afterFrame x))) =
      E.all fun a => decide (a.1 < p) && decide (a.2 < q) := by
    apply allF_decode hr
    intro e a he
    obtain ⟨ha, hb⟩ := decode_pair_fields he
    simp only [inSides, Option.some.inj ha, Option.some.inj hb, Option.some.inj hp,
      Option.some.inj hq]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkEdges, hside,
    frameLt_decode hw, Option.some.inj hk, crossRows_eq (decode_join hr hw), Bool.and_eq_true,
    distinctEdges_iff hr, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, WellFormed, and_assoc]

/-! ### Running time -/

private theorem polyHasCross {R E F : List Bool → List Bool} (hr : IsPolyTime R)
    (he : IsPolyTime E) (hf : IsPolyTime F) : IsPolyTime fun s => hasCross (R s) (E s) (F s) := by
  have p := polyFirstFrame
  have q := polyAfterFrame
  exact polyAnyF (combine Bool.and (polyNatEq (p.comp p) (q.comp p))
    (polyNatEq (p.comp q) (q.comp q))) (polyPack (he.comp p) (hf.comp q)) hr

private theorem polyDistinctEdges : IsPolyTime distinctEdges := by
  have hid : IsPolyTime (fun s : List Bool => s) :=
    isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst
  have hstep : IsPolyTime peel :=
    polyIte (polyHasCross polyAfterFrame polyFirstFrame polyFirstFrame) hid polyAfterFrame
  refine (hstep.iterate 0 ?_).comp polyIsEmpty
  intro r
  rw [length_bitEncode_bits, length_bitEncode_bits]
  unfold peel
  split <;> have := length_afterFrame_le r <;> omega

private theorem polyVerify : IsPolyTime verify := by
  have p := polyFirstFrame
  have q := polyAfterFrame
  have hpair : IsPolyTime fun s => crossPair (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyHasCross (p.comp q) (p.comp p) q) (polyHasCross (p.comp q) q (p.comp p))
  have hrow : IsPolyTime fun s => crossRow (firstFrame s) (afterFrame s) :=
    polyAllF hpair (polyPack q p) p
  have hside : IsPolyTime fun s => inSides (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (q.comp p) (p.comp p)) (polyNatLt (q.comp q) ((p.comp q).comp p))
  have hun : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := p.comp hun
  have hw := q.comp hun
  have hu := (hx.comp q).comp q
  have hr := hu.comp p
  have hl := StreamScan.polyAppend hr hw
  have hcheck := combine Bool.and (combine Bool.and (combine Bool.and (hr.comp polyDistinctEdges)
    (polyAllF hside hx hr)) (polyNotB (polyFrameLt (hu.comp q) hw))) (polyAllF hrow hl hl)
  have hc := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi : PolyDecodable ChainGraphCompletionInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hc polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) hcheck
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun z => ?_
  obtain ⟨x, w⟩ := z
  have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify, checkEdges]

/-- **CHAIN GRAPH COMPLETION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem chainGraphCompletion_mem_NP :
    chainGraphCompletionDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X ^ 2 * (Polynomial.C 6 * Polynomial.X + Polynomial.C 3), verify,
    polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ChainGraphCompletionInstance) x with
  | none => simp [chainGraphCompletionDec, hx, verify]
  | some i =>
    simp only [chainGraphCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, hk, hc, hlen, he⟩ := short_completion hw hf
      refine ⟨bitEncode C, ?_, (verify_iff hx (bitDecode_bitEncode C)).mpr ⟨hw, hk, hc⟩⟩
      simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
        Polynomial.eval_C] using certificate_length hx hlen he
    · rintro ⟨w, _, hv⟩
      have hd : (bitDecode (α := List (ℕ × ℕ)) w).isSome = true := by
        simp only [verify, Bool.and_eq_true] at hv
        exact hv.1.2
      obtain ⟨C, hw⟩ := Option.isSome_iff_exists.mp hd
      obtain ⟨hi, hk, hc⟩ := (verify_iff hx hw).mp hv
      exact ⟨hi, feasible_of_crosses hk hc⟩

end MetaMathlibExt.Complexity.NPComplete.ChainGraphCompletion
