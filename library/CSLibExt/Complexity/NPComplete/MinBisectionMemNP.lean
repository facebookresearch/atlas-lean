/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinBisectionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Card

/-!
# MINIMUM BISECTION belongs to NP

The vertex count is binary, so listing half the vertices can cost exponentially many bits.
Instead the certificate lists two disjoint partial sides and at most `K` exceptional edges.
Every other edge must have both endpoints on the same listed side. We extend the partial sides
without moving any listed endpoint; only exceptional edges can then cross. Conversely, from a
bisection we list just its incident vertices and crossing edges.

We check the graph by using the edges themselves as the pairs of endpoint colours for GRAPH
COLORING. For the three length bounds we compare frame counts with binary numbers, without
expanding either the vertex count or the cut bound in unary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinBisection

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open GraphColoring.Verification

private abbrev Certificate := List ℕ × List ℕ × List (ℕ × ℕ)

private def Valid (i : MinBisectionInstance) (c : Certificate) : Prop :=
  c.1.length ≤ i.1 / 2 ∧ c.2.1.length ≤ i.1 / 2 ∧ c.2.2.length ≤ i.2.2 ∧
  (∀ a ∈ c.1, a ∉ c.2.1) ∧ ∀ e ∈ i.2.1,
    (e.1 ∈ c.1 ∧ e.2 ∈ c.1) ∨ (e.1 ∈ c.2.1 ∧ e.2 ∈ c.2.1) ∨ e ∈ c.2.2

/-! ### Extending and compressing a bisection -/

private theorem extend {n K : ℕ} {E : List (ℕ × ℕ)} {A B : List ℕ} {C : List (ℕ × ℕ)}
    (hw : WellFormed (n, E, K)) (hc : Valid (n, E, K) (A, B, C)) :
    MinBisectionFeasible (n, E, K) := by
  obtain ⟨hA, hB, hC, hd, he⟩ := hc
  obtain ⟨-, hnd, hE⟩ := hw
  dsimp only at hA hB hC hd he hnd hE
  let V := Finset.range n
  have hsub : V ∩ A.toFinset ⊆ V \ B.toFinset := by
    intro v hv
    obtain ⟨hv, ha⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_sdiff.mpr ⟨hv, fun hb => hd v (List.mem_toFinset.mp ha)
      (List.mem_toFinset.mp hb)⟩
  have hmin : (V ∩ A.toFinset).card ≤ n / 2 := (Finset.card_le_card Finset.inter_subset_right).trans
    ((List.toFinset_card_le A).trans hA)
  have hmax : n / 2 ≤ (V \ B.toFinset).card := by
    have := Finset.card_le_card_sdiff_add_card (s := V) (t := B.toFinset)
    have := (List.toFinset_card_le B).trans hB
    have : V.card = n := Finset.card_range n
    omega
  obtain ⟨S, hAS, hSB, hcard⟩ := Finset.exists_subsuperset_card_eq hsub hmin hmax
  have left (v : ℕ) (hv : v < n) (ha : v ∈ A) : v ∈ S :=
    hAS (Finset.mem_inter.mpr ⟨Finset.mem_range.mpr hv, List.mem_toFinset.mpr ha⟩)
  have right (v : ℕ) (hb : v ∈ B) : v ∉ S := fun hs =>
    (Finset.mem_sdiff.mp (hSB hs)).2 (List.mem_toFinset.mpr hb)
  refine ⟨S, fun _ hv => Finset.mem_range.mp (Finset.mem_sdiff.mp (hSB hv)).1, hcard, ?_⟩
  rintro ⟨cut, hcut, hl, crosses⟩
  have hs : cut ⊆ C := by
    intro e hm
    have hm' := hcut.subset hm
    obtain ⟨hu, hv, -⟩ := hE e hm'
    rcases he e hm' with ha | hb | hc
    · exact False.elim ((crosses e hm).elim (fun h => h.2 (left _ hv ha.2))
        (fun h => h.1 (left _ hu ha.1)))
    · exact False.elim ((crosses e hm).elim (fun h => right _ hb.1 h.1)
        (fun h => right _ hb.2 h.2))
    · exact hc
  have := ((hcut.nodup hnd).subperm hs).length_le
  dsimp only at hl
  omega

private theorem compress {n K : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E, K))
    (hf : MinBisectionFeasible (n, E, K)) :
    ∃ A B C, Valid (n, E, K) (A, B, C) ∧
      A.length ≤ 2 * E.length ∧ B.length ≤ 2 * E.length ∧
      (∀ v ∈ A, v < n) ∧ (∀ v ∈ B, v < n) ∧ C.Sublist E := by
  obtain ⟨S, hS, hs, hcut⟩ := hf
  obtain ⟨hn, -, he⟩ := hw
  dsimp only at hS hs hcut hn he
  let V := (E.map Prod.fst ++ E.map Prod.snd).toFinset
  let T := Finset.range n \ S
  let A := V ∩ S
  let B := V ∩ T
  let C := E.filter fun e => decide ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))
  have hC : C.Sublist E := List.filter_sublist
  have hc : C.length ≤ K := by
    by_contra! h
    refine hcut ⟨C.take (K + 1), (List.take_sublist _ _).trans hC, ?_, fun e hm => ?_⟩
    · rw [List.length_take, min_eq_left h]
    · exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hm)).2
  have ht : T.card = n / 2 := by
    have hsub : S ⊆ Finset.range n := fun v hv => Finset.mem_range.mpr (hS v hv)
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_range]
    omega
  have hV : V.card ≤ 2 * E.length := (List.toFinset_card_le _).trans (by simp [two_mul])
  refine ⟨A.toList, B.toList, C, ?_, ?_⟩
  · simp only [Valid, Finset.length_toList, Finset.mem_toList]
    refine ⟨(Finset.card_le_card Finset.inter_subset_right).trans hs.le,
      (Finset.card_le_card Finset.inter_subset_right).trans ht.le, hc, ?_, ?_⟩
    · intro a ha hb
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb).2).2 (Finset.mem_inter.mp ha).2
    · intro e hm
      have hu : e.1 ∈ V := List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map.mpr
        ⟨e, hm, rfl⟩))
      have hv : e.2 ∈ V := List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map.mpr
        ⟨e, hm, rfl⟩))
      obtain ⟨hu', hv', -⟩ := he e hm
      simp only [A, B, T, C, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_range, hu, hv,
        hu', hv', List.mem_filter, hm, decide_eq_true_eq, true_and]
      tauto
  · simp only [Finset.length_toList, Finset.mem_toList]
    exact ⟨(Finset.card_le_card Finset.inter_subset_left).trans hV,
      (Finset.card_le_card Finset.inter_subset_left).trans hV,
      fun v hv => hS v (Finset.mem_inter.mp hv).2,
      fun _ hv => Finset.mem_range.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).1, hC⟩

/-! ### The check on raw frames -/

private def listed (L v : List Bool) : Bool :=
  anyF (fun p q => decide (decodeNat p = decodeNat q)) v L

private def edgePass (w e : List Bool) : Bool :=
  let both := fun L => listed L (firstFrame e) && listed L (afterFrame e)
  both (firstFrame w) || (both (firstFrame (afterFrame w)) ||
    anyF (fun p q => decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) &&
      decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))) e (afterFrame (afterFrame w)))

private def check (x w : List Bool) : Bool :=
  let N := firstFrame x
  let E := firstFrame (afterFrame x)
  let half := (normalizeNat N).tail
  gcCheck (delimit N ++ (delimit E ++ N)) E &&
    (!(normalizeNat N).headD false &&
    (!frameLt half (firstFrame w) &&
    (!frameLt half (firstFrame (afterFrame w)) &&
    (!frameLt (afterFrame (afterFrame x)) (afterFrame (afterFrame w)) &&
    (allF (fun B v => !listed B v) (firstFrame (afterFrame w)) (firstFrame w) &&
    allF edgePass w E)))))

private def verify (p : List Bool × List Bool) : Bool :=
  (bitDecode (α := MinBisectionInstance) p.1).isSome &&
    ((bitDecode (α := Certificate) p.2).isSome && check p.1 p.2)

private theorem listed_eq {L : List Bool} {A : List ℕ} (h : bitDecode L = some A)
    (v : List Bool) : listed L v = decide (decodeNat v ∈ A) := by
  unfold listed
  rw [anyF_decode (Q := fun a => decide (decodeNat v = a)) h
    (fun p a hp => by rw [Option.some.inj hp])]
  rw [Bool.eq_iff_iff]
  simp [List.any_eq_true]

private theorem edgePass_eq {w e : List Bool} {c : Certificate} {a : ℕ × ℕ}
    (hw : bitDecode w = some c) (he : bitDecode e = some a) :
    edgePass w e = decide ((a.1 ∈ c.1 ∧ a.2 ∈ c.1) ∨ (a.1 ∈ c.2.1 ∧ a.2 ∈ c.2.1) ∨
      a ∈ c.2.2) := by
  obtain ⟨hA, hr⟩ := decode_pair_fields hw
  obtain ⟨hB, hC⟩ := decode_pair_fields hr
  obtain ⟨hu, hv⟩ := decode_pair_fields he
  unfold edgePass
  dsimp only
  rw [anyF_decode (Q := fun b => decide (a = b)) hC (fun q b hq => by
    obtain ⟨hx, hy⟩ := decode_pair_fields hq
    simp [Option.some.inj hu, Option.some.inj hv, Option.some.inj hx, Option.some.inj hy,
      Prod.ext_iff])]
  rw [Bool.eq_iff_iff]
  simp [listed_eq hA, listed_eq hB, Option.some.inj hu, Option.some.inj hv,
    List.any_eq_true]

private theorem selfColor {n : ℕ} {E : List (ℕ × ℕ)} :
    ok n n E E = true ↔ GraphColoring.WellFormed (n, E, n) := by
  refine ⟨fun h => (sound h).1, fun ⟨hn, he⟩ => ?_⟩
  have hr := recs_map E id
  rw [List.map_id] at hr
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, List.all_map, Function.comp_apply, single_iff, allPairs_iff,
    List.pairwise_map, true_and, id_eq]
  refine ⟨⟨em _, fun e hm => ?_⟩, ?_⟩
  · obtain ⟨hu, hv, hne, -⟩ := he e hm
    exact ⟨hu, hv, hu, hv, hne, hne⟩
  · refine hn.imp_of_mem fun {e f} hm hf hne => ?_
    rw [pairOk_iff]
    exact ⟨fun h => hne (Prod.ext h.1 h.2), fun h => (he e hm).2.2.2
      ((show f = (e.2, e.1) from Prod.ext h.2.symm h.1.symm) ▸ hf), id, id, id, id⟩

private theorem check_iff {x w : List Bool} {i : MinBisectionInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    check x w = true ↔ WellFormed i ∧ Valid i c := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨hE, hk⟩ := decode_pair_fields hr
  obtain ⟨hA, hs⟩ := decode_pair_fields hw
  obtain ⟨hB, hC⟩ := decode_pair_fields hs
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) =
      some (n, E, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn, hE, Option.map_some]
  have hd : allF (fun B v => !listed B v) (firstFrame (afterFrame w)) (firstFrame w) =
      c.1.all (fun a => !decide (a ∈ c.2.1)) := by
    refine allF_decode hA fun p a hp => ?_
    rw [listed_eq hB, Option.some.inj hp]
  have hp : n % 2 ≠ 1 ↔ n % 2 = 0 := by omega
  simp only [check, gcCheck, hg, hE, normalizeNat_eq_encode_decode, Option.some.inj hn,
    Cslib.Complexity.Karp.SSVerify.headD_encodeNat, Cslib.Complexity.Karp.SSVerify.tail_encodeNat,
    frameLt_decode hA, frameLt_decode hB, frameLt_decode hC, decode_encodeNat,
    Option.some.inj hk, hd, allF_decode hE (fun _ _ he => edgePass_eq hw he),
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, List.all_eq_true,
    decide_eq_true_eq, selfColor, hp, WellFormed, Valid, GraphColoring.WellFormed]
  tauto

/-! ### Polynomial running time and witness size -/

private theorem polyListed {L v : List Bool → List Bool} (hL : IsPolyTime L)
    (hv : IsPolyTime v) : IsPolyTime fun s => listed (L s) (v s) :=
  polyAnyF (P := fun p q => decide (decodeNat p = decodeNat q))
    (polyNatEq polyFirstFrame polyAfterFrame) hv hL

private theorem polyEdge : IsPolyTime fun s => edgePass (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have hu := r.comp f
  have hv := r.comp r
  have hA := f.comp f
  have hB := (f.comp r).comp f
  have hC := (f.comp r).comp r
  exact combine Bool.or (combine Bool.and (polyListed hA hu) (polyListed hA hv))
    (combine Bool.or (combine Bool.and (polyListed hB hu) (polyListed hB hv))
      (polyAnyF (P := fun p q => decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) &&
        decide (decodeNat (afterFrame p) = decodeNat (afterFrame q)))
        (combine Bool.and (polyNatEq (f.comp f) hu) (polyNatEq (f.comp r) hv)) r hC))

private theorem polyCheck {X W : List Bool → List Bool} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => check (X s) (W s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have hN := hx.comp f
  have hE := (hx.comp r).comp f
  have hK := (hx.comp r).comp r
  have hA := hw.comp f
  have hB := (hw.comp r).comp f
  have hC := (hw.comp r).comp r
  have hn := hN.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hh := hn.comp polyTail
  have hg := (StreamScan.polyPair (polyPack hN (polyPack hE hN)) hE).comp isPolyTime_gcCheck
  have hd := polyAllF (P := fun B v => !listed B v) (polyNotB (polyListed f r)) hB hA
  exact combine Bool.and hg (combine Bool.and (polyNotB (polyHead hn))
    (combine Bool.and (polyNotB (polyFrameLt hh hA))
    (combine Bool.and (polyNotB (polyFrameLt hh hB))
    (combine Bool.and (polyNotB (polyFrameLt hK hC))
    (combine Bool.and hd (polyAllF polyEdge hw hE))))))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hp := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hl := polyDecodable_list polyDecodable_nat
  have hi : PolyDecodable MinBisectionInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hp polyDecodable_nat)
  have hc : PolyDecodable Certificate := polyDecodable_prod hl (polyDecodable_prod hl hp)
  have h := combine Bool.and (hi _ hx) (combine Bool.and (hc _ hw) (polyCheck hx hw))
  refine KeyTheorems.PHCollapse.polyFromRaw h fun ⟨x, w⟩ => ?_
  have henc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [verify, henc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode]

private theorem short {x : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, K)) (hw : WellFormed (n, E, K))
    {A B : List ℕ} {C : List (ℕ × ℕ)} (ha : A.length ≤ 2 * E.length)
    (hb : B.length ≤ 2 * E.length) (hA : ∀ v ∈ A, v < n) (hB : ∀ v ∈ B, v < n)
    (hC : C.Sublist E) : (bitEncode (A, B, C)).length ≤ 32 * (x.length + 1) ^ 2 := by
  have hE := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame x)
    rw [normalizeNat_eq_encode_decode, Option.some.inj (decode_pair_fields hx).1,
      BinaryNatEncoding.length_encodeNat] at h
    have := length_frames x
    omega
  have sides (L : List ℕ) (hl : L.length ≤ 2 * E.length) (hv : ∀ v ∈ L, v < n) :
      (bitEncode L).length ≤ 2 * x.length * (2 * (x.length + 1) + 1) :=
    (list_nat_encode_length_le L (x.length + 1) fun v hm =>
      (Nat.size_le_size (hv v hm).le).trans hn).trans (Nat.mul_le_mul_right _ (by omega))
  have edges : (bitEncode C).length ≤ x.length * (6 * (x.length + 1) + 3) := by
    rw [encoded_pairs_length]
    refine (List.sum_le_length_nsmul _ (6 * (x.length + 1) + 3) ?_).trans ?_
    · intro k hk
      obtain ⟨e, hm, rfl⟩ := List.mem_map.mp hk
      obtain ⟨hu, hv, -⟩ := hw.2.2 e (hC.subset hm)
      have := (Nat.size_le_size hu.le).trans hn
      have := (Nat.size_le_size hv.le).trans hn
      omega
    · rw [List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hC.length_le.trans hE)
  have enc : bitEncode (A, B, C) = delimit (bitEncode A) ++
      (delimit (bitEncode B) ++ bitEncode C) := rfl
  simp only [enc, List.length_append, length_delimit]
  have := sides A ha hA
  have := sides B hb hB
  nlinarith

/-- **MINIMUM BISECTION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem minBisection_mem_NP :
    minBisectionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MinBisectionInstance) x with
  | none => simp [minBisectionDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [minBisectionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨A, B, C, hc, ha, hb, hA, hB, hC⟩ := compress hw hf
      refine ⟨bitEncode (A, B, C), ?_, ?_⟩
      · simpa using short hx hw ha hb hA hB hC
      · have := (check_iff hx (bitDecode_bitEncode (A, B, C))).mpr ⟨hw, hc⟩
        simp [verify, hx, this]
    · rintro ⟨w, -, hv⟩
      cases hc : bitDecode (α := Certificate) w with
      | none => simp [verify, hc] at hv
      | some c =>
        simp only [verify, hx, hc, Option.isSome_some, Bool.true_and] at hv
        obtain ⟨hw, h⟩ := (check_iff hx hc).mp hv
        exact ⟨hw, extend hw h⟩

end MetaMathlibExt.Complexity.NPComplete.MinBisection
