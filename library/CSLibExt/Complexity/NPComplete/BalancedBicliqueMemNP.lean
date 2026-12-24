/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BalancedBicliqueDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.CombinatorialAuctionWinnerDetermination.Membership
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Fin

/-!
# BALANCED BICLIQUE belongs to NP

The certificate lists the two sides. The verifier checks the edge list by using it as its own
GRAPH COLORING certificate: each vertex is its own color. It checks the concatenated sides for
distinctness and range, counts the frames on each side, and searches the edges in either
orientation for each cross pair. All comparisons are on decoded numbers, not their spellings.

The number of vertices is binary, so it need not be polynomial in the input length. Instead,
when the sides are nonempty every selected vertex is an endpoint of a listed edge. This bounds
the number of entries independently of the number of isolated vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BalancedBiclique

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open CombinatorialAuctionWinnerDetermination (gcOK gcOK_frames polyGcOK)

/-! ### Two lists as a certificate -/

private def Sides (i : BalancedBicliqueInstance) (A B : List ℕ) : Prop :=
  A.length = i.2.2 ∧ B.length = i.2.2 ∧ (∀ v ∈ A ++ B, v < i.1) ∧ (A ++ B).Nodup ∧
    ∀ a ∈ A, ∀ b ∈ B, (a, b) ∈ i.2.1 ∨ (b, a) ∈ i.2.1

private theorem feasible_iff_sides (i : BalancedBicliqueInstance) :
    BalancedBicliqueFeasible i ↔ ∃ A B, Sides i A B := by
  constructor
  · rintro ⟨S, T, hS, hT, hd, he⟩
    refine ⟨S.toList.map Fin.val, T.toList.map Fin.val, by simpa using hS, by simpa using hT,
      ?_, List.nodup_append.mpr ⟨S.nodup_toList.map Fin.val_injective,
        T.nodup_toList.map Fin.val_injective, ?_⟩, ?_⟩
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv <;>
        obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv <;> exact u.isLt
    · intro a ha b hb hab
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
      obtain rfl := Fin.ext hab
      exact Finset.disjoint_left.mp hd (Finset.mem_toList.mp hu) (Finset.mem_toList.mp hv)
    · intro a ha b hb
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
      exact (he u (Finset.mem_toList.mp hu) v (Finset.mem_toList.mp hv)).2
  · rintro ⟨A, B, hA, hB, hlt, hnd, he⟩
    obtain ⟨ha, hb, hd⟩ := List.nodup_append.mp hnd
    have h₁ : ∀ a ∈ A.toFinset, a < i.1 := fun a h =>
      hlt a (List.mem_append_left _ (List.mem_toFinset.mp h))
    have h₂ : ∀ b ∈ B.toFinset, b < i.1 := fun b h =>
      hlt b (List.mem_append_right _ (List.mem_toFinset.mp h))
    refine ⟨A.toFinset.attachFin h₁, B.toFinset.attachFin h₂, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_attachFin, List.toFinset_card_of_nodup ha, hA]
    · rw [Finset.card_attachFin, List.toFinset_card_of_nodup hb, hB]
    · simp only [Finset.disjoint_left, Finset.mem_attachFin, List.mem_toFinset]
      exact fun v hv hw => hd _ hv _ hw rfl
    · intro a ha b hb
      simp only [Finset.mem_attachFin, List.mem_toFinset] at ha hb
      exact ⟨fun h => hd _ ha _ hb (congrArg Fin.val h), he _ ha _ hb⟩

private theorem certificate_size {x : List Bool} {i : BalancedBicliqueInstance}
    (hx : bitDecode x = some i) {A B : List ℕ} (h : Sides i A B) :
    (bitEncode (A, B)).length ≤ (Polynomial.C 16 * (Polynomial.X + 1) ^ 2).eval x.length := by
  obtain ⟨n, E, k⟩ := i
  obtain ⟨ha, hb, hlt, hnd, he⟩ := h
  dsimp only at ha hb hlt he
  have hk : k ≤ 2 * E.length := by
    by_cases h0 : k = 0
    · simp [h0]
    obtain ⟨b, hb'⟩ := List.exists_mem_of_ne_nil (l := B) (by intro h; simp [h] at hb; omega)
    have hs : A ⊆ E.map Prod.fst ++ E.map Prod.snd := by
      intro a ha'
      rcases he a ha' b hb' with hab | hba
      · exact List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) hab)
      · exact List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) hba)
    simpa [ha, two_mul] using ((List.nodup_append.mp hnd).1.subperm hs).length_le
  have hxE : E.length ≤ x.length := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    have hv : decodeNat p = n := Option.some.inj hp
    rw [← hv, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    refine (Cslib.Complexity.FramedCNF.length_normalizeNat_le p).trans ?_
    rw [List.length_append, length_delimit]
    omega
  have hA := list_nat_encode_length_le A n.size fun a ha' =>
    Nat.size_le_size (hlt a (List.mem_append_left _ ha')).le
  have hB := list_nat_encode_length_le B n.size fun b hb' =>
    Nat.size_le_size (hlt b (List.mem_append_right _ hb')).le
  rw [ha] at hA
  rw [hb] at hB
  have hm : k * (2 * n.size + 1) ≤ 2 * x.length * (2 * x.length + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  change (delimit (bitEncode A) ++ bitEncode B).length ≤ _
  simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  nlinarith

/-! ### The edge list certifies its own well-formedness -/

open GraphColoring.Verification in
private theorem identity_coloring (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) :
    ok n n E E = true ↔ WellFormed (n, E, k) := by
  refine ⟨fun h => (sound h).1, ?_⟩
  rintro ⟨hnd, hw⟩
  have hr : recs E E = E.map fun e => (e.1, e.2, e.1, e.2) := by
    simpa using recs_map E id
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, true_and,
    List.all_eq_true, allPairs_iff, List.pairwise_map]
  refine ⟨⟨Classical.em _, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hu, hv, hne, -⟩ := hw e he
    exact (single_iff _ _ _).mpr ⟨hu, hv, hu, hv, hne, hne⟩
  · refine hnd.imp_of_mem fun {e f} he hf hne => (pairOk_iff _ _).mpr
      ⟨fun h => hne (Prod.ext h.1 h.2), ?_, id, id, id, id⟩
    intro h
    apply (hw e he).2.2.2
    rwa [show (e.2, e.1) = f from Prod.ext h.2 h.1]

/-! ### Checking the cross pairs -/

/-- Compare two raw edges in both orientations. -/
private def sameEdge (p q : List Bool) : Bool :=
  let a := decodeNat (firstFrame p)
  let b := decodeNat (afterFrame p)
  let u := decodeNat (firstFrame q)
  let v := decodeNat (afterFrame q)
  (decide (u = a) && decide (v = b)) || (decide (u = b) && decide (v = a))

/-- The context contains the edge list and a vertex of the left side. -/
private def adjacent (c b : List Bool) : Bool :=
  anyF sameEdge (delimit (afterFrame c) ++ b) (firstFrame c)

/-- The context contains the edge list and the right side. -/
private def fullRow (c a : List Bool) : Bool :=
  allF adjacent (delimit (firstFrame c) ++ a) (afterFrame c)

private theorem cross_iff {e u v : List Bool} {E : List (ℕ × ℕ)} {A B : List ℕ}
    (he : bitDecode e = some E) (hu : bitDecode u = some A) (hv : bitDecode v = some B) :
    allF fullRow (delimit e ++ v) u = true ↔
      ∀ a ∈ A, ∀ b ∈ B, (a, b) ∈ E ∨ (b, a) ∈ E := by
  let matchesPair (a b : ℕ) (p : ℕ × ℕ) := decide (p = (a, b) ∨ p = (b, a))
  have row (s : List Bool) (a : ℕ) (hs : bitDecode s = some a) :
      fullRow (delimit e ++ v) s = B.all fun b => E.any (matchesPair a b) := by
    rw [fullRow, firstFrame_delimit, afterFrame_delimit]
    apply allF_decode hv
    intro t b ht
    rw [adjacent, firstFrame_delimit, afterFrame_delimit]
    apply anyF_decode he
    intro q p hq
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hq
    simp only [sameEdge, firstFrame_delimit, afterFrame_delimit, Option.some.inj hs,
      Option.some.inj ht, Option.some.inj h₁, Option.some.inj h₂, matchesPair, Prod.ext_iff,
      Bool.decide_or, Bool.decide_and]
  rw [allF_decode hu row]
  simp [matchesPair, List.all_eq_true, List.any_eq_true, and_or_left, exists_or]

private theorem polyFullRow : IsPolyTime fun s => fullRow (firstFrame s) (afterFrame s) := by
  have hf := polyFirstFrame
  have ht := polyAfterFrame
  have hp : IsPolyTime fun s => sameEdge (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (ht.comp hf) (hf.comp hf)) (polyNatEq (ht.comp ht) (hf.comp ht)))
      (combine Bool.and (polyNatEq (ht.comp hf) (hf.comp ht)) (polyNatEq (ht.comp ht) (hf.comp hf)))
  have ha : IsPolyTime fun s => adjacent (firstFrame s) (afterFrame s) :=
    polyAnyF hp (polyPack (hf.comp ht) ht) (hf.comp hf)
  exact polyAllF ha (polyPack (hf.comp hf) ht) (hf.comp ht)

/-! ### Checking all the fields on raw bit strings -/

private def checkFields (n e k u v : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (delimit n ++ (delimit e ++ n)) e &&
    frameCountEq k u && frameCountEq k v && gcOK n (u ++ v) && allF fullRow (delimit e ++ v) u

private theorem checkFields_iff {n e k u v : List Bool} {N K : ℕ} {E : List (ℕ × ℕ)}
    {A B : List ℕ} (hn : bitDecode n = some N) (he : bitDecode e = some E)
    (hk : bitDecode k = some K) (hu : bitDecode u = some A) (hv : bitDecode v = some B) :
    checkFields n e k u v = true ↔ WellFormed (N, E, K) ∧ Sides (N, E, K) A B := by
  have hgc : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit n ++ (delimit e ++ n)) = some (N, E, N) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, Option.map_some]
  have hbounds : gcOK n (u ++ v) = true ↔ (∀ a ∈ A ++ B, a < N) ∧ (A ++ B).Nodup := by
    rw [decode_list_nat] at hu hv
    obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp hu
    obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.mp hv
    rw [blocks_decode_sound hp, blocks_decode_sound hq, ← List.flatten_append,
      ← List.map_append, gcOK_frames, ← List.map_append, Option.some.inj hn]
    simp only [List.forall_mem_map]
  simp only [checkFields, GraphColoring.Verification.gcCheck, hgc, he, Bool.and_eq_true,
    identity_coloring N E K, frameCountEq_decode hu, frameCountEq_decode hv, Option.some.inj hk,
    decide_eq_true_eq, hbounds, cross_iff he hu hv, Sides, and_assoc]

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := BalancedBicliqueInstance) q.1).isSome &&
    (bitDecode (α := List ℕ × List ℕ) q.2).isSome &&
    checkFields (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (afterFrame q.2)

private theorem verify_iff {x w : List Bool} {i : BalancedBicliqueInstance} {A B : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (A, B)) :
    verify (x, w) = true ↔ WellFormed i ∧ Sides i A B := by
  obtain ⟨n, E, k⟩ := i
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  obtain ⟨hu, hv⟩ := decode_pair_fields hw
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and]
  exact checkFields_iff hn he hk hu hv

private theorem polyVerify : IsPolyTime verify := by
  have hinst : PolyDecodable BalancedBicliqueInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hlist := polyDecodable_list polyDecodable_nat
  have hbits : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hbits
  have hw := polyAfterFrame.comp hbits
  have hn := hx.comp polyFirstFrame
  have he := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hk := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hu := hw.comp polyFirstFrame
  have hv := hw.comp polyAfterFrame
  have hg := (StreamScan.polyPair (polyPack hn (polyPack he hn)) he).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have hfields := combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and hg (polyFrameCountEq hk hu))
      (polyFrameCountEq hk hv)) (polyGcOK hn (StreamScan.polyAppend hu hv)))
    (polyAllF polyFullRow (polyPack he hv) hu)
  have h := combine Bool.and (combine Bool.and (hinst _ hx)
    (polyDecodable_prod hlist hlist _ hw)) hfields
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h ?_
  rintro ⟨x, w⟩
  have henc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [henc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify, checkFields]

/-- **BALANCED BICLIQUE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem balancedBiclique_mem_NP :
    balancedBicliqueDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BalancedBicliqueInstance) x with
  | none => simp [balancedBicliqueDec, hx, verify]
  | some i =>
    simp only [balancedBicliqueDec, hx, decide_eq_true_eq, feasible_iff_sides]
    constructor
    · rintro ⟨hw, A, B, h⟩
      exact ⟨bitEncode (A, B), certificate_size hx h,
        (verify_iff hx (bitDecode_bitEncode (A, B))).mpr ⟨hw, h⟩⟩
    · rintro ⟨w, -, h⟩
      have hd : (bitDecode (α := List ℕ × List ℕ) w).isSome = true := by
        simp only [verify, Bool.and_eq_true] at h
        exact h.1.2
      obtain ⟨⟨A, B⟩, hw⟩ := Option.isSome_iff_exists.mp hd
      obtain ⟨hi, hs⟩ := (verify_iff hx hw).mp h
      exact ⟨hi, A, B, hs⟩

end MetaMathlibExt.Complexity.NPComplete.BalancedBiclique
