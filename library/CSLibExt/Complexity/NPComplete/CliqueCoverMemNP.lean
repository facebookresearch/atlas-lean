/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueCover
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Fintype.EquivFin

/-!
# CLIQUE COVER belongs to NP

`CSLibExt.Complexity.NPComplete.CliqueCover` defines the decision problem `cliqueCoverDec` and
reduces SAT to it; this module proves that it belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueCover

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

-- `(m, R, r)` records `m` non-representatives, their assignments `R` and `r` representatives.
private abbrev Certificate := ℕ × List (ℕ × ℕ) × ℕ

/-! ### Checking a sparse certificate -/

private theorem identity_ok (n : ℕ) (E : List (ℕ × ℕ)) :
    GraphColoring.Verification.ok n n E E = true ↔ WellFormed (n, E, n) := by
  refine ⟨fun h => (GraphColoring.Verification.sound h).1, ?_⟩
  rintro ⟨hd, he⟩
  have hr : GraphColoring.Verification.recs E E = E.map fun e => (e.1, e.2, e.1, e.2) := by
    simpa using GraphColoring.Verification.recs_map E id
  simp only [GraphColoring.Verification.ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    bne_iff_ne, List.all_eq_true, List.forall_mem_map, GraphColoring.Verification.allPairs_iff,
    List.pairwise_map]
  refine ⟨⟨⟨trivial, eq_or_ne n 0⟩, ?_⟩, ?_⟩
  · intro e h
    obtain ⟨hu, hv, hne, -⟩ := he e h
    exact (GraphColoring.Verification.single_iff ..).2 ⟨hu, hv, hu, hv, hne, hne⟩
  · refine hd.imp_of_mem fun {e f} he' hf hne => ?_
    rw [GraphColoring.Verification.pairOk_iff]
    refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => ?_, id, id, id, id⟩
    exact (he e he').2.2.2 ((show f = (e.2, e.1) from Prod.ext h.2.symm h.1.symm) ▸ hf)

private def listedEdge (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  E.any fun e => (decide (e.1 = u) && decide (e.2 = v)) ||
    (decide (e.1 = v) && decide (e.2 = u))

private theorem listedEdge_iff {E : List (ℕ × ℕ)} {u v : ℕ} :
    listedEdge E u v = true ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
  simp only [listedEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨e, he, h | h⟩
    · exact Or.inl ((show e = (u, v) from Prod.ext h.1 h.2) ▸ he)
    · exact Or.inr ((show e = (v, u) from Prod.ext h.1 h.2) ▸ he)
  · rintro (h | h)
    · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩

private def compatible (E : List (ℕ × ℕ)) (e f : ℕ × ℕ) : Bool :=
  !decide (e.2 = f.1) && (!decide (e.1 = f.1) || decide (e.2 = f.2)) &&
    (!decide (e.2 = f.2) || decide (e.1 = f.1) || listedEdge E e.1 f.1)

private def check (n : ℕ) (E : List (ℕ × ℕ)) (k m : ℕ) (R : List (ℕ × ℕ)) (r : ℕ) : Bool :=
  GraphColoring.Verification.ok n n E E && GraphColoring.Verification.ok n n R R &&
    decide (R.length = m) && decide (m + r = n) && !decide (k < r) &&
    R.all fun e => listedEdge E e.1 e.2 && R.all (compatible E e)

private theorem check_iff {n k m r : ℕ} {E R : List (ℕ × ℕ)} : check n E k m R r = true ↔
    WellFormed (n, E, k) ∧ WellFormed (n, R, n) ∧ R.length = m ∧ m + r = n ∧ r ≤ k ∧
    ∀ e ∈ R, listedEdge E e.1 e.2 = true ∧ ∀ f ∈ R, e.2 ≠ f.1 ∧
      (e.1 = f.1 → e.2 = f.2) ∧ (e.2 = f.2 → e.1 ≠ f.1 → listedEdge E e.1 f.1 = true) := by
  simp only [check, compatible, Bool.and_eq_true, identity_ok, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, List.all_eq_true, Bool.or_eq_true,
    and_assoc, or_assoc, imp_iff_not_or, ne_eq, not_not]
  rfl

private theorem sound {n k m r : ℕ} {E R : List (ℕ × ℕ)} (h : check n E k m R r = true) :
    WellFormed (n, E, k) ∧ CliqueCoverFeasible (n, E, k) := by
  classical
  obtain ⟨hw, ⟨hd, hb⟩, hlen, hsum, hr, hp⟩ := check_iff.mp h
  let D := (R.map Prod.fst).toFinset
  let S := Finset.range n \ D
  have hD : D ⊆ Finset.range n := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact Finset.mem_range.mpr (hb e he).1
  have hcard : S.card ≤ k := by
    have hnd : (R.map Prod.fst).Nodup := hd.map_on fun e he f hf heq =>
      Prod.ext heq (((hp e he).2 f hf).2.1 heq)
    have hsize : S.card + R.length = n := by
      simpa [S, D, List.toFinset_card_of_nodup hnd] using Finset.card_sdiff_add_card_eq_card hD
    omega
  obtain ⟨label⟩ : Nonempty (↥S ↪ Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  have hrep (v : Fin n) : ∃ a : ↥S, v.val = a.val ∨ (v.val, a.val) ∈ R := by
    by_cases hv : v.val ∈ D
    · obtain ⟨e, he, hv⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      have hnot : e.2 ∉ D := by
        intro h'
        obtain ⟨f, hf, hfe⟩ := List.mem_map.mp (List.mem_toFinset.mp h')
        exact ((hp e he).2 f hf).1 hfe.symm
      refine ⟨⟨e.2, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hb e he).2.1, hnot⟩⟩, Or.inr ?_⟩
      rw [← hv]
      exact he
    · exact ⟨⟨v.val, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr v.isLt, hv⟩⟩, Or.inl rfl⟩
  choose a ha using hrep
  refine ⟨hw, fun v => label (a v), ?_⟩
  intro u v hne heq
  have hu := ha u
  rw [label.injective heq] at hu
  have huv : u.val ≠ v.val := fun h => hne (Fin.ext h)
  change u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E)
  refine ⟨hne, ?_⟩
  rcases hu with hu | hu <;> rcases ha v with hv | hv
  · exact (huv (hu.trans hv.symm)).elim
  · rw [hu]
    exact (listedEdge_iff.mp (hp _ hv).1).symm
  · rw [hv]
    exact listedEdge_iff.mp (hp _ hu).1
  · exact listedEdge_iff.mp (((hp _ hu).2 _ hv).2.2 rfl huv)

private theorem complete {n k : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E, k))
    (hf : CliqueCoverFeasible (n, E, k)) : ∃ m R r, check n E k m R r = true := by
  classical
  obtain ⟨c, hc⟩ := hf
  -- The unused label `k` outside the vertex set ensures that the inverse stays in range.
  let color (u : ℕ) := if h : u < n then (c ⟨u, h⟩).val else k
  let rep (u : ℕ) := Function.invFun color (color u)
  have hcolor (u : ℕ) : color (rep u) = color u := Function.invFun_eq ⟨u, rfl⟩
  have hlt {u : ℕ} (hu : u < n) : color u < k := by
    simpa only [color, dite_eq_left hu] using (c ⟨u, hu⟩).isLt
  have hrange {u : ℕ} (hu : u < n) : rep u < n := by
    by_contra h
    have h' := hcolor u
    rw [show color (rep u) = k from dite_eq_right h] at h'
    exact (hlt hu).ne h'.symm
  have hfix (u : ℕ) : rep (rep u) = rep u := congrArg (Function.invFun color) (hcolor u)
  have hedge {u v : ℕ} (hu : u < n) (hv : v < n) (hne : u ≠ v) (he : color u = color v) :
      listedEdge E u v = true := by
    simp only [color, dite_eq_left hu, dite_eq_left hv] at he
    exact listedEdge_iff.mpr (hc ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Fin.val h)) (Fin.ext he)).2
  let D := (Finset.range n).filter fun u => rep u ≠ u
  let S := Finset.range n \ D
  have hs {u : ℕ} (hu : u ∈ S) : u < n ∧ rep u = u := by
    obtain ⟨hn, hd⟩ := Finset.mem_sdiff.mp hu
    exact ⟨Finset.mem_range.mp hn, by_contra fun h => hd (Finset.mem_filter.mpr ⟨hn, h⟩)⟩
  have hcard : S.card ≤ k := by
    rw [← Finset.card_range k]
    apply Finset.card_le_card_of_injOn color
    · exact fun _ hu => Finset.mem_range.mpr (hlt (hs hu).1)
    · intro u hu v hv he
      exact (hs hu).2.symm.trans ((congrArg (Function.invFun color) he).trans (hs hv).2)
  let R := D.toList.map fun u => (u, rep u)
  have hm {e : ℕ × ℕ} (he : e ∈ R) : e.1 < n ∧ e.2 = rep e.1 ∧ e.1 ≠ e.2 := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
    obtain ⟨hn, hne⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hu)
    exact ⟨Finset.mem_range.mp hn, rfl, hne.symm⟩
  have hdisj {e f : ℕ × ℕ} (he : e ∈ R) (hf : f ∈ R) : e.2 ≠ f.1 := by
    intro h
    apply (hm hf).2.2
    rw [(hm hf).2.1, ← h, (hm he).2.1, hfix]
  refine ⟨D.card, R, S.card, check_iff.mpr ⟨hw, ⟨?_, ?_⟩, by simp [R], ?_, hcard, ?_⟩⟩
  · exact D.nodup_toList.map (fun _ _ h => congrArg Prod.fst h)
  · intro e he
    obtain ⟨hu, heq, hne⟩ := hm he
    exact ⟨hu, heq.symm ▸ hrange hu, hne, fun h => hdisj he h rfl⟩
  · rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _), Finset.card_range]
  · intro e he
    obtain ⟨hu, heq, hne⟩ := hm he
    refine ⟨hedge hu (heq.symm ▸ hrange hu) hne (heq.symm ▸ (hcolor _).symm), ?_⟩
    intro f hf
    obtain ⟨hv, hfq, -⟩ := hm hf
    refine ⟨hdisj he hf, fun h => by rw [heq, hfq, h], fun h hne' => hedge hu hv hne' ?_⟩
    rw [heq, hfq] at h
    exact (hcolor _).symm.trans ((congrArg color h).trans (hcolor _))

/-! ### Certificate length, including noncanonical encodings of the instance -/

private theorem short {x : List Bool} {n k m r : ℕ} {E R : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, k)) (h : check n E k m R r = true) :
    (bitEncode (m, R, r)).length ≤ 40 * (x.length + 1) ^ 2 := by
  obtain ⟨-, ⟨hd, hb⟩, -, hsum, -, hp⟩ := check_iff.mp h
  have hlen : R.length ≤ 2 * x.length := by
    have hsub : R ⊆ E ++ E.map Prod.swap := by
      intro e he
      rcases listedEdge_iff.mp (hp e he).1 with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, h, rfl⟩)
    have hle := (List.subperm_of_subset hd hsub).length_le
    have := Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
    simp only [List.length_append, List.length_map] at hle
    omega
  have hn : n.size ≤ x.length + 1 := by
    have h₁ := MaximumWeightConnectedSubgraph.size_decodeNat_le (firstFrame x)
    rw [Option.some.inj (decode_pair_fields hx).1] at h₁
    have := length_frames x
    omega
  have hs {a : ℕ} (ha : a ≤ n) : a.size ≤ x.length + 1 :=
    Nat.size_le.mpr (lt_of_le_of_lt ha (Nat.size_le.mp hn))
  have hR : (bitEncode R).length ≤ 2 * x.length * (6 * (x.length + 1) + 3) := by
    rw [GraphColoring.Verification.encoded_pairs_length]
    refine le_trans (List.sum_le_length_nsmul _ (6 * (x.length + 1) + 3) ?_) ?_
    · intro a ha
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      have := hs (hb e he).1.le
      have := hs (hb e he).2.1.le
      omega
    · simp only [List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hlen
  change (delimit (bitEncode m) ++ (delimit (bitEncode R) ++ bitEncode r)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have hm := hs (a := m) (by omega)
  have hr := hs (a := r) (by omega)
  nlinarith

/-! ### Checking framed bit strings -/

-- The context of the edge search encodes the two endpoints `u` and `v` being sought.
private def matchesEdgeRaw (p e : List Bool) : Bool :=
  let u := decodeNat (firstFrame p)
  let v := decodeNat (afterFrame p)
  let a := decodeNat (firstFrame e)
  let b := decodeNat (afterFrame e)
  (decide (a = u) && decide (b = v)) || (decide (a = v) && decide (b = u))

-- The context of the inner loop carries the graph and the outer record.
private def compatibleRaw (c f : List Bool) : Bool :=
  let e := afterFrame c
  !decide (decodeNat (afterFrame e) = decodeNat (firstFrame f)) &&
    (!decide (decodeNat (firstFrame e) = decodeNat (firstFrame f)) ||
      decide (decodeNat (afterFrame e) = decodeNat (afterFrame f))) &&
    (!decide (decodeNat (afterFrame e) = decodeNat (afterFrame f)) ||
      decide (decodeNat (firstFrame e) = decodeNat (firstFrame f)) ||
      anyF matchesEdgeRaw (delimit (firstFrame e) ++ firstFrame f) (firstFrame c))

private def rowRaw (c e : List Bool) : Bool :=
  anyF matchesEdgeRaw e (firstFrame c) &&
    allF compatibleRaw (delimit (firstFrame c) ++ e) (afterFrame c)

private def identityRaw (N E : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) E

private def checkRaw (N E K M R S : List Bool) : Bool :=
  identityRaw N E && identityRaw N R && frameCountEq M R &&
    decide (decodeNat M + decodeNat S = decodeNat N) && !decide (decodeNat K < decodeNat S) &&
    allF rowRaw (delimit E ++ R) R

private def verifyCover (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := CliqueCoverInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    checkRaw (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (firstFrame (afterFrame q.2)) (afterFrame (afterFrame q.2))

private theorem search_eq {E p : List Bool} {es : List (ℕ × ℕ)} (h : bitDecode E = some es) :
    anyF matchesEdgeRaw p E =
      listedEdge es (decodeNat (firstFrame p)) (decodeNat (afterFrame p)) := by
  refine anyF_decode h fun e a he => ?_
  obtain ⟨hu, hv⟩ := decode_pair_fields he
  simp only [matchesEdgeRaw, Option.some.inj hu, Option.some.inj hv]

private theorem row_eq {E R e : List Bool} {es rs : List (ℕ × ℕ)} {a : ℕ × ℕ}
    (hE : bitDecode E = some es) (hR : bitDecode R = some rs) (he : bitDecode e = some a) :
    rowRaw (delimit E ++ R) e = (listedEdge es a.1 a.2 && rs.all (compatible es a)) := by
  obtain ⟨hu, hv⟩ := decode_pair_fields he
  simp only [rowRaw, firstFrame_delimit, afterFrame_delimit, search_eq hE, Option.some.inj hu,
    Option.some.inj hv]
  congr 1
  refine allF_decode hR fun f b hf => ?_
  obtain ⟨hs, ht⟩ := decode_pair_fields hf
  simp only [compatibleRaw, compatible, firstFrame_delimit, afterFrame_delimit, search_eq hE,
    Option.some.inj hu, Option.some.inj hv, Option.some.inj hs, Option.some.inj ht]

private theorem identityRaw_eq {N E : List Bool} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es) :
    identityRaw N E = GraphColoring.Verification.ok (decodeNat N) (decodeNat N) es es := by
  simp only [identityRaw, GraphColoring.Verification.gcCheck,
    Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some, GraphColoring.Verification.Top.decode_nat, hE, Option.map_some]

private theorem verifyCover_eq {x w : List Bool} {n k m r : ℕ} {E R : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, k)) (hw : bitDecode w = some (m, R, r)) :
    verifyCover (x, w) = check n E k m R r := by
  obtain ⟨hN, ht⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields ht
  obtain ⟨hM, hu⟩ := decode_pair_fields hw
  obtain ⟨hR, hS⟩ := decode_pair_fields hu
  simp only [verifyCover, hx, hw, Option.isSome_some, Bool.true_and, checkRaw, check,
    identityRaw_eq hE, identityRaw_eq hR, frameCountEq_decode hR, Option.some.inj hN,
    Option.some.inj hK, Option.some.inj hM, Option.some.inj hS]
  rw [allF_decode hR fun _ _ he => row_eq hE hR he]

/-! ### Polynomial running time -/

private theorem polyRowRaw : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have edge : IsPolyTime fun s => matchesEdgeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (A.comp F) (F.comp F)) (polyNatEq (A.comp A) (F.comp A)))
      (combine Bool.and (polyNatEq (A.comp F) (F.comp A)) (polyNatEq (A.comp A) (F.comp F)))
  have u := (F.comp A).comp F
  have v := (F.comp A).comp A
  have sameKey := polyNatEq u (A.comp F)
  have sameRep := polyNatEq v (A.comp A)
  have pair : IsPolyTime fun s => compatibleRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (combine Bool.and (polyNotB (polyNatEq v (A.comp F)))
        (combine Bool.or (polyNotB sameKey) sameRep))
      (combine Bool.or (combine Bool.or (polyNotB sameRep) sameKey)
        (polyAnyF edge (polyPack u (A.comp F)) (F.comp F)))
  exact combine Bool.and (polyAnyF edge A (F.comp F)) (polyAllF pair (polyPack (F.comp F) A)
    (F.comp A))

private theorem polyIdentity {N E : List Bool → List Bool} (hN : IsPolyTime N) (hE : IsPolyTime E) :
    IsPolyTime fun s => identityRaw (N s) (E s) :=
  (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair (polyPack hN (polyPack hE hN)) hE).comp
    GraphColoring.Verification.isPolyTime_gcCheck

private theorem polyCheck {N E K M R S : List Bool → List Bool} (hN : IsPolyTime N)
    (hE : IsPolyTime E) (hK : IsPolyTime K) (hM : IsPolyTime M) (hR : IsPolyTime R)
    (hS : IsPolyTime S) : IsPolyTime fun s => checkRaw (N s) (E s) (K s) (M s) (R s) (S s) := by
  have hLists := combine Bool.and (polyIdentity hN hE) (polyIdentity hN hR)
  have hCounts := combine Bool.and (combine Bool.and hLists (polyFrameCountEq hM hR))
    (MaximumWeightConnectedSubgraph.polyNatAdd hM hS hN)
  exact combine Bool.and (combine Bool.and hCounts (polyNotB (polyNatLt hK hS)))
    (polyAllF polyRowRaw (polyPack hE hR) hR)

private theorem polyVerifyCover : IsPolyTime verifyCover := by
  have unpack : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unpack
  have w := polyAfterFrame.comp unpack
  have hd : PolyDecodable CliqueCoverInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat)) polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hd _ x) (hd _ w))
    (polyCheck (x.comp polyFirstFrame) ((x.comp polyAfterFrame).comp polyFirstFrame)
      ((x.comp polyAfterFrame).comp polyAfterFrame) (w.comp polyFirstFrame)
      ((w.comp polyAfterFrame).comp polyFirstFrame) ((w.comp polyAfterFrame).comp polyAfterFrame))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨a, b⟩ => ?_
  have he : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verifyCover]

/-- **CLIQUE COVER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem cliqueCover_mem_NP :
    cliqueCoverDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, verifyCover, polyVerifyCover, fun x => ?_⟩
  cases hx : bitDecode (α := CliqueCoverInstance) x with
  | none => simp [cliqueCoverDec, hx, verifyCover]
  | some i =>
    obtain ⟨n, E, k⟩ := i
    simp only [cliqueCoverDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨m, R, r, h⟩ := complete hw hf
      refine ⟨bitEncode (m, R, r), by simpa using short hx h, ?_⟩
      rw [verifyCover_eq hx (bitDecode_bitEncode _)]
      exact h
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verifyCover, hw] at h
      | some c =>
        obtain ⟨m, R, r⟩ := c
        rw [verifyCover_eq hx hw] at h
        exact sound h

end MetaMathlibExt.Complexity.NPComplete.CliqueCover
