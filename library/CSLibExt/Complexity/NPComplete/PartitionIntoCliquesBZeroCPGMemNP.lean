/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesBZeroCPGDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP
import CSLibExt.Complexity.NPComplete.IndependentSetBZeroCPGMemNP
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.Preimage
import Mathlib.Data.Finset.Sort

/-!
# PARTITION INTO CLIQUES on B₀-CPG graphs belongs to NP

The proof combines a sparse table of clique labels with `independentSetBZeroCPG_mem_NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesBZeroCPG

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open PartitionIntoCliques (PartitionIntoCliquesInstance PartitionIntoCliquesFeasible)
open IndependentSetBZeroCPG (independentSetBZeroCPGDec independentSetBZeroCPG_mem_NP)
open MaximumLeafSpanningTree (ascending ascending_iff decode_shift keyLtRaw inListRaw pairEqRaw
  pairEqRaw_eq)
open MaximumWeightConnectedSubgraph (polyNatAdd size_decodeNat_le)
open GraphColoring.Verification.Top (decode_delimit_append)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

-- Each omitted vertex gets a separate block; q labels remain for the listed vertices.
private def Fits (i : PartitionIntoCliquesInstance) (u q : ℕ) (T : List (ℕ × ℕ)) : Prop :=
  u + T.length = i.1 ∧ u + q = i.2.2 ∧ (T.map Prod.fst).Pairwise (· < ·) ∧
    (∀ a ∈ T, a.1 < i.1) ∧ ∀ a ∈ T, a.2 < q ∧ ∀ b ∈ T, a.2 = b.2 →
      a.1 = b.1 ∨ (a.1, b.1) ∈ i.2.1 ∨ (b.1, a.1) ∈ i.2.1

variable {i : PartitionIntoCliquesInstance} {u q : ℕ} {T : List (ℕ × ℕ)}

private theorem Fits.feasible (h : Fits i u q T) : PartitionIntoCliquesFeasible i := by
  obtain ⟨hn, hk, hlt, hb, hr⟩ := h
  let keys := (T.map Prod.fst).toFinset
  let outside := Finset.range i.1 \ keys
  have hs : keys ⊆ Finset.range i.1 := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact Finset.mem_range.mpr (hb a ha)
  have hcard : Fintype.card (Fin q ⊕ ↥outside) = i.2.2 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset hs,
      Finset.card_range, List.toFinset_card_of_nodup hlt.nodup, List.length_map]
    omega
  have label (v : Fin i.1) (hv : v.val ∈ keys) : ∃ j : Fin q, (v.val, j.val) ∈ T := by
    obtain ⟨⟨a, b⟩, hab, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact ⟨⟨b, (hr _ hab).1⟩, (show a = v.val from he) ▸ hab⟩
  choose l hl using label
  let block (v : Fin i.1) : Fin q ⊕ ↥outside :=
    if hv : v.val ∈ keys then .inl (l v hv)
    else .inr ⟨v.val, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr v.isLt, hv⟩⟩
  let e := Fintype.equivFin (Fin q ⊕ ↥outside)
  refine ⟨_, hcard.le, e ∘ block, fun j a ha b hb' hne => ⟨hne, ?_⟩⟩
  have he : block a = block b := e.injective ((show e (block a) = j from ha).trans hb'.symm)
  unfold block at he
  split at he <;> split at he
  · rename_i h₁ h₂
    exact ((hr _ (hl a h₁)).2 _ (hl b h₂) (congrArg Fin.val (Sum.inl.inj he))).resolve_left
      (fun h => hne (Fin.ext h))
  · cases he
  · cases he
  · exact (hne (Fin.ext (congrArg Subtype.val (Sum.inr.inj he)))).elim

private theorem small_table (hf : PartitionIntoCliquesFeasible i) :
    ∃ u q T, Fits i u q T ∧ T.length ≤ 2 * i.2.1.length := by
  obtain ⟨m, hm, c, hc⟩ := hf
  let ends := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  let S := Finset.univ.filter fun v : Fin i.1 => v.val ∈ ends
  have hsize : S.card ≤ 2 * i.2.1.length := by
    have hsub : S.image Fin.val ⊆ ends.toFinset := by
      intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
    rw [← Finset.card_image_of_injective S Fin.val_injective]
    exact (Finset.card_le_card hsub).trans (by simpa [ends, two_mul] using ends.toFinset_card_le)
  -- An isolated vertex uses a label no other vertex can use.
  have unique {v w : Fin i.1} (hv : v ∈ Sᶜ) (he : c v = c w) : v = w := by
    by_contra hn
    apply Finset.mem_compl.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases (hc (c w) he rfl hn).2 with h | h
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, h, rfl⟩)
  let labels := S.image c
  have disj : Disjoint (Sᶜ.image c) labels := by
    refine Finset.disjoint_left.mpr fun j hj hj' => ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hj'
    exact Finset.mem_compl.mp hv ((unique hv he.symm).symm ▸ hw)
  have budget : Sᶜ.card + labels.card ≤ i.2.2 := by
    have h := (Sᶜ.image c ∪ labels).card_le_univ
    rw [Finset.card_union_of_disjoint disj, Finset.card_image_of_injOn
      (show Set.InjOn c ↑(Sᶜ) from fun _ hv _ _ => unique hv), Fintype.card_fin] at h
    exact h.trans hm
  let label (v : Fin i.1) : ℕ :=
    if h : c v ∈ labels then (labels.equivFin ⟨c v, h⟩).val else 0
  let row (v : Fin i.1) := (v.val, label v)
  refine ⟨Sᶜ.card, i.2.2 - Sᶜ.card, S.sort.map row, ?_, by simpa using hsize⟩
  refine ⟨by simp [Finset.card_compl_add_card], Nat.add_sub_of_le (by omega), ?_, ?_, ?_⟩
  · exact List.pairwise_map.mpr (List.pairwise_map.mpr S.sortedLT_sort.pairwise)
  · intro a ha
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    exact v.isLt
  · intro a ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    have hv' : c v ∈ labels := Finset.mem_image_of_mem c ((Finset.mem_sort _).mp hv)
    change label v < _ ∧ _
    refine ⟨?_, fun b hb he => ?_⟩
    · rw [show label v = _ from dite_eq_left hv']
      exact lt_of_lt_of_le (Fin.isLt _) (by omega)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
      have hw' : c w ∈ labels := Finset.mem_image_of_mem c ((Finset.mem_sort _).mp hw)
      change label v = label w at he
      simp only [label, dite_eq_left hv', dite_eq_left hw', Fin.val_inj, Equiv.apply_eq_iff_eq,
        Subtype.mk.injEq] at he
      by_cases h : v = w
      · exact .inl (congrArg Fin.val h)
      · exact .inr (hc (c w) he rfl h).2

/-! ### Checking a sparse table on the original bit strings -/

-- In the shifted copy of the table, the final key is the exclusive vertex bound.
private def ordered (N R : Bits) : Bool :=
  frameCountEq [] R || all2 keyLtRaw [] R (afterFrame R ++ delimit (delimit N ++ []))

private theorem ordered_iff {R : Bits} (hR : bitDecode R = some T) (N : Bits) :
    ordered N R = true ↔ (T.map Prod.fst).Pairwise (· < ·) ∧ ∀ a ∈ T, a.1 < decodeNat N := by
  have hs : bitDecode (delimit N ++ []) = some (decodeNat N, 0) := by
    rw [decode_delimit_append]
    rfl
  have h : all2 keyLtRaw [] R (afterFrame R ++ delimit (delimit N ++ [])) =
      ascending Prod.fst T (decodeNat N, 0) := by
    apply all2_decode (Q := fun a b => decide (a.1 < b.1)) hR (decode_shift hR hs)
    intro x y a b ha hb
    simp only [keyLtRaw, Option.some.inj (decode_pair_fields ha).1,
      Option.some.inj (decode_pair_fields hb).1]
  rw [ordered, h, Bool.or_eq_true, ascending_iff, frameCountEq_decode hR, decide_eq_true_eq]
  change T.length = 0 ∨ _ ↔ _
  by_cases ht : T = [] <;> simp [ht]

private theorem inList_iff {E : Bits} {es : List (ℕ × ℕ)} (he : bitDecode E = some es)
    (x y : Bits) : inListRaw E (delimit x ++ y) = true ↔ (decodeNat x, decodeNat y) ∈ es := by
  have hd : bitDecode (delimit x ++ y) = some (decodeNat x, decodeNat y) := by
    rw [decode_delimit_append]
    rfl
  rw [inListRaw, anyF_decode he (fun _ _ h => pairEqRaw_eq hd h)]
  simp

private def compareLabels (c b : Bits) : Bool :=
  let a := afterFrame c
  let E := firstFrame c
  !decide (decodeNat (afterFrame a) = decodeNat (afterFrame b)) ||
    (decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) ||
      inListRaw E (delimit (firstFrame a) ++ firstFrame b) ||
      inListRaw E (delimit (firstFrame b) ++ firstFrame a))

private def checkRow (c a : Bits) : Bool :=
  decide (decodeNat (afterFrame a) < decodeNat (firstFrame c)) &&
    allF compareLabels (delimit (firstFrame (afterFrame c)) ++ a) (afterFrame (afterFrame c))

private theorem rows_iff {E R : Bits} {es : List (ℕ × ℕ)} (he : bitDecode E = some es)
    (hR : bitDecode R = some T) (Q : Bits) :
    allF checkRow (delimit Q ++ (delimit E ++ R)) R = true ↔
      ∀ a ∈ T, a.2 < decodeNat Q ∧ ∀ b ∈ T, a.2 = b.2 →
        a.1 = b.1 ∨ (a.1, b.1) ∈ es ∨ (b.1, a.1) ∈ es := by
  let rel (a b : ℕ × ℕ) := a.2 = b.2 → a.1 = b.1 ∨ (a.1, b.1) ∈ es ∨ (b.1, a.1) ∈ es
  have hrow (x : Bits) (a : ℕ × ℕ) (ha : bitDecode x = some a) :
      checkRow (delimit Q ++ (delimit E ++ R)) x =
        (decide (a.2 < decodeNat Q) && T.all fun b => decide (rel a b)) := by
    obtain ⟨hu, hv⟩ := decode_pair_fields ha
    simp only [checkRow, firstFrame_delimit, afterFrame_delimit, Option.some.inj hv]
    congr 1
    refine allF_decode hR fun y b hb => ?_
    obtain ⟨hr, hs⟩ := decode_pair_fields hb
    rw [Bool.eq_iff_iff]
    simp only [compareLabels, afterFrame_delimit, firstFrame_delimit, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, inList_iff he,
      Option.some.inj hu, Option.some.inj hv, Option.some.inj hr, Option.some.inj hs, rel,
      imp_iff_not_or, or_assoc]
  rw [allF_decode hR hrow]
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, rel]

private def checkTable (N E K U Q D R : Bits) : Bool :=
  (bitDecode (α := List (ℕ × ℕ)) R).isSome && frameCountEq D R &&
    decide (decodeNat U + decodeNat D = decodeNat N) &&
    decide (decodeNat U + decodeNat Q = decodeNat K) && ordered N R &&
    allF checkRow (delimit Q ++ (delimit E ++ R)) R

private theorem checkTable_iff {N E K R : Bits} (hn : bitDecode N = some i.1)
    (he : bitDecode E = some i.2.1) (hk : bitDecode K = some i.2.2)
    (hR : bitDecode R = some T) (U Q D : Bits) :
    checkTable N E K U Q D R = true ↔
      T.length = decodeNat D ∧ Fits i (decodeNat U) (decodeNat Q) T := by
  simp only [checkTable, hR, Option.isSome_some, frameCountEq_decode hR, Bool.and_eq_true,
    true_and, decide_eq_true_eq, ordered_iff hR, rows_iff he hR, Option.some.inj hn,
    Option.some.inj hk, Fits, and_assoc]
  exact and_congr_right fun h => by rw [h]

private theorem polyCheckTable {N E K U Q D R : Bits → Bits} (hn : IsPolyTime N)
    (he : IsPolyTime E) (hk : IsPolyTime K) (hu : IsPolyTime U) (hq : IsPolyTime Q)
    (hd : IsPolyTime D) (hr : IsPolyTime R) :
    IsPolyTime fun s => checkTable (N s) (E s) (K s) (U s) (Q s) (D s) (R s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have zero := polyConst []
  have step : IsPolyTime fun s => keyLtRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyNatLt ((g.comp f).comp f) ((g.comp g).comp f)
  have ho : IsPolyTime fun s => ordered (N s) (R s) :=
    combine Bool.or (polyFrameCountEq zero hr) (polyAll2 step zero hr
      (polyAppend (hr.comp g) ((polyPack hn zero).comp polyDelimit)))
  have pair : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (f.comp f) (g.comp f)) (polyNatEq (f.comp g) (g.comp g))
  have a := (f.comp g).comp f
  have b := g.comp f
  have cmp : IsPolyTime fun s => compareLabels (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq ((f.comp g).comp g) (g.comp g)))
      (combine Bool.or (combine Bool.or (polyNatEq a b) (polyAnyF pair (polyPack a b) (f.comp f)))
        (polyAnyF pair (polyPack b a) (f.comp f)))
  have row : IsPolyTime fun s => checkRow (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (g.comp g) (f.comp f))
      (polyAllF cmp (polyPack a g) ((f.comp g).comp g))
  have pairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (pairs _ hr) (polyFrameCountEq hd hr)) (polyNatAdd hu hd hn))
    (polyNatAdd hu hq hk)) ho) (polyAllF row (polyPack hq (polyPack he hr)) hr)

/-! ### Combining the graph and partition certificates -/

-- With a positive vertex count, an independent set of size one always exists.
private def graphQuery (x : Bits) : Bits :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ bitEncode (1 : ℕ))

private theorem graphQuery_iff {x : Bits} (hx : bitDecode x = some i)
    (hk : 0 < i.2.2 ∧ i.2.2 ≤ i.1) : independentSetBZeroCPGDec (graphQuery x) = true ↔
      WellFormed i := by
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  have hd : bitDecode (graphQuery x) = some (i.1, i.2.1, (1 : ℕ)) := by
    simp only [graphQuery, decode_delimit_append, hn, (decode_pair_fields hrest).1,
      bitDecode_bitEncode, Option.map_some, Option.bind_some]
  simp only [independentSetBZeroCPGDec, hd, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h, hg, -⟩, -⟩
    exact ⟨⟨h, hk⟩, hg⟩
  · rintro ⟨⟨h, -⟩, hg⟩
    have hn' := hk.1.trans_le hk.2
    exact ⟨⟨h, hg, Nat.zero_lt_one, hn'⟩, {⟨0, hn'⟩}, by simp, by simp⟩

-- The partition witness y has fields (omitted count, label budget, row count, rows).
private def partitionTest (x y : Bits) : Bool :=
  let N := firstFrame x
  let K := afterFrame (afterFrame x)
  let z := afterFrame (afterFrame y)
  decide (0 < decodeNat K) && !decide (decodeNat N < decodeNat K) &&
    checkTable N (firstFrame (afterFrame x)) K (firstFrame y) (firstFrame (afterFrame y))
      (firstFrame z) (afterFrame z)

private theorem partitionTest_iff {x y : Bits} (hx : bitDecode x = some i)
    (ht : bitDecode (afterFrame (afterFrame (afterFrame y))) = some T) :
    partitionTest x y = true ↔ (0 < i.2.2 ∧ i.2.2 ≤ i.1) ∧
      T.length = decodeNat (firstFrame (afterFrame (afterFrame y))) ∧
      Fits i (decodeNat (firstFrame y)) (decodeNat (firstFrame (afterFrame y))) T := by
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hrest
  simp only [partitionTest, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, Option.some.inj hn, Option.some.inj hk,
    checkTable_iff (i := i) hn he hk ht]

-- Enforce the graph verifier's own length bound, not just the combined bound.
private def verify (p : Polynomial ℕ) (V : Bits × Bits → Bool) (z : Bits × Bits) : Bool :=
  (bitDecode (α := PartitionIntoCliquesInstance) z.1).isSome &&
    decide ((firstFrame z.2).length ≤ p.eval z.1.length) && V (z.1, firstFrame z.2) &&
    partitionTest z.1 (afterFrame z.2)

private theorem polyVerify (p : Polynomial ℕ) {V : Bits × Bits → Bool} (hv : IsPolyTime V) :
    IsPolyTime (verify p V) := by
  have un : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp un
  have w := polyAfterFrame.comp un
  have g := w.comp polyFirstFrame
  have y := w.comp polyAfterFrame
  have z := (y.comp polyAfterFrame).comp polyAfterFrame
  have n := x.comp polyFirstFrame
  have e := (x.comp polyAfterFrame).comp polyFirstFrame
  have k := (x.comp polyAfterFrame).comp polyAfterFrame
  have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat)
  have hlen := (polyPair (x.comp (polySize p)) g).comp polyLengthLe
  have ht := polyCheckTable n e k (y.comp polyFirstFrame)
    ((y.comp polyAfterFrame).comp polyFirstFrame) (z.comp polyFirstFrame) (z.comp polyAfterFrame)
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hi _ x) hlen)
    ((polyPair x g).comp hv)) (combine Bool.and (combine Bool.and (polyNatLt (polyConst []) k)
      (polyNotB (polyNatLt n k))) ht)
  refine polyFromRaw h fun ⟨a, b⟩ => ?_
  have hab : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [verify, partitionTest, Function.comp_apply, hab, firstFrame_delimit,
    afterFrame_delimit, unframeBits_encode, List.length_replicate]
  rfl

private theorem partitionTest_sound {x y : Bits} (hx : bitDecode x = some i)
    (h : partitionTest x y = true) :
    (0 < i.2.2 ∧ i.2.2 ≤ i.1) ∧ PartitionIntoCliquesFeasible i := by
  cases ht : bitDecode (α := List (ℕ × ℕ)) (afterFrame (afterFrame (afterFrame y))) with
  | none => simp [partitionTest, checkTable, ht] at h
  | some T =>
    obtain ⟨hk, -, hf⟩ := (partitionTest_iff hx ht).mp h
    exact ⟨hk, hf.feasible⟩

private theorem partitionTest_complete {x : Bits} (hx : bitDecode x = some i)
    (hk : 0 < i.2.2 ∧ i.2.2 ≤ i.1) (hf : PartitionIntoCliquesFeasible i) :
    ∃ y : Bits, y.length ≤ 24 * (x.length + 1) ^ 2 ∧ partitionTest x y = true := by
  obtain ⟨u, q, T, ht, hshort⟩ := small_table hf
  let y := delimit (bitEncode u) ++ (delimit (bitEncode q) ++
    (delimit (bitEncode T.length) ++ bitEncode T))
  refine ⟨y, ?_, ?_⟩
  · have hn := size_decodeNat_le (firstFrame x)
    rw [Option.some.inj (decode_pair_fields hx).1] at hn
    have hframe := length_frames x
    have bound (a : ℕ) (ha : a ≤ i.1) : a.size ≤ x.length + 1 :=
      (Nat.size_le_size ha).trans (by omega)
    have hcount := ht.1
    have hslots := ht.2.1
    have hu := bound u (by omega)
    have hq : q ≤ i.1 := by omega
    have hlabels := bound q hq
    have hlen := bound T.length (by omega)
    have hbits := ConjunctiveBooleanQuery.length_encode_pairs_le T (x.length + 1) (x.length + 1)
      fun a ha => ⟨bound _ (ht.2.2.2.1 a ha).le, bound _ ((ht.2.2.2.2 a ha).1.le.trans hq)⟩
    have hr : T.length ≤ 2 * x.length :=
      hshort.trans (Nat.mul_le_mul_left 2 (decoded_middle_list_length_le hx))
    simp only [y, List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    nlinarith [Nat.mul_le_mul_right (4 * (x.length + 1) + 2 * (x.length + 1) + 3) hr]
  · have hT : bitDecode (afterFrame (afterFrame (afterFrame y))) = some T := by
      simp only [y, afterFrame_delimit, bitDecode_bitEncode]
    rw [partitionTest_iff hx hT]
    simp only [y, firstFrame_delimit, afterFrame_delimit, BinaryNatEncoding.bitEncode_nat,
      decode_encodeNat, hk, ht, and_self]

/-- **PARTITION INTO CLIQUES on `B₀-CPG` graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem partitionIntoCliquesBZeroCPG_mem_NP :
    partitionIntoCliquesBZeroCPGDec ∈ Cslib.Complexity.NP := by
  have hQuery : IsPolyTime graphQuery := polyPack polyFirstFrame
    (polyPack (polyAfterFrame.comp polyFirstFrame) (polyConst (bitEncode (1 : ℕ))))
  obtain ⟨p, V, hv, spec⟩ := comp_mem_NP independentSetBZeroCPG_mem_NP hQuery
  refine ⟨Polynomial.C 2 * p + 1 + Polynomial.C 24 * (Polynomial.X + 1) ^ 2,
    verify p V, polyVerify p hv, fun x => ?_⟩
  cases hx : bitDecode (α := PartitionIntoCliquesInstance) x with
  | none => simp [partitionIntoCliquesBZeroCPGDec, hx, verify]
  | some i =>
    simp only [partitionIntoCliquesBZeroCPGDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨v, hl, hV⟩ := (spec x).mp ((graphQuery_iff hx hw.1.2).mpr hw)
      obtain ⟨y, hy, ht⟩ := partitionTest_complete hx hw.1.2 hf
      refine ⟨delimit v ++ y, ?_, ?_⟩
      · simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, List.length_append,
          length_delimit] using
          Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hl) 1) hy
      · simp [verify, hx, hl, hV, ht]
    · rintro ⟨w, -, h⟩
      simp only [verify, hx, Option.isSome_some, Bool.and_eq_true, true_and, decide_eq_true_eq] at h
      obtain ⟨hk, hf⟩ := partitionTest_sound hx h.2
      exact ⟨(graphQuery_iff hx hk).mp ((spec x).mpr ⟨_, h.1⟩), hf⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesBZeroCPG
