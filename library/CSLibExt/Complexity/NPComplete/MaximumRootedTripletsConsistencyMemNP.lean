/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumRootedTripletsConsistencyDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# MAXIMUM ROOTED TRIPLETS CONSISTENCY belongs to NP

The species count is binary, so even listing all the leaves can take exponential space.
Instead, certify exactly `K` distinct input triplets and a laminar list of clusters displaying
those triplets. In a yes-instance it suffices to keep one cluster per selected triplet and
restrict all of them to the species occurring in the paired positions. Conversely, completing
the nonempty clusters by the root and singletons gives a hierarchy on the full leaf set.

The verifier compares decoded numbers even in its duplicate check: different bit strings can
decode to the same triplet. The check drops a frame only if its triplet is absent from the
remaining frames, so a repeated triplet stalls the scan.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumRootedTripletsConsistency

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Bioinformatics.Phylogenetics.Splits (isHierarchy_completion)
open MinimumEquivalentDigraph (list_frames length_encode_list_le size_decodeNat_le)

private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Certificate := List Triple × List (List ℕ)

private def Good (i : MaximumRootedTripletsConsistencyInstance) (c : Certificate) : Prop :=
  WellFormed i ∧ c.1.Nodup ∧ c.1.length = i.2.2 ∧ c.1 ⊆ i.2.1 ∧
  (∀ C ∈ c.2, ∀ a ∈ C, a < i.1) ∧
  (∀ C ∈ c.2, ∀ D ∈ c.2, C.toFinset ⊆ D.toFinset ∨ D.toFinset ⊆ C.toFinset ∨
    Disjoint C.toFinset D.toFinset) ∧
  ∀ t ∈ c.1, ∃ C ∈ c.2, t.1 ∈ C ∧ t.2.1 ∈ C ∧ t.2.2 ∉ C

private theorem sound {i : MaximumRootedTripletsConsistencyInstance} {c : Certificate}
    (h : Good i c) : WellFormed i ∧ MaximumRootedTripletsConsistencyFeasible i := by
  obtain ⟨hw, hd, hk, hsub, hb, hl, ht⟩ := h
  let F := (c.2.toFinset.image List.toFinset).filter Finset.Nonempty
  have mem (A : Finset ℕ) : A ∈ F ↔ (∃ C ∈ c.2, C.toFinset = A) ∧ A.Nonempty := by
    simp [F]
  have hF : ∀ A ∈ F, A.Nonempty ∧ A ⊆ Finset.range i.1 := by
    intro A hA
    obtain ⟨⟨C, hC, rfl⟩, hne⟩ := (mem A).mp hA
    exact ⟨hne, fun a ha => Finset.mem_range.mpr (hb C hC a (List.mem_toFinset.mp ha))⟩
  have hlam : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
    intro A hA B hB
    obtain ⟨C, hC, rfl⟩ := ((mem A).mp hA).1
    obtain ⟨D, hD, rfl⟩ := ((mem B).mp hB).1
    exact hl C hC D hD
  let R := i.2.1.filter fun t => decide (t ∈ c.1)
  have hR : c.1 ⊆ R := fun t h => List.mem_filter.mpr ⟨hsub h, decide_eq_true h⟩
  refine ⟨hw, _, isHierarchy_completion ⟨0, Finset.mem_range.mpr hw.1⟩ hF hlam,
    R, List.filter_sublist, hk ▸ (hd.subperm hR).length_le, ?_⟩
  intro t h
  obtain ⟨C, hC, ha, hb', hc⟩ := ht t (of_decide_eq_true (List.mem_filter.mp h).2)
  have hCF := (mem C.toFinset).mpr ⟨⟨C, hC, rfl⟩, t.1, List.mem_toFinset.mpr ha⟩
  exact ⟨C.toFinset, Finset.mem_insert_of_mem (Finset.mem_union_left _ hCF),
    List.mem_toFinset.mpr ha, List.mem_toFinset.mpr hb', fun h => hc (List.mem_toFinset.mp h)⟩

private theorem complete {i : MaximumRootedTripletsConsistencyInstance} (hw : WellFormed i)
    (hf : MaximumRootedTripletsConsistencyFeasible i) :
    ∃ c, Good i c ∧ c.2.length = c.1.length ∧ ∀ C ∈ c.2, C.length ≤ 2 * c.1.length := by
  obtain ⟨H, hH, R, hR, hk, ht⟩ := hf
  let L := R.take i.2.2
  have hL : L.Sublist i.2.1 := (List.take_sublist _ _).trans hR
  choose! f hmem ha hb hc using ht
  let S := L.map Prod.fst ++ L.map (fun t => t.2.1)
  let g (t : Triple) := S.filter fun a => decide (a ∈ f t)
  have hg (t : Triple) (a : ℕ) : a ∈ g t ↔ a ∈ S ∧ a ∈ f t := by simp [g]
  have Ht (t : Triple) (h : t ∈ L) : t ∈ R := List.mem_of_mem_take h
  refine ⟨(L, L.map g), ⟨hw, hw.2.2.sublist hL, ?_, hL.subset, ?_, ?_, ?_⟩,
    List.length_map _, ?_⟩
  · exact List.length_take.trans (min_eq_left hk)
  · intro C hC a h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hC
    exact Finset.mem_range.mp ((hH.2.1 _ (hmem t (Ht t ht))).2 ((hg t a).mp h).2)
  · intro C hC D hD
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hC
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hD
    simp only [Finset.subset_iff, Finset.disjoint_left, List.mem_toFinset, hg]
    rcases hH.2.2.2 _ (hmem t (Ht t ht)) _ (hmem u (Ht u hu)) with h | h | h
    · exact Or.inl fun _ hx => ⟨hx.1, h hx.2⟩
    · exact Or.inr (Or.inl fun _ hx => ⟨hx.1, h hx.2⟩)
    · exact Or.inr (Or.inr fun _ hx hy => Finset.disjoint_left.mp h hx.2 hy.2)
  · intro t h
    refine ⟨g t, List.mem_map_of_mem h, (hg _ _).mpr ⟨?_, ha t (Ht t h)⟩,
      (hg _ _).mpr ⟨?_, hb t (Ht t h)⟩, fun hx => hc t (Ht t h) ((hg _ _).mp hx).2⟩
    · exact List.mem_append_left _ (List.mem_map_of_mem h)
    · exact List.mem_append_right _ (List.mem_map_of_mem h)
  · intro C hC
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hC
    exact (List.length_filter_le _ S).trans (by simp [S, two_mul])

/-! ### Length of the sparse certificate -/

private theorem short {x : List Bool} {i : MaximumRootedTripletsConsistencyInstance}
    (hx : bitDecode x = some i) {c : Certificate} (h : Good i c)
    (hlen : c.2.length = c.1.length) (hs : ∀ C ∈ c.2, C.length ≤ 2 * c.1.length) :
    (bitEncode c).length ≤ 64 * (x.length + 1) ^ 3 := by
  have hL := (h.2.1.subperm h.2.2.2.1).length_le.trans (decoded_middle_list_length_le hx)
  have hn : i.1.size ≤ x.length + 1 := by
    have he : decodeNat (firstFrame x) = i.1 := Option.some.inj (decode_pair_fields hx).1
    rw [← he]
    have := length_frames x
    have := size_decodeNat_le (firstFrame x)
    omega
  have hT : (bitEncode c.1).length ≤ x.length * (2 * (5 * (x.length + 1) + 2) + 1) := by
    refine (length_encode_list_le c.1 (5 * (x.length + 1) + 2) ?_).trans
      (Nat.mul_le_mul_right _ hL)
    intro t ht
    obtain ⟨hab, hb, hc, -⟩ := h.1.2.1 t (h.2.2.2.1 ht)
    have ha' := Nat.size_le_size (hab.trans hb).le
    have hb' := Nat.size_le_size hb.le
    have hc' := Nat.size_le_size hc.le
    change (delimit (encodeNat t.1) ++ bitEncode t.2).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have hC : (bitEncode c.2).length ≤
      x.length * (2 * (2 * x.length * (2 * (x.length + 1) + 1)) + 1) := by
    refine (length_encode_list_le c.2 (2 * x.length * (2 * (x.length + 1) + 1)) ?_).trans
      (Nat.mul_le_mul_right _ (hlen.le.trans hL))
    intro C hC
    exact (list_nat_encode_length_le C (x.length + 1) fun a ha =>
      (Nat.size_le_size (h.2.2.2.2.1 C hC a ha).le).trans hn).trans
      (Nat.mul_le_mul_right _ ((hs C hC).trans (Nat.mul_le_mul_left 2 hL)))
  change (delimit (bitEncode c.1) ++ bitEncode c.2).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith

/-! ### Duplicate detection on raw lists of triplets -/

private def triple (p : List Bool) : Triple :=
  (decodeNat (firstFrame p), decodeNat (firstFrame (afterFrame p)),
    decodeNat (afterFrame (afterFrame p)))

private theorem triple_eq {p : List Bool} {t : Triple} (hp : bitDecode p = some t) :
    triple p = t := by
  obtain ⟨ha, hr⟩ := decode_pair_fields hp
  obtain ⟨hb, hc⟩ := decode_pair_fields hr
  simp only [triple, Option.some.inj ha, Option.some.inj hb, Option.some.inj hc]

private def member (p xs : List Bool) :=
  anyF (fun a b => decide (triple a = triple b)) p xs

private theorem member_iff {p xs : List Bool} {t : Triple} {L : List Triple}
    (hp : bitDecode p = some t) (hx : bitDecode xs = some L) : member p xs = true ↔ t ∈ L := by
  rw [member, anyF_decode (Q := fun u => decide (t = u)) hx (fun b u h => by
    rw [triple_eq hp, triple_eq h])]
  simp

private def peel (xs : List Bool) :=
  if member (firstFrame xs) (afterFrame xs) then xs else afterFrame xs

private def distinct (xs : List Bool) := (peel^[(bitEncode xs).length + 1] xs).isEmpty

private theorem peel_iff {L : List Triple} {xs : List Bool} (hx : bitDecode xs = some L)
    (k : ℕ) (hk : L.length ≤ k) : (peel^[k] xs).isEmpty = true ↔ L.Nodup := by
  induction L generalizing xs k with
  | nil =>
    obtain ⟨ps, rfl, h⟩ := list_frames hx
    cases h
    change (peel^[k] []).isEmpty = true ↔ _
    rw [Function.iterate_fixed (show peel [] = [] by rfl)]
    simp
  | cons t L ih =>
    obtain ⟨ps, rfl, h⟩ := list_frames hx
    cases h with
    | @cons p _ ps _ hp hps =>
      let r := (ps.map delimit).flatten
      have hr : bitDecode r = some L := by
        change (undelimitBlocks (ps.map delimit).flatten).bind (List.mapM bitDecode) = _
        rw [undelimitBlocks_flatten_delimit, Option.bind_some]
        exact List.mapM_eq_some_iff_forall₂.mpr hps
      change (peel^[k] (delimit p ++ r)).isEmpty = true ↔ _
      rw [List.nodup_cons]
      by_cases ht : t ∈ L
      · have he : peel (delimit p ++ r) = delimit p ++ r := by
          simp [peel, (member_iff hp hr).mpr ht]
        rw [Function.iterate_fixed he, List.isEmpty_iff]
        have hne : delimit p ++ r ≠ [] := by
          intro hnil
          have := congrArg List.length hnil
          simp [length_delimit] at this
        simp [ht, hne]
      · cases k with
        | zero => simp at hk
        | succ k =>
          have he : peel (delimit p ++ r) = r := by simp [peel, member_iff hp hr, ht]
          rw [Function.iterate_succ_apply, he, ih hr k (by simpa using hk)]
          simp [ht]

private theorem distinct_iff {L : List Triple} {xs : List Bool} (hx : bitDecode xs = some L) :
    distinct xs = true ↔ L.Nodup := by
  apply peel_iff hx
  rw [length_bitEncode_bits]
  have := decoded_list_length_le hx
  omega

/-! ### Verifying the certificate on the original bit strings -/

private def valid (n t : List Bool) :=
  decide ((triple t).1 < (triple t).2.1) && decide ((triple t).2.1 < decodeNat n) &&
    decide ((triple t).2.2 < decodeNat n) && !decide ((triple t).2.2 = (triple t).1) &&
    !decide ((triple t).2.2 = (triple t).2.1)

private def has (a C : List Bool) := anyF (fun x y => decide (decodeNat x = decodeNat y)) a C

private def nested (C D : List Bool) := allF (fun s a => has a s) D C

private def compatible (C D : List Bool) :=
  nested C D || nested D C || allF (fun s a => !has a s) D C

private def displays (t C : List Bool) :=
  has (firstFrame t) C && has (firstFrame (afterFrame t)) C && !has (afterFrame (afterFrame t)) C

private def checkFields (n ts k rs cs : List Bool) :=
  !n.isEmpty && allF valid n ts && distinct ts && distinct rs && frameCountEq k rs &&
    allF (fun T t => member t T) ts rs &&
    allF (fun N C => allF (fun b a => decide (decodeNat a < decodeNat b)) N C) n cs &&
    allF (fun F C => allF compatible C F) cs cs && allF (fun F t => anyF displays t F) cs rs

private def verify (q : List Bool × List Bool) :=
  (bitDecode (α := MaximumRootedTripletsConsistencyInstance) q.1).isSome &&
  (bitDecode (α := Certificate) q.2).isSome &&
  checkFields (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
    (firstFrame q.2) (afterFrame q.2)

private theorem forallFrames {α : Type} [BitstringEncoding α] {P : List Bool → List Bool → Bool}
    {c x : List Bool} {L : List α} (hx : bitDecode x = some L) (Q : α → Prop)
    (h : ∀ p a, bitDecode p = some a → (P c p = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ L, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) hx (fun p a hp => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, h p a hp])]
  simp

private theorem has_iff {x : List Bool} {C : List ℕ} (hx : bitDecode x = some C) (a : List Bool) :
    has a x = true ↔ decodeNat a ∈ C := by
  rw [has, anyF_decode (Q := fun b => decide (decodeNat a = b)) hx (fun p b hp => by
    rw [Option.some.inj hp])]
  simp

private theorem nested_iff {x y : List Bool} {C D : List ℕ} (hx : bitDecode x = some C)
    (hy : bitDecode y = some D) : nested x y = true ↔ C.toFinset ⊆ D.toFinset := by
  rw [nested, forallFrames hx (fun a => a ∈ D) (fun p a hp => by
    rw [has_iff hy, Option.some.inj hp])]
  simp [Finset.subset_iff]

private theorem compatible_iff {x y : List Bool} {C D : List ℕ} (hx : bitDecode x = some C)
    (hy : bitDecode y = some D) : compatible x y = true ↔
      C.toFinset ⊆ D.toFinset ∨ D.toFinset ⊆ C.toFinset ∨ Disjoint C.toFinset D.toFinset := by
  rw [compatible, Bool.or_eq_true, Bool.or_eq_true, nested_iff hx hy, nested_iff hy hx,
    forallFrames hx (fun a => a ∉ D) (fun p a hp => by
      rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, has_iff hy, Option.some.inj hp])]
  simp [or_assoc, Finset.disjoint_left]

private theorem displays_iff {x p : List Bool} {Cs : List (List ℕ)} {t : Triple}
    (hx : bitDecode x = some Cs) (hp : bitDecode p = some t) :
    anyF displays p x = true ↔ ∃ C ∈ Cs, t.1 ∈ C ∧ t.2.1 ∈ C ∧ t.2.2 ∉ C := by
  rw [anyF_decode (Q := fun C => decide (t.1 ∈ C ∧ t.2.1 ∈ C ∧ t.2.2 ∉ C)) hx]
  · simp
  · intro b C hC
    rw [Bool.eq_iff_iff, decide_eq_true_eq, displays, Bool.and_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, has_iff hC, has_iff hC, has_iff hC,
      ← triple_eq hp, and_assoc]
    rfl

private theorem verify_iff {x w : List Bool} {i : MaximumRootedTripletsConsistencyInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = true ↔ Good i c := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨ht, hk⟩ := decode_pair_fields hr
  obtain ⟨hs, hc⟩ := decode_pair_fields hw
  have hpos : (!(firstFrame x).isEmpty) = true ↔ 0 < i.1 := by
    rw [← Option.some.inj hn, Nat.pos_iff_ne_zero, ne_eq, decodeNat_eq_zero_iff]
    simp
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkFields, Bool.and_eq_true,
    hpos, distinct_iff ht, distinct_iff hs, frameCountEq_decode hs, Option.some.inj hk,
    decide_eq_true_eq, Good, WellFormed, and_assoc]
  rw [forallFrames ht (fun t => t.1 < t.2.1 ∧ t.2.1 < i.1 ∧ t.2.2 < i.1 ∧
      t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1) (fun p t hp => by
        simp [valid, triple_eq hp, Option.some.inj hn, and_assoc]),
    forallFrames hs (fun t => t ∈ i.2.1) (fun p t hp => by exact member_iff hp ht),
    forallFrames hc (fun C => ∀ a ∈ C, a < i.1) (fun b C hb => by
      refine forallFrames hb (fun a => a < i.1) ?_
      intro p a hp
      simp only [Option.some.inj hp, Option.some.inj hn, decide_eq_true_eq]),
    forallFrames hc (fun C => ∀ D ∈ c.2, C.toFinset ⊆ D.toFinset ∨ D.toFinset ⊆ C.toFinset ∨
      Disjoint C.toFinset D.toFinset) (fun b C hb => by
        refine forallFrames hc _ ?_
        exact fun d D hd => compatible_iff hb hd),
    forallFrames hs (fun t => ∃ C ∈ c.2, t.1 ∈ C ∧ t.2.1 ∈ C ∧ t.2.2 ∉ C)
      (fun p t hp => by exact displays_iff hc hp)]
  simp [List.subset_def]

/-! ### Polynomial running time -/

private theorem polyMember {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => member (f s) (g s) := by
  refine polyAnyF (P := fun a b => decide (triple a = triple b)) ?_ hf hg
  simp only [triple, Prod.ext_iff, Bool.decide_and]
  have F := polyFirstFrame
  have A := polyAfterFrame
  exact combine Bool.and (polyNatEq (F.comp F) (A.comp F))
    (combine Bool.and (polyNatEq ((F.comp A).comp F) ((A.comp A).comp F))
      (polyNatEq ((F.comp A).comp A) ((A.comp A).comp A)))

private theorem polyDistinct : IsPolyTime distinct := by
  have hid : IsPolyTime (fun x : List Bool => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hp : IsPolyTime peel := polyIte (polyMember polyFirstFrame polyAfterFrame) hid polyAfterFrame
  have h := hp.iterate 0 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits, Nat.add_zero]
    apply Nat.mul_le_mul_left
    unfold peel
    split
    · exact le_rfl
    · exact length_afterFrame_le s
  exact h.comp polyIsEmpty

private theorem polyHas {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => has (f s) (g s) :=
  polyAnyF (P := fun a b => decide (decodeNat a = decodeNat b))
    (polyNatEq polyFirstFrame polyAfterFrame) hf hg

private theorem polyFields {n ts k rs cs : List Bool → List Bool} (hn : IsPolyTime n)
    (ht : IsPolyTime ts) (hk : IsPolyTime k) (hr : IsPolyTime rs) (hc : IsPolyTime cs) :
    IsPolyTime fun s => checkFields (n s) (ts s) (k s) (rs s) (cs s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have a := A.comp F
  have b := (A.comp A).comp F
  have z := (A.comp A).comp A
  have hv : IsPolyTime fun s => valid (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt a b) (polyNatLt b F)) (polyNatLt z F)) (polyNotB (polyNatEq z a)))
      (polyNotB (polyNatEq z b))
  have hsub := polyAllF (P := fun T t => member t T) (polyMember A F) ht hr
  have hbound := polyAllF (P := fun N C => allF (fun d e => decide (decodeNat e < decodeNat d)) N C)
    (polyAllF (P := fun d e => decide (decodeNat e < decodeNat d)) (polyNatLt A F) F A) hn hc
  have hcompat : IsPolyTime fun s => compatible (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or
      (polyAllF (P := fun C x => has x C) (polyHas A F) A F)
      (polyAllF (P := fun C x => has x C) (polyHas A F) F A))
      (polyAllF (P := fun C x => !has x C) (polyNotB (polyHas A F)) A F)
  have hlam := polyAllF (P := fun L C => allF compatible C L) (polyAllF hcompat A F) hc hc
  have hd : IsPolyTime fun s => displays (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyHas (F.comp F) A) (polyHas ((F.comp A).comp F) A))
      (polyNotB (polyHas ((F.comp A).comp A) A))
  have hdisp := polyAllF (P := fun L t => anyF displays t L) (polyAnyF hd A F) hc hr
  have hw := combine Bool.and (combine Bool.and (polyNotB (hn.comp polyIsEmpty))
    (polyAllF hv hn ht)) (ht.comp polyDistinct)
  have hsel := combine Bool.and (combine Bool.and (combine Bool.and hw (hr.comp polyDistinct))
    (polyFrameCountEq hk hr)) hsub
  exact combine Bool.and (combine Bool.and (combine Bool.and hsel hbound) hlam) hdisp

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have ht : PolyDecodable (List Triple) := polyDecodable_list
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hi : PolyDecodable MaximumRootedTripletsConsistencyInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod ht polyDecodable_nat)
  have hc : PolyDecodable Certificate :=
    polyDecodable_prod ht (polyDecodable_list (polyDecodable_list polyDecodable_nat))
  have hraw := polyFields (hx.comp polyFirstFrame) ((hx.comp polyAfterFrame).comp polyFirstFrame)
    ((hx.comp polyAfterFrame).comp polyAfterFrame) (hw.comp polyFirstFrame) (hw.comp polyAfterFrame)
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) hraw
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h ?_
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **MAXIMUM ROOTED TRIPLETS CONSISTENCY belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem maximumRootedTripletsConsistency_mem_NP :
    maximumRootedTripletsConsistencyDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MaximumRootedTripletsConsistencyInstance) x with
  | none => simp [maximumRootedTripletsConsistencyDec, hx, verify]
  | some i =>
    simp only [maximumRootedTripletsConsistencyDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hg, hl, hs⟩ := complete hw hf
      exact ⟨bitEncode c, by simpa using short hx hg hl hs,
        (verify_iff hx (bitDecode_bitEncode c)).mpr hg⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c => exact sound ((verify_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.MaximumRootedTripletsConsistency
