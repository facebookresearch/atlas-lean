/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.WeakPartitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# WEAK PARTITION belongs to NP

A certificate for a list of sizes `s₀, …, s_{n-1}` is a raw bit string
`delimit t ++ delimit m₁ ++ m₂`: a target `t` in binary and two masks `m₁` and `m₂`, read as the
sets of positions `i` whose bit is true. The check `checkRaw x w` asks that every size is positive,
that `t ≠ 0`, that the two masks have the same length and no common true bit, and that the sizes
that each mask picks sum to `t`. The last test runs the SUBSET SUM verifier
`Cslib.Complexity.Karp.SSVerify.ssCheck` on the SUBSET SUM instance with target `t` and the
sizes, after a finite-state scan has made the binary payloads of the sizes canonical
(`normFrames_of_decode`).

* `verify_sound`: a passing certificate gives a well-formed instance and two disjoint sets of
  positions with equal sums, both nonempty because `t ≠ 0`.
* `verify_complete` and `length_certOf_le`: a yes-instance `x` has a passing certificate of at
  most `5 (|x| + 1)` bits.
* `polyVerify`: the verifier is polynomial-time, built from the frame loops of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`, finite-state scans and `ssCheck`.
* `weakPartition_mem_NP`: WEAK PARTITION belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.WeakPartition

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.Partition (PartitionInstance)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (blocks polyBlocks blocks_frame polyPair
  unframeBits unframeBits_encode)
open Cslib.Complexity.Karp.SSVerify (ssCheck pick decodeSS decodeSS_eq_some ssCheck_encode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Helpers adapted from other modules

Each helper in this section names the private declaration of a module on `main` that it copies or
adapts.
-/

-- Same definition as the private `normList` of
-- `CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership`.
/-- Make every frame of a sequence of frames canonical: a payload that ends in false gets a final
true bit. -/
private def normFrames : List Bool → List Bool :=
  blocks [] (fun b => [true, b]) fun o => if o = some false then [true, true, false] else [false]

-- Adapted from the private `normList_frames` of
-- `CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership`.
private theorem normFrames_frames (bs : List (List Bool)) :
    normFrames (bs.map delimit).flatten =
      (bs.map fun p => delimit (Cslib.Complexity.FramedCNF.normalizeNat p)).flatten := by
  induction bs with
  | nil => simp [normFrames]
  | cons p bs ih =>
    simp only [normFrames] at ih ⊢
    simp only [List.map_cons, List.flatten_cons, blocks_frame, ih, List.nil_append]
    unfold Cslib.Complexity.FramedCNF.normalizeNat
    have hd := Cslib.Complexity.PolynomialEncoding.FrameMap.delimit_append p []
    rw [List.append_nil] at hd
    split_ifs <;> simp [hd, Cslib.Complexity.PolynomialEncoding.FrameMap.delimit_append, delimit]

-- Adapted from the private `normList_eq` of
-- `CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership`.
/-- On an instance that decodes, the scan writes the canonical encoding of its sizes. -/
private theorem normFrames_of_decode {x : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) x = some as) : normFrames x = bitEncode as := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, normFrames_frames,
    Cslib.Complexity.PolynomialEncoding.encode_decoded_nat_blocks]

-- The statement of the private `encodeSS_eq` of
-- `CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership`.
private theorem encodeSS_eq (as : List ℕ) (t : ℕ) :
    Cslib.Complexity.Karp.encodeSS as t = delimit (encodeNat t) ++ bitEncode as := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
  rfl

-- Copy of the private lemma `size_decodeNat_le` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-! ### The verifier -/

/-- Two one-bit frames are not both true. -/
private def disjRaw (_ a b : List Bool) : Bool := !(a.headD false && b.headD false)

/-- The check on a raw instance `x` and a raw certificate `w = delimit t ++ delimit m₁ ++ m₂`. -/
private def checkRaw (x w : List Bool) : Bool :=
  ssCheck (delimit (firstFrame w) ++ normFrames x) (firstFrame (afterFrame w)) &&
    ssCheck (delimit (firstFrame w) ++ normFrames x) (afterFrame (afterFrame w)) &&
    !(firstFrame w).isEmpty && allF (fun _ a => !a.isEmpty) [] x &&
    all2 disjRaw [] (bitEncode (firstFrame (afterFrame w))) (bitEncode (afterFrame (afterFrame w)))

-- Adapted from the private `verify` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
/-- **The verifier.** The instance decodes, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := PartitionInstance) q.1).isSome && checkRaw q.1 q.2

/-! ### Encodings -/

/-- A SUBSET SUM check that passes on the target payload `T` and the canonical sizes reads `T` as
a canonical target that the sizes picked by `m` sum to. -/
private theorem ss_sound {T m : List Bool} {as : List ℕ}
    (h : ssCheck (delimit T ++ bitEncode as) m = true) :
    ∃ t, T = encodeNat t ∧ (pick as m).sum = t := by
  unfold ssCheck at h
  cases hd : decodeSS (delimit T ++ bitEncode as) with
  | none => rw [hd] at h; exact absurd h (by simp)
  | some p =>
    obtain ⟨as', t⟩ := p
    rw [hd] at h
    have he := (decodeSS_eq_some.mp hd).symm
    rw [encodeSS_eq] at he
    have hu := congrArg undelimit he
    rw [undelimit_delimit, undelimit_delimit] at hu
    obtain ⟨rfl, hb⟩ := Prod.mk.inj (Option.some.inj hu)
    have has : as = as' := by
      have := congrArg (bitDecode (α := List ℕ)) hb
      rwa [bitDecode_bitEncode, bitDecode_bitEncode, Option.some.injEq] at this
    subst has
    exact ⟨t, rfl, by simpa using h⟩

/-! ### Masks and sums -/

private theorem pick_sum (as : List ℕ) (m : List Bool) :
    (pick as m).sum = ∑ i : Fin as.length, if m.getD i false then as.get i else 0 := by
  induction as generalizing m with
  | nil => rfl
  | cons a as ih =>
    change (pick (a :: as) m).sum =
      ∑ i : Fin (as.length + 1), if m.getD i false then (a :: as).get i else 0
    rw [Fin.sum_univ_succ]
    cases m with
    | nil => simp [pick, ih]
    | cons b m => cases b <;> simp [pick, ih]

private theorem sum_filter_getD (as : List ℕ) (m : List Bool) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin as.length => m.getD i false = true), as.get i =
      (pick as m).sum := by
  rw [pick_sum, Finset.sum_filter]

private theorem all2_bitEncode (m₁ m₂ : List Bool) :
    all2 disjRaw [] (bitEncode m₁) (bitEncode m₂) = List.all₂ (fun b c => !(b && c)) m₁ m₂ := by
  rw [all2_decode (Q := fun b c => !(b && c)) (bitDecode_bitEncode m₁) (bitDecode_bitEncode m₂)
    fun x y a b ha hb => by rw [bool_eq_of_decode ha, bool_eq_of_decode hb]; rfl]
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true, List.all₂_eq_true,
    List.forall₂_iff_zip]
  simp

private theorem getD_of_all₂ {m₁ m₂ : List Bool}
    (h : List.all₂ (fun b c => !(b && c)) m₁ m₂ = true) (i : ℕ) :
    ¬(m₁.getD i false = true ∧ m₂.getD i false = true) := by
  rw [List.all₂_eq_true, List.forall₂_iff_get] at h
  obtain ⟨hl, h⟩ := h
  by_cases hi : i < m₁.length
  · have := h i hi (hl ▸ hi)
    simp only [List.get_eq_getElem] at this
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (hl ▸ hi), Option.getD_some]
    revert this
    cases m₁[i] <;> cases m₂[i] <;> simp
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : m₁.length ≤ i)]

private theorem all₂_ofFn {n : ℕ} (f g : Fin n → Bool) (h : ∀ i, ¬(f i = true ∧ g i = true)) :
    List.all₂ (fun b c => !(b && c)) (List.ofFn f) (List.ofFn g) = true := by
  rw [List.all₂_eq_true, List.forall₂_iff_get]
  refine ⟨by simp, fun i h₁ h₂ => ?_⟩
  have := h ⟨i, by simpa using h₁⟩
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  revert this
  cases f ⟨i, _⟩ <;> cases g ⟨i, _⟩ <;> simp

/-! ### Size bounds -/

private theorem sum_lt_of_frames (bs : List (List Bool)) :
    (bs.map decodeNat).sum + 1 ≤ 2 ^ ((bs.map delimit).flatten).length := by
  induction bs with
  | nil => simp
  | cons p bs ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append, length_delimit]
    have hp : decodeNat p + 1 ≤ 2 ^ (p.length + 1) := by
      have h₁ := Nat.lt_size_self (decodeNat p)
      have h₂ := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (size_decodeNat_le p)
      omega
    have h₃ : 2 ^ (p.length + 1) * 2 ^ ((bs.map delimit).flatten).length ≤
        2 ^ (2 * p.length + 1 + ((bs.map delimit).flatten).length) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    calc decodeNat p + (bs.map decodeNat).sum + 1
        ≤ (decodeNat p + 1) * ((bs.map decodeNat).sum + 1) := by
          generalize decodeNat p = a
          generalize (bs.map decodeNat).sum = S
          rw [show (a + 1) * (S + 1) = a * S + (a + S + 1) by ring]
          omega
      _ ≤ 2 ^ (p.length + 1) * 2 ^ ((bs.map delimit).flatten).length := Nat.mul_le_mul hp ih
      _ ≤ _ := h₃

private theorem sum_lt_of_decode {x : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) x = some as) : as.sum < 2 ^ x.length := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  have := sum_lt_of_frames bs
  rw [← Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb] at this
  omega

/-! ### Soundness -/

private theorem verify_sound {x w : List Bool} (h : verify (x, w) = true) :
    weakPartitionDec x = true := by
  classical
  cases hx : bitDecode (α := PartitionInstance) x with
  | none => simp [verify, hx] at h
  | some as =>
    have hc : checkRaw x w = true := by simpa [verify, hx] using h
    simp only [checkRaw, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨h₁, h₂⟩, hT⟩, hpos⟩, hdisj⟩ := hc
    rw [normFrames_of_decode hx] at h₁ h₂
    obtain ⟨t, hTt, hs₁⟩ := ss_sound h₁
    obtain ⟨t', hTt', hs₂⟩ := ss_sound h₂
    have htt : t' = t := by
      have := congrArg decodeNat (hTt'.symm.trans hTt)
      simpa using this
    subst htt
    have ht0 : t' ≠ 0 := by
      rintro rfl
      rw [hTt] at hT
      simp [MetaMathlibExt.TM2Recursive.encodeNat_zero] at hT
    have hpos' : as.all (fun a => decide (0 < a)) = true := by
      rw [← allF_decode hx (P := fun _ a => !a.isEmpty) fun b a hb => ?_]
      · exact hpos
      · have e : decodeNat b = a := Option.some.inj hb
        subst e
        cases b with
        | nil => rfl
        | cons c b => simp [Nat.pos_iff_ne_zero, decodeNat_eq_zero_iff]
    rw [all2_bitEncode] at hdisj
    have hd := getD_of_all₂ hdisj
    unfold weakPartitionDec
    rw [hx]
    simp only [decide_eq_true_eq]
    refine ⟨fun a ha => by simpa using List.all_eq_true.mp hpos' a ha,
      Finset.univ.filter (fun i : Fin as.length => (firstFrame (afterFrame w)).getD i false = true),
      Finset.univ.filter (fun i : Fin as.length => (afterFrame (afterFrame w)).getD i false = true),
      ?_, ?_, ?_, ?_⟩
    · exact Finset.disjoint_filter.2 fun i _ h₁ h₂ => hd i ⟨h₁, h₂⟩
    · refine Finset.nonempty_of_sum_ne_zero (f := as.get) ?_
      rw [sum_filter_getD, hs₁]
      exact ht0
    · refine Finset.nonempty_of_sum_ne_zero (f := as.get) ?_
      rw [sum_filter_getD, hs₂]
      exact ht0
    · rw [sum_filter_getD, sum_filter_getD, hs₁, hs₂]

/-! ### Completeness -/

/-- The certificate of two sets of positions: their common sum and their masks. -/
private def certOf (as : List ℕ) (A₁ A₂ : Finset (Fin as.length)) : List Bool :=
  delimit (encodeNat (∑ a ∈ A₁, as.get a)) ++
    (delimit (List.ofFn fun i => decide (i ∈ A₁)) ++ List.ofFn fun i => decide (i ∈ A₂))

private theorem pick_ofFn (as : List ℕ) (A : Finset (Fin as.length)) :
    (pick as (List.ofFn fun i => decide (i ∈ A))).sum = ∑ a ∈ A, as.get a := by
  rw [← sum_filter_getD]
  congr 1
  ext i
  simp

private theorem verify_complete {x : List Bool} {as : List ℕ}
    (hx : bitDecode (α := PartitionInstance) x = some as) (hw : WellFormed as)
    {A₁ A₂ : Finset (Fin as.length)} (hd : Disjoint A₁ A₂) (h₁ : A₁.Nonempty)
    (hs : ∑ a ∈ A₁, as.get a = ∑ a ∈ A₂, as.get a) :
    verify (x, certOf as A₁ A₂) = true := by
  have ht0 : ∑ a ∈ A₁, as.get a ≠ 0 := by
    obtain ⟨i, hi⟩ := h₁
    have h := Finset.single_le_sum (f := as.get) (fun j _ => Nat.zero_le _) hi
    have hp := hw _ (List.get_mem as i)
    omega
  have hss : ∀ A : Finset (Fin as.length), ∑ a ∈ A, as.get a = ∑ a ∈ A₁, as.get a →
      ssCheck (delimit (encodeNat (∑ a ∈ A₁, as.get a)) ++ normFrames x)
        (List.ofFn fun i => decide (i ∈ A)) = true := by
    intro A hA
    rw [normFrames_of_decode hx, ← encodeSS_eq, ssCheck_encode, pick_ofFn, hA]
  have hne : (encodeNat (∑ a ∈ A₁, as.get a)).isEmpty = false := by
    rw [MetaMathlibExt.TM2Recursive.encodeNat_eq_cons ht0]
    rfl
  have hpos : allF (fun _ a => !a.isEmpty) [] x = true := by
    rw [allF_decode hx (Q := fun a => decide (0 < a)) fun b a hb => ?_]
    · exact List.all_eq_true.mpr fun a ha => by simpa using hw a ha
    · have e : decodeNat b = a := Option.some.inj hb
      subst e
      cases b with
      | nil => rfl
      | cons c b => simp [Nat.pos_iff_ne_zero, decodeNat_eq_zero_iff]
  have hdisj : List.all₂ (fun b c => !(b && c)) (List.ofFn fun i => decide (i ∈ A₁))
      (List.ofFn fun i => decide (i ∈ A₂)) = true :=
    all₂_ofFn _ _ fun i h => Finset.disjoint_left.mp hd (by simpa using h.1) (by simpa using h.2)
  simp only [verify, hx, Option.isSome_some, checkRaw, certOf, firstFrame_delimit,
    afterFrame_delimit, hss A₁ rfl, hss A₂ hs.symm, hne, Bool.not_false, hpos, all2_bitEncode,
    hdisj, Bool.and_self]

private theorem length_certOf_le {x : List Bool} {as : List ℕ}
    (hx : bitDecode (α := PartitionInstance) x = some as) (A₁ A₂ : Finset (Fin as.length)) :
    (certOf as A₁ A₂).length ≤ 5 * (x.length + 1) := by
  have hle : ∑ a ∈ A₁, as.get a ≤ as.sum := by
    calc ∑ a ∈ A₁, as.get a ≤ ∑ a, as.get a :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
      _ = as.sum := by simp
  have hlt := sum_lt_of_decode hx
  have hsize : (∑ a ∈ A₁, as.get a).size ≤ x.length := Nat.size_le.2 (by omega)
  have hn : as.length ≤ x.length := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hx
  simp only [certOf, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat,
    List.length_ofFn]
  omega

/-! ### The verifier is polynomial-time -/

-- Adapted from the private `polyVerify` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hX := hF.comp hu
  have hW := hA.comp hu
  have hT := hW.comp hF
  have hM₁ := (hW.comp hA).comp hF
  have hM₂ := (hW.comp hA).comp hA
  have hN : IsPolyTime normFrames := polyBlocks _ _ _
  have hY := polyPack hT (hX.comp hN)
  have hss₁ := (polyPair hY hM₁).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  have hss₂ := (polyPair hY hM₂).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  have hnz := polyNotB (hT.comp polyIsEmpty)
  have hpos := polyAllF (P := fun _ a => !a.isEmpty) (polyNotB (hA.comp polyIsEmpty))
    (polyConst []) hX
  have hB : IsPolyTime (bitEncode (α := List Bool)) := polyEncode
  have hdisj := polyAll2 (P := disjRaw)
    (polyNotB (combine Bool.and (polyHead (hA.comp hF)) (polyHead (hA.comp hA))))
    (polyConst []) (hM₁.comp hB) (hM₂.comp hB)
  have hinst : PolyDecodable PartitionInstance := polyDecodable_list polyDecodable_nat
  have h := combine Bool.and (hinst _ hX) (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and hss₁ hss₂) hnz) hpos) hdisj)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify, checkRaw]

/-! ### WEAK PARTITION belongs to NP -/

/-- **WEAK PARTITION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem weakPartition_mem_NP :
    weakPartitionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 5 * (Polynomial.X + 1), verify, polyVerify, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one]
  constructor
  · intro hx
    cases hd : bitDecode (α := PartitionInstance) x with
    | none => simp [weakPartitionDec, hd] at hx
    | some as =>
      simp only [weakPartitionDec, hd, decide_eq_true_eq] at hx
      obtain ⟨hw, A₁, A₂, hdis, hn₁, -, hs⟩ := hx
      exact ⟨certOf as A₁ A₂, length_certOf_le hd A₁ A₂, verify_complete hd hw hdis hn₁ hs⟩
  · rintro ⟨w, -, hv⟩
    exact verify_sound hv

end MetaMathlibExt.Complexity.NPComplete.WeakPartition
