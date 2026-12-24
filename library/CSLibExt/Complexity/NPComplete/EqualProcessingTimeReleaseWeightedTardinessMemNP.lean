/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EqualProcessingTimeReleaseWeightedTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Equal processing times, release dates and weighted tardiness: NP membership

A certificate lists indices, start times and prefix costs, in input order. The indices must
include zero and be closed under successor below the job count. This lets the verifier check
all jobs and all pairs by scanning frames, without looping up to a binary input value.
Two inequalities check each cost increment without computing truncated subtraction.
Positive weights bound every start time by its due date plus the cost bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EqualProcessingTimeReleaseWeightedTardiness

open BitstringEncoding ComplexityTheory Computability ClosureCertificatesRaw
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Inst := EqualProcessingTimeReleaseWeightedTardinessInstance

private def jobs (x : Bits) := firstFrame (afterFrame x)
-- Only the index list needs to decode. Even missing or malformed tables give total functions
-- via `frameAt`'s empty default; the verifier checks the values of those functions directly.
private def entry (l : Bits) (j : ℕ) := decodeNat (frameAt (encodeNat j) l)
private def start (w : Bits) := entry (firstFrame (afterFrame w))
private def cost (w : Bits) := entry (afterFrame (afterFrame w))

private def every (r : Bits) (P : ℕ → Bool) : Bool :=
  (bitDecode (α := List ℕ) r).any fun l => l.all P

private def separated (x w : Bits) (j k : ℕ) : Bool :=
  let p := decodeNat (firstFrame x)
  !frameLt (encodeNat k) (jobs x) || decide (j = k) ||
    decide (start w j + p ≤ start w k) || decide (start w k + p ≤ start w j)

private def checkJob (x w : Bits) (j : ℕ) : Bool :=
  let row := frameAt (encodeNat j) (jobs x)
  let a := decodeNat (afterFrame (afterFrame row))
  let d := decodeNat (firstFrame (afterFrame row))
  let c := start w j + decodeNat (firstFrame x)
  !frameLt (encodeNat j) (jobs x) ||
    (natMemRaw (firstFrame w) (encodeNat (j + 1)) && decide (0 < a) &&
      decide (decodeNat (firstFrame row) ≤ start w j) &&
      decide (cost w j ≤ cost w (j + 1)) &&
      decide (cost w j + a * c ≤ cost w (j + 1) + a * d) &&
      decide (cost w (j + 1) ≤ decodeNat (afterFrame (afterFrame x))) &&
      every (firstFrame w) (separated x w j))

private def verify (x w : Bits) : Bool :=
  (bitDecode (α := Inst) x).isSome && decide (0 < decodeNat (firstFrame x)) &&
    natMemRaw (firstFrame w) (encodeNat 0) && every (firstFrame w) (checkJob x w)

/-! ## Polynomial time on all inputs -/

private def Binary (f : Bits → ℕ) := IsPolyTime fun s => encodeNat (f s)

private theorem Binary.read {f : Bits → Bits} (h : IsPolyTime f) :
    Binary fun s => decodeNat (f s) := by
  simpa only [Binary, Function.comp_def, normalizeNat_eq_encode_decode] using
    h.comp NormalizeMachine.isPolyTime_normalizeNat

private theorem Binary.const (n : ℕ) : Binary fun _ => n := polyConst _

private theorem Binary.add {f g : Bits → ℕ} (hf : Binary f) (hg : Binary g) :
    Binary fun s => f s + g s := by
  unfold Binary at *
  simpa using polyEncodeAdd hf hg

private theorem Binary.mul {f g : Bits → ℕ} (hf : Binary f) (hg : Binary g) :
    Binary fun s => f s * g s := by
  unfold Binary at *
  simpa using polyEncodeMul hf hg

private theorem Binary.lt {f g : Bits → ℕ} (hf : Binary f) (hg : Binary g) :
    IsPolyTime fun s => decide (f s < g s) := by
  unfold Binary at *
  simpa using polyNatLt hf hg

private theorem Binary.le {f g : Bits → ℕ} (hf : Binary f) (hg : Binary g) :
    IsPolyTime fun s => decide (f s ≤ g s) := by
  convert polyNotB (hg.lt hf) using 2 with s
  apply Bool.eq_iff_iff.mpr
  simp

private theorem polyEvery {r : Bits → Bits} (hr : IsPolyTime r) {P : Bits → ℕ → Bool}
    (hp : IsPolyTime fun s => P (firstFrame s) (decodeNat (afterFrame s))) :
    IsPolyTime fun s => every (r s) (P s) := by
  have hi : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have h := polyAllF (P := fun s j => P s (decodeNat j)) hp hi hr
  convert combine Bool.and (polyDecodable_list polyDecodable_nat _ hr) h using 2 with s
  unfold every
  cases he : bitDecode (α := List ℕ) (r s) with
  | none => rfl
  | some l =>
    rw [allF_decode he (Q := P s)]
    · rfl
    · intro b n hb
      rw [show decodeNat b = n from Option.some.inj hb]
      rfl

private theorem polySeparated {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w)
    {j k : Bits → ℕ} (hj : Binary j) (hk : Binary k) :
    IsPolyTime fun s => separated (x s) (w s) (j s) (k s) := by
  have hp := Binary.read (hx.comp polyFirstFrame)
  have hs := (hw.comp polyAfterFrame).comp polyFirstFrame
  have ha := Binary.read (polyFrameAt hj hs)
  have hb := Binary.read (polyFrameAt hk hs)
  have he : IsPolyTime fun s => decide (j s = k s) := by
    unfold Binary at hj hk
    simpa using polyNatEq hj hk
  have hl := polyFrameLt hk ((hx.comp polyAfterFrame).comp polyFirstFrame)
  exact combine Bool.or (combine Bool.or (combine Bool.or (polyNotB hl) he)
    ((ha.add hp).le hb)) ((hb.add hp).le ha)

private theorem polyCheckJob {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w)
    {j : Bits → ℕ} (hj : Binary j) : IsPolyTime fun s => checkJob (x s) (w s) (j s) := by
  have hn := hj.add (Binary.const 1)
  have hl := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hr := polyFrameAt hj hl
  have ha := Binary.read ((hr.comp polyAfterFrame).comp polyAfterFrame)
  have hd := Binary.read ((hr.comp polyAfterFrame).comp polyFirstFrame)
  have hs := Binary.read (polyFrameAt hj ((hw.comp polyAfterFrame).comp polyFirstFrame))
  have hc := hs.add (Binary.read (hx.comp polyFirstFrame))
  have hb := (hw.comp polyAfterFrame).comp polyAfterFrame
  have hu := Binary.read (polyFrameAt hj hb)
  have hv := Binary.read (polyFrameAt hn hb)
  have h₁ := combine Bool.and (polyNatMemRaw (hw.comp polyFirstFrame) hn) ((Binary.const 0).lt ha)
  have h₂ := combine Bool.and h₁ ((Binary.read (hr.comp polyFirstFrame)).le hs)
  have h₃ := combine Bool.and (combine Bool.and h₂ (hu.le hv))
    ((hu.add (ha.mul hc)).le (hv.add (ha.mul hd)))
  have hK := Binary.read ((hx.comp polyAfterFrame).comp polyAfterFrame)
  have h₄ := combine Bool.and h₃ (hv.le hK)
  refine combine Bool.or (polyNotB (polyFrameLt hj hl)) (combine Bool.and h₄ ?_)
  apply polyEvery (P := fun s => separated (x s) (w s) (j s)) (hw.comp polyFirstFrame)
  exact polySeparated (polyFirstFrame.comp hx) (polyFirstFrame.comp hw)
    (j := fun s => j (firstFrame s)) (polyFirstFrame.comp hj) (Binary.read polyAfterFrame)

private theorem polyVerify : IsPolyTime fun q : Bits × Bits => verify q.1 q.2 := by
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hd : PolyDecodable Inst := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))) polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hd _ hx)
    ((Binary.const 0).lt (Binary.read (hx.comp polyFirstFrame))))
    (polyNatMemRaw (hw.comp polyFirstFrame) (polyConst (encodeNat 0)))
  have he := polyEvery (hw.comp polyFirstFrame)
    (P := fun s => checkJob (unframeBits (firstFrame s)) (unframeBits (afterFrame s)))
    (polyCheckJob (polyFirstFrame.comp hx) (polyFirstFrame.comp hw) (Binary.read polyAfterFrame))
  apply polyFromRaw (combine Bool.and h he)
  rintro ⟨x, w⟩
  change verify (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)))
    (unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = verify x w
  simp [unframeBits_encode]

/-! ## Reading the checks -/

private def charge (i : Inst) (s : ℕ → ℕ) (j : ℕ) :=
  if h : j < i.2.1.length then weight i ⟨j, h⟩ * (s j + i.1 - dueDate i ⟨j, h⟩) else 0

private theorem total (i : Inst) (s : ℕ → ℕ) :
    ∑ j ∈ Finset.range i.2.1.length, charge i s j =
      ∑ j : Job i, weight i j * (s j + i.1 - dueDate i j) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => by simp [charge, j.isLt]

private def Valid (i : Inst) (r : List ℕ) (s b : ℕ → ℕ) : Prop :=
  0 < i.1 ∧ 0 ∈ r ∧ ∀ j : Job i, j.val ∈ r →
    j.val + 1 ∈ r ∧ 0 < weight i j ∧ release i j ≤ s j ∧
    b j + charge i s j ≤ b (j.val + 1) ∧ b (j.val + 1) ≤ i.2.2 ∧
    ∀ k ∈ r, k < i.2.1.length → j.val = k ∨ s j + i.1 ≤ s k ∨ s k + i.1 ≤ s j

private theorem fields {x : Bits} {i : Inst} (hx : bitDecode x = some i) :
    decodeNat (firstFrame x) = i.1 ∧ bitDecode (jobs x) = some i.2.1 ∧
    decodeNat (afterFrame (afterFrame x)) = i.2.2 := by
  obtain ⟨hp, ht⟩ := decode_pair_fields hx
  obtain ⟨hl, hk⟩ := decode_pair_fields ht
  exact ⟨Option.some.inj hp, hl, Option.some.inj hk⟩

private theorem checkJob_iff {x w : Bits} {i : Inst} {r : List ℕ}
    (hx : bitDecode x = some i) (hr : bitDecode (firstFrame w) = some r) (j : Job i) :
    checkJob x w j = true ↔
      j.val + 1 ∈ r ∧ 0 < weight i j ∧ release i j ≤ start w j ∧
      cost w j + charge i (start w) j ≤ cost w (j.val + 1) ∧ cost w (j.val + 1) ≤ i.2.2 ∧
      ∀ k ∈ r, k < i.2.1.length → j.val = k ∨ start w j + i.1 ≤ start w k ∨
        start w k + i.1 ≤ start w j := by
  obtain ⟨hp, hl, hk⟩ := fields hx
  have hrow : bitDecode (frameAt (encodeNat j.val) (jobs x)) = some (i.2.1.get j) := by
    simpa using frameAt_decode hl (j := encodeNat j.val) (by simp)
  obtain ⟨ha, ht⟩ := decode_pair_fields hrow
  obtain ⟨hd, hw⟩ := decode_pair_fields ht
  have step (u v a c d : ℕ) : (u ≤ v ∧ u + a * c ≤ v + a * d) ↔ u + a * (c - d) ≤ v := by
    rw [Nat.mul_sub]
    omega
  simp only [checkJob, separated, every, frameLt_decode hl, hp, hk, natMemRaw_eq hr, hr,
    Option.any_some, decode_encodeNat, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.all_eq_true,
    (Option.some.inj ha : decodeNat _ = _), (Option.some.inj hd : decodeNat _ = _),
    (Option.some.inj hw : decodeNat _ = _), charge, j.isLt, ↓reduceDIte, not_true_eq_false,
    false_or, or_assoc, imp_iff_not_or, and_assoc, release, weight, dueDate]
  simp only [← step, and_assoc]

private theorem valid_iff {x w : Bits} {i : Inst} {r : List ℕ}
    (hx : bitDecode x = some i) (hr : bitDecode (firstFrame w) = some r) :
    verify x w = true ↔ Valid i r (start w) (cost w) := by
  simp only [verify, hx, Option.isSome_some, Bool.true_and, (fields hx).1, natMemRaw_eq hr,
    decode_encodeNat, every, hr, Option.any_some, Bool.and_eq_true, decide_eq_true_eq,
    List.contains_iff_mem, List.all_eq_true, and_assoc, Valid]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h j hj =>
    (checkJob_iff hx hr j).mp (h j hj), fun h j hj => ?_⟩
  by_cases hn : j < i.2.1.length
  · exact (checkJob_iff hx hr ⟨j, hn⟩).mpr (h ⟨j, hn⟩ hj)
  · simp [checkJob, frameLt_decode (fields hx).2.1, hn]

private theorem sound {i : Inst} {r : List ℕ} {s b : ℕ → ℕ} (h : Valid i r s b) :
    WellFormed i ∧ EqualProcessingTimeReleaseWeightedTardinessFeasible i := by
  obtain ⟨hp, hzero, hall⟩ := h
  have cover (j : ℕ) (hj : j ≤ i.2.1.length) : j ∈ r := by
    induction j with
    | zero => exact hzero
    | succ j ih => exact (hall ⟨j, hj⟩ (ih (by omega))).1
  have row (j : Job i) := hall j (cover j j.isLt.le)
  have gap (j k : Job i) := (row j).2.2.2.2.2 k (cover k k.isLt.le) k.isLt
  refine ⟨⟨hp, ?_⟩, fun j => s j, ⟨?_, ?_⟩, fun j => (row j).2.2.1, ?_⟩
  · intro x hx
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hx
    exact (row j).2.1
  · intro j k he
    have := gap j k
    apply Fin.ext
    change s j = s k at he
    omega
  · intro j k hlt
    change s k < s j at hlt
    rcases gap j k with he | h₁ | h₂
    · rw [he] at hlt
      omega
    · omega
    · exact h₂
  · rw [← total]
    have aux (n : ℕ) (hn : n ≤ i.2.1.length) :
        ∑ j ∈ Finset.range n, charge i s j ≤ b n ∧
        ∑ j ∈ Finset.range n, charge i s j ≤ i.2.2 := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep := (row ⟨n, hn⟩).2.2.2
        rw [Finset.sum_range_succ]
        have hle := (Nat.add_le_add_right (ih (by omega)).1 (charge i s n)).trans hstep.1
        exact ⟨hle, hle.trans hstep.2.1⟩
    exact (aux _ le_rfl).2

/-! ## Construction and size of the certificate -/

private def table (n : ℕ) (f : ℕ → ℕ) := bitEncode ((List.range n).map f)

private theorem entry_table {j n : ℕ} (h : j < n) (f : ℕ → ℕ) : entry (table n f) j = f j := by
  have he := frameAt_decode (bitDecode_bitEncode ((List.range n).map f))
    (j := encodeNat j) (by simpa using h)
  simpa [entry, table] using (Option.some.inj he : decodeNat _ = _)

private def certificate (n : ℕ) (s b : ℕ → ℕ) :=
  delimit (bitEncode (List.range (n + 1))) ++ (delimit (table n s) ++ table (n + 1) b)

private theorem number_size {x : Bits} {n : ℕ} (h : bitDecode x = some n) :
    n.size ≤ x.length + 1 := by
  have he := length_normalizeNat_le x
  rwa [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat,
    (Option.some.inj h : decodeNat x = n)] at he

private theorem due_size {x : Bits} {i : Inst} (hx : bitDecode x = some i) (j : Job i) :
    (dueDate i j).size ≤ x.length := by
  let f (a : ℕ × ℕ × ℕ) := a.2.1.size
  have hf : ∀ q a, bitDecode q = some a → f a ≤ q.length := by
    rintro q ⟨r, d, a⟩ h
    obtain ⟨u, v, rfl, _, hv⟩ := decoded_pair_parts h
    obtain ⟨y, z, rfl, hd, _⟩ := decoded_pair_parts hv
    have := number_size hd
    simp only [f, List.length_append, length_delimit]
    omega
  have hs := sum_le_of_decode f hf (fields hx).2.1
  have hj : f (i.2.1.get j) ∈ i.2.1.map f := List.mem_map_of_mem (List.get_mem _ _)
  refine (List.le_sum_of_mem hj).trans (hs.trans ?_)
  have := length_frames (afterFrame x)
  unfold jobs
  have := length_afterFrame_le x
  omega

private noncomputable def bound : Polynomial ℕ :=
  open Polynomial in C 5 * ((X + 1) * (C 2 * (X + C 2) + 1)) + C 2

private theorem certificate_size {n m : ℕ} (hn : n ≤ m) {s b : ℕ → ℕ}
    (hs : ∀ j < n, (s j).size ≤ m + 2) (hb : ∀ j ≤ n, (b j).size ≤ m + 2) :
    (certificate n s b).length ≤ bound.eval m := by
  have ht {l : ℕ} {f : ℕ → ℕ} (hl : l ≤ m + 1) (hf : ∀ j < l, (f j).size ≤ m + 2) :
      (table l f).length ≤ (m + 1) * (2 * (m + 2) + 1) := by
    refine (list_nat_encode_length_le _ (m + 2) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      exact hf j (List.mem_range.mp hj)
    · simpa using hl
  have hr := bounded_nat_list_encode_length_le (List.range (n + 1)) (m + 1)
    (by simp [hn]) (fun j hj => (List.mem_range.mp hj).trans_le (by omega))
  have hu := ht (by omega) hs
  have hv := ht (l := n + 1) (f := b) (by omega) (fun j hj => hb j (by omega))
  simp only [certificate, List.length_append, length_delimit, bound, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  nlinarith

private theorem complete {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : EqualProcessingTimeReleaseWeightedTardinessFeasible i) :
    ∃ w : Bits, w.length ≤ bound.eval x.length ∧ verify x w = true := by
  obtain ⟨σ, ⟨hinj, hgap⟩, hrel, hsum⟩ := hf
  let n := i.2.1.length
  let s (j : ℕ) := if h : j < n then σ ⟨j, h⟩ else 0
  have hs (j : Job i) : s j = σ j := by simp [s, n]
  let b (k : ℕ) := ∑ j ∈ Finset.range k, charge i s j
  have hb : b n ≤ i.2.2 := by
    unfold b n
    rw [total]
    simpa only [hs] using hsum
  have hpart (k : ℕ) (hk : k ≤ n) : b k ≤ i.2.2 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      (fun _ _ _ => Nat.zero_le _)) hb
  have pos (j : Job i) : 0 < weight i j := hw.2 _ (List.get_mem _ _)
  have hK : i.2.2.size ≤ x.length + 1 := by
    exact (number_size (decode_pair_fields (decode_pair_fields hx).2).2).trans
      (Nat.succ_le_succ ((length_afterFrame_le _).trans (length_afterFrame_le x)))
  let w := certificate n s b
  refine ⟨w, certificate_size (decoded_middle_list_length_le hx) ?_ ?_, ?_⟩
  · intro k hk
    let j : Job i := ⟨k, hk⟩
    have hcost : weight i j * (σ j + i.1 - dueDate i j) ≤ i.2.2 :=
      (Finset.single_le_sum (f := fun t => weight i t * (σ t + i.1 - dueDate i t))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hsum
    have hlate := (Nat.le_mul_of_pos_left _ (pos j)).trans hcost
    have hd := Nat.size_le.mp (due_size hx j)
    have hc := Nat.size_le.mp hK
    change (s j).size ≤ _
    rw [hs, Nat.size_le, pow_succ, pow_succ]
    rw [pow_succ] at hc
    omega
  · intro k hk
    exact (Nat.size_le_size (hpart k hk)).trans (by omega)
  · have hr : bitDecode (firstFrame w) = some (List.range (n + 1)) := by
      simp [w, certificate]
    have hstart (j : Job i) : start w j = σ j := by
      simp only [start, w, certificate, afterFrame_delimit, firstFrame_delimit]
      exact (entry_table j.isLt s).trans (hs j)
    have hcost (k : ℕ) (hk : k ≤ n) : cost w k = b k := by
      simp only [cost, w, certificate, afterFrame_delimit]
      exact entry_table (Nat.lt_succ_of_le hk) b
    apply (valid_iff hx hr).mpr
    refine ⟨hw.1, List.mem_range.mpr (by omega), fun j _ =>
      ⟨List.mem_range.mpr (Nat.succ_lt_succ j.isLt), pos j, ?_, ?_, ?_, ?_⟩⟩
    · rw [hstart]; exact hrel j
    · rw [hcost _ j.isLt.le, hcost _ j.isLt]
      simp only [b, Finset.sum_range_succ, charge, j.isLt, ↓reduceDIte, hstart, hs, le_refl]
    · rw [hcost _ j.isLt]; exact hpart _ j.isLt
    · intro k _ hk
      let t : Job i := ⟨k, hk⟩
      change j.val = t.val ∨ start w j + i.1 ≤ start w t ∨ start w t + i.1 ≤ start w j
      rw [hstart, hstart]
      rcases lt_trichotomy (σ j) (σ t) with h | h | h
      · exact Or.inr (Or.inl (hgap t j h))
      · exact Or.inl (congrArg Fin.val (hinj h))
      · exact Or.inr (Or.inr (hgap j t h))

/-- **EQUAL-PROCESSING-TIME WEIGHTED TARDINESS WITH RELEASE DATES (`1|p_i=p;r_i|Σw_iT_i`) belongs
to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem equalProcessingTimeReleaseWeightedTardiness_mem_NP :
    equalProcessingTimeReleaseWeightedTardinessDec ∈ Cslib.Complexity.NP := by
  refine ⟨bound, fun q => verify q.1 q.2, polyVerify, fun x => ?_⟩
  unfold equalProcessingTimeReleaseWeightedTardinessDec
  cases hx : bitDecode (α := Inst) x with
  | none => simp [verify, hx]
  | some i =>
    simp only [decide_eq_true_eq]
    refine ⟨fun h => complete hx h.1 h.2, ?_⟩
    rintro ⟨w, _, hv⟩
    cases hr : bitDecode (α := List ℕ) (firstFrame w) with
    | none => simp [verify, every, hr] at hv
    | some r => exact sound ((valid_iff hx hr).mp hv)

end MetaMathlibExt.Complexity.NPComplete.EqualProcessingTimeReleaseWeightedTardiness
