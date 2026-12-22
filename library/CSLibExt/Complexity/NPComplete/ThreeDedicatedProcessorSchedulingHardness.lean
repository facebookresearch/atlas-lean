/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeDedicatedProcessorSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Order.Interval.Finset.Nat

/-!
# SAT reduces to 3-DEDICATED PROCESSOR SCHEDULING

We reduce binary PARTITION, doubling the entries so the target `B` is the original sum.
For `B > 0`, five extra jobs fill processors 1 and 2 up to time `4B`. Two of those jobs also
use processor 0, leaving two separate windows of length `B` for the positive doubled entries.
Choosing which jobs run in the first window gives the required sublist, even for repeated
entries. This establishes ordinary hardness, not strong hardness.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDedicatedProcessorScheduling

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.Partition

/-! ### Adding one job to a schedule -/

private abbrev Job := ℕ × List ℕ

private def Compatible (x : Job) (a : ℕ) (y : Job) (b : ℕ) : Prop :=
  (∃ k ∈ x.2, k ∈ y.2) → a + x.1 ≤ b ∨ b + y.1 ≤ a

-- `P` describes the restrictions imposed by the deadline and jobs already scheduled.
private def Fits (jobs : List Job) (P : Job → ℕ → Prop) : Prop :=
  ∃ s : Fin jobs.length → ℕ, (∀ i, P (jobs.get i) (s i)) ∧
    ∀ i j, i ≠ j → Compatible (jobs.get i) (s i) (jobs.get j) (s j)

private theorem fits_cons (x : Job) (xs : List Job) (P : Job → ℕ → Prop) :
    Fits (x :: xs) P ↔ ∃ a, P x a ∧ Fits xs (fun y b => P y b ∧ Compatible x a y b) := by
  constructor
  · rintro ⟨s, hp, hc⟩
    exact ⟨s 0, hp 0, fun i => s i.succ,
      fun i => ⟨hp i.succ, hc 0 i.succ (Fin.succ_ne_zero i).symm⟩,
      fun i j h => hc i.succ j.succ (mt (Fin.succ_injective _).eq_iff.mp h)⟩
  · rintro ⟨a, ha, s, hp, hc⟩
    refine ⟨Fin.cons a s, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ha
      | succ i => exact (hp i).1
    · intro i j h
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (h rfl).elim
      · rename_i j
        exact (hp j).2
      · rename_i i
        rintro ⟨k, hk, hk'⟩
        exact ((hp i).2 ⟨k, hk', hk⟩).symm
      · rename_i i j
        exact hc i j (mt (congrArg Fin.succ) h)

/-! ### Two windows on processor 0 -/

private def item (n : ℕ) : Job := (n, [0])

-- Remove the occupied times from both finite sets before scheduling the tail. Charge each
-- job to just one set, retaining the original order of the entries charged to the first.
private theorem sublist_of_windows (xs : List ℕ) (P : Job → ℕ → Prop) (S T : Finset ℕ)
    (h : Fits (xs.map item) P)
    (hw : ∀ n t, P (item n) t → Finset.Ico t (t + n) ⊆ S ∨ Finset.Ico t (t + n) ⊆ T) :
    ∃ ys : List ℕ, ys.Sublist xs ∧ ys.sum ≤ S.card ∧ xs.sum ≤ ys.sum + T.card := by
  induction xs generalizing P S T with
  | nil => exact ⟨[], .slnil, by simp⟩
  | cons n xs ih =>
    rw [List.map_cons, fits_cons] at h
    obtain ⟨t, ht, hr⟩ := h
    let I := Finset.Ico t (t + n)
    have hI : I.card = n := by simp [I]
    obtain ⟨ys, hy, hs, hu⟩ := ih _ (S \ I) (T \ I) hr (by
      rintro m u ⟨hp, hc⟩
      have hd := hc ⟨0, by simp [item], by simp [item]⟩
      change t + n ≤ u ∨ u + m ≤ t at hd
      have dis : ∀ v ∈ Finset.Ico u (u + m), v ∉ I := by
        intro v hv hv'
        simp only [I, Finset.mem_Ico] at hv hv'
        omega
      exact (hw m u hp).imp (fun hs v hv => Finset.mem_sdiff.mpr ⟨hs hv, dis v hv⟩)
        (fun hu v hv => Finset.mem_sdiff.mpr ⟨hu hv, dis v hv⟩))
    rcases hw n t ht with hS | hT
    · have hcard : (S \ I).card + I.card = S.card := Finset.card_sdiff_add_card_eq_card hS
      have : (T \ I).card ≤ T.card := Finset.card_le_card Finset.sdiff_subset
      refine ⟨n :: ys, hy.cons_cons n, ?_⟩
      simp only [List.sum_cons]
      omega
    · have hcard : (T \ I).card + I.card = T.card := Finset.card_sdiff_add_card_eq_card hT
      have : (S \ I).card ≤ S.card := Finset.card_le_card Finset.sdiff_subset
      exact ⟨ys, hy.cons n, hs.trans this, by rw [List.sum_cons]; omega⟩

-- Pack the chosen entries from the left of the first window, and all others from the left
-- of the second. The two remaining capacities shrink independently.
private theorem fits_of_sublist {ys xs : List ℕ} (hy : ys.Sublist xs)
    (P : Job → ℕ → Prop) (u v w z : ℕ) (hu : u + ys.sum ≤ v) (hv : v ≤ w)
    (hw : w + xs.sum ≤ z + ys.sum)
    (hp : ∀ n t, (u ≤ t ∧ t + n ≤ v) ∨ (w ≤ t ∧ t + n ≤ z) → P (item n) t) :
    Fits (xs.map item) P := by
  induction hy generalizing P u w with
  | slnil => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | cons n hsub ih =>
    rw [List.map_cons, fits_cons]
    simp only [List.sum_cons] at hw
    have hle := hsub.sum_le_sum (fun _ _ => Nat.zero_le _)
    refine ⟨w, hp n w (.inr ⟨le_rfl, by omega⟩), ih _ u (w + n) hu (by omega) (by omega) ?_⟩
    intro m t ht
    exact ⟨hp m t (by omega), fun _ => show w + n ≤ t ∨ t + m ≤ w by omega⟩
  | cons_cons n _ ih =>
    rw [List.map_cons, fits_cons]
    simp only [List.sum_cons] at hu hw
    refine ⟨u, hp n u (.inl ⟨le_rfl, by omega⟩), ih _ (u + n) w (by omega) hv (by omega) ?_⟩
    intro m t ht
    exact ⟨hp m t (by omega), fun _ => show u + n ≤ t ∨ t + m ≤ u by omega⟩

/-! ### The five fixed jobs -/

private def gadget (B : ℕ) (xs : List ℕ) : ThreeDedicatedProcessorSchedulingInstance :=
  ((B, [0, 1]) :: (B, [0, 2]) :: (B, [1, 2]) :: (2 * B, [1]) :: (2 * B, [2]) ::
    xs.map item, 4 * B)

-- On each of processors 1 and 2 the jobs have lengths B, B and 2B, with no slack.
private theorem occupied_slots {B a c d : ℕ} (ha : a + B ≤ 4 * B) (hc : c + B ≤ 4 * B)
    (hd : d + 2 * B ≤ 4 * B) (hac : a + B ≤ c ∨ c + B ≤ a)
    (had : a + B ≤ d ∨ d + 2 * B ≤ a) (hcd : c + B ≤ d ∨ d + 2 * B ≤ c) :
    (c = 0 ∧ (a = B ∨ a = 3 * B)) ∨ (c = B ∧ a = 0) ∨
    (c = 2 * B ∧ a = 3 * B) ∨ (c = 3 * B ∧ (a = 0 ∨ a = 2 * B)) := by
  omega

private theorem gadget_iff {B : ℕ} (hB : 0 < B) (xs : List ℕ) (hs : xs.sum = 2 * B) :
    ThreeDedicatedProcessorSchedulingFeasible (gadget B xs) ↔
      ∃ ys : List ℕ, ys.Sublist xs ∧ ys.sum = B := by
  change Fits (gadget B xs).1 (fun j t => t + j.1 ≤ 4 * B) ↔ _
  simp only [gadget, fits_cons]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, ab⟩, c, ⟨⟨hc, ac⟩, bc⟩, d, ⟨⟨⟨hd, ad⟩, -⟩, cd⟩,
      e, ⟨⟨⟨⟨he, -⟩, be⟩, ce⟩, -⟩, hr⟩
    -- The job at c is shared by processors 1 and 2. The other two short jobs (a and b)
    -- share processor 0, so they must occupy different slots relative to c.
    have h₁ := occupied_slots ha hc hd (ac ⟨1, by simp, by simp⟩)
      (ad ⟨1, by simp, by simp⟩) (cd ⟨1, by simp, by simp⟩)
    have h₂ := occupied_slots hb hc he (bc ⟨2, by simp, by simp⟩)
      (be ⟨2, by simp, by simp⟩) (ce ⟨2, by simp, by simp⟩)
    have hab := ab ⟨0, by simp, by simp⟩
    have hp : (a = 0 ∧ b = 2 * B) ∨ (b = 0 ∧ a = 2 * B) ∨
        (a = B ∧ b = 3 * B) ∨ (b = B ∧ a = 3 * B) := by omega
    clear h₁ h₂ hb hc hd he hab
    let u := if a = 0 ∨ b = 0 then B else 0
    obtain ⟨ys, hy, hleft, hright⟩ := sublist_of_windows xs _ (Finset.Ico u (u + B))
      (Finset.Ico (u + 2 * B) (u + 3 * B)) hr (by
        intro n t ht
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        have hrest : (t + n ≤ 4 * B ∧ (a + B ≤ t ∨ t + n ≤ a)) ∧
            (b + B ≤ t ∨ t + n ≤ b) := by simpa [Compatible, item] using ht
        have hwin : (u ≤ t ∧ t + n ≤ u + B) ∨ (u + 2 * B ≤ t ∧ t + n ≤ u + 3 * B) := by
          unfold u
          split <;> omega
        exact hwin.imp (fun h => Finset.Ico_subset_Ico h.1 h.2)
          (fun h => Finset.Ico_subset_Ico h.1 h.2))
    rw [Nat.card_Ico] at hleft hright
    exact ⟨ys, hy, by omega⟩
  · rintro ⟨ys, hy, hsum⟩
    refine ⟨0, by omega, 2 * B, ?_, 3 * B, ?_, B, ?_, 0, ?_, ?_⟩
    all_goals try (simp [Compatible]; omega)
    apply fits_of_sublist hy _ B (2 * B) (3 * B) (4 * B) (by omega) (by omega) (by omega)
    intro n t ht
    simp [Compatible, item]
    omega

/-! ### Streaming the encoded jobs -/

open Computability Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private def jobFrame (p : List Bool) (ps : List ℕ) : List Bool :=
  delimit (delimit p ++ bitEncode ps)

-- A nonempty payload is copied through two levels of framing. The terminator supplies the
-- end of the length field, the fixed processor list and the end of the job. Skip empty frames.
private def itemFrames : List Bool → List Bool :=
  blocks [] (fun b => [true, true, true, b])
    (fun last => if last.isSome then jobFrame [] [0] else [])

private theorem itemFrames_encode (xs : List ℕ) :
    itemFrames (xs.flatMap fun n => delimit (encodeNat n)) =
      bitEncode ((xs.filter (· != 0)).map item) := by
  have frame (p : List Bool) :
      p.flatMap (fun b => [true, true, true, b]) ++ jobFrame [] [0] = jobFrame p [0] := by
    induction p with
    | nil => rfl
    | cons b p ih => exact congrArg ([true, true, true, b] ++ ·) ih
  induction xs with
  | nil => exact blocks_nil ..
  | cons n xs ih =>
    unfold itemFrames at ih ⊢
    rw [List.flatMap_cons, blocks_frame, List.nil_append, ih]
    by_cases hn : n = 0
    · subst n
      rfl
    · have hne : encodeNat n ≠ [] := mt Emit3.encodeNat_eq_nil.mp hn
      have hl : (encodeNat n).getLast?.isSome = true := by simp [hne]
      rw [ite_eq_left hl, frame, List.filter_cons_of_pos (by simp [hn])]
      rfl

private def gadgetBits (p r : List Bool) : List Bool :=
  delimit (jobFrame p [0, 1] ++ (jobFrame p [0, 2] ++ (jobFrame p [1, 2] ++
    (jobFrame (false :: p) [1] ++ (jobFrame (false :: p) [2] ++ itemFrames r))))) ++
    (false :: false :: p)

private theorem gadgetBits_encode {B : ℕ} (hB : 0 < B) (xs : List ℕ) :
    gadgetBits (encodeNat B) (xs.flatMap fun n => delimit (encodeNat n)) =
      bitEncode (gadget B (xs.filter (· != 0))) := by
  have h4 : encodeNat (4 * B) = false :: false :: encodeNat B := by
    rw [show 4 * B = 2 * (2 * B) by omega, Emit3.encodeNat_bit0 _ (by omega),
      Emit3.encodeNat_bit0 B hB]
  rw [gadgetBits, itemFrames_encode, ← h4, ← Emit3.encodeNat_bit0 B hB]
  rfl

-- The first field is the original sum. A zero sum always admits the empty sublist. A nonzero
-- sum with no entries is the sentinel `noSS` returned for a decoding failure.
private def convertBits (x : List Bool) : List Bool :=
  if (firstFrame x).isEmpty then bitEncode (([], 1) : ThreeDedicatedProcessorSchedulingInstance)
  else if (afterFrame x).isEmpty then []
  else gadgetBits (firstFrame x) (afterFrame x)

private theorem poly_convertBits : IsPolyTime convertBits := by
  have hj {f : List Bool → List Bool} (hf : IsPolyTime f) (ps : List ℕ) :
      IsPolyTime (fun x => jobFrame (f x) ps) :=
    (polyPack hf (polyConst (bitEncode ps))).comp polyDelimit
  have h₂ := polyAppend (polyConst [false]) polyFirstFrame
  have h₄ := polyAppend (polyConst [false]) h₂
  have hi : IsPolyTime itemFrames := polyBlocks _ _ _
  exact polyIte (polyFirstFrame.comp polyIsEmpty) (polyConst _)
    (polyIte (polyAfterFrame.comp polyIsEmpty) (polyConst [])
      (polyPack (polyAppend (hj polyFirstFrame [0, 1]) (polyAppend (hj polyFirstFrame [0, 2])
        (polyAppend (hj polyFirstFrame [1, 2]) (polyAppend (hj h₂ [1])
          (polyAppend (hj h₂ [2]) (polyAfterFrame.comp hi)))))) h₄))

private theorem gadget_correct (xs : List ℕ) (hB : 0 < xs.sum) :
    threeDedicatedProcessorSchedulingDec
      (bitEncode (gadget xs.sum ((xs.map (· * 2)).filter (· != 0)))) = true ↔
      PartitionFeasible xs := by
  have hw : WellFormed (gadget xs.sum ((xs.map (· * 2)).filter (· != 0))) := by
    simp [WellFormed, gadget, item, hB]
    grind
  have hs : ((xs.map (· * 2)).filter (· != 0)).sum = 2 * xs.sum := by
    rw [List.sum_filter_bne_zero, mul_comm]
    simpa using List.sum_map_mul_right xs id 2
  rw [threeDedicatedProcessorSchedulingDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq, and_iff_right hw, gadget_iff hB _ hs,
    feasible_iff_doubled_sublist]
  constructor
  · rintro ⟨ys, hy, he⟩
    exact ⟨ys, hy.trans List.filter_sublist, he⟩
  · rintro ⟨ys, hy, he⟩
    exact ⟨ys.filter (· != 0), hy.filter _, (List.sum_filter_bne_zero ys).trans he⟩

private theorem convert_correct (x : List Bool) :
    partitionDec x = threeDedicatedProcessorSchedulingDec (convertBits (reduceToSubsetSum x)) := by
  classical
  rw [partitionDec, reduceToSubsetSum]
  cases hd : bitDecode (α := List ℕ) x with
  | none => rfl
  | some xs =>
    change decide (PartitionFeasible xs) =
      threeDedicatedProcessorSchedulingDec (convertBits (encodeSS (xs.map (· * 2)) xs.sum))
    rw [Bool.eq_iff_iff, decide_eq_true_eq, convertBits, encodeSS, firstFrame_delimit,
      afterFrame_delimit]
    rcases Nat.eq_zero_or_pos xs.sum with h | h
    · have hf : PartitionFeasible xs := ⟨[], List.nil_sublist _, by simp [h]⟩
      have hempty : ThreeDedicatedProcessorSchedulingFeasible ([], 1) :=
        ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
      simp [h, hf, threeDedicatedProcessorSchedulingDec, WellFormed, hempty,
        show encodeNat 0 = [] from rfl]
    · have hp : (encodeNat xs.sum).isEmpty = false := by
        simp [Emit3.encodeNat_eq_nil, h.ne']
      have hr : ((xs.map (· * 2)).flatMap fun n => delimit (encodeNat n)).isEmpty = false := by
        cases xs with
        | nil => simp at h
        | cons a xs =>
          simp only [List.map_cons, List.flatMap_cons, List.isEmpty_append]
          cases encodeNat (a * 2) <;> rfl
      rw [hp, hr, ite_eq_right (by decide), ite_eq_right (by decide), gadgetBits_encode h]
      exact (gadget_correct xs h).symm

/-- **SAT reduces to 3-DEDICATED PROCESSOR SCHEDULING.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Hoogeveen, van de Velde and Veltman (1994), Theorem 2.3;
Błażewicz, Dell'Olmo, Drozdowski and Speranza (1992). -/
public theorem satDec_polyManyOneRed_threeDedicatedProcessorScheduling :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeDedicatedProcessorSchedulingDec := by
  obtain ⟨f, hf, he⟩ := partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  exact ⟨convertBits ∘ reduceToSubsetSum ∘ f,
    (hf.comp MembershipMachine.isPolyTime_reduceToSubsetSum).comp poly_convertBits,
    fun x => (he x).trans (convert_correct (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeDedicatedProcessorScheduling
