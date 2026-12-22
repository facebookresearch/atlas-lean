/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UniformMachinesWeightedLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NP membership for uniform machines with a bound on the weight of late jobs

The witness gives a machine and a priority per job. The verifier sums processing times
on that machine up to the job's priority, then compares by cross multiplication. Ties
can only inflate this estimate, so no permutation test or rational witness is needed.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UniformMachinesWeightedLateJobs

open BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyDecode polyEncode)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF
open IsPolyTime (combine)

/-! ### Binary arithmetic on the verifier's tapes -/

-- Only canonical outputs are required; inputs to the decoder may be noncanonical.
private abbrev Fast (f : Bits → ℕ) := IsPolyTime fun s => encodeNat (f s)

private theorem readFast {f : Bits → Bits} (hf : IsPolyTime f) : Fast fun s => decodeNat (f s) := by
  simpa only [Fast, Function.comp_def, normalizeNat_eq_encode_decode] using
    hf.comp NormalizeMachine.isPolyTime_normalizeNat

-- The target of the PARTITION reduction on a two-element list is the required sum.
private theorem plusFast {f g : Bits → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast fun s => f s + g s := by
  have hp : IsPolyTime fun s => bitEncode [f s, g s] :=
    polyPack hf (polyPack hg (polyConst []))
  have h := (hp.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame
  convert h using 1
  funext s
  simp [Partition.reduceToSubsetSum, bitDecode_bitEncode, Cslib.Complexity.Karp.encodeSS]

private theorem ltFast {f g : Bits → ℕ} (hf : Fast f) (hg : Fast g) :
    IsPolyTime fun s => decide (f s < g s) := by
  simpa only [decode_encodeNat] using polyNatLt hf hg

-- Fold over bits. The framed accumulator can grow by a constant per bit, even when
-- the raw initial state of the iteration is malformed.
private def bitStep (f : Bits → Bool → Bits) (s : Bits) : Bits :=
  if (afterFrame s).isEmpty then s else
    delimit (f (firstFrame s) ((afterFrame s).headD false)) ++ (afterFrame s).tail

private theorem foldFast {f : Bits → Bool → Bits} (d : ℕ)
    (hf : IsPolyTime fun s => f (firstFrame s) ((afterFrame s).headD false))
    (hd : ∀ a b, (f a b).length ≤ a.length + d)
    {a l : Bits → Bits} (ha : IsPolyTime a) (hl : IsPolyTime l) :
    IsPolyTime fun s => (l s).foldl f (a s) := by
  have hs : IsPolyTime (bitStep f) := polyIte (polyAfterFrame.comp polyIsEmpty)
    (polyDecode polyEncode) (polyPack hf (polyAfterFrame.comp polyTail))
  have hi := hs.iterate (6 * d + 3) fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold bitStep
    split
    · omega
    · simp only [List.length_append, length_delimit, List.length_tail]
      have := hd (firstFrame s) ((afterFrame s).headD false)
      have := length_frames s
      omega
  have run (k : ℕ) (bs acc : Bits) (hk : bs.length ≤ k) :
      firstFrame ((bitStep f)^[k] (delimit acc ++ bs)) = bs.foldl f acc := by
    induction k generalizing bs acc with
    | zero =>
      rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk)]
      exact firstFrame_delimit acc []
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      cases bs with
      | nil =>
        simp only [bitStep, afterFrame_delimit, List.isEmpty_nil, ↓reduceIte]
        exact ih [] acc (by simp)
      | cons b bs =>
        simp only [bitStep, afterFrame_delimit, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          firstFrame_delimit, List.headD_cons, List.tail_cons, List.foldl_cons]
        exact ih _ _ (by simpa using hk)
  convert ((polyPack ha hl).comp hi).comp polyFirstFrame using 1
  funext s
  exact (run _ (l s) (a s) (by rw [length_bitEncode_bits, List.length_append]; omega)).symm

private theorem revFast {l : Bits → Bits} (hl : IsPolyTime l) :
    IsPolyTime fun s => (l s).reverse := by
  have h := foldFast (f := fun a b => b :: a) 1
    (polyAppend ((polyHead polyAfterFrame).comp isPolyTime_singleton) polyFirstFrame)
    (by simp) (polyConst []) hl
  convert h using 1
  funext s
  apply List.reverse_injective
  rw [List.reverse_reverse, List.reverse_foldl]

-- Horner's rule starting at the top one bit. The guard is redundant on a run, but
-- bounds the step even on arbitrary states by ensuring the addend fits the accumulator.
private def horner (s : Bits) (b : Bool) : Bits :=
  let y := decodeNat (firstFrame s)
  let z := decodeNat (afterFrame s)
  delimit (firstFrame s) ++ encodeNat (z + z + if b && !decide (z < y) then y else 0)

private theorem hornerBound (s : Bits) (b : Bool) : (horner s b).length ≤ s.length + 4 := by
  have hz := length_normalizeNat_le (afterFrame s)
  rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] at hz
  have h (z y : ℕ) : (z + z + if b && !decide (z < y) then y else 0).size ≤ z.size + 2 := by
    rw [Nat.size_le, pow_add]
    have := Nat.lt_size_self z
    split
    · rename_i he
      simp at he
      omega
    · omega
  have := length_frames s
  have := h (decodeNat (afterFrame s)) (decodeNat (firstFrame s))
  simp only [horner, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  omega

private theorem hornerRun (x y : ℕ) (hx : x ≠ 0) :
    (encodeNat x).reverse.tail.foldl horner (delimit (encodeNat y) ++ encodeNat y) =
      delimit (encodeNat y) ++ encodeNat (x * y) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases h : x / 2 = 0
    · rw [show x = 1 by omega, one_mul]; rfl
    have hn : (encodeNat (x / 2)).reverse ≠ [] := by
      simp [TM2Recursive.encodeNat_eq_cons h]
    rw [TM2Recursive.encodeNat_eq_cons hx, List.reverse_cons, List.tail_append_of_ne_nil hn,
      List.foldl_append, ih _ (by omega) h, List.foldl_cons, List.foldl_nil]
    have hy : y ≤ x / 2 * y := Nat.le_mul_of_pos_left _ (by omega)
    simp only [horner, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
      decide_eq_false (not_lt.mpr hy), Bool.not_false, Bool.and_true, decide_eq_true_eq]
    congr 2
    split
    · conv => rhs; rw [show x = x / 2 + x / 2 + 1 by omega]
      ring
    · conv => rhs; rw [show x = x / 2 + x / 2 by omega]
      ring

private theorem timesFast {f g : Bits → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast fun s => f s * g s := by
  have hy := readFast (polyFirstFrame.comp polyFirstFrame)
  have hz := readFast (polyFirstFrame.comp polyAfterFrame)
  have hb := combine Bool.and (polyHead polyAfterFrame) (polyNotB (ltFast hz hy))
  have hif : Fast fun s => if (afterFrame s).headD false &&
      !decide (decodeNat (afterFrame (firstFrame s)) < decodeNat (firstFrame (firstFrame s)))
      then decodeNat (firstFrame (firstFrame s)) else 0 := by
    simp only [Fast, apply_ite encodeNat]
    exact polyIte hb hy (polyConst _)
  have hs := foldFast (f := horner) 4
    (polyPack (polyFirstFrame.comp polyFirstFrame) (plusFast (plusFast hz hz) hif)) hornerBound
    (polyPack hg hg) ((revFast hf).comp polyTail)
  convert polyIte (hf.comp polyIsEmpty) (polyConst []) (hs.comp polyAfterFrame) using 1
  funext s
  simp only [Function.comp_apply]
  by_cases h : f s = 0
  · simp [h, TM2Recursive.encodeNat_zero]
  · rw [hornerRun _ _ h, afterFrame_delimit, TM2Recursive.encodeNat_eq_cons h]
    simp

/-! ### Indexed summation over raw lists

Consume one frame at each step. Its space pays for any large increase of the running sum.
The extra input `c` is fixed throughout; it carries, e.g., the job whose load is wanted.
-/

private def subtotal (P : ℕ → Bool) (j : ℕ) (ns : List ℕ) : ℕ :=
  ∑ t : Fin ns.length, if P (j + t.val) then ns.get t else 0

private def total (P : Bits → ℕ → Bool) (c x : Bits) : ℕ :=
  subtotal (P c) 0 ((bitDecode (α := List ℕ) x).getD [])

private def countStep (P : Bits → ℕ → Bool) (s : Bits) : Bits :=
  let c := firstFrame s
  let j := decodeNat (firstFrame (afterFrame s))
  let a := decodeNat (firstFrame (afterFrame (afterFrame s)))
  let r := afterFrame (afterFrame (afterFrame s))
  if r.isEmpty then s else
    delimit c ++ (delimit (encodeNat (j + 1)) ++
      (delimit (encodeNat (a + if P c j then decodeNat (firstFrame r) else 0)) ++ afterFrame r))

private theorem countStep_length (P : Bits → ℕ → Bool) (s : Bits) :
    (countStep P s).length ≤ s.length + 12 := by
  have add (x y : Bits) (b : Bool) :
      (decodeNat x + if b then decodeNat y else 0).size ≤ x.length + y.length + 2 := by
    have small (u : Bits) (hu : u.length ≤ x.length + y.length) :
        decodeNat u < 2 ^ (x.length + y.length + 1) := by
      have h := length_normalizeNat_le u
      rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] at h
      exact Nat.size_le.mp (by omega)
    have := small x (by omega)
    have := small y (by omega)
    rw [Nat.size_le, pow_succ]
    split <;> omega
  have inc (x : Bits) : (decodeNat x + 1).size ≤ x.length + 2 := by
    have h := length_normalizeNat_le x
    rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] at h
    have := Nat.size_le.mp h
    rw [Nat.size_le, pow_succ]
    omega
  have := length_frames s
  have := length_frames (afterFrame s)
  have := length_frames (afterFrame (afterFrame s))
  have := length_frames (afterFrame (afterFrame (afterFrame s)))
  have := inc (firstFrame (afterFrame s))
  have := add (firstFrame (afterFrame (afterFrame s)))
    (firstFrame (afterFrame (afterFrame (afterFrame s))))
    (P (firstFrame s) (decodeNat (firstFrame (afterFrame s))))
  simp only [countStep]
  split
  · omega
  · simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
    omega

private theorem countRun (P : Bits → ℕ → Bool) (c : Bits) (k : ℕ) (bs : List Bits) (j a : ℕ)
    (hk : bs.length ≤ k) :
    firstFrame (afterFrame (afterFrame ((countStep P)^[k] (delimit c ++
      (delimit (encodeNat j) ++ (delimit (encodeNat a) ++ (bs.map delimit).flatten)))))) =
      encodeNat (a + subtotal (P c) j (bs.map decodeNat)) := by
  induction k generalizing j a bs with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk)]
    simp [subtotal, -List.append_nil]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases bs with
    | nil =>
      simp only [countStep, afterFrame_delimit, List.map_nil, List.flatten_nil, List.isEmpty_nil,
        ↓reduceIte]
      exact ih [] _ _ (by simp)
    | cons b bs =>
      have ne : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
        apply List.isEmpty_eq_false_iff.mpr
        intro he
        have := congrArg List.length he
        simp [length_delimit] at this
      simp only [List.map_cons, List.flatten_cons, countStep, firstFrame_delimit,
        afterFrame_delimit, ne, Bool.false_eq_true, ↓reduceIte, decode_encodeNat]
      rw [ih _ _ _ (by simpa using hk)]
      simp only [subtotal, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Nat.add_zero,
        List.get_cons_zero, Fin.val_succ, Nat.add_assoc, add_comm 1]
      rfl

private theorem totalFast {P : Bits → ℕ → Bool}
    (hp : IsPolyTime fun s => P (firstFrame s) (decodeNat (afterFrame s)))
    {c x : Bits → Bits} (hc : IsPolyTime c) (hx : IsPolyTime x) :
    Fast fun s => total P (c s) (x s) := by
  have hj := polyAfterFrame.comp polyFirstFrame
  have hr := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have htest : IsPolyTime fun s => P (firstFrame s) (decodeNat (firstFrame (afterFrame s))) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack polyFirstFrame hj).comp hp
  have hval : Fast fun s => if P (firstFrame s) (decodeNat (firstFrame (afterFrame s))) then
      decodeNat (firstFrame (afterFrame (afterFrame (afterFrame s)))) else 0 := by
    simp only [Fast, apply_ite encodeNat]
    exact polyIte htest (readFast (hr.comp polyFirstFrame)) (polyConst _)
  have hs : IsPolyTime (countStep P) :=
    polyIte (hr.comp polyIsEmpty) (polyDecode polyEncode)
      (polyPack polyFirstFrame (polyPack (plusFast (readFast hj) (g := fun _ => 1) (polyConst _))
        (polyPack (plusFast (readFast ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame))
          hval) (hr.comp polyAfterFrame))))
  have hi := hs.iterate 36 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := countStep_length P s
    omega
  have init := polyPack hc
    (polyPack (polyConst (encodeNat 0)) (polyPack (polyConst (encodeNat 0)) hx))
  have out := (((init.comp hi).comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  convert polyIte (hx.comp polyUndelimitBlocksIsSome) out (polyConst []) using 1
  funext s
  simp only [total, decode_list_nat, Function.comp_apply]
  cases he : undelimitBlocks (x s) with
  | none => simp [subtotal, TM2Recursive.encodeNat_zero]
  | some bs =>
    have hb := blocks_length_le he
    rw [blocks_decode_sound he, countRun _ _ _ _ _ _ (by
      rw [length_bitEncode_bits, List.length_append, List.length_append, List.length_append,
        ← blocks_decode_sound he]; omega)]
    simp

/-! ### Scheduling by priorities -/

open UniformMachinesReleaseMakespan (completion IsNonOverlapping)
open MultiprocessorSchedulingSpeedFactors (speed toMultiprocessorScheduling)

private abbrev Inst := UniformMachinesWeightedLateJobsInstance
private abbrev Job (i : Inst) := MultiprocessorScheduling.Task (toMultiprocessorScheduling i.1.1)
private abbrev Mach (i : Inst) := Fin i.1.1.2.1.length

private def units (i : Inst) (t : Job i) := i.1.1.1.get t

private def estimate (i : Inst) (μ : Job i → Mach i) (r : Job i → ℕ) (t : Job i) : ℚ :=
  ((∑ u ∈ Finset.univ.filter (fun u => μ u = μ t ∧ r u ≤ r t), i.1.1.1.get u : ℕ) : ℚ) /
    speed i.1.1 (μ t)

private def passes (i : Inst) (μ : Job i → Mach i) (r : Job i → ℕ) : Prop :=
  ∑ t ∈ Finset.univ.filter (fun t : Job i => (dueDate i t : ℚ) < estimate i μ r t),
    weight i t ≤ i.1.1.2.2

section Schedule

variable {m : ℕ} {i : Inst}

private theorem speedPos (hw : WellFormed m i) (k : Mach i) : 0 < speed i.1.1 k := by
  have h := hw.1.2.2.1 _ (List.get_mem i.1.1.2.1 k)
  exact div_pos (by exact_mod_cast h.1) (by exact_mod_cast h.2)

-- A job starts after all strictly earlier keys on the same machine. Its actual completion
-- is bounded by the estimate, which counts the whole group of tied keys.
private theorem scheduleOf (hw : WellFormed m i) (μ : Job i → Mach i) (r : Job i → ℕ)
    (hp : passes i μ r) : UniformMachinesWeightedLateJobsFeasible i := by
  let key (t : Job i) := toLex (r t, t)
  let prev (t : Job i) := Finset.univ.filter fun u => μ u = μ t ∧ key u < key t
  let work (A : Finset (Job i)) := ∑ u ∈ A, i.1.1.1.get u
  let S (t : Job i) := (work (prev t) : ℚ) / speed i.1.1 (μ t)
  have hc (t : Job i) : completion i.1.1 μ S t =
      (work (insert t (prev t)) : ℚ) / speed i.1.1 (μ t) := by
    have ht : t ∉ prev t := by simp [prev]
    change (work (prev t) : ℚ) / _ + (i.1.1.1.get t : ℚ) / _ = _
    rw [← add_div, add_comm, show work (insert t (prev t)) = i.1.1.1.get t + work (prev t)
      from Finset.sum_insert ht, Nat.cast_add]
  have before (t u : Job i) (he : μ t = μ u) (hlt : key t < key u) :
      completion i.1.1 μ S t ≤ S u := by
    rw [hc, he]
    apply div_le_div_of_nonneg_right _ (speedPos hw (μ u)).le
    apply Nat.cast_le.mpr
    apply Finset.sum_le_sum_of_subset
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hlt⟩
    · obtain ⟨h, h'⟩ := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans he, h'.trans hlt⟩
  refine ⟨μ, S, ?_, fun t => div_nonneg (Nat.cast_nonneg _) (speedPos hw _).le, ?_⟩
  · intro t u htu he
    have hn : key t ≠ key u := fun h => htu (congrArg (fun p => (ofLex p).2) h)
    exact (lt_or_gt_of_ne hn).imp (before t u he) (before u t he.symm)
  · refine le_trans (Finset.sum_le_sum_of_subset ?_) hp
    intro t ht
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.trans_le ?_⟩
    rw [hc]
    apply div_le_div_of_nonneg_right _ (speedPos hw _).le
    apply Nat.cast_le.mpr
    apply Finset.sum_le_sum_of_subset
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · simp
    · obtain ⟨h, h'⟩ := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, Prod.Lex.monotone_fst _ _ h'.le⟩

-- Peel off the last completion on a machine. Every remaining job must have finished
-- by its start, so even schedules with idle time dominate the back-to-back load.
private theorem fitsBy (hw : WellFormed m i) {μ : Job i → Mach i} {S : Job i → ℚ}
    (ho : IsNonOverlapping i.1.1 μ S) (hs : ∀ t, 0 ≤ S t) (k : Mach i)
    (A : Finset (Job i)) (D : ℚ) (hd : 0 ≤ D)
    (ha : ∀ t ∈ A, μ t = k ∧ completion i.1.1 μ S t ≤ D) :
    ((∑ t ∈ A, units i t : ℕ) : ℚ) / speed i.1.1 k ≤ D := by
  induction A using Finset.strongInductionOn generalizing D with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simpa using hd
    obtain ⟨t, ht, hmax⟩ := A.exists_max_image (completion i.1.1 μ S) hA
    obtain ⟨he, hD⟩ := ha t ht
    have hrem : ∀ u ∈ A.erase t, μ u = k ∧ completion i.1.1 μ S u ≤ S t := by
      intro u hu
      obtain ⟨hne, hu⟩ := Finset.mem_erase.mp hu
      have heu := (ha u hu).1
      refine ⟨heu, (ho u t hne (heu.trans he.symm)).resolve_right ?_⟩
      have hp : 0 < (i.1.1.1.get u : ℚ) := by
        exact_mod_cast hw.1.1 _ (List.get_mem i.1.1.1 u)
      have hlt : S u < completion i.1.1 μ S u :=
        lt_add_of_pos_right _ (div_pos hp (speedPos hw (μ u)))
      exact not_le.mpr (hlt.trans_le (hmax u hu))
    have h := ih _ (Finset.erase_ssubset ht) (S t) (hs t) hrem
    rw [← Finset.sum_erase_add _ _ ht, Nat.cast_add, add_div]
    apply le_trans _ hD
    unfold completion
    rw [he]
    exact add_le_add_left h _

private theorem prioritiesOf (hw : WellFormed m i)
    (hf : UniformMachinesWeightedLateJobsFeasible i) :
    ∃ (μ : Job i → Mach i) (r : Job i → ℕ), (∀ t, r t ≤ i.1.1.1.length) ∧ passes i μ r := by
  obtain ⟨μ, S, ho, hs, hcost⟩ := hf
  let C := completion i.1.1 μ S
  let completed (t : Job i) := Finset.univ.filter fun u => C u ≤ C t
  let r (t : Job i) := (completed t).card
  have ord (u t : Job i) (h : r u ≤ r t) : C u ≤ C t := by
    by_contra! hlt
    apply (not_lt.mpr h)
    apply Finset.card_lt_card
    refine ⟨Finset.monotone_filter_right _ (fun _ _ hv => hv.trans hlt.le), fun hsub => ?_⟩
    have hu : u ∈ completed u := by simp [completed]
    exact hlt.not_ge (Finset.mem_filter.mp (hsub hu)).2
  refine ⟨μ, r, fun t => ?_, le_trans (Finset.sum_le_sum_of_subset ?_) hcost⟩
  · exact (Finset.card_le_univ (completed t)).trans_eq (Fintype.card_fin _)
  · intro t ht
    have hC : 0 ≤ C t := add_nonneg (hs t) (div_nonneg (Nat.cast_nonneg _) (speedPos hw _).le)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.trans_le
      (fitsBy hw ho hs (μ t) _ (C t) hC ?_)⟩
    intro u hu
    obtain ⟨he, hr⟩ := (Finset.mem_filter.mp hu).2
    exact ⟨he, ord u t hr⟩

end Schedule

/-! ### The verifier

Any strings define two tables: a missing priority is harmless, and an out-of-range machine
is redirected to machine zero. Only the instance is subject to decoding and format checks.
-/

private def procBits (x : Bits) := firstFrame (firstFrame (firstFrame x))
private def speedBits (x : Bits) := firstFrame (afterFrame (firstFrame (firstFrame x)))
private def dueBits (x : Bits) := afterFrame (firstFrame x)
private def budget (x : Bits) := decodeNat (afterFrame (afterFrame (firstFrame (firstFrame x))))

private def formatOK (m : ℕ) (x : Bits) : Bool :=
  let positive := fun (_ : Bits) (b : Bits) => decide (0 < decodeNat b)
  allF positive [] (procBits x) && frameCountEq (encodeNat m) (speedBits x) &&
    allF (fun _ b => positive [] (firstFrame b) && positive [] (afterFrame b)) [] (speedBits x) &&
    all2 (fun _ _ _ => true) [] (dueBits x) (procBits x) &&
    all2 (fun _ _ _ => true) [] (afterFrame x) (procBits x) &&
    allF positive [] (dueBits x) && allF positive [] (afterFrame x) && decide (0 < budget x)

private def entry (l : Bits) (j : ℕ) := decodeNat (frameAt (encodeNat j) l)

private def machine (m : ℕ) (w : Bits) (j : ℕ) :=
  let k := entry (firstFrame w) j
  if k < m then k else 0

private def priority (w : Bits) (j : ℕ) := entry (afterFrame w) j

private def counts (m : ℕ) (d : Bits) (u : ℕ) : Bool :=
  let w := firstFrame d
  let t := decodeNat (afterFrame d)
  decide (machine m w u = machine m w t) && !decide (priority w t < priority w u)

private def tooLate (m : ℕ) (c : Bits) (t : ℕ) : Bool :=
  let x := firstFrame c
  let w := afterFrame c
  let s := frameAt (encodeNat (machine m w t)) (speedBits x)
  let load := total (counts m) (delimit w ++ encodeNat t) (procBits x)
  decide (entry (dueBits x) t * decodeNat (firstFrame s) < load * decodeNat (afterFrame s))

private def cost (m : ℕ) (x w : Bits) := total (tooLate m) (delimit x ++ w) (afterFrame x)

private def verify (m : ℕ) (q : Bits × Bits) : Bool :=
  (bitDecode (α := Inst) q.1).isSome && formatOK m q.1 && !decide (budget q.1 < cost m q.1 q.2)

private theorem format_spec (m : ℕ) {i : Inst} {x : Bits} (hx : bitDecode x = some i) :
    formatOK m x ↔ WellFormed m i := by
  obtain ⟨h₁, hw⟩ := decode_pair_fields hx
  obtain ⟨h₂, hd⟩ := decode_pair_fields h₁
  obtain ⟨hp, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hs, hk⟩ := decode_pair_fields h₃
  change bitDecode (procBits x) = some i.1.1.1 at hp
  change bitDecode (dueBits x) = some i.1.2 at hd
  change bitDecode (speedBits x) = some i.1.1.2.1 at hs
  change some (budget x) = some i.1.1.2.2 at hk
  have pos {l : List ℕ} {b : Bits} (h : bitDecode b = some l) :
      allF (fun _ a => decide (0 < decodeNat a)) [] b = l.all (fun a => decide (0 < a)) :=
    allF_decode h fun _ _ he => congrArg (fun n => decide (0 < n)) (Option.some.inj he)
  have sz {l : List ℕ} {b : Bits} (h : bitDecode b = some l) :
      all2 (fun _ _ _ => true) [] b (procBits x) = decide (l.length = i.1.1.1.length) := by
    rw [all2_decode (Q := fun _ _ => true) h hp (by intros; rfl)]
    simp
  have sp : allF (fun _ b => decide (0 < decodeNat (firstFrame b)) &&
      decide (0 < decodeNat (afterFrame b))) [] (speedBits x) =
      i.1.1.2.1.all (fun a => decide (0 < a.1) && decide (0 < a.2)) := by
    refine allF_decode hs fun b a h => ?_
    obtain ⟨ha, hb⟩ := decode_pair_fields h
    change some (decodeNat (firstFrame b)) = some a.1 at ha
    change some (decodeNat (afterFrame b)) = some a.2 at hb
    rw [Option.some.inj ha, Option.some.inj hb]
  simp only [formatOK, pos hp, pos hd, pos hw, sz hd, sz hw, sp, Option.some.inj hk,
    frameCountEq_decode hs, decode_encodeNat, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, WellFormed, UniformMachinesReleaseMakespan.WellFormed, and_assoc]

private theorem machineFast (m : ℕ) {w : Bits → Bits} {j : Bits → ℕ}
    (hw : IsPolyTime w) (hj : Fast j) : Fast fun s => machine m (w s) (j s) := by
  have hk := readFast (polyFrameAt hj (hw.comp polyFirstFrame))
  have h := polyIte (ltFast hk (g := fun _ => m) (polyConst _)) hk (polyConst (encodeNat 0))
  convert h using 1
  funext s
  simp only [machine, entry, Function.comp_apply, decide_eq_true_eq]
  exact apply_ite encodeNat _ _ _

private theorem countsFast (m : ℕ) :
    IsPolyTime fun s => counts m (firstFrame s) (decodeNat (afterFrame s)) := by
  have hw := polyFirstFrame.comp polyFirstFrame
  have hu := readFast polyAfterFrame
  have ht := readFast (polyFirstFrame.comp polyAfterFrame)
  have h := combine Bool.and (polyNatEq (machineFast m hw hu) (machineFast m hw ht))
    (polyNotB (polyNatLt (polyFrameAt ht (hw.comp polyAfterFrame))
      (polyFrameAt hu (hw.comp polyAfterFrame))))
  simpa only [Function.comp_def, decode_encodeNat] using! h

private theorem lateFast (m : ℕ) :
    IsPolyTime fun s => tooLate m (firstFrame s) (decodeNat (afterFrame s)) := by
  have hx := polyFirstFrame.comp polyFirstFrame
  have hw := polyFirstFrame.comp polyAfterFrame
  have ht := readFast polyAfterFrame
  have hj := machineFast m hw ht
  have hb := (hx.comp polyFirstFrame).comp polyFirstFrame
  have hs := polyFrameAt hj ((hb.comp polyAfterFrame).comp polyFirstFrame)
  have hl := totalFast (P := counts m) (countsFast m) (polyPack hw ht) (hb.comp polyFirstFrame)
  have hd := readFast (polyFrameAt ht ((hx.comp polyFirstFrame).comp polyAfterFrame))
  exact ltFast (timesFast hd (readFast (hs.comp polyFirstFrame)))
    (timesFast hl (readFast (hs.comp polyAfterFrame)))

private theorem verifyFast (m : ℕ) : IsPolyTime (verify m) := by
  have hd : PolyDecodable Inst := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hb := (hx.comp polyFirstFrame).comp polyFirstFrame
  have hp := hb.comp polyFirstFrame
  have hs := (hb.comp polyAfterFrame).comp polyFirstFrame
  have hk := readFast ((hb.comp polyAfterFrame).comp polyAfterFrame)
  have hcost := totalFast (P := tooLate m) (lateFast m) (polyPack hx hw) (hx.comp polyAfterFrame)
  have hz : Fast fun _ => 0 := polyConst _
  have hpos := ltFast hz (readFast polyAfterFrame)
  have hpair := combine Bool.and (ltFast hz (readFast (polyAfterFrame.comp polyFirstFrame)))
    (ltFast hz (readFast (polyAfterFrame.comp polyAfterFrame)))
  have htrue : IsPolyTime fun _ : Bits => true := polyHead (polyConst [true])
  have hfmt : IsPolyTime fun s => formatOK m (unframeBits (firstFrame s)) := by
    unfold formatOK
    repeat' apply combine Bool.and
    · exact polyAllF hpos (polyConst []) hp
    · exact polyFrameCountEq (polyConst _) hs
    · exact polyAllF hpair (polyConst []) hs
    · exact polyAll2 htrue (polyConst []) ((hx.comp polyFirstFrame).comp polyAfterFrame) hp
    · exact polyAll2 htrue (polyConst []) (hx.comp polyAfterFrame) hp
    · exact polyAllF hpos (polyConst []) ((hx.comp polyFirstFrame).comp polyAfterFrame)
    · exact polyAllF hpos (polyConst []) (hx.comp polyAfterFrame)
    · exact ltFast hz hk
  have h := combine Bool.and (combine Bool.and (hd _ hx) hfmt) (polyNotB (ltFast hk hcost))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  change verify m (unframeBits (firstFrame (delimit (bitEncode q.1) ++ bitEncode q.2)),
    unframeBits (afterFrame (delimit (bitEncode q.1) ++ bitEncode q.2))) = _
  rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]

/-! ### Reading the two sums on decoded data -/

private theorem total_spec {P : Bits → ℕ → Bool} {c x : Bits} {ns : List ℕ} {n : ℕ}
    {q : Fin n → Prop} [DecidablePred q] {v : Fin n → ℕ} (hx : bitDecode x = some ns)
    (hn : ns.length = n) (hv : ∀ t, ns.getD t.val 0 = v t)
    (hp : ∀ t, P c t.val ↔ q t) :
    total P c x = ∑ t ∈ Finset.univ.filter q, v t := by
  subst n
  rw [total, hx, Option.getD_some, subtotal, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  rw [zero_add, if_congr (hp t) _ rfl]
  simpa [List.getD_eq_getElem _ _ t.isLt] using hv t

private theorem atIndex {α : Type} [BitstringEncoding α] {x : Bits} {l : List α}
    (hx : bitDecode x = some l) (k : Fin l.length) :
    bitDecode (frameAt (encodeNat k.val) x) = some (l.get k) := by
  have h := frameAt_decode hx (j := encodeNat k.val) (by rw [decode_encodeNat]; exact k.isLt)
  simpa only [decode_encodeNat, List.get_eq_getElem] using h

private theorem cost_spec {m : ℕ} {i : Inst} {x w : Bits} (hx : bitDecode x = some i)
    (hw : WellFormed m i) {μ : Job i → Mach i} {r : Job i → ℕ}
    (hμ : ∀ t, machine m w t.val = (μ t).val) (hr : ∀ t, priority w t.val = r t) :
    cost m x w ≤ budget x ↔ passes i μ r := by
  obtain ⟨h₁, hwt⟩ := decode_pair_fields hx
  obtain ⟨h₂, hd⟩ := decode_pair_fields h₁
  obtain ⟨hp, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hs, hk⟩ := decode_pair_fields h₃
  change some (budget x) = some i.1.1.2.2 at hk
  rw [Option.some.inj hk]
  unfold cost passes
  apply iff_of_eq
  congr 1
  refine total_spec hwt hw.2.1 (fun _ => rfl) ?_
  intro t
  have hload : total (counts m) (delimit w ++ encodeNat t.val) (procBits x) =
      ∑ u ∈ Finset.univ.filter (fun u => μ u = μ t ∧ r u ≤ r t), units i u := by
    refine total_spec hp rfl (fun u => List.getD_eq_getElem _ _ u.isLt) ?_
    intro u
    simp only [counts, firstFrame_delimit, afterFrame_delimit, decode_encodeNat, hμ u, hμ t,
      hr u, hr t, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      not_lt, Fin.val_inj]
  have hdate : entry (dueBits x) t.val = dueDate i t := by
    have ht : t.val < i.1.2.length := hw.1.2.2.2.symm ▸ t.isLt
    have h := atIndex hd ⟨t.val, ht⟩
    change some (entry (dueBits x) t.val) = some (i.1.2.get ⟨t.val, ht⟩) at h
    rw [Option.some.inj h, dueDate, List.getD_eq_getElem _ _ ht]
    rfl
  obtain ⟨ha, hb⟩ := decode_pair_fields (atIndex hs (μ t))
  let s := frameAt (encodeNat (μ t).val) (speedBits x)
  change some (decodeNat (firstFrame s)) = some (i.1.1.2.1.get (μ t)).1 at ha
  change some (decodeNat (afterFrame s)) = some (i.1.1.2.1.get (μ t)).2 at hb
  have hpos : 0 < ((i.1.1.2.1.get (μ t)).1 : ℚ) := by
    exact_mod_cast (hw.1.2.2.1 _ (List.get_mem _ (μ t))).1
  simp only [tooLate, firstFrame_delimit, afterFrame_delimit, hμ t, hdate, hload,
    decide_eq_true_eq, estimate, speed, div_div_eq_mul_div, lt_div_iff₀ hpos]
  rw [Option.some.inj ha, Option.some.inj hb]
  exact_mod_cast Iff.rfl

private def certificate {i : Inst} (μ : Job i → Mach i) (r : Job i → ℕ) :=
  delimit (bitEncode (List.ofFn fun t => (μ t).val)) ++ bitEncode (List.ofFn r)

private theorem entry_table {n : ℕ} (f : Fin n → ℕ) (j : Fin n) :
    entry (bitEncode (List.ofFn f)) j.val = f j := by
  have h := atIndex (bitDecode_bitEncode (List.ofFn f)) ⟨j.val, by simp⟩
  change some (entry (bitEncode (List.ofFn f)) j.val) = some _ at h
  simpa using Option.some.inj h

private theorem certificate_bound {m : ℕ} {i : Inst} {x : Bits} (hx : bitDecode x = some i)
    (hw : WellFormed m i) (μ : Job i → Mach i) (r : Job i → ℕ) (hr : ∀ t, r t ≤ i.1.1.1.length) :
    (certificate μ r).length ≤ 3 * (x.length + m + 1) * (2 * (x.length + m + 1) + 1) + 1 := by
  have hn : i.1.1.1.length ≤ x.length := by
    apply (decoded_fst_list_length_le (decode_pair_fields (decode_pair_fields hx).1).1).trans
    have := length_frames (firstFrame x)
    have := length_frames x
    omega
  let N := x.length + m + 1
  have bound (f : Job i → ℕ) (h : ∀ t, f t < N) :
      (bitEncode (List.ofFn f)).length ≤ N * (2 * N + 1) := by
    apply bounded_nat_list_encode_length_le
    · rw [List.length_ofFn]
      change i.1.1.1.length ≤ N
      unfold N
      omega
    · simpa only [List.mem_ofFn, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
        using h
  have br := bound r fun t => by unfold N; have := hr t; omega
  have bm := bound (fun t => (μ t).val) fun t => by
    have h := (μ t).isLt.trans_eq hw.1.2.1
    unfold N
    omega
  rw [certificate, List.length_append, length_delimit, mul_assoc 3]
  exact (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 bm) 1) br).trans
    (show 2 * (N * (2 * N + 1)) + 1 + N * (2 * N + 1) ≤ 3 * (N * (2 * N + 1)) + 1 by omega)

/-- **UNIFORM PARALLEL MACHINE SCHEDULING, weighted number of late jobs (`Qm||Σw_iU_i`), belongs
to NP for every fixed number `m ≥ 1` of machines.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem uniformMachinesWeightedLateJobs_mem_NP (m : ℕ) (hm : 1 ≤ m) :
    uniformMachinesWeightedLateJobsDec m ∈ Cslib.Complexity.NP := by
  classical
  let N := Polynomial.X + Polynomial.C m + 1
  refine ⟨3 * N * (2 * N + 1) + 1, verify m, verifyFast m, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [uniformMachinesWeightedLateJobsDec, hx, verify]
  | some i =>
    simp only [uniformMachinesWeightedLateJobsDec, hx, decide_eq_true_eq, verify,
      Option.isSome_some, Bool.true_and, Bool.and_eq_true, format_spec m hx,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨μ, r, hr, hp⟩ := prioritiesOf hw hf
      refine ⟨certificate μ r, ?_, hw, (cost_spec hx hw (μ := μ) (r := r) ?_ ?_).mpr hp⟩
      · simpa [N] using certificate_bound hx hw μ r hr
      · intro t
        have h := (μ t).isLt.trans_eq hw.1.2.1
        simp only [machine, certificate, firstFrame_delimit, entry_table, h, ↓reduceIte]
      · intro t
        simp only [priority, certificate, afterFrame_delimit, entry_table]
    · rintro ⟨w, -, hw, hcost⟩
      have ok (t : Job i) : machine m w t.val < i.1.1.2.1.length := by
        rw [hw.1.2.1]
        simp only [machine]
        split <;> omega
      let μ (t : Job i) : Mach i := ⟨_, ok t⟩
      let r (t : Job i) := priority w t.val
      exact ⟨hw, scheduleOf hw μ r ((cost_spec hx hw (fun _ => rfl) (fun _ => rfl)).mp hcost)⟩

end MetaMathlibExt.Complexity.NPComplete.UniformMachinesWeightedLateJobs
