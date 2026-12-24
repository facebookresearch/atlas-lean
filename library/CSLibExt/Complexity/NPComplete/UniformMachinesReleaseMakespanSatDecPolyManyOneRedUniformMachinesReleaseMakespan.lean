/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UniformMachinesReleaseMakespanDefs

import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Data.Finset.Max

/-!
# SAT reduces to uniform parallel machine scheduling with release dates

`satDec_polyManyOneRed_uniformMachinesReleaseMakespan` reduces through PARTITION. It doubles
the weights, discards zero entries, and uses the original sum as the makespan bound. Two
machines have unit speed, any other machine needs more than the bound for even one job,
and all release dates are zero.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UniformMachinesReleaseMakespan

open BitstringEncoding ComplexityTheory Partition Computability Finset
open MultiprocessorSchedulingSpeedFactors (speed)
open Cslib.CookLevin
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)

private def speeds (m d : ℕ) : List (ℕ × ℕ) :=
  (1, 1) :: (1, 1) :: List.replicate (m - 2) (1, 2 * d + 1)

private def schedulingInstance (m : ℕ) (xs : List ℕ) (d : ℕ) :
    UniformMachinesReleaseMakespanInstance :=
  ((xs, speeds m d, d), List.replicate xs.length 0)

private theorem speed_schedulingInstance (m : ℕ) (xs : List ℕ) (d : ℕ)
    (p : Fin (speeds m d).length) :
    speed (schedulingInstance m xs d).1 p =
      if p.val < 2 then 1 else 1 / (2 * (d : ℚ) + 1) := by
  change (((speeds m d).get p).1 : ℚ) / ((speeds m d).get p).2 = _
  rcases p with ⟨(_ | _ | k), hk⟩ <;>
    simp [speeds, List.get_eq_getElem, Nat.cast_mul, Nat.cast_add]

private theorem wellFormed_schedulingInstance (m : ℕ) (xs : List ℕ) (d : ℕ)
    (hm : 2 ≤ m) (hx : ∀ a ∈ xs, 0 < a) : WellFormed m (schedulingInstance m xs d) := by
  refine ⟨hx, ?_, ?_, by simp [schedulingInstance]⟩
  · change (speeds m d).length = m
    simp [speeds]
    omega
  · intro s hs
    change s ∈ speeds m d at hs
    simp only [speeds, List.mem_cons, List.mem_replicate] at hs
    rcases hs with rfl | rfl | ⟨_, rfl⟩ <;> simp

-- Remove the latest job and bound the remaining work by its start time.
private theorem sum_durations_le {ι : Type} (s : Finset ι)
    (start duration : ι → ℚ) (finish : ℚ)
    (hstart : ∀ i ∈ s, 0 ≤ start i) (hpos : ∀ i ∈ s, 0 < duration i)
    (hfinish : ∀ i ∈ s, start i + duration i ≤ finish) (hbound : 0 ≤ finish)
    (hdisjoint : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      start i + duration i ≤ start j ∨ start j + duration j ≤ start i) :
    ∑ i ∈ s, duration i ≤ finish := by
  classical
  revert hstart hpos hfinish hbound hdisjoint
  induction s using Finset.strongInductionOn generalizing finish with
  | _ s ih =>
    intro hstart hpos hfinish hbound hdisjoint
    by_cases hs : s.Nonempty
    · obtain ⟨j, hj, hmax⟩ := s.exists_max_image start hs
      have hsub := erase_subset j s
      have hb := ih (s.erase j) (erase_ssubset hj) (start j)
        (fun i hi => hstart i (hsub hi)) (fun i hi => hpos i (hsub hi))
        (fun i hi => by
          have h := hdisjoint i (hsub hi) j hj (ne_of_mem_erase hi)
          rcases h with h | h
          · exact h
          · linarith [hmax i (hsub hi), hpos j hj])
        (hstart j hj) (fun i hi k hk => hdisjoint i (hsub hi) k (hsub hk))
      rw [← sum_erase_add _ _ hj]
      linarith [hfinish j hj]
    · simpa [Finset.not_nonempty_iff_eq_empty.mp hs] using hbound

private theorem feasible_iff_partition (m : ℕ) (xs : List ℕ) (d : ℕ)
    (hx : ∀ a ∈ xs, 0 < a) (ht : xs.sum = 2 * d) :
    UniformMachinesReleaseMakespanFeasible (schedulingInstance m xs d) ↔
      ∃ ys : List ℕ, ys.Sublist xs ∧ ys.sum = d := by
  classical
  have hindices := List.exists_sublist_map_sum_eq_iff (List.finRange xs.length)
    (List.nodup_finRange _) xs.get d
  rw [← List.ofFn_eq_map, List.ofFn_get] at hindices
  rw [hindices]
  let i := schedulingInstance m xs d
  let p (j : Fin xs.length) : ℕ := xs.get j
  have hp (j : Fin xs.length) : 0 < p j := hx _ (List.get_mem xs j)
  let rate (k : Fin (speeds m d).length) : ℚ := speed i.1 k
  have speed_eq (k : Fin (speeds m d).length) :
      rate k = if k.val < 2 then 1 else 1 / (2 * (d : ℚ) + 1) :=
    speed_schedulingInstance m xs d k
  let finish (μ : Fin xs.length → Fin (speeds m d).length) (S : Fin xs.length → ℚ)
      (j : Fin xs.length) := S j + (p j : ℚ) / rate (μ j)
  let releaseAt (j : Fin xs.length) : ℚ := release i j
  have release_zero (j : Fin xs.length) : releaseAt j = 0 := by
    simp [releaseAt, release, i, schedulingInstance, List.getD_eq_getElem?_getD]
  have hsum : ∑ j, p j = 2 * d := (Fin.sum_univ_getElem xs).trans ht
  change (∃ μ : Fin xs.length → Fin (speeds m d).length, ∃ S : Fin xs.length → ℚ,
    (∀ j k : Fin xs.length, j ≠ k → μ j = μ k → finish μ S j ≤ S k ∨ finish μ S k ≤ S j) ∧
    ∀ j : Fin xs.length, releaseAt j ≤ S j ∧ finish μ S j ≤ (d : ℚ)) ↔ _
  simp only [release_zero]
  constructor
  · rintro ⟨μ, S, hsep, htimes⟩
    have hstart (j : Fin xs.length) : 0 ≤ S j := (htimes j).1
    have hfast (j : Fin xs.length) : (μ j).val < 2 := by
      by_contra h
      have hc := (htimes j).2
      change S j + (p j : ℚ) / rate (μ j) ≤ (d : ℚ) at hc
      rw [speed_eq, ite_eq_right h, div_div_eq_mul_div, div_one] at hc
      have hjob : (1 : ℚ) ≤ p j := by exact_mod_cast (show 1 ≤ p j from hp j)
      have := mul_le_mul_of_nonneg_right hjob (show (0 : ℚ) ≤ 2 * (d : ℚ) + 1 by positivity)
      linarith [hstart j, show (0 : ℚ) ≤ (d : ℚ) by positivity]
    have hcompletion (j : Fin xs.length) : finish μ S j = S j + (p j : ℚ) := by
      change S j + (p j : ℚ) / rate (μ j) = _
      rw [speed_eq, ite_eq_left (hfast j), div_one]
    have hload (s : Finset (Fin xs.length))
        (hs : ∀ j ∈ s, ∀ k ∈ s, μ j = μ k) : ∑ j ∈ s, p j ≤ d := by
      have h := sum_durations_le s S (fun j => (p j : ℚ)) d
        (fun j _ => hstart j) (fun j _ => by exact_mod_cast hp j)
        (fun j _ => by simpa only [hcompletion] using (htimes j).2) (by positivity)
        (fun j hj k hk hne => by
          simpa only [hcompletion] using hsep j k hne (hs j hj k hk))
      exact_mod_cast h
    let s : Finset (Fin xs.length) := univ.filter (fun j => (μ j).val = 0)
    have hzero (j : Fin xs.length) : j ∈ s ↔ (μ j).val = 0 := by simp [s]
    have hleft := hload s (fun j hj k hk => Fin.ext ((hzero j).mp hj |>.trans
      ((hzero k).mp hk).symm))
    have hright := hload sᶜ (fun j hj k hk => by
      apply Fin.ext
      have hj' := mt (hzero j).mpr (mem_compl.mp hj)
      have hk' := mt (hzero k).mpr (mem_compl.mp hk)
      have := hfast j
      have := hfast k
      omega)
    have htotal := (sum_add_sum_compl s p).trans hsum
    refine ⟨s, by simp, ?_⟩
    change ∑ j ∈ s, p j = d
    omega
  · rintro ⟨s, -, hs⟩
    change ∑ j ∈ s, p j = d at hs
    have htotal := (sum_add_sum_compl s p).trans hsum
    have hcompl : ∑ j ∈ sᶜ, p j = d := by omega
    let μ (j : Fin xs.length) : Fin (speeds m d).length :=
      ⟨if j ∈ s then 0 else 1, by
        simp only [speeds, List.length_cons, List.length_replicate]
        split <;> omega⟩
    let earlier (j : Fin xs.length) := univ.filter (fun k => μ k = μ j ∧ k < j)
    let S (j : Fin xs.length) : ℚ := (∑ k ∈ earlier j, p k : ℕ)
    have hfast (j : Fin xs.length) : (μ j).val < 2 := by
      change (if j ∈ s then 0 else 1) < 2
      split <;> decide
    have hfinish (j : Fin xs.length) :
        finish μ S j = ((∑ k ∈ insert j (earlier j), p k : ℕ) : ℚ) := by
      change S j + (p j : ℚ) / rate (μ j) = _
      rw [speed_eq, ite_eq_left (hfast j), div_one, sum_insert (by simp [earlier]), Nat.cast_add]
      exact add_comm _ _
    have hbefore {j k : Fin xs.length} (hjk : j < k) (heq : μ j = μ k) :
        finish μ S j ≤ S k := by
      rw [hfinish]
      change ((∑ a ∈ insert j (earlier j), p a : ℕ) : ℚ) ≤
        ((∑ a ∈ earlier k, p a : ℕ) : ℚ)
      exact_mod_cast (sum_le_sum_of_subset (s := insert j (earlier j)) (t := earlier k)
        (f := p) (by
          intro a ha
          simp only [earlier, mem_insert, mem_filter, mem_univ, true_and] at ha ⊢
          rcases ha with rfl | ⟨ha, hlt⟩
          · exact ⟨heq, hjk⟩
          · exact ⟨ha.trans heq, hlt.trans hjk⟩))
    refine ⟨μ, S, ?_, fun j => ⟨by dsimp [S]; positivity, ?_⟩⟩
    · intro j k hne heq
      exact (lt_or_gt_of_ne hne).imp (fun h => hbefore h heq) (fun h => hbefore h heq.symm)
    · rw [hfinish]
      have sameSide (a : Fin xs.length) (ha : a ∈ insert j (earlier j)) :
          a ∈ s ↔ j ∈ s := by
        have heq : μ a = μ j := by
          rcases mem_insert.mp ha with rfl | ha
          · rfl
          · exact (mem_filter.mp ha).2.1
        have hv := congrArg Fin.val heq
        by_cases hj : j ∈ s <;> by_cases ha : a ∈ s <;> simp_all [μ]
      have hle : ∑ k ∈ insert j (earlier j), p k ≤ d := by
        by_cases hj : j ∈ s
        · rw [← hs]
          exact sum_le_sum_of_subset (fun a ha => (sameSide a ha).mpr hj)
        · rw [← hcompl]
          exact sum_le_sum_of_subset (fun a ha => mem_compl.mpr (mt (sameSide a ha).mp hj))
      exact_mod_cast hle

private theorem sum_filter_positive (xs : List ℕ) :
    (xs.filter (fun a => a != 0)).sum = xs.sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => by_cases h : a = 0 <;> simp [h, ih]

private theorem positive_sublist_sum (xs : List ℕ) (d : ℕ) :
    (∃ ys : List ℕ, ys.Sublist (xs.filter (fun a => a != 0)) ∧ ys.sum = d) ↔
      ∃ ys : List ℕ, ys.Sublist xs ∧ ys.sum = d := by
  constructor
  · rintro ⟨ys, hy, rfl⟩
    exact ⟨ys, hy.trans List.filter_sublist, rfl⟩
  · rintro ⟨ys, hy, rfl⟩
    exact ⟨_, hy.filter _, sum_filter_positive ys⟩

private def positiveFrames : List Bool → List Bool :=
  blocks [] (fun b => [true, b]) (fun last => if last.isSome then [false] else [])

private theorem positiveFrames_encode (xs : List ℕ) :
    positiveFrames (bitEncode xs) = bitEncode (xs.filter (fun a => a != 0)) := by
  have frame (p : List Bool) : p.flatMap (fun b => [true, b]) ++ [false] = delimit p := by
    induction p <;> simp_all [delimit]
  induction xs with
  | nil =>
    change blocks _ _ _ [] = []
    exact blocks_nil _ _ _
  | cons a xs ih =>
    rw [bitEncode_cons]
    unfold positiveFrames at ih ⊢
    rw [blocks_frame, ih]
    change (encodeNat a).flatMap _ ++ _ ++ _ = _
    by_cases ha : a = 0
    · subst a
      simp [show encodeNat 0 = [] from rfl]
    · have hn : encodeNat a ≠ [] := mt Cslib.Complexity.Karp.Emit3.encodeNat_eq_nil.mp ha
      have ho : (encodeNat a).getLast?.isSome = true := by
        cases he : encodeNat a with
        | nil => exact (hn he).elim
        | cons => simp
      simp [ha, ho, frame, bitEncode_cons]

private def slowFrames (n : ℕ) (denom : List Bool) : List Bool :=
  (List.replicate n (delimit (delimit (bitEncode (1 : ℕ)) ++ denom))).flatten

private theorem poly_slowFrames (n : ℕ) {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => slowFrames n (f x)) := by
  induction n with
  | zero => exact polyConst []
  | succ n ih =>
    simpa only [slowFrames, List.replicate_succ, List.flatten_cons, Function.comp_apply] using
      polyAppend ((polyAppend (polyConst (delimit (bitEncode (1 : ℕ)))) hf).comp polyDelimit) ih

private theorem encode_speeds (m d : ℕ) :
    bitEncode (speeds m d) = bitEncode ([(1, 1), (1, 1)] : List (ℕ × ℕ)) ++
      slowFrames (m - 2) (bitEncode (2 * d + 1)) := by
  have h (n : ℕ) :
      bitEncode (List.replicate n ((1, 2 * d + 1) : ℕ × ℕ)) =
        slowFrames n (bitEncode (2 * d + 1)) := by
    rw [bitEncode_eq_flatMap, List.flatMap_def, List.map_replicate]
    rfl
  simp [speeds, bitEncode_cons, h, List.append_assoc,
    show bitEncode ([] : List (ℕ × ℕ)) = [] from rfl]

private def packSchedule (m : ℕ) (x : List Bool) : List Bool :=
  let d := firstFrame x
  let work := positiveFrames (afterFrame x)
  let rates := bitEncode ([(1, 1), (1, 1)] : List (ℕ × ℕ)) ++
    slowFrames (m - 2) (true :: d)
  delimit (delimit work ++ (delimit rates ++ d)) ++ marks [false] work

private theorem poly_packSchedule (m : ℕ) : IsPolyTime (packSchedule m) := by
  have hw : IsPolyTime (fun x => positiveFrames (afterFrame x)) :=
    polyAfterFrame.comp (polyBlocks _ _ _)
  have hden : IsPolyTime (fun x => true :: firstFrame x) :=
    polyAppend (polyConst [true]) polyFirstFrame
  have hrates := polyAppend (polyConst (bitEncode ([(1, 1), (1, 1)] : List (ℕ × ℕ))))
    (poly_slowFrames (m - 2) hden)
  exact polyPack (polyPack hw (polyPack hrates polyFirstFrame)) (hw.comp (polyBlocks _ _ _))

private theorem packSchedule_encode (m : ℕ) (xs : List ℕ) (d : ℕ) :
    packSchedule m (Cslib.Complexity.Karp.encodeSS xs d) =
      bitEncode (schedulingInstance m (xs.filter (fun a => a != 0)) d) := by
  have he : Cslib.Complexity.Karp.encodeSS xs d = delimit (bitEncode d) ++ bitEncode xs := by
    rw [bitEncode_eq_flatMap]
    rfl
  have zeros (ys : List ℕ) :
      marks [false] (bitEncode ys) = bitEncode (List.replicate ys.length (0 : ℕ)) := by
    change marks [false] ((ys.map bitEncode).map delimit).flatten = _
    rw [marks_frames, List.length_map, bitEncode_eq_flatMap, List.flatMap_def,
      List.map_replicate]
    rfl
  rw [he]
  simp only [packSchedule, firstFrame_delimit, afterFrame_delimit, positiveFrames_encode, zeros]
  have hd : true :: bitEncode d = bitEncode (2 * d + 1) :=
    (Cslib.Complexity.Karp.Emit3.encodeNat_bit1 d).symm
  rw [hd, ← encode_speeds m d]
  rfl

/-- **SAT reduces to UNIFORM PARALLEL MACHINE SCHEDULING with release dates (`Qm|r_i|C_max`) for
every fixed number `m ≥ 2` of machines.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust, class "Parallel machine problems without
preemption"; Lenstra, Rinnooy Kan and Brucker (1977), Theorem 3(a); Garey and Johnson (1979),
[SS8]. -/
public theorem satDec_polyManyOneRed_uniformMachinesReleaseMakespan (m : ℕ) (hm : 2 ≤ m) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (uniformMachinesReleaseMakespanDec m) := by
  refine (partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans ?_
  let accepts (x : List Bool) := (bitDecode (α := List ℕ) x).isSome
  have ha : IsPolyTime accepts :=
    polyDecodable_list polyDecodable_nat (fun x => x) (polyDecode polyEncode)
  refine ⟨_, polyIte ha (MembershipMachine.isPolyTime_reduceToSubsetSum.comp
    (poly_packSchedule m)) (polyConst []), ?_⟩
  intro x
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    have hbad : uniformMachinesReleaseMakespanDec m [] = false := rfl
    simp [partitionDec, accepts, hx, hbad]
  | some xs =>
    let ys := xs.map (· * 2)
    let zs := ys.filter (fun a => a != 0)
    have hp : ∀ a ∈ zs, 0 < a := by
      intro a ha
      simpa [zs, Nat.pos_iff_ne_zero] using (List.mem_filter.mp ha).2
    have hsum : zs.sum = 2 * xs.sum := by
      change (ys.filter (fun a => a != 0)).sum = _
      rw [sum_filter_positive]
      simpa [ys, Nat.mul_comm] using List.sum_map_mul_right xs id 2
    rw [Bool.eq_iff_iff]
    simp only [partitionDec, accepts, hx, Option.isSome_some, ↓reduceIte, Function.comp_apply,
      reduceToSubsetSum, packSchedule_encode, uniformMachinesReleaseMakespanDec,
      bitDecode_bitEncode, decide_eq_true_eq]
    change PartitionFeasible xs ↔ WellFormed m (schedulingInstance m zs xs.sum) ∧
      UniformMachinesReleaseMakespanFeasible (schedulingInstance m zs xs.sum)
    rw [and_iff_right (wellFormed_schedulingInstance _ _ _ hm hp),
      feasible_iff_partition _ _ _ hp hsum, positive_sublist_sum]
    exact feasible_iff_doubled_sublist xs

end MetaMathlibExt.Complexity.NPComplete.UniformMachinesReleaseMakespan
