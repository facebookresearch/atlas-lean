/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopMaximumLatenessDefs

import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdgesMemNP
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.NatArith
import Mathlib.Data.List.OfFn

/-!
# OPEN SHOP O2||Lmax belongs to NP

`twoProcessorOpenShopMaximumLateness_mem_NP` proves membership in NP using the two
binary starting times of each job as a certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopMaximumLateness

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding Decoded FrameLoop
open Cslib.Complexity.PolyTimeKit
open TwoProcessorFlowShopMaximumLateness
  (TwoProcessorFlowShopMaximumLatenessInstance Job time₁ time₂ dueDate WellFormed)
open Cslib.Complexity.FramedCNF

local notation "Inst" => TwoProcessorFlowShopMaximumLatenessInstance

private abbrev Times := ℕ × ℕ
private abbrev JobData := ℕ × ℕ × ℕ

private def localDataOK (bound : Times) (j : JobData) (s : Times) : Bool :=
  decide ((s.1 + j.1 ≤ s.2 ∨ s.2 + j.2.1 ≤ s.1) ∧
    s.1 + j.1 + bound.2 ≤ j.2.2 + bound.1 ∧
    s.2 + j.2.1 + bound.2 ≤ j.2.2 + bound.1)

private def apartDataOK (a b : JobData × Times) : Bool :=
  decide ((a.2.1 + a.1.1 ≤ b.2.1 ∨ b.2.1 + b.1.1 ≤ a.2.1) ∧
    (a.2.2 + a.1.2.1 ≤ b.2.2 ∨ b.2.2 + b.1.2.1 ≤ a.2.2))

private theorem apartDataOK_symm {a b : JobData × Times} (h : apartDataOK a b = true) :
    apartDataOK b a = true := by
  simpa only [apartDataOK, decide_eq_true_eq, or_comm] using h

private def check (i : Inst) (times : List Times) : Prop :=
  i.1.length = times.length ∧
    (∀ a ∈ i.1.zip times, localDataOK i.2 a.1 a.2 = true) ∧
    (i.1.zip times).Pairwise (fun a b => apartDataOK a b = true)

private theorem checkPoly : DecodedInputTests.Checks
    (fun z : Inst × List Times => check z.1 z.2) := by
  have h : Readable (fun z : Inst × List Times => z) := .input
  have rows : Readable (fun z : Inst × List Times => z.1.1.zip z.2) := by
    -- The raw zip expects canonical encodings, including for noncanonical input payloads.
    obtain ⟨C, hC, hc⟩ := Decodable.canon (α := Inst × List Times)
    have hz : PolyRaw (fun z : Inst × List Times => z.1.1.zip z.2) :=
      ((PolyRaw.fst.comp PolyRaw.fst).pair PolyRaw.snd).comp PolyRaw.zip
    obtain ⟨Z, hZ, hz⟩ := hz
    refine ⟨_, hC.comp hZ, fun s z hs => ?_⟩
    rw [Function.comp_apply, hc s z hs, hz, bitDecode_bitEncode]
  unfold check
  apply Test.and (Test.eq h.fst.fst.len h.snd.len)
  apply Test.and
  · apply Test.all rows
    have row : Readable (fun z : (Inst × List Times) × JobData × Times => z.2) :=
      Readable.input.snd
    have a := row.snd.fst.add row.fst.fst
    have b := row.snd.snd.add row.fst.snd.fst
    have due := row.fst.snd.snd.add h.fst.snd.fst.lift
    simp only [localDataOK, decide_eq_true_eq]
    apply Test.and ((Test.le a row.snd.snd).or (Test.le b row.snd.fst))
    exact (Test.le (a.add h.fst.snd.snd.lift) due).and (Test.le (b.add h.fst.snd.snd.lift) due)
  · apply MinimumSpanningTreeDeletingKEdges.Reads.pairwise rows
    have pair : Readable (fun z : (JobData × Times) × JobData × Times => z) := .input
    have a := pair.fst
    have b := pair.snd
    simp only [apartDataOK, decide_eq_true_eq]
    exact ((Test.le (a.snd.fst.add a.fst.fst) b.snd.fst).or
      (Test.le (b.snd.fst.add b.fst.fst) a.snd.fst)).and
      ((Test.le (a.snd.snd.add a.fst.snd.fst) b.snd.snd).or
        (Test.le (b.snd.snd.add b.fst.snd.fst) a.snd.snd))

private def start (i : Inst) (times : List Times) (hlen : i.1.length = times.length)
    (j : Job i) : Times :=
  times[j.val]'(hlen ▸ j.isLt)

private theorem zip_length (i : Inst) (times : List Times) (hlen : i.1.length = times.length) :
    (i.1.zip times).length = i.1.length := by
  simp [List.length_zip, ← hlen]

private theorem zip_lt (i : Inst) (times : List Times) (hlen : i.1.length = times.length)
    (n : ℕ) (h : n < i.1.length) : n < (i.1.zip times).length := by
  rw [zip_length i times hlen]
  exact h

private theorem zip_get (i : Inst) (times : List Times) (hlen : i.1.length = times.length)
    (j : Job i) :
    (i.1.zip times)[j.val]'(zip_lt i times hlen _ j.isLt) =
      (i.1.get j, start i times hlen j) := by
  simp [start]

private theorem rows_iff (i : Inst) (times : List Times) (hlen : i.1.length = times.length) :
    ((∀ a ∈ i.1.zip times, localDataOK i.2 a.1 a.2 = true) ∧
      (i.1.zip times).Pairwise (fun a b => apartDataOK a b = true)) ↔
    (∀ j, localDataOK i.2 (i.1.get j) (start i times hlen j) = true) ∧
      ∀ j k : Job i, j ≠ k →
        apartDataOK (i.1.get j, start i times hlen j)
          (i.1.get k, start i times hlen k) = true := by
  rw [List.pairwise_iff_getElem]
  constructor
  · rintro ⟨hl, ha⟩
    refine ⟨fun j => ?_, fun j k hjk => ?_⟩
    · simpa only [zip_get i times hlen j] using
        hl _ (List.getElem_mem (l := i.1.zip times) (zip_lt i times hlen _ j.isLt))
    · have compare : ∀ (a b : Job i), a < b →
          apartDataOK (i.1.get a, start i times hlen a)
            (i.1.get b, start i times hlen b) = true := by
        intro a b hab
        simpa only [zip_get i times hlen a, zip_get i times hlen b] using
          ha a.val b.val (zip_lt i times hlen _ a.isLt)
            (zip_lt i times hlen _ b.isLt) hab
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · exact compare j k hlt
      · exact apartDataOK_symm (compare k j hgt)
  · rintro ⟨hl, ha⟩
    refine ⟨?_, ?_⟩
    · intro a hm
      obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hm
      let j : Job i := ⟨n, by simpa only [zip_length i times hlen] using hn⟩
      rw [show (i.1.zip times)[n] = _ from zip_get i times hlen j]
      exact hl j
    · intro n m hn hm hlt
      let j : Job i := ⟨n, by simpa only [zip_length i times hlen] using hn⟩
      let k : Job i := ⟨m, by simpa only [zip_length i times hlen] using hm⟩
      rw [show (i.1.zip times)[n] = _ from zip_get i times hlen j,
        show (i.1.zip times)[m] = _ from zip_get i times hlen k]
      exact ha j k (ne_of_lt hlt)

/-- **OPEN SHOP O2||Lmax belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem twoProcessorOpenShopMaximumLateness_mem_NP :
    twoProcessorOpenShopMaximumLatenessDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have ht := polyDecodable_prod hn hn
  refine DecodedInputTests.mem_NP_of_checks (good := TwoProcessorOpenShopMaximumLatenessFeasible)
    (check := check) (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn ht)) ht)
    (polyDecodable_list ht) (Polynomial.X * (6 * (Polynomial.X + 2) + 3))
    (fun x => ?_) checkPoly (fun i times hok => ?_) ?_
  · cases hx : bitDecode (α := Inst) x <;>
      simp [twoProcessorOpenShopMaximumLatenessDec, WellFormed, hx]
  · obtain ⟨hlen, hlocal, hapart⟩ := hok
    obtain ⟨hl, ha⟩ := (rows_iff i times hlen).mp ⟨hlocal, hapart⟩
    simp only [localDataOK, decide_eq_true_eq] at hl
    simp only [apartDataOK, decide_eq_true_eq] at ha
    exact ⟨fun j => (start i times hlen j).1, fun j => (start i times hlen j).2,
      fun j k hjk => (ha j k hjk).1, fun j k hjk => (ha j k hjk).2,
      fun j => (hl j).1, fun j => (hl j).2⟩
  · rintro x i hx ⟨s₁, s₂, hm₁, hm₂, ho, hl⟩
    let times : List Times := List.ofFn fun j : Job i => (s₁ j, s₂ j)
    have hlen : i.1.length = times.length := by simp [times]
    have hstart (j : Job i) : start i times hlen j = (s₁ j, s₂ j) := by
      simp [start, times]
    refine ⟨times, ⟨hlen, (rows_iff i times hlen).mpr ?_⟩, ?_⟩
    · refine ⟨fun j => ?_, fun j k hjk => ?_⟩
      · simpa only [hstart, localDataOK, decide_eq_true_eq, time₁, time₂, dueDate] using
          (show _ ∧ _ ∧ _ from ⟨ho j, (hl j).1, (hl j).2⟩)
      · simpa only [hstart, apartDataOK, decide_eq_true_eq, time₁, time₂] using
          And.intro (hm₁ j k hjk) (hm₂ j k hjk)
    · have hcount := decoded_fst_list_length_le hx
      obtain ⟨hj, hb⟩ := decode_pair_fields hx
      have hy : i.2.1.size ≤ x.length + 1 := by
        have hs := length_normalizeNat_le (firstFrame (afterFrame x))
        rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat,
          Option.some.inj (decode_pair_fields hb).1] at hs
        have := length_frames (afterFrame x)
        have := length_frames x
        exact hs.trans (by omega)
      have hd := sum_le_of_decode (fun a : JobData => a.2.2.size) (by
        intro p a ha
        obtain ⟨_, _, rfl, -, hr⟩ := decoded_pair_parts ha
        obtain ⟨_, d, rfl, -, hd⟩ := decoded_pair_parts hr
        have hs := length_normalizeNat_le d
        rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat,
          Option.some.inj hd] at hs
        exact hs.trans (by simp only [List.length_append, length_delimit]; omega)) hj
      have hshort : (bitEncode times).length ≤ listSize x.length (3 * (x.length + 2) + 1) := by
        refine list_bound (hlen ▸ hcount) ?_
        intro a ha
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
        have hm : (dueDate i j).size ∈ i.1.map (fun a => a.2.2.size) :=
          List.mem_map_of_mem (List.get_mem _ _)
        have hdj := (List.le_sum_of_mem hm).trans hd
        have hs := size_add_le (dueDate i j) i.2.1
        obtain ⟨h₁, h₂⟩ := hl j
        have hs₁ := Nat.size_le_size (show s₁ j ≤ dueDate i j + i.2.1 by omega)
        have hs₂ := Nat.size_le_size (show s₂ j ≤ dueDate i j + i.2.1 by omega)
        have := length_frames x
        simp only [BinaryNatEncoding.bitEncode_pair_nat_length]
        omega
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      exact hshort.trans (Nat.mul_le_mul_left x.length (by omega))

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopMaximumLateness
