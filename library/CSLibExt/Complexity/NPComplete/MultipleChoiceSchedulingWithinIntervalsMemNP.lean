/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervalsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.NisanWigderson.SeedList.Prims
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.NatPair
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# MULTIPLE CHOICE SCHEDULING WITHIN INTERVALS belongs to NP

A certificate lists, for each task `t` in order, a starting time `s(t)` and a list of Booleans
that marks, among all tasks, those running at time `s(t)`. The check `check i T` asks that the
instance is well formed, that each task starts inside one of its permissible intervals, and that
the marks of each task `j` cover every task `t` with `s(t) ≤ s(j) < s(t) + l` while marking at
most `m` tasks. Checking the starting times suffices: a task running at a time `u` starts no
later than the latest start `s(j)` of a task running at `u` and ends after `u ≥ s(j)`, so it is
running at `s(j)`, and no more tasks run at `u` than at `s(j)` (`card_le_of_starts`). Starting
times are only compared, never enumerated, so the certificate stays short when the intervals are
long.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed feasible instance,
  and a well-formed instance with feasible starting times `s` passes the certificate of `s`,
  which has at most `10 (|x| + 1)²` bits on an encoding `x` (`length_certificateOf_le`).
* `checkPoly`: decoded addition and comparison test the intervals. Two equal-length zips
  pair each task with its proposed start and each mark with the start it refers to. Counting
  the true bits in a mark list tests capacity.
* `multipleChoiceSchedulingWithinIntervals_mem_NP`: MULTIPLE CHOICE SCHEDULING WITHIN INTERVALS
  belongs to NP.

`card_filter_getElem` is `List.count_ofFn` read on a list's entries.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervals

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.NisanWigderson.SeedList (polyCountTrue length_countTrue)
open DecodedInputTests

/-! ### Counting tasks -/

private theorem card_filter_getElem {n : ℕ} (B : List Bool) (hB : B.length = n) :
    (Finset.univ.filter fun t : Fin n => B[t.1]'(hB ▸ t.2) = true).card = B.count true := by
  subst hB
  rw [← List.count_ofFn, List.ofFn_getElem]

-- At most as many tasks run at any time `u` as at the latest start of a task running at `u`.
private theorem card_le_of_starts {n l m : ℕ} (s : Fin n → ℕ)
    (h : ∀ j, (Finset.univ.filter fun t => s t ≤ s j ∧ s j < s t + l).card ≤ m) (u : ℕ) :
    (Finset.univ.filter fun t => s t ≤ u ∧ u < s t + l).card ≤ m := by
  rcases (Finset.univ.filter fun t => s t ≤ u ∧ u < s t + l).eq_empty_or_nonempty with hR | hR
  · rw [hR]
    exact Nat.zero_le _
  · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image _ s hR
    refine le_trans (Finset.card_le_card fun t ht => ?_) (h j)
    have hjt := hmax t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ht ⊢
    omega

/-! ### The check on decoded instances -/

/-- The certificate: for each task, in order, its starting time `s` and the list of Booleans that
marks the tasks running at time `s`. -/
private abbrev Certificate := List (ℕ × List Bool)

-- A task with starting time `s'` runs at time `s`: `s' ≤ s < s' + l`.
private def runsAt (l s' s : ℕ) : Bool := decide (s' ≤ s) && !decide (s' + l ≤ s)

private theorem runsAt_eq_true {l s' s : ℕ} : runsAt l s' s = true ↔ s' ≤ s ∧ s < s' + l := by
  simp only [runsAt, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not]
  omega

-- Every permissible interval `(a, b)` has `a + l ≤ b`.
private def wellFormedB (i : MultipleChoiceSchedulingWithinIntervalsInstance) : Bool :=
  i.2.2.all fun C => C.all fun I => decide (I.1 + i.2.1 ≤ I.2)

-- A task of length `l` with permissible intervals `C` that starts at `s` starts inside one of them.
private def placed (l : ℕ) (C : List (ℕ × ℕ)) (s : ℕ) : Bool :=
  C.any fun I => decide (I.1 ≤ s) && decide (s + l ≤ I.2)

-- The marks `e.2` of a certificate entry `e` cover every task of `T` running at time `e.1` and
-- mark at most `m` tasks.
private def capOk (m l : ℕ) (T : Certificate) (e : ℕ × List Bool) : Bool :=
  !decide (m < e.2.count true) &&
    (decide (e.2.length = T.length) && (e.2.zip T).all fun q => q.1 || !runsAt l q.2.1 e.1)

/-- The check of a certificate against a decoded instance. -/
private def check (i : MultipleChoiceSchedulingWithinIntervalsInstance) (T : Certificate) : Bool :=
  wellFormedB i &&
    (decide (i.2.2.length = T.length) && (i.2.2.zip T).all fun p => placed i.2.1 p.1 p.2.1) &&
      T.all (capOk i.1 i.2.1 T)

private theorem getElem_zip_mem {α β : Type} {xs : List α} {ys : List β} {k : ℕ}
    (hx : k < xs.length) (hy : k < ys.length) : (xs[k], ys[k]) ∈ xs.zip ys := by
  have hk : k < (xs.zip ys).length := by simp [hx, hy]
  have := List.getElem_mem hk
  rwa [List.getElem_zip] at this

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {i : MultipleChoiceSchedulingWithinIntervalsInstance}
    {T : Certificate} (h : check i T = true) :
    WellFormed i ∧ MultipleChoiceSchedulingWithinIntervalsFeasible i := by
  obtain ⟨m, l, C⟩ := i
  simp only [check, wellFormedB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hwf, hlen, hplace⟩, hcap⟩ := h
  have hT (t : Fin C.length) : t.1 < T.length := lt_of_lt_of_eq t.2 hlen
  refine ⟨hwf, fun t => (T[t.1]'(hT t)).1, card_le_of_starts _ fun j => ?_, fun t => ?_⟩
  · have he := hcap _ (List.getElem_mem (hT j))
    simp only [capOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      decide_eq_true_eq, List.all_eq_true] at he
    obtain ⟨hcount, hBlen, hmarks⟩ := he
    have hB : (T[j.1]'(hT j)).2.length = C.length := hBlen.trans hlen.symm
    rw [← card_filter_getElem _ hB] at hcount
    refine le_trans (Finset.card_le_card fun t ht => ?_) hcount
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    have hq := hmarks _ (getElem_zip_mem (lt_of_lt_of_eq t.2 hB.symm) (hT t))
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hq
    rcases hq with hq | hq
    · exact hq
    · rw [← Bool.not_eq_true, runsAt_eq_true] at hq
      exact absurd ht hq
  · have hp := hplace _ (getElem_zip_mem t.2 (hT t))
    simp only [placed, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact hp

-- The certificate of starting times `s`: each task's starting time and the marks of the tasks
-- running at it.
private def certificateOf (l : ℕ) {n : ℕ} (s : Fin n → ℕ) : Certificate :=
  List.ofFn fun j => (s j, List.ofFn fun t => runsAt l (s t) (s j))

/-- **Completeness.** A well-formed instance with feasible starting times `s` passes the
certificate of `s`. -/
private theorem check_complete {i : MultipleChoiceSchedulingWithinIntervalsInstance}
    (hw : WellFormed i) {s : Fin i.2.2.length → ℕ}
    (hcap : ∀ u : ℕ, (Finset.univ.filter fun t => s t ≤ u ∧ u < s t + i.2.1).card ≤ i.1)
    (hplace : ∀ t : Fin i.2.2.length, ∃ I ∈ i.2.2[t], I.1 ≤ s t ∧ s t + i.2.1 ≤ I.2) :
    check i (certificateOf i.2.1 s) = true := by
  obtain ⟨m, l, C⟩ := i
  simp only [check, wellFormedB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨hw, by simp [certificateOf], fun p hp => ?_⟩, fun e he => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hkC : k < C.length := by simp at hk; omega
    obtain ⟨I, hI, h₁, h₂⟩ := hplace ⟨k, hkC⟩
    simp only [List.getElem_zip, certificateOf, List.getElem_ofFn, placed, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨I, hI, h₁, h₂⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    simp only [capOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      decide_eq_true_eq, List.all_eq_true]
    refine ⟨?_, by simp [certificateOf], fun q hq => ?_⟩
    · rw [List.count_ofFn]
      refine le_trans (le_of_eq (congrArg Finset.card (Finset.filter_congr fun t _ => ?_)))
        (hcap (s j))
      exact runsAt_eq_true
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
      simp only [List.getElem_zip, certificateOf, List.getElem_ofFn, Bool.or_not_self]

/-! ### Polynomial-time tests on decoded inputs -/

private theorem checkPoly : Checks (fun z : MultipleChoiceSchedulingWithinIntervalsInstance ×
    Certificate => check z.1 z.2 = true) := by
  let Z := MultipleChoiceSchedulingWithinIntervalsInstance × Certificate
  have h := Reads.self (α := Z)
  have hl := h.fst.snd.fst
  have hC := h.fst.snd.snd
  have hT := h.snd
  simp only [check, wellFormedB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  apply Checks.and
  · apply Checks.and
    · apply Checks.all hC
      apply Checks.all Reads.self.snd
      exact Decoded.Reads.le (Decoded.Reads.add Reads.self.snd.fst hl.lift.lift) Reads.self.snd.snd
    · have hp := BusRouting.Reads.zip hC hT (p := fun z C e => placed z.1.2.1 C e.1 = true) (by
        simp only [placed, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        apply Checks.any Reads.self.snd.fst
        apply Checks.and (Decoded.Reads.le Reads.self.snd.fst Reads.self.fst.snd.snd.fst)
        exact Decoded.Reads.le (Decoded.Reads.add Reads.self.fst.snd.snd.fst hl.lift.lift)
          Reads.self.snd.snd)
      simpa only [List.forall₂_iff_zip, Prod.forall] using! hp
  apply Checks.all hT
  have he := (Reads.self (α := Z × ℕ × List Bool)).snd
  simp only [capOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true]
  apply Checks.and
  · have hc : Reads (fun z : Z × ℕ × List Bool => z.2.2.count true) := by
      obtain ⟨F, hF, hd⟩ := he.snd
      refine ⟨_, hF.comp (polyDecodeThen (polyCountTrue.comp polyLengthBinary) []), ?_⟩
      intro s z hs
      simp only [Function.comp_apply, hd hs, Option.elim_some, length_countTrue]
      exact bitDecode_bitEncode _
    exact (Checks.lt h.fst.fst.lift hc).not
  · have hm := BusRouting.Reads.zip he.snd hT.lift
      (p := fun z b e => (b || !runsAt z.1.1.2.1 e.1 z.2.1) = true) (by
        have ht := (Reads.self (α := (Z × ℕ × List Bool) × Bool × ℕ × List Bool)).snd
        simp only [Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, runsAt_eq_true]
        apply Checks.or
        · obtain ⟨F, hF, hd⟩ := ht.fst
          exact ⟨_, polyHead hF, fun hs => by rw [bool_eq_of_decode (hd hs)]; rfl⟩
        · apply Checks.not
          apply Checks.and (Decoded.Reads.le ht.snd.fst he.fst.lift)
          exact Checks.lt he.fst.lift (Decoded.Reads.add ht.snd.fst hl.lift.lift))
    simpa only [List.forall₂_iff_zip, Prod.forall] using! hm

/-! ### The certificate is short -/

-- Every right endpoint of a decoded list of interval lists is at most one bit longer than the bit
-- string it is decoded from.
private theorem size_snd_le {x : List Bool} {C : List (List (ℕ × ℕ))}
    (hx : bitDecode x = some C) {Ct : List (ℕ × ℕ)} (hCt : Ct ∈ C) {I : ℕ × ℕ} (hI : I ∈ Ct) :
    I.2.size ≤ x.length + 1 := by
  have h₁ : ∀ (b : List Bool) (J : ℕ × ℕ), bitDecode b = some J → J.2.size - 1 ≤ b.length := by
    intro b J hb
    have h := NatPair.decoded_payload_length_le hb
    simp only [BinaryNatEncoding.length_encodeNat] at h
    omega
  have h₂ : ∀ (b : List Bool) (D : List (ℕ × ℕ)), bitDecode b = some D →
      (D.map fun J => J.2.size - 1).sum ≤ b.length :=
    fun b D hb => sum_le_of_decode _ h₁ hb
  have h₃ := sum_le_of_decode _ h₂ hx
  have h₄ : I.2.size - 1 ≤ (Ct.map fun J => J.2.size - 1).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hI)
  have h₅ : (Ct.map fun J => J.2.size - 1).sum ≤
      (C.map fun D => (D.map fun J => J.2.size - 1).sum).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (f := fun D => (D.map fun J => J.2.size - 1).sum) hCt)
  omega

/-- **The certificate is short.** The certificate of starting times that place every task inside
one of its permissible intervals is at most `10 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificateOf_le {x : List Bool}
    {i : MultipleChoiceSchedulingWithinIntervalsInstance} (hx : bitDecode x = some i)
    {s : Fin i.2.2.length → ℕ}
    (hplace : ∀ t : Fin i.2.2.length, ∃ I ∈ i.2.2[t], I.1 ≤ s t ∧ s t + i.2.1 ≤ I.2) :
    (bitEncode (certificateOf i.2.1 s)).length ≤ 10 * (x.length + 1) ^ 2 := by
  obtain ⟨m, l, C⟩ := i
  obtain ⟨Mp, r, rfl, -, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Lp, Cp, rfl, -, hC⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  have hn : C.length ≤ Cp.length := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hC
  have hsize : ∀ e ∈ certificateOf l s, (bitEncode e).length ≤
      2 * (Cp.length + 1) + 1 + 3 * C.length := by
    intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    obtain ⟨I, hI, -, hle⟩ := hplace j
    have hs := (Nat.size_le_size (by omega : s j ≤ I.2)).trans
      (size_snd_le hC (List.getElem_mem _) hI)
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode, length_bitEncode_bits,
      List.length_ofFn]
    omega
  have h := length_bitEncode_list_le hsize
  rw [show (certificateOf l s).length = C.length from List.length_ofFn] at h
  refine h.trans ((Nat.mul_le_mul hn (show _ ≤ 10 * Cp.length + 7 by omega)).trans ?_)
  calc
    _ ≤ 10 * (Cp.length + 1) ^ 2 := by nlinarith
    _ ≤ _ := by gcongr; simp only [List.length_append]; omega

/-- **MULTIPLE CHOICE SCHEDULING WITHIN INTERVALS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem multipleChoiceSchedulingWithinIntervals_mem_NP :
    multipleChoiceSchedulingWithinIntervalsDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_checks
    (good := fun i => WellFormed i ∧ MultipleChoiceSchedulingWithinIntervalsFeasible i)
    (check := fun i T => check i T = true)
    (fun _ h => h.comp Decodable.isSome) (fun _ h => h.comp Decodable.isSome)
    (Polynomial.C 10 * (Polynomial.X + 1) ^ 2) (fun x => ?_) checkPoly (fun _ _ => check_sound) ?_
  · cases hx : bitDecode (α := MultipleChoiceSchedulingWithinIntervalsInstance) x <;>
      simp [multipleChoiceSchedulingWithinIntervalsDec, hx]
  · rintro x i hx ⟨hw, s, hcap, hplace⟩
    exact ⟨certificateOf i.2.1 s, check_complete hw hcap hplace,
      by simpa using length_certificateOf_le hx hplace⟩

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervals
