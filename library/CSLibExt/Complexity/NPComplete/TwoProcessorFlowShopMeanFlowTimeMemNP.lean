/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopMeanFlowTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# TWO-PROCESSOR FLOW-SHOP MEAN FLOW TIME belongs to NP

For two processors, a positive bound `K` and two tasks per job, `accepts` checks a schedule
with one pair of start times per job and a natural-number slack. Each job must finish its first
task before or at the start of its second. On each processor, different jobs must not overlap
and must have distinct start times, even for tasks of length zero. The completion times on the
second processor plus the slack must sum to `K`.

A passing certificate gives a well-formed instance and a feasible schedule (`accepts_sound`).
Conversely, for a well-formed instance with a feasible schedule, the sum bound and processor order
bound every start time by `K`. Thus `accepts_complete` constructs an accepted certificate of encoded
length at most `20 (n + 1)²`, where `n` is the length of the canonical instance encoding.
`mem_NP_of_polyRaw` handles decoding and composes this polynomial with a bound on the length of
the canonical encoding.

The former bit-string verifier used helpers from these modules:

* normalization, counting and summation from `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`;
* the size of a decoded number from
  `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`;
* the encoding length of a list from
  `CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.Certificate`.
-/

-- Credits for the former normalization helpers replaced by `polyCanonical_list`:
-- From `KAnonymityMemNP` (`natStep`).
-- From `KAnonymityMemNP` (`natFinish`).
-- From `KAnonymityMemNP` (`scan_nat_aux`).
-- From `KAnonymityMemNP` (`scan_nat`).
-- The one-level form of `canonRows` of `KAnonymityMemNP`.
-- Adapted from `KAnonymityMemNP` (`polyMap2`).
-- Adapted from `KAnonymityMemNP` (`map2_enc2`).
-- Adapted from `KAnonymityMemNP` (`canon_iff`).
-- Credits for the former multiplicity test replaced by pairwise checks with `PolyRaw.all_comp`:
-- From `KAnonymityMemNP` (`countCheck_frames`).
-- Adapted from `KAnonymityMemNP` (`canon_iff`).
-- Credits for the former summation helpers replaced by `PolyRaw.listSum`:
-- Adapted from `KAnonymityMemNP` (`guard`).
-- Adapted from `KAnonymityMemNP` (`guard_iff`).
-- Adapted from `KAnonymityMemNP` (`polyGuard`).
-- Credits for the old bounds replaced by `PolyRaw.length_encode_snd_le` and
-- `PolyRaw.length_encode_list_le`, respectively:
-- From `ConjunctiveBooleanQueryMemNP` (`size_decodeNat_le`).
-- From `PermutationConsensusBlockMedian/Internal/Certificate` (`list_encode_le`).

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMeanFlowTime

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The certificate: the start times `[σ₀(j), σ₁(j)]` of every job `j`, and the slack of the
bound. -/
private abbrev Certificate := List (List ℕ) × ℕ

/-- Check that there are two processors, a positive bound, two tasks per job and one pair of
start times per job. Check processor order, distinct starts and non-overlap on each processor,
and equality of the sum of second-task completion times plus the slack to the bound. -/
private def accepts (i : ℕ × List (List ℕ) × ℕ) (c : Certificate) : Bool :=
  let jobs := i.2.1
  let indices := List.range jobs.length
  let start := fun p j => (c.1.getD j []).getD p 0
  let finish := fun p j => start p j + (jobs.getD j []).getD p 0
  decide (i.1 = 2) && decide (0 < i.2.2) && jobs.all (fun row => decide (row.length = 2)) &&
    decide (c.1.length = jobs.length) && c.1.all (fun row => decide (row.length = 2)) &&
    indices.all (fun j => decide (finish 0 j ≤ start 1 j)) &&
    (List.range 2).all (fun p => indices.all fun j => indices.all fun k =>
      decide (j = k) || (!decide (start p j = start p k) &&
        (decide (finish p j ≤ start p k) || decide (finish p k ≤ start p j)))) &&
    decide ((indices.map (finish 1)).sum + c.2 = i.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

/-- Checking the schedule and slack on decoded pairs is raw polynomial-time. -/
private theorem polyAccepts :
    PolyRaw (fun z : (ℕ × List (List ℕ) × ℕ) × Certificate => accepts z.1 z.2) := by
  simp only [accepts]
  fun_prop

/-- A passing certificate gives a well-formed instance with a feasible schedule. -/
private theorem accepts_sound {i : ℕ × List (List ℕ) × ℕ} {c : Certificate}
    (h : accepts i c = true) : WellFormed i ∧ TwoProcessorFlowShopMeanFlowTimeFeasible i := by
  obtain ⟨m, jobs, K⟩ := i
  obtain ⟨S, s⟩ := c
  simp only [accepts, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, List.mem_range, and_assoc] at h
  obtain ⟨rfl, hK, hjobs, -, -, hflow, hpairs, hsum⟩ := h
  refine ⟨⟨⟨by simp, hjobs, hK⟩, rfl⟩, fun p j => (S.getD j []).getD p 0, ?_, ?_, ?_, ?_⟩
  · intro p j k heq
    by_contra hne
    exact ((hpairs p p.isLt j j.isLt k k.isLt).resolve_left (Fin.val_ne_of_ne hne)).1 heq
  · intro p j k hne
    exact ((hpairs p p.isLt j j.isLt k k.isLt).resolve_left (Fin.val_ne_of_ne hne)).2
  · rintro ⟨p, hp⟩ h j
    change p + 1 < 2 at h
    have : p = 0 := by omega
    subst p
    exact hflow j j.isLt
  · intro p hp
    have hp1 : p.1 = 1 := by simpa using hp
    change ∑ j : Fin jobs.length, ((S.getD j []).getD p.1 0 + (jobs.getD j []).getD p.1 0) ≤ K
    rw [hp1]
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range] at hsum
    exact Nat.le_of_add_right_le hsum.le

/-- A well-formed instance with a feasible schedule has an accepted certificate of encoded
length at most `20 (n + 1)²`, where `n` is the canonical encoding length of the instance. -/
private theorem accepts_complete {i : ℕ × List (List ℕ) × ℕ} (hw : WellFormed i)
    (hf : TwoProcessorFlowShopMeanFlowTimeFeasible i) :
    ∃ c : Certificate, accepts i c = true ∧
      (bitEncode c).length ≤ 20 * ((bitEncode i).length + 1) ^ 2 := by
  obtain ⟨m, jobs, K⟩ := i
  obtain ⟨⟨-, hjobs, hK⟩, h2⟩ := hw
  change m = 2 at h2
  subst h2
  obtain ⟨σ, hinj, hsep, hflow, hsum⟩ := hf
  have hsum1 := hsum 1 rfl
  let S := List.ofFn fun j : Fin jobs.length => [σ 0 j, σ 1 j]
  have hSlen : S.length = jobs.length := List.length_ofFn
  have hσ (p : Fin 2) (j : Fin jobs.length) : (S.getD j []).getD p 0 = σ p j := by
    rw [List.getD_eq_getElem S [] (by rw [hSlen]; exact j.isLt)]
    simp only [S, List.getElem_ofFn]
    fin_cases p <;> rfl
  let total := ((List.range jobs.length).map fun j =>
    (S.getD j []).getD 1 0 + (jobs.getD j []).getD 1 0).sum
  have htotal : total ≤ K := by
    unfold total
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hsum1
    rw [← hσ 1 j]
    rfl
  refine ⟨(S, K - total), ?_, ?_⟩
  · simp only [accepts, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, List.mem_range, and_assoc]
    refine ⟨trivial, hK, hjobs, hSlen, ?_, ?_, ?_, Nat.add_sub_of_le htotal⟩
    · intro row hr
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      rfl
    · intro j hj
      have h := hflow 0 (by simp) ⟨j, hj⟩
      simp only [← hσ] at h
      exact h
    · intro p hp j hj k hk
      by_cases h : j = k
      · exact Or.inl h
      have hne : (⟨j, hj⟩ : Fin jobs.length) ≠ ⟨k, hk⟩ := fun e => h (congrArg Fin.val e)
      have hs := hsep ⟨p, hp⟩ ⟨j, hj⟩ ⟨k, hk⟩ hne
      have hd := (hinj ⟨p, hp⟩).ne hne
      simp only [← hσ] at hd hs
      exact Or.inr ⟨hd, hs⟩
  · -- Each start time is at most the corresponding second-task completion time.
    have hstart (j : Fin jobs.length) : σ 0 j ≤ K ∧ σ 1 j ≤ K := by
      have h1 := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hsum1
      have h01 := hflow 0 (by simp) j
      have h1' : σ 1 j ≤ K := Nat.le_of_add_right_le h1
      exact ⟨(Nat.le_of_add_right_le h01).trans h1', h1'⟩
    let n := (bitEncode (2, jobs, K)).length
    have hrest := PolyRaw.length_encode_snd_le (2, jobs, K)
    have hn : jobs.length ≤ n := (PolyRaw.length_le_encode_list jobs).trans
      ((PolyRaw.length_encode_fst_le (jobs, K)).trans hrest)
    have hKb : (bitEncode K).length ≤ n := (PolyRaw.length_encode_snd_le (jobs, K)).trans hrest
    have hrow : ∀ row ∈ S, (bitEncode row).length ≤ 2 * (2 * n + 1) := by
      intro row hr
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      apply PolyRaw.length_encode_list_le _ n
      intro a ha
      apply le_trans (PolyRaw.length_encode_nat_mono (b := K) _) hKb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact (hstart j).1
      · exact (hstart j).2
    have hSb := (PolyRaw.length_encode_list_le S _ hrow).trans
      (Nat.mul_le_mul_right _ (hSlen.le.trans hn))
    have hs := (PolyRaw.length_encode_nat_mono (Nat.sub_le K total)).trans hKb
    rw [PolyRaw.length_encode_prod]
    change 2 * (bitEncode S).length + 1 + (bitEncode (K - total)).length ≤ 20 * (n + 1) ^ 2
    nlinarith only [hSb, hs]

/-! ### Membership in NP -/

/-- **TWO-PROCESSOR FLOW-SHOP MEAN FLOW TIME belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
theorem twoProcessorFlowShopMeanFlowTime_mem_NP :
    twoProcessorFlowShopMeanFlowTimeDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ TwoProcessorFlowShopMeanFlowTimeFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hc polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hd polyDecodable_nat))
    (polyCanonical_prod hc polyCanonical_nat) (polyDecodable_prod hd polyDecodable_nat)
    (fun x => ?_) polyAccepts (fun _ _ h => accepts_sound h)
    (Polynomial.C 20 * (Polynomial.X + 1) ^ 2) ?_
  · cases hx : bitDecode (α := ℕ × List (List ℕ) × ℕ) x <;>
      simp [twoProcessorFlowShopMeanFlowTimeDec, hx]
  · intro i hP
    obtain ⟨c, hc, hlen⟩ := accepts_complete hP.1 hP.2
    exact ⟨c, hc, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMeanFlowTime
