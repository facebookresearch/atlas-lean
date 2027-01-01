/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# SEQUENCING TO MINIMIZE TOTAL COMPLETION TIME WITH RELEASE TIMES belongs to NP

The verifier takes a list of natural start times, one per task in input order. It checks that
all task lengths and the bound `K` are positive, each start respects its release time, the sum
of completion times is at most `K`, and the execution intervals of distinct tasks are disjoint.
Positive lengths ensure that disjoint intervals have distinct start times.

For a well-formed instance with a feasible one-processor schedule, the list of that schedule's
start times passes the check. Each start is at most `K`, so this list encodes in at most
`n (2 n + 1)` bits, where `n` is the length of the canonical instance encoding.

Source: certificate and verifier derived here, for the problem stated in
`TotalCompletionTimeWithReleaseTimesDefs` (M. R. Garey and D. S. Johnson, *Computers and
Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS4]
(not read; unverified); J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker, "Complexity of machine
scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362,
doi:10.1016/S0167-5060(08)70743-X, Theorem 4(a) (not read; unverified)).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimes

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- An entry pairs the input task (length, release time) with its proposed start time.
private abbrev Entry := (ℕ × ℕ) × ℕ

private def nonOverlap (p q : Entry) : Bool :=
  decide (p.2 + p.1.1 ≤ q.2) || decide (q.2 + q.1.1 ≤ p.2)

private def check (i : TotalCompletionTimeWithReleaseTimesInstance) (starts : List ℕ) : Bool :=
  let jobs := i.1.zip starts
  decide (starts.length = i.1.length) &&
    (i.1.all (fun t => decide (0 < t.1)) && decide (0 < i.2)) &&
    (jobs.all fun p => decide (p.1.2 ≤ p.2)) &&
    decide ((jobs.map fun p => p.2 + p.1.1).sum ≤ i.2) &&
    decide (jobs.Pairwise fun p q => nonOverlap p q = true)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck :
    PolyRaw (fun z : TotalCompletionTimeWithReleaseTimesInstance × List ℕ => check z.1 z.2) := by
  have hz : PolyRaw (fun z : TotalCompletionTimeWithReleaseTimesInstance × List ℕ =>
      z.1.1.zip z.2) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.snd) PolyRaw.zip
  unfold check
  refine PolyRaw.and_comp ?_ (PolyRaw.listPairwise (R := fun _ => nonOverlap) hz ?_)
  · fun_prop
  · unfold nonOverlap
    fun_prop

private theorem check_ofFn (i : TotalCompletionTimeWithReleaseTimesInstance) (σ : Task i → ℕ) :
    check i (List.ofFn σ) = true ↔ WellFormed i ∧
      SequencingToMinimizeWeightedTardiness.IsOneProcessorSchedule (taskLength i) σ ∧
      (∀ t, releaseTime i t ≤ σ t) ∧ ∑ t, (σ t + taskLength i t) ≤ i.2 := by
  have hz : i.1.zip (List.ofFn σ) = List.ofFn (fun t : Task i => (i.1.get t, σ t)) := by
    refine List.ext_getElem (by simp) fun k hk hk' => ?_
    simp
  simp only [check, hz, List.length_ofFn, decide_true, Bool.true_and, Bool.and_eq_true,
    List.all_eq_true, List.forall_mem_ofFn_iff, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
    List.pairwise_ofFn, nonOverlap, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨hw, hrel⟩, hsum⟩, hpairs⟩
    have hdisj (t u : Task i) (hne : t ≠ u) :
        σ t + taskLength i t ≤ σ u ∨ σ u + taskLength i u ≤ σ t := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact hpairs h
      · exact (hpairs h).symm
    refine ⟨hw, ⟨?_, ?_⟩, hrel, hsum⟩
    · intro t u heq
      by_contra hne
      have ht : 0 < taskLength i t := hw.1 _ (List.get_mem _ t)
      have hu : 0 < taskLength i u := hw.1 _ (List.get_mem _ u)
      have := hdisj t u hne
      omega
    · intro t u hlt
      exact (hdisj u t (ne_of_apply_ne σ hlt.ne)).resolve_right (by omega)
  · rintro ⟨hw, hsched, hrel, hsum⟩
    refine ⟨⟨⟨hw, hrel⟩, hsum⟩, ?_⟩
    intro t u htu
    rcases lt_or_gt_of_ne (hsched.1.ne htu.ne) with h | h
    · exact .inl (hsched.2 u t h)
    · exact .inr (hsched.2 t u h)

private theorem check_sound (i : TotalCompletionTimeWithReleaseTimesInstance) (starts : List ℕ)
    (h : check i starts = true) : WellFormed i ∧ TotalCompletionTimeWithReleaseTimesFeasible i := by
  have hlen : starts.length = i.1.length := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    exact h.1
  rw [← List.ofFn_get starts, List.ofFn_congr hlen, check_ofFn] at h
  exact ⟨h.1, _, h.2⟩

private theorem length_starts_le {i : TotalCompletionTimeWithReleaseTimesInstance} {σ : Task i → ℕ}
    (hsum : ∑ t, (σ t + taskLength i t) ≤ i.2) :
    (bitEncode (List.ofFn σ)).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  refine (PolyRaw.length_encode_list_le _ (bitEncode i).length ?_).trans ?_
  · rw [List.forall_mem_ofFn_iff]
    intro t
    have ht : σ t + taskLength i t ≤ i.2 :=
      (Finset.single_le_sum (f := fun u => σ u + taskLength i u)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans hsum
    exact (PolyRaw.length_encode_nat_mono ((Nat.le_add_right _ _).trans ht)).trans
      (PolyRaw.length_encode_snd_le i)
  · rw [List.length_ofFn]
    exact Nat.mul_le_mul_right _ ((PolyRaw.length_le_encode_list i.1).trans
      (PolyRaw.length_encode_fst_le i))

/-- **SEQUENCING TO MINIMIZE TOTAL COMPLETION TIME WITH RELEASE TIMES belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem totalCompletionTimeWithReleaseTimes_mem_NP :
    totalCompletionTimeWithReleaseTimesDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw
    (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat)
    (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (P := fun i => WellFormed i ∧ TotalCompletionTimeWithReleaseTimesFeasible i)
    (fun x => ?_) polyCheck check_sound (Polynomial.X * (2 * Polynomial.X + 1)) ?_
  · cases hx : bitDecode (α := TotalCompletionTimeWithReleaseTimesInstance) x <;>
      simp [totalCompletionTimeWithReleaseTimesDec, hx]
  · rintro i ⟨hw, σ, hsched, hrel, hsum⟩
    refine ⟨List.ofFn σ, (check_ofFn i σ).mpr ⟨hw, hsched, hrel, hsum⟩, ?_⟩
    simpa using length_starts_le hsum

end MetaMathlibExt.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimes
