/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.NatArith
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Perm.Subperm

/-!
# TOTAL TARDINESS belongs to NP

For a list of `n` jobs and a bound `K`, the verifier checks that the proposed order has length
`n`, contains every job index, and has total tardiness at most `K`. The elapsed time and the
total tardiness start at zero. After `k` steps each needs at most the encoded length of the job
list plus `2k` bits, even for repeated or out-of-range indices.

A feasible order gives an accepted certificate. Its encoding is as long as that of `List.range n`,
which the verifier can generate in polynomial time from the instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TotalTardiness

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (size_add_le)

-- The two additions in a step each cost at most one extra bit; subtraction cannot increase size.
private theorem state_size (jobs : List (ℕ × ℕ)) (order : List ℕ) :
    let s := order.foldl (TardinessStep jobs) (0, 0)
    max s.1.size s.2.size ≤ (bitEncode jobs).length + 2 * order.length := by
  induction order using List.reverseRecOn with
  | nil => simp
  | append_singleton order j ih =>
    let s := order.foldl (TardinessStep jobs) (0, 0)
    let job := jobs.getD j (0, 0)
    have hp : job.1.size ≤ (bitEncode jobs).length := by
      have h := PolyRaw.length_encode_getD_le jobs j (0, 0)
      simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode, Nat.size_zero] at h
      unfold job
      omega
    have ht := size_add_le s.1 job.1
    have hx := Nat.size_le_size (Nat.sub_le (s.1 + job.1) job.2)
    have hs := size_add_le s.2 (s.1 + job.1 - job.2)
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, TardinessStep]
    simp only [s, job] at hp ht hx hs
    omega

private theorem polyValue :
    PolyRaw (fun z : TotalTardinessInstance × List ℕ => TotalTardinessValue z.1.1 z.2) := by
  unfold TotalTardinessValue
  apply PolyRaw.snd_comp
  refine PolyRaw.foldl_ctx (α := TotalTardinessInstance × List ℕ) (β := ℕ) (γ := ℕ × ℕ)
    (f := fun p => TardinessStep p.1.1.1 p.2.1 p.2.2)
    (PolyRaw.const (0, 0)) PolyRaw.snd ?_ (Polynomial.C 6 * Polynomial.X + 1) ?_
  · unfold TardinessStep
    fun_prop
  · rintro ⟨⟨jobs, K⟩, order⟩ j
    change (bitEncode ((order.take j).foldl (TardinessStep jobs) (0, 0))).length ≤ _
    have h := state_size jobs (order.take j)
    have hl := (List.length_take_le' j order).trans (PolyRaw.length_le_encode_list order)
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    omega

private def check (i : TotalTardinessInstance) (order : List ℕ) : Bool :=
  decide (order.length = i.1.length) &&
    (List.range i.1.length).all (fun j => decide (j ∈ order)) &&
    decide (TotalTardinessValue i.1 order ≤ i.2)

-- The range has no duplicates, so covering it with exactly as many entries forces a permutation.
private theorem check_iff (i : TotalTardinessInstance) (order : List ℕ) :
    check i order = true ↔
      order.Perm (List.range i.1.length) ∧ TotalTardinessValue i.1 order ≤ i.2 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine and_congr_left' ⟨fun ⟨hlen, hmem⟩ => ?_, fun hp => ?_⟩
  · exact ((List.nodup_range.subperm fun j hj => hmem j hj).perm_of_length_le (by simp [hlen])).symm
  · exact ⟨by simpa using hp.length_eq, fun _ hj => hp.symm.subset hj⟩

/-- **TOTAL TARDINESS belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem totalTardiness_mem_NP :
    totalTardinessDec ∈ Cslib.Complexity.NP := by
  have hr : PolyRaw (fun i : TotalTardinessInstance => List.range i.1.length) := by fun_prop
  obtain ⟨q, hq⟩ := hr.length_bound
  refine mem_NP_of_polyRaw (P := TotalTardinessFeasible) (V := fun z => check z.1 z.2)
    (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat)
    (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat) ?_ ?_
    (fun i order h => ⟨order, (check_iff i order).mp h⟩) q ?_
  · intro x
    cases hx : bitDecode (α := TotalTardinessInstance) x <;> simp [totalTardinessDec, hx]
  · unfold check
    exact PolyRaw.and_comp (by fun_prop) (PolyRaw.le polyValue (by fun_prop))
  · rintro i ⟨order, hp, hv⟩
    refine ⟨order, (check_iff i order).mpr ⟨hp, hv⟩, ?_⟩
    have hlen : (bitEncode order).length = (bitEncode (List.range i.1.length)).length :=
      ((hp.map bitEncode).map delimit).flatten.length_eq
    exact hlen.le.trans (hq i)

end MetaMathlibExt.Complexity.NPComplete.TotalTardiness
