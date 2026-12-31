/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# TWO-PROCESSOR TASKS, TOTAL COMPLETION TIME `P2|size_i|ΣC_i` belongs to NP

The verifier takes one natural start time per task. It checks that every task has size `1` or `2`,
that the total size of the tasks running at each start time is at most `2`, and that the sum of the
completion times is at most `K`. Checking capacity at start times suffices: if any tasks run at
`t`, they all run at the latest of their start times.

For a well-formed instance with a schedule that fits on two processors and has total completion
time at most `K`, the list of that schedule's start times passes the check. Each such start time
is at most `K`, so this list takes at most `n (2 n + 1)` bits when the canonical instance encoding
has `n` bits.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeTotalCompletion

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- If at every start time the tasks running there have total size at most `2`, the start times
fit on two processors: the tasks running at a time `t` all run at the latest start time among
them. -/
private theorem fits_of_startTimes {tasks : List (ℕ × ℕ)} {s : Fin tasks.length → ℕ}
    (h : ∀ i, ∑ j ∈ Finset.univ.filter (fun j => s j ≤ s i ∧ s i < s j + (tasks.get j).1),
      (tasks.get j).2 ≤ 2) :
    FitsOnTwoProcessors tasks s := by
  intro t
  rcases (Finset.univ.filter fun j => s j ≤ t ∧ t < s j + (tasks.get j).1).eq_empty_or_nonempty
    with he | hne
  · rw [he, Finset.sum_empty]
    omega
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ s hne
    refine le_trans (Finset.sum_le_sum_of_subset fun j hj => ?_) (h i)
    have hji := hmax j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj ⊢
    omega

/-- Check that the list gives one start time per task, all sizes are `1` or `2`, the load at each
start time is at most `2` and the total completion time is at most the instance's bound. -/
private def check (i : TwoProcessorTaskSizeTotalCompletionInstance) (starts : List ℕ) : Bool :=
  let jobs := i.1.zip starts
  decide (starts.length = i.1.length) &&
    i.1.all (fun task => decide (1 ≤ task.2 ∧ task.2 ≤ 2)) &&
    starts.all (fun t => decide ((jobs.map fun j =>
      if j.2 ≤ t ∧ t < j.2 + j.1.1 then j.1.2 else 0).sum ≤ 2)) &&
    decide ((jobs.map fun j => j.2 + j.1.1).sum ≤ i.2)

private theorem check_ofFn (tasks : List (ℕ × ℕ)) (K : ℕ) (s : Fin tasks.length → ℕ) :
    check (tasks, K) (List.ofFn s) = true ↔ WellFormed (tasks, K) ∧
      FitsOnTwoProcessors tasks s ∧ ∑ j, (s j + (tasks.get j).1) ≤ K := by
  have hzip : tasks.zip (List.ofFn s) = List.ofFn fun j => (tasks.get j, s j) := by
    apply List.ext_getElem <;> simp
  simp only [check, hzip, Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn, true_and,
    List.all_eq_true, List.forall_mem_ofFn_iff, List.map_ofFn, Function.comp_def, List.sum_ofFn,
    ← Finset.sum_filter, WellFormed, and_assoc]
  exact and_congr_right fun _ => and_congr_left fun _ => ⟨fits_of_startTimes, fun h i => h (s i)⟩

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip

private theorem polyCheck :
    PolyRaw (fun z : TwoProcessorTaskSizeTotalCompletionInstance × List ℕ => check z.1 z.2) := by
  unfold check
  fun_prop

/-- **TWO-PROCESSOR TASKS, TOTAL COMPLETION TIME `P2|size_i|ΣC_i` belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorTaskSizeTotalCompletion_mem_NP :
    twoProcessorTaskSizeTotalCompletionDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      polyCanonical_nat)) polyCanonical_nat)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat)) polyDecodable_nat)
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (P := fun i => WellFormed i ∧ TwoProcessorTaskSizeTotalCompletionFeasible i)
    ?_ polyCheck ?_ (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := TwoProcessorTaskSizeTotalCompletionInstance) x <;>
      simp [twoProcessorTaskSizeTotalCompletionDec, hx]
  · rintro ⟨tasks, K⟩ starts h
    have hlen : starts.length = tasks.length := by
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1
    rw [← List.ofFn_get starts, List.ofFn_congr hlen] at h
    obtain ⟨hw, hfit, hsum⟩ := (check_ofFn ..).mp h
    exact ⟨hw, _, hfit, hsum⟩
  · rintro ⟨tasks, K⟩ ⟨hw, s, hfit, hsum⟩
    refine ⟨List.ofFn s, (check_ofFn ..).mpr ⟨hw, hfit, hsum⟩, ?_⟩
    refine (PolyRaw.length_encode_list_le _ (bitEncode K).length ?_).trans ?_
    · rw [List.forall_mem_ofFn_iff]
      intro j
      rw [BinaryNatEncoding.length_bitEncode, BinaryNatEncoding.length_bitEncode]
      apply Nat.size_le_size
      calc
        s j ≤ s j + (tasks.get j).1 := Nat.le_add_right _ _
        _ ≤ ∑ l, (s l + (tasks.get l).1) :=
          Finset.single_le_sum (fun l _ => Nat.zero_le (s l + (tasks.get l).1)) (Finset.mem_univ j)
        _ ≤ K := hsum
    · simp only [List.length_ofFn, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_one]
      exact Nat.mul_le_mul ((PolyRaw.length_le_encode_list tasks).trans
        (PolyRaw.length_encode_fst_le (tasks, K)))
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (PolyRaw.length_encode_snd_le (tasks, K))) _)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeTotalCompletion
