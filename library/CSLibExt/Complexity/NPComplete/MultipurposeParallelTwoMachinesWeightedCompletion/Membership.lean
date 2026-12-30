/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesWeightedCompletionDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.OfFn

/-!
# TWO-MACHINE MULTIPURPOSE-MACHINE SCHEDULING (`PMPM2||Σw_iC_i`) belongs to NP

This module proves `multipurposeParallelTwoMachinesWeightedCompletion_mem_NP`.

A certificate lists one machine and start time per job. The verifier checks well-formedness,
machine eligibility, separation of distinct jobs assigned to the same machine, and the bound on
total weighted completion time. It works on decoded data; `mem_NP_of_polyRaw` handles decoding.

For a feasible well-formed instance, pack the positive-length jobs on each machine in start-time
order and start zero-length jobs at zero. This preserves feasibility and separates even the
zero-length jobs from the others. The resulting start times are at most the total processing
time. Thus a yes-instance of canonical encoding length `n` has an accepted certificate of encoded
length at most `n * (4 * n + 11)`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesWeightedCompletion

open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength eligible MPMWellFormed)

/-! ### Left-shift packing -/

section Packing

private abbrev singleOp (i : MPMJobShopInstance)
    (h1 : ∀ job ∈ i.2.1, job.length = 1) (j : Fin i.2.1.length) : Operation i :=
  ⟨j, ⟨0, by rw [h1 _ (List.get_mem _ _)]; omega⟩⟩

private theorem op_eq_singleOp (i : MPMJobShopInstance)
    (h1 : ∀ job ∈ i.2.1, job.length = 1) (t : Operation i) :
    t = singleOp i h1 t.1 := by
  rcases t with ⟨j, ⟨k, hk⟩⟩
  have hlen : (i.2.1.get j).length = 1 := h1 _ (List.get_mem _ _)
  have hk0 : k = 0 := by omega
  subst hk0
  rfl

private theorem sum_ops_eq_sum_jobs (i : MultipurposeParallelTwoMachinesWeightedCompletionInstance)
    (h1 : ∀ job ∈ i.1.2.1, job.length = 1) (f : Operation i.1 → ℕ) :
    (∑ t : Operation i.1, f t) = ∑ j : Fin i.1.2.1.length, f (singleOp i.1 h1 j) := by
  refine Fintype.sum_equiv
    { toFun := fun t => t.1
      invFun := fun j => singleOp i.1 h1 j
      left_inv := fun t => (op_eq_singleOp i.1 h1 t).symm
      right_inv := fun _ => rfl }
    f (fun j => f (singleOp i.1 h1 j)) fun t => ?_
  dsimp only [Equiv.coe_fn_mk]
  congr 1
  exact op_eq_singleOp i.1 h1 t

/-- Positive-length jobs on the same machine have strictly distinct start times, so shifting each
positive-length job to the sum of the lengths of earlier positive-length jobs on its machine
preserves feasibility, does not increase any start time, and enforces non-overlap for all jobs
including zero-length ones. -/
private theorem exists_packed_schedule
    (i : MultipurposeParallelTwoMachinesWeightedCompletionInstance)
    (h1 : ∀ job ∈ i.1.2.1, job.length = 1)
    (hf : MultipurposeParallelTwoMachinesWeightedCompletionFeasible i) :
    ∃ a σ : Fin i.1.2.1.length → ℕ,
      (∀ j, a j ∈ eligible i.1 (singleOp i.1 h1 j)) ∧
      (∀ j k, j ≠ k → a j = a k →
        σ j + opLength i.1 (singleOp i.1 h1 j) ≤ σ k ∨
        σ k + opLength i.1 (singleOp i.1 h1 k) ≤ σ j) ∧
      (∑ j : Fin i.1.2.1.length,
        weight i j * (σ j + opLength i.1 (singleOp i.1 h1 j))) ≤ i.1.2.2 ∧
      ∀ j, σ j ≤ ∑ k : Fin i.1.2.1.length, opLength i.1 (singleOp i.1 h1 k) := by
  classical
  obtain ⟨a₀, σ₀, hsched, hcost⟩ := hf
  let p : Fin i.1.2.1.length → ℕ := fun j => opLength i.1 (singleOp i.1 h1 j)
  let a : Fin i.1.2.1.length → ℕ := fun j => a₀ (singleOp i.1 h1 j)
  let s : Fin i.1.2.1.length → ℕ := fun j => σ₀ (singleOp i.1 h1 j)
  have hsep : ∀ j k, j ≠ k → a j = a k → 0 < p j → 0 < p k →
      s j + p j ≤ s k ∨ s k + p k ≤ s j := by
    intro j k hne ha hpj hpk
    have hop : singleOp i.1 h1 j ≠ singleOp i.1 h1 k := by
      intro he; exact hne (congrArg Sigma.fst he)
    exact hsched.2.1 _ _ hop ha hpj hpk
  let prev (j : Fin i.1.2.1.length) : Finset (Fin i.1.2.1.length) :=
    Finset.univ.filter fun k => a k = a j ∧ 0 < p k ∧ s k < s j
  let σ : Fin i.1.2.1.length → ℕ := fun j => if p j = 0 then 0 else ∑ k ∈ prev j, p k
  have hle : ∀ n (j : Fin i.1.2.1.length), (prev j).card = n → 0 < p j →
      (∑ k ∈ prev j, p k) ≤ s j := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j hcard hpj
      by_cases hne : (prev j).Nonempty
      · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (prev j) s hne
        have hm' := Finset.mem_filter.mp hm
        have hmj : m ≠ j := by rintro rfl; omega
        have hsub : prev j \ {m} ⊆ prev m := by
          intro r hr
          rw [Finset.mem_sdiff, Finset.mem_singleton] at hr
          have hr' := Finset.mem_filter.mp hr.1
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hr'.2.1.trans hm'.2.1.symm, hr'.2.2.1, ?_⟩
          have hle_m := hmax r hr.1
          rcases hsep r m hr.2 (hr'.2.1.trans hm'.2.1.symm) hr'.2.2.1 hm'.2.2.1 with h | h <;> omega
        have hsub' : prev m ⊆ prev j \ {m} := by
          intro r hr
          have hr' := Finset.mem_filter.mp hr
          rw [Finset.mem_sdiff, Finset.mem_singleton]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'.2.1.trans hm'.2.1, hr'.2.2.1,
            lt_trans hr'.2.2.2 hm'.2.2.2⟩, fun h => by subst h; omega⟩
        have heq : prev m = prev j \ {m} := Finset.Subset.antisymm hsub' hsub
        have hcm : (prev m).card < n := by
          rw [heq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hm),
            Finset.card_singleton, hcard]
          have := Finset.card_pos.mpr hne
          omega
        have ihm := ih (prev m).card hcm m rfl hm'.2.2.1
        have hms : s m + p m ≤ s j := by
          rcases hsep m j hmj hm'.2.1 hm'.2.2.1 hpj with h | h
          · exact h
          · omega
        have hsum : (∑ k ∈ prev j, p k) = p m + ∑ k ∈ prev j \ {m}, p k := by
          rw [← Finset.add_sum_erase _ _ hm, Finset.sdiff_singleton_eq_erase]
        rw [hsum, ← heq]
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        exact Nat.zero_le _
  have hσ_le : ∀ j, σ j ≤ s j := by
    intro j
    dsimp only [σ]
    split_ifs with hz
    · exact Nat.zero_le _
    · exact hle (prev j).card j rfl (Nat.pos_of_ne_zero hz)
  refine ⟨a, σ, fun j => hsched.1 _, ?_, ?_, ?_⟩
  · intro j k hne ha
    change σ j + p j ≤ σ k ∨ σ k + p k ≤ σ j
    by_cases hpj : p j = 0
    · left; simp [σ, hpj]
    by_cases hpk : p k = 0
    · right; simp [σ, hpk]
    have hpj' : 0 < p j := Nat.pos_of_ne_zero hpj
    have hpk' : 0 < p k := Nat.pos_of_ne_zero hpk
    rcases hsep j k hne ha hpj' hpk' with h | h
    · left
      have hsub : insert j (prev j) ⊆ prev k := by
        intro r hr
        rw [Finset.mem_insert] at hr
        rcases hr with rfl | hr
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hpj', by omega⟩
        · have hr' := Finset.mem_filter.mp hr
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'.2.1.trans ha, hr'.2.2.1, by omega⟩
      have hnot : j ∉ prev j := by simp [prev]
      have hsum := Finset.sum_le_sum_of_subset (f := p) hsub
      rw [Finset.sum_insert hnot] at hsum
      simp only [σ, hpj, hpk, ↓reduceIte]
      omega
    · right
      have hsub : insert k (prev k) ⊆ prev j := by
        intro r hr
        rw [Finset.mem_insert] at hr
        rcases hr with rfl | hr
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.symm, hpk', by omega⟩
        · have hr' := Finset.mem_filter.mp hr
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hr'.2.1.trans ha.symm, hr'.2.2.1, by omega⟩
      have hnot : k ∉ prev k := by simp [prev]
      have hsum := Finset.sum_le_sum_of_subset (f := p) hsub
      rw [Finset.sum_insert hnot] at hsum
      simp only [σ, hpj, hpk, ↓reduceIte]
      omega
  · rw [sum_ops_eq_sum_jobs i h1] at hcost
    refine le_trans ?_ hcost
    refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (Nat.add_le_add_right (hσ_le j) _)
  · intro j
    dsimp only [σ]
    split_ifs
    · exact Nat.zero_le _
    · exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end Packing

/-! ### Verification on decoded schedules -/

private def verify (z : MultipurposeParallelTwoMachinesWeightedCompletionInstance × List (ℕ × ℕ)) :
    Bool :=
  let i := z.1
  let jobs := i.1.2.1
  let indices := List.range jobs.length
  let op := fun j => (jobs.getD j []).getD 0 (0, [])
  let slot := fun j => z.2.getD j (0, 0)
  let finish := fun j => (slot j).2 + (op j).1
  letI : Decidable (MPMWellFormed 2 i.1) := by unfold MPMWellFormed; infer_instance
  decide (((MPMWellFormed 2 i.1 ∧ ∀ job ∈ jobs, job.length = 1) ∧ i.2.length = jobs.length) ∧
    z.2.length = jobs.length ∧
    (∀ j ∈ indices, (slot j).1 ∈ (op j).2) ∧
    (∀ j ∈ indices, ∀ k ∈ indices, j ≠ k → (slot j).1 = (slot k).1 →
      finish j ≤ (slot k).2 ∨ finish k ≤ (slot j).2) ∧
    (indices.map fun j => i.2.getD j 0 * finish j).sum ≤ i.1.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyVerify : PolyRaw verify := by
  unfold verify MPMWellFormed
  simp only [Bool.decide_and, List.decide_forall_mem]
  simp only [imp_iff_not_or, ne_eq, decide_not, Bool.decide_or]
  fun_prop

-- On well-formed inputs the list indices enumerate exactly the operations, one per job.
private theorem verify_iff (i : MultipurposeParallelTwoMachinesWeightedCompletionInstance)
    (w : List (ℕ × ℕ)) :
    verify (i, w) = true ↔ ∃ hw : WellFormed i,
      let slot := fun j : Fin i.1.2.1.length => w.getD j (0, 0)
      let finish := fun j => (slot j).2 + opLength i.1 (singleOp i.1 hw.1.2 j)
      w.length = i.1.2.1.length ∧
      (∀ j, (slot j).1 ∈ eligible i.1 (singleOp i.1 hw.1.2 j)) ∧
      (∀ j k, j ≠ k → (slot j).1 = (slot k).1 →
        finish j ≤ (slot k).2 ∨ finish k ≤ (slot j).2) ∧
      (∑ j, weight i j * finish j) ≤ i.1.2.2 := by
  simp only [verify, decide_eq_true_eq]
  rw [← exists_prop]
  refine exists_congr fun hw => ?_
  have hop (j : Fin i.1.2.1.length) :
      (i.1.2.1.getD j []).getD 0 (0, []) =
        (opLength i.1 (singleOp i.1 hw.1.2 j), eligible i.1 (singleOp i.1 hw.1.2 j)) := by
    rw [List.getD_eq_getElem _ _ j.isLt, List.getD_eq_getElem _ _
      (by rw [hw.1.2 _ (List.getElem_mem _)]; decide)]
    rfl
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, ← Fin.sum_univ_eq_sum_range]
  have hrange (P : ℕ → Prop) : (∀ j ∈ List.range i.1.2.1.length, P j) ↔
      ∀ j : Fin i.1.2.1.length, P j := by simp [Fin.forall_iff]
  simp only [hrange, ne_eq, Fin.ext_iff, weight, hop]

private theorem verify_sound (i : MultipurposeParallelTwoMachinesWeightedCompletionInstance)
    (w : List (ℕ × ℕ)) (hv : verify (i, w) = true) :
    WellFormed i ∧ MultipurposeParallelTwoMachinesWeightedCompletionFeasible i := by
  obtain ⟨hw, -, helig, hsep, hcost⟩ := (verify_iff i w).mp hv
  refine ⟨hw, fun t => (w.getD t.1 (0, 0)).1, fun t => (w.getD t.1 (0, 0)).2,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · intro t
    rw [op_eq_singleOp i.1 hw.1.2 t]
    exact helig t.1
  · intro t u hne ha _ _
    rw [op_eq_singleOp i.1 hw.1.2 t, op_eq_singleOp i.1 hw.1.2 u] at hne ⊢
    exact hsep t.1 u.1 (fun h => hne (congrArg (singleOp i.1 hw.1.2) h)) ha
  · intro j k k' hk
    have := hw.1.2 _ (List.get_mem _ j)
    have := k'.isLt
    omega
  · rw [sum_ops_eq_sum_jobs i hw.1.2]
    exact hcost

private theorem verify_complete (i : MultipurposeParallelTwoMachinesWeightedCompletionInstance)
    (hi : WellFormed i ∧ MultipurposeParallelTwoMachinesWeightedCompletionFeasible i) :
    ∃ w : List (ℕ × ℕ), verify (i, w) = true ∧
      (bitEncode w).length ≤ (bitEncode i).length * (4 * (bitEncode i).length + 11) := by
  obtain ⟨hw, hf⟩ := hi
  obtain ⟨a, σ, helig, hsep, hcost, hstart⟩ := exists_packed_schedule i hw.1.2 hf
  let w := List.ofFn fun j => (a j, σ j)
  refine ⟨w, (verify_iff i w).mpr ⟨hw, List.length_ofFn, ?_⟩, ?_⟩
  · have hget (j : Fin i.1.2.1.length) : w.getD j (0, 0) = (a j, σ j) := by
      simp [w, j.isLt]
    simp only [hget]
    exact ⟨helig, hsep, hcost⟩
  · let n := (bitEncode i).length
    have hjobs : (bitEncode i.1.2.1).length ≤ n :=
      (PolyRaw.length_encode_fst_le i.1.2).trans
        ((PolyRaw.length_encode_snd_le i.1).trans (PolyRaw.length_encode_fst_le i))
    have hn := (PolyRaw.length_le_encode_list _).trans hjobs
    let p := fun j => opLength i.1 (singleOp i.1 hw.1.2 j)
    have hsum : (∑ j, p j) < 2 ^ (2 * n) := by
      calc
        _ ≤ ∑ _j : Fin i.1.2.1.length, 2 ^ n := by
          refine Finset.sum_le_sum fun j _ => le_of_lt (Nat.size_le.mp ?_)
          rw [← BinaryNatEncoding.length_bitEncode]
          have hjob := (PolyRaw.length_encode_mem_le (List.get_mem _ j)).trans hjobs
          exact (PolyRaw.length_encode_fst_le _).trans
            ((PolyRaw.length_encode_mem_le (List.get_mem _ _)).trans hjob)
        _ = i.1.2.1.length * 2 ^ n := by simp
        _ < 2 ^ n * 2 ^ n :=
          Nat.mul_lt_mul_of_pos_right (hn.trans_lt Nat.lt_two_pow_self) (by positivity)
        _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
    refine (PolyRaw.length_encode_list_le w (2 * n + 5) ?_).trans ?_
    · intro x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      have ha := (hw.1.1.2.2.2 _ (List.get_mem _ j) _ (List.get_mem _ _) _ (helig j)).2
      have ha' : (a j).size ≤ 2 := (Nat.size_le_size (ha.trans_eq hw.1.1.1)).trans (by decide)
      have hs := Nat.size_le.mpr ((hstart j).trans_lt hsum)
      simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    · rw [show w.length = i.1.2.1.length from List.length_ofFn]
      exact Nat.mul_le_mul hn (by dsimp [n]; omega)

/-- **`PMPM2||Σw_iC_i` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeParallelTwoMachinesWeightedCompletion_mem_NP :
    multipurposeParallelTwoMachinesWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧
    MultipurposeParallelTwoMachinesWeightedCompletionFeasible i) ?_ ?_ ?_ ?_ ?_ polyVerify
    verify_sound (Polynomial.X * (Polynomial.C 4 * Polynomial.X + Polynomial.C 11)) ?_
  · have hn := polyCanonical_nat
    have hl := polyCanonical_list hn
    have hj := polyCanonical_list (polyCanonical_list (polyCanonical_prod hn hl))
    exact polyCanonical_prod (polyCanonical_prod hn (polyCanonical_prod hj hn)) hl
  · have hn := polyDecodable_nat
    have hl := polyDecodable_list hn
    have hj := polyDecodable_list (polyDecodable_list (polyDecodable_prod hn hl))
    exact polyDecodable_prod (polyDecodable_prod hn (polyDecodable_prod hj hn)) hl
  · exact polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  · exact polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  · intro x
    unfold multipurposeParallelTwoMachinesWeightedCompletionDec
    cases h : bitDecode (α := MultipurposeParallelTwoMachinesWeightedCompletionInstance) x <;>
      simp
  · simpa only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C]
      using verify_complete

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesWeightedCompletion
