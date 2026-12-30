/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesWeightedCompletionDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to two-machine multipurpose scheduling with weighted completion times

In `satDec_polyManyOneRed_multipurposeParallelTwoMachinesWeightedCompletion`, a PARTITION entry
`a` becomes a job of length and weight `2a`, eligible on either machine. The bound is
`S² + 2 ∑ a²`, where `S` is the total of the entries. Twice the weighted completion cost on
one machine is at least its load squared plus the sum of its squared processing times.
Scheduling without idle time attains this bound, so the constructed instance is feasible
exactly when its jobs can be split into two equal loads. Binary arithmetic and bounded
iteration over the list encoding compute the reduction in polynomial time.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesWeightedCompletion

open MultiPurposeJobShopThreeJobs (Operation opLength eligible IsMPMJobShopSchedule)
open Finset
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.FramedCNF (normalizeNat_eq_encode_decode length_normalizeNat_le)
open FrameLoop StreamScan
open Cslib.Complexity (isPolyTime_id isPolyTime_const)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons)

private def prefixLoad {J : Type*} [LinearOrder J] (p : J → ℕ) (s : Finset J) (j : J) : ℕ :=
  ∑ k ∈ s.filter (· < j), p k

private theorem prefixLoad_finish_le {J : Type*} [LinearOrder J] (p : J → ℕ) (s : Finset J)
    {j k : J} (hj : j ∈ s) (h : j < k) :
    prefixLoad p s j + p j ≤ prefixLoad p s k := by
  unfold prefixLoad
  rw [add_comm, ← sum_insert (by simp : j ∉ s.filter (· < j))]
  apply sum_le_sum_of_subset
  intro t ht
  rcases mem_insert.mp ht with rfl | ht
  · exact mem_filter.mpr ⟨hj, h⟩
  · obtain ⟨hts, htj⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hts, htj.trans h⟩

private theorem prefixLoad_cost {J : Type*} [LinearOrder J] (p : J → ℕ) (s : Finset J) :
    2 * (∑ j ∈ s, p j * (prefixLoad p s j + p j)) =
      (∑ j ∈ s, p j) ^ 2 + ∑ j ∈ s, p j ^ 2 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨j, hj, hmax⟩ := s.exists_max_image id hs
      let r := s.erase j
      have hrj : j ∉ r := by simp [r]
      have hsr : insert j r = s := insert_erase hj
      have hr := ih r (erase_ssubset hj)
      have hl : ∀ k ∈ r, k < j := by
        intro k hk
        obtain ⟨hne, hks⟩ := mem_erase.mp hk
        exact lt_of_le_of_ne (hmax k hks) hne
      have he : prefixLoad p s j = ∑ k ∈ r, p k := by
        unfold prefixLoad
        congr 1
        ext k
        exact ⟨fun hk => mem_erase.mpr ⟨ne_of_lt (mem_filter.mp hk).2, (mem_filter.mp hk).1⟩,
          fun hk => mem_filter.mpr ⟨(mem_erase.mp hk).2, hl k hk⟩⟩
      have he' : ∀ k ∈ r, prefixLoad p s k = prefixLoad p r k := by
        intro k hk
        unfold prefixLoad
        congr 1
        ext t
        simp only [mem_filter, mem_erase, r]
        exact ⟨fun ⟨ht, htk⟩ => ⟨⟨ne_of_lt (htk.trans (hl k hk)), ht⟩, htk⟩,
          fun ⟨⟨_, ht⟩, htk⟩ => ⟨ht, htk⟩⟩
      have hcost : (∑ k ∈ r, p k * (prefixLoad p s k + p k)) =
          ∑ k ∈ r, p k * (prefixLoad p r k + p k) :=
        sum_congr rfl fun k hk => by rw [he' k hk]
      rw [← hsr, sum_insert hrj, sum_insert hrj, sum_insert hrj, hsr, he, hcost]
      nlinarith only [hr]
    · simp [not_nonempty_iff_eq_empty.mp hs]

private theorem serial_lower_bound {J : Type*} (p σ : J → ℕ) (s : Finset J) (T : ℕ)
    (hend : ∀ j ∈ s, 0 < p j → σ j + p j ≤ T)
    (hsep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → 0 < p j → 0 < p k →
      σ j + p j ≤ σ k ∨ σ k + p k ≤ σ j) :
    (∑ j ∈ s, p j) ≤ T ∧
      (∑ j ∈ s, p j) ^ 2 + (∑ j ∈ s, p j ^ 2) ≤ 2 * ∑ j ∈ s, p j * (σ j + p j) := by
  classical
  induction s using Finset.strongInductionOn generalizing T with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun j => σ j + p j) hs
      have hj' : j ∉ s.erase j := by simp
      have hh := ih (s.erase j) (erase_ssubset hj)
      have hsub : s.erase j ⊆ s := erase_subset _ _
      have hsep' := fun k hk l hl => hsep k (hsub hk) l (hsub hl)
      by_cases hp : 0 < p j
      · have hprev k (hk : k ∈ s.erase j) (hpk : 0 < p k) : σ k + p k ≤ σ j := by
          rcases hsep k (hsub hk) j hj (mem_erase.mp hk).1 hpk hp with h | h
          · exact h
          · have := hmax k (hsub hk)
            omega
        obtain ⟨hload, hcost⟩ := hh (σ j) hprev hsep'
        have hfinish := hend j hj hp
        rw [← insert_erase hj, sum_insert hj', sum_insert hj', sum_insert hj']
        exact ⟨by omega, by nlinarith [Nat.mul_le_mul_left (p j) hload]⟩
      · obtain ⟨hload, hcost⟩ := hh T (fun k hk => hend k (hsub hk)) hsep'
        have hz : p j = 0 := by omega
        rw [← insert_erase hj, sum_insert hj', sum_insert hj', sum_insert hj', hz]
        simpa using And.intro hload hcost
    · simp [not_nonempty_iff_eq_empty.mp hs]

private theorem partition_iff_finset (xs : List ℕ) :
    Partition.PartitionFeasible xs ↔
      ∃ s : Finset (Fin xs.length), 2 * (∑ j ∈ s, xs.get j) = xs.sum := by
  classical
  constructor
  · rintro ⟨ys, hys, hy⟩
    have hmap : ys.Sublist ((List.finRange xs.length).map xs.get) := by
      simpa only [List.map_get_finRange] using hys
    obtain ⟨js, hjs, rfl⟩ := List.sublist_map_iff.mp hmap
    refine ⟨js.toFinset, ?_⟩
    rw [List.sum_toFinset _ ((List.nodup_finRange _).sublist hjs)]
    exact (Nat.mul_comm 2 _).trans hy
  · rintro ⟨s, hs⟩
    let js := (List.finRange xs.length).filter (· ∈ s)
    have hjs : js.Sublist (List.finRange xs.length) := List.filter_sublist
    have hset : js.toFinset = s := by ext j; simp [js]
    refine ⟨js.map xs.get, ?_, ?_⟩
    · simpa only [List.map_get_finRange] using hjs.map xs.get
    · rw [← List.sum_toFinset _ ((List.nodup_finRange _).sublist hjs), hset]
      exact (Nat.mul_comm _ 2).trans hs

private def threshold (xs : List ℕ) : ℕ := xs.sum ^ 2 + 2 * (xs.map (· ^ 2)).sum

private def toJob (x : ℕ) : List (ℕ × List ℕ) := [(x + x, [1, 2])]

private def target (xs : List ℕ) : MultipurposeParallelTwoMachinesWeightedCompletionInstance :=
  ((2, xs.map toJob, threshold xs), xs.map fun x => x + x)

private theorem target_wellFormed (xs : List ℕ) : WellFormed (target xs) := by
  refine ⟨⟨⟨rfl, ?_, ?_, ?_⟩, ?_⟩, by simp [target]⟩
  · intro job hj
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hj
    simp [toJob]
  · intro job hj o ho
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hj
    obtain rfl := List.mem_singleton.mp ho
    exact List.cons_ne_nil _ _
  · intro job hj o ho m hm
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hj
    obtain rfl := List.mem_singleton.mp ho
    change m ∈ ([1, 2] : List ℕ) at hm
    change 1 ≤ m ∧ m ≤ 2
    simp at hm
    omega
  · intro job hj
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hj
    rfl

private def jobIndex (xs : List ℕ) : Operation (target xs).1 ≃ Fin xs.length where
  toFun t := ⟨t.1.val, by simpa only [target, List.length_map] using t.1.isLt⟩
  invFun j :=
    ⟨⟨j.val, by simp [target]⟩, ⟨0, by simp [target, toJob, List.get_eq_getElem]⟩⟩
  left_inv t := by
    have h := t.2.isLt
    simp [target, toJob, List.get_eq_getElem] at h
    have ht : t.2.val = 0 := by omega
    apply Sigma.ext
    · rfl
    · exact heq_of_eq (Fin.ext ht.symm)
  right_inv _ := rfl

private def lengthOf (xs : List ℕ) (j : Fin xs.length) : ℕ := xs.get j + xs.get j

private theorem target_length (xs : List ℕ) (t : Operation (target xs).1) :
    opLength (target xs).1 t = lengthOf xs (jobIndex xs t) := by
  have h := t.2.isLt
  simp [target, toJob, List.get_eq_getElem] at h
  have ht : t.2.val = 0 := by omega
  change _ = xs[t.1.val]'((jobIndex xs t).isLt) + xs[t.1.val]'((jobIndex xs t).isLt)
  simp [opLength, target, toJob, List.get_eq_getElem, ht]
  rfl

private theorem target_weight (xs : List ℕ) (t : Operation (target xs).1) :
    weight (target xs) t.1 = lengthOf xs (jobIndex xs t) := by
  have h := (jobIndex xs t).isLt
  change t.1.val < xs.length at h
  change _ = xs[t.1.val] + xs[t.1.val]
  simp [weight, target, List.getD_eq_getElem?_getD, h]

private theorem target_eligible (xs : List ℕ) (t : Operation (target xs).1) :
    eligible (target xs).1 t = [1, 2] := by
  have h := t.2.isLt
  simp [target, toJob, List.get_eq_getElem] at h
  have ht : t.2.val = 0 := by omega
  simp [eligible, target, toJob, List.get_eq_getElem, ht]

private theorem target_feasible_iff (xs : List ℕ) :
    MultipurposeParallelTwoMachinesWeightedCompletionFeasible (target xs) ↔
    ∃ a σ : Fin xs.length → ℕ, (∀ j, a j ∈ ([1, 2] : List ℕ)) ∧
      (∀ j k, j ≠ k → a j = a k → 0 < lengthOf xs j → 0 < lengthOf xs k →
        σ j + lengthOf xs j ≤ σ k ∨ σ k + lengthOf xs k ≤ σ j) ∧
      (∑ j, lengthOf xs j * (σ j + lengthOf xs j)) ≤ threshold xs := by
  let e := jobIndex xs
  constructor
  · rintro ⟨a, σ, ⟨ha, hn, _⟩, hc⟩
    refine ⟨a ∘ e.symm, σ ∘ e.symm, fun j => ?_, fun j k hjk hmk hp hq => ?_, ?_⟩
    · simpa only [Function.comp_apply, target_eligible] using ha (e.symm j)
    · have h := hn (e.symm j) (e.symm k) (e.symm.injective.ne hjk) hmk
      have hp' : 0 < opLength (target xs).1 (e.symm j) := by
        simpa only [target_length, e, Equiv.apply_symm_apply] using hp
      have hq' : 0 < opLength (target xs).1 (e.symm k) := by
        simpa only [target_length, e, Equiv.apply_symm_apply] using hq
      simpa only [target_length, e, Equiv.apply_symm_apply, Function.comp_apply] using h hp' hq'
    · have he := Fintype.sum_equiv e (fun t => weight (target xs) t.1 *
          (σ t + opLength (target xs).1 t))
        (fun j => lengthOf xs j * (σ (e.symm j) + lengthOf xs j))
        (fun t => by simp only [target_weight, target_length, e, Equiv.symm_apply_apply])
      exact he ▸ hc
  · rintro ⟨a, σ, ha, hn, hc⟩
    refine ⟨a ∘ e, σ ∘ e, ⟨fun t => ?_, fun t u htu hm hp hq => ?_, ?_⟩, ?_⟩
    · rw [target_eligible]
      exact ha _
    · simpa only [target_length, Function.comp_apply, e] using
        hn (e t) (e u) (e.injective.ne htu) hm (by rwa [target_length] at hp)
          (by rwa [target_length] at hq)
    · intro j k k' h
      have hk := k'.isLt
      have hlen := (target_wellFormed xs).1.2 _ (List.get_mem (target xs).1.2.1 j)
      omega
    · rw [Fintype.sum_equiv e _ (fun j => lengthOf xs j * (σ j + lengthOf xs j))
        (fun t => by simp only [target_weight, target_length]; rfl)]
      exact hc

private theorem target_correct (xs : List ℕ) :
    MultipurposeParallelTwoMachinesWeightedCompletionFeasible (target xs) ↔
      Partition.PartitionFeasible xs := by
  classical
  rw [target_feasible_iff, partition_iff_finset]
  let p := lengthOf xs
  have hload (s : Finset (Fin xs.length)) : (∑ j ∈ s, p j) = 2 * ∑ j ∈ s, xs.get j := by
    simp [p, lengthOf, sum_add_distrib, two_mul]
  have htotal : (∑ j, p j) = 2 * xs.sum := by
    rw [hload, ← Fin.sum_ofFn]
    simp [List.ofFn_get]
  have hsq : (∑ j, p j ^ 2) = 4 * (xs.map (· ^ 2)).sum := by
    have he : (∑ j, p j ^ 2) = ∑ j : Fin xs.length, 4 * (xs.get j) ^ 2 := by
      apply sum_congr rfl
      intro j _
      dsimp [p, lengthOf]
      ring
    rw [he, ← mul_sum, ← Fin.sum_ofFn]
    conv_rhs => rw [← List.ofFn_get xs, List.map_ofFn]
    rfl
  have hadd (s : Finset (Fin xs.length)) (f : Fin xs.length → ℕ) :
      (∑ j ∈ s, f j) + (∑ j ∈ sᶜ, f j) = ∑ j, f j :=
    Finset.sum_add_sum_compl s f
  constructor
  · rintro ⟨a, σ, ha, hn, hc⟩
    let s : Finset (Fin xs.length) := univ.filter fun j => a j = 1
    have hsame (j k : Fin xs.length) (h : (j ∈ s ↔ k ∈ s)) : a j = a k := by
      have hj := ha j
      have hk := ha k
      simp [s] at h
      simp at hj hk
      omega
    have hb (r : Finset (Fin xs.length)) (hr : ∀ j ∈ r, ∀ k ∈ r, a j = a k) :
        (∑ j ∈ r, p j) ^ 2 + (∑ j ∈ r, p j ^ 2) ≤
          2 * (∑ j ∈ r, p j * (σ j + p j)) :=
      (serial_lower_bound p σ r (∑ j, (σ j + p j))
        (fun j _ _ => single_le_sum (f := fun k => σ k + p k) (fun _ _ => Nat.zero_le _)
          (mem_univ j))
        (fun j hj k hk hne => hn j k hne (hr j hj k hk))).2
    have hs := hb s (fun j hj k hk => hsame j k (iff_of_true hj hk))
    have ht := hb sᶜ fun j hj k hk =>
      hsame j k (iff_of_false (mem_compl.mp hj) (mem_compl.mp hk))
    have hloads := hadd s p
    rw [htotal] at hloads
    have hcost := hadd s (fun j => p j * (σ j + p j))
    have hsquares := hadd s (fun j => p j ^ 2)
    rw [hsq] at hsquares
    change (∑ j, p j * (σ j + p j)) ≤ threshold xs at hc
    unfold threshold at hc
    let L := ∑ j ∈ s, p j
    let R := ∑ j ∈ sᶜ, p j
    have hbal : L = R := by
      change L + R = 2 * xs.sum at hloads
      have hle : L ^ 2 + R ^ 2 ≤ 2 * xs.sum ^ 2 := by
        change L ^ 2 + _ ≤ _ at hs
        change R ^ 2 + _ ≤ _ at ht
        omega
      have hsqLe : ((L : ℤ) - R) ^ 2 ≤ 0 := by
        have h₁ : (L : ℤ) + R = 2 * (xs.sum : ℤ) := by exact_mod_cast hloads
        have h₂ : (L : ℤ) ^ 2 + (R : ℤ) ^ 2 ≤ 2 * (xs.sum : ℤ) ^ 2 := by exact_mod_cast hle
        nlinarith [congrArg (fun n : ℤ => n ^ 2) h₁]
      have hz : (L : ℤ) - R = 0 := by
        by_contra hne
        exact (not_lt_of_ge hsqLe) (sq_pos_of_ne_zero hne)
      exact_mod_cast (sub_eq_zero.mp hz)
    refine ⟨s, ?_⟩
    change L + R = _ at hloads
    dsimp only [L] at hbal hloads
    rw [hload] at hbal hloads
    omega
  · rintro ⟨s, hs⟩
    let a : Fin xs.length → ℕ := fun j => if j ∈ s then 1 else 2
    let σ : Fin xs.length → ℕ := fun j =>
      if j ∈ s then prefixLoad p s j else prefixLoad p sᶜ j
    refine ⟨a, σ, fun j => ?_, fun j k hne he _ _ => ?_, ?_⟩
    · by_cases h : j ∈ s <;> simp [a, h]
    · have hmono (j k : Fin xs.length) (he : a j = a k) (hjk : j < k) :
          σ j + p j ≤ σ k := by
        by_cases hj : j ∈ s <;> by_cases hk : k ∈ s
        · simpa [σ, hj, hk] using prefixLoad_finish_le p s hj hjk
        · simp [a, hj, hk] at he
        · simp [a, hj, hk] at he
        · simpa [σ, hj, hk] using prefixLoad_finish_le p sᶜ (mem_compl.mpr hj) hjk
      rcases lt_or_gt_of_ne hne with hjk | hkj
      · exact Or.inl (hmono j k he hjk)
      · exact Or.inr (hmono k j he.symm hkj)
    · have hL : (∑ j ∈ s, p j) = xs.sum := (hload s).trans hs
      have hR : (∑ j ∈ sᶜ, p j) = xs.sum := by
        have h := hadd s p
        omega
      have hc₁ := prefixLoad_cost p s
      have hc₂ := prefixLoad_cost p sᶜ
      have e₁ : (∑ j ∈ s, p j * (σ j + p j)) =
          ∑ j ∈ s, p j * (prefixLoad p s j + p j) :=
        sum_congr rfl fun j hj => by simp [σ, hj]
      have e₂ : (∑ j ∈ sᶜ, p j * (σ j + p j)) =
          ∑ j ∈ sᶜ, p j * (prefixLoad p sᶜ j + p j) :=
        sum_congr rfl fun j hj => by simp [σ, mem_compl.mp hj]
      have hc := hadd s (fun j => p j * (σ j + p j))
      rw [e₁, e₂] at hc
      rw [hL] at hc₁
      rw [hR] at hc₂
      have hq := hadd s (fun j => p j ^ 2)
      rw [hsq] at hq
      change (∑ j, p j * (σ j + p j)) ≤ threshold xs
      unfold threshold
      omega

open Computability (decodeNat encodeNat decode_encodeNat)
open MetaMathlibExt.BinaryNatEncoding (length_encodeNat bitEncode_nat)

-- The nested frames reserve space for each output chunk as its input frame is consumed.
private def mapState (pending out : List Bool) : List Bool :=
  delimit (delimit (delimit pending)) ++ out

private def unread (s : List Bool) : List Bool := firstFrame (firstFrame (firstFrame s))

private def mapStep (chunk : List Bool → List Bool) (s : List Bool) : List Bool :=
  if (unread s).isEmpty then s else
    mapState (afterFrame (unread s)) (afterFrame s ++ chunk (firstFrame (unread s)))

private theorem polyMapState {f g : List Bool → List Bool} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime (fun x => mapState (f x) (g x)) :=
  polyPack ((hf.comp polyDelimit).comp polyDelimit) hg

private theorem polyMapNat {α : Type} [BitstringEncoding α] (f : ℕ → α)
    (chunk : List Bool → List Bool) (hp : IsPolyTime chunk) (C : ℕ)
    (hsize : ∀ b, (chunk b).length ≤ 16 * b.length + C)
    (hchunk : ∀ a, chunk (encodeNat a) = delimit (bitEncode (f a))) :
    ∃ g : List Bool → List Bool, IsPolyTime g ∧
      ∀ xs : List ℕ, g (bitEncode xs) = bitEncode (xs.map f) := by
  have hu : IsPolyTime unread := polyFirstFrame.comp (polyFirstFrame.comp polyFirstFrame)
  have hs : IsPolyTime (mapStep chunk) :=
    polyIte (hu.comp polyIsEmpty) isPolyTime_id
      (polyMapState (hu.comp polyAfterFrame)
        (polyAppend polyAfterFrame ((hu.comp polyFirstFrame).comp hp)))
  have hstep : ∀ s, (bitEncode (mapStep chunk s)).length ≤ (bitEncode s).length + 3 * (C + 7) := by
    intro s
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold mapStep
    split
    · omega
    · have h₁ := length_frames s
      have h₂ := length_frames (firstFrame s)
      have h₃ := length_frames (firstFrame (firstFrame s))
      have h₄ := length_frames (unread s)
      have h₅ := hsize (firstFrame (unread s))
      simp only [mapState, List.length_append, length_delimit]
      unfold unread at *
      omega
  have hi := hs.iterate (3 * (C + 7)) hstep
  refine ⟨_, ((polyMapState isPolyTime_id (isPolyTime_const [])).comp hi).comp polyAfterFrame, ?_⟩
  have first (b : List Bool) : firstFrame (delimit b) = b := by
    simpa only [List.append_nil] using firstFrame_delimit b []
  have un (b o : List Bool) : unread (mapState b o) = b := by
    simp only [unread, mapState, firstFrame_delimit, first]
  have run (xs : List ℕ) (o : List Bool) (n : ℕ) (hn : (bitEncode xs).length ≤ n) :
      afterFrame ((mapStep chunk)^[n] (mapState (bitEncode xs) o)) =
        o ++ bitEncode (xs.map f) := by
    induction xs generalizing o n with
    | nil =>
      have hfix : mapStep chunk (mapState (bitEncode ([] : List ℕ)) o) =
          mapState (bitEncode ([] : List ℕ)) o := by
        rw [mapStep, un]
        rfl
      rw [Function.iterate_fixed hfix]
      change afterFrame (mapState [] o) = o ++ []
      rw [mapState, afterFrame_delimit, List.append_nil]
    | cons a xs ih =>
      have hn' : (bitEncode xs).length < (bitEncode (a :: xs)).length := by
        rw [bitEncode_cons, List.length_append, length_delimit]
        omega
      cases n with
      | zero => omega
      | succ n =>
        have hnonempty : (delimit (encodeNat a) ++ bitEncode xs).isEmpty = false := by
          cases encodeNat a <;> rfl
        have hnext : mapStep chunk (mapState (bitEncode (a :: xs)) o) =
            mapState (bitEncode xs) (o ++ delimit (bitEncode (f a))) := by
          rw [mapStep, un, bitEncode_cons, bitEncode_nat]
          simp only [hnonempty, Bool.false_eq_true, ↓reduceIte, afterFrame_delimit,
            firstFrame_delimit, mapState, hchunk]
        rw [Function.iterate_succ_apply, hnext, ih _ _ (by omega),
          List.map_cons, bitEncode_cons, List.append_assoc]
  intro xs
  apply run
  simp only [length_bitEncode_bits, mapState, List.length_append, length_delimit, id_eq,
    List.length_nil]
  omega

private theorem arithmeticLengths (b : List Bool) :
    (encodeNat (decodeNat b + decodeNat b)).length ≤ b.length + 2 ∧
      (encodeNat (decodeNat b * decodeNat b)).length ≤ 2 * b.length + 2 := by
  have hn := length_normalizeNat_le b
  rw [normalizeNat_eq_encode_decode, length_encodeNat, Nat.size_le] at hn
  simp only [length_encodeNat, Nat.size_le]
  constructor
  · change decodeNat b + decodeNat b < 2 ^ ((b.length + 1) + 1)
    rw [pow_succ]
    omega
  · have h : 2 * b.length + 2 = (b.length + 1) + (b.length + 1) := by omega
    rw [h, pow_add]
    exact Nat.mul_self_lt_mul_self hn

private theorem polyTarget :
    ∃ f : List Bool → List Bool, IsPolyTime f ∧
      ∀ xs : List ℕ, f (bitEncode xs) = bitEncode (target xs) := by
  have pairCode {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (x : α) (y : β) :
      bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y := rfl
  let dbl (p : List Bool) := encodeNat (decodeNat p + decodeNat p)
  let sq (p : List Bool) := encodeNat (decodeNat p * decodeNat p)
  let job (p : List Bool) := delimit (delimit (delimit (dbl p) ++ bitEncode ([1, 2] : List ℕ)))
  have hd : IsPolyTime dbl := polyEncodeAdd isPolyTime_id isPolyTime_id
  have hj : IsPolyTime job :=
    ((polyPack hd (isPolyTime_const _)).comp polyDelimit).comp polyDelimit
  obtain ⟨jobs, hjobs, ejobs⟩ := polyMapNat toJob job hj 64 (fun b => by
    have h := (arithmeticLengths b).1
    simp only [job, List.length_append, length_delimit]
    change (dbl b).length ≤ _ at h
    have he : (bitEncode ([1, 2] : List ℕ)).length = 8 := rfl
    rw [he]
    omega) (fun a => by
      simp only [job, dbl, decode_encodeNat, toJob, bitEncode_cons, pairCode, bitEncode_nat]
      change _ = delimit (_ ++ [])
      rw [List.append_nil])
  obtain ⟨weights, hw, ew⟩ := polyMapNat (fun a => a + a) (delimit ∘ dbl)
    (hd.comp polyDelimit) 5 (fun b => by
      have h := (arithmeticLengths b).1
      simp only [Function.comp_apply, length_delimit, dbl]
      omega) (fun a => by simp [dbl, decode_encodeNat])
  have hsq : IsPolyTime sq := polyEncodeMul isPolyTime_id isPolyTime_id
  obtain ⟨squares, hsq', esq⟩ := polyMapNat (fun a => a ^ 2) (delimit ∘ sq)
    (hsq.comp polyDelimit) 5 (fun b => by
      have h := (arithmeticLengths b).2
      simp only [Function.comp_apply, length_delimit, sq]
      omega) (fun a => by simp [sq, decode_encodeNat, pow_two])
  let sumField := firstFrame ∘ Partition.reduceToSubsetSum
  have hsum : IsPolyTime sumField :=
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame
  have esum (xs : List ℕ) : sumField (bitEncode xs) = encodeNat xs.sum := by
    simp [sumField, Partition.reduceToSubsetSum, Cslib.Complexity.Karp.encodeSS]
  have hA := hsum.comp hsq
  have hB := hsq'.comp hsum
  have hK := polyEncodeAdd hA (polyEncodeAdd hB hB)
  refine ⟨_, polyPack (polyPack (isPolyTime_const (encodeNat 2)) (polyPack hjobs hK)) hw, ?_⟩
  intro xs
  change delimit (delimit (encodeNat 2) ++ (delimit (jobs (bitEncode xs)) ++
    encodeNat (decodeNat (sq (sumField (bitEncode xs))) +
      decodeNat (encodeNat (decodeNat (sumField (squares (bitEncode xs))) +
                            decodeNat (sumField (squares (bitEncode xs)))))))) ++
    weights (bitEncode xs) = _
  rw [ejobs, ew, esq, esum, esum]
  simp only [target, pairCode, threshold, two_mul, sq, decode_encodeNat, bitEncode_nat, pow_two]

/-- **SAT reduces to `PMPM2||Σw_iC_i`.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS13] (`m = 2`), and Lenstra,
Rinnooy Kan and Brucker (1977), via the case `μᵢ = {M₁, M₂}`; Bruno, Coffman and Sethi (1974), as
recorded in Brucker and Knust's classification; Brucker (2007), Chapter 10. -/
public theorem satDec_polyManyOneRed_multipurposeParallelTwoMachinesWeightedCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeParallelTwoMachinesWeightedCompletionDec
    := by
  obtain ⟨toSubsetSum, htime, hsat⟩ := Cslib.Complexity.Karp.subsetSumDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  obtain ⟨encodeSchedule, hwrite, hencode⟩ := polyTarget
  refine ⟨fun x => encodeSchedule (Partition.reduceFromSubsetSum (toSubsetSum x)),
    (htime.comp Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum).comp hwrite, ?_⟩
  intro x
  have hcanonical (b : List Bool) :
      ∃ xs : List ℕ, Partition.reduceFromSubsetSum b = bitEncode xs := by
    unfold Partition.reduceFromSubsetSum
    split <;> exact ⟨_, rfl⟩
  obtain ⟨xs, hx⟩ := hcanonical (toSubsetSum x)
  calc
    Cslib.CookLevin.satDec x = Cslib.Complexity.Karp.subsetSumDec (toSubsetSum x) := hsat x
    _ = Partition.partitionDec (Partition.reduceFromSubsetSum (toSubsetSum x)) :=
      Partition.reduceFromSubsetSum_correct _
    _ = multipurposeParallelTwoMachinesWeightedCompletionDec
        (encodeSchedule (Partition.reduceFromSubsetSum (toSubsetSum x))) := by
      rw [hx, hencode, Bool.eq_iff_iff, Partition.partitionDec_bitEncode]
      simp [multipurposeParallelTwoMachinesWeightedCompletionDec, target_wellFormed, target_correct]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesWeightedCompletion
