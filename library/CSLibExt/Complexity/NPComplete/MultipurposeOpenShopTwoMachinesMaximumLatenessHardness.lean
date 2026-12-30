/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesMaximumLatenessDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# SAT reduces to two-machine multipurpose open shop with maximum lateness

The reduction is polynomial-time on all bit strings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesMaximumLateness

open Finset BitstringEncoding ComplexityTheory
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

private abbrev shop (xs : List ℕ) (d : ℕ) :
    MultipurposeOpenShopTwoMachinesMaximumLatenessInstance :=
  ([[0, 1]], xs.map (fun x => [x]), xs.map (fun _ => 0), d, 0)

private lemma shop_wellFormed {xs : List ℕ} (hx : xs ≠ []) (d : ℕ) : WellFormed (shop xs d) := by
  simp [WellFormed, StagesWellFormed, hx]

private lemma stage_eq_zero {xs : List ℕ} {d : ℕ} (s : Stage (shop xs d)) : s = 0 :=
  Fin.eq_zero s

private lemma shop_completion {xs : List ℕ} {d : ℕ}
    (σ : Job (shop xs d) → Stage (shop xs d) → ℕ) (j : Job (shop xs d)) :
    completionTime (processingTime (shop xs d)) σ j = σ j 0 + processingTime (shop xs d) j 0 := by
  apply le_antisymm (Finset.sup_le fun s _ => ?_) (Finset.le_sup (Finset.mem_univ 0))
  rw [stage_eq_zero s]

private lemma shop_dueDate (xs : List ℕ) (d : ℕ) (j : Job (shop xs d)) :
    (shop xs d).2.2.1.getD j 0 = 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa [shop] using j.isLt)]
  simp [shop]

private lemma shop_iff_loads (xs : List ℕ) (d : ℕ) :
    MultipurposeOpenShopTwoMachinesMaximumLatenessFeasible (shop xs d) ↔
      ∃ a : Job (shop xs d) → Fin 2, ∀ m,
        ∑ j ∈ univ.filter (fun j => a j = m), processingTime (shop xs d) j 0 ≤ d := by
  let p (j : Job (shop xs d)) := processingTime (shop xs d) j 0
  constructor
  · rintro ⟨σ, a, ⟨-, -, hsep⟩, hfinish⟩
    refine ⟨fun j => a j 0, fun m => ?_⟩
    let S := univ.filter fun j => a j 0 = m
    let slots (j : Job (shop xs d)) := Ico (σ j 0) (σ j 0 + p j)
    have hdis : (S : Set _).PairwiseDisjoint slots := by
      intro i hi j hj hij
      exact hsep i 0 j 0 (fun e => hij (congrArg Prod.fst e))
        ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    have hsub : S.biUnion slots ⊆ range d := by
      intro k hk
      obtain ⟨j, -, hk⟩ := mem_biUnion.mp hk
      have hj := hfinish j
      rw [shop_completion, shop_dueDate] at hj
      exact mem_range.mpr ((mem_Ico.mp hk).2.trans_le (by simpa [shop, p] using hj))
    have hcard := card_le_card hsub
    rw [card_biUnion hdis, card_range] at hcard
    simpa [slots] using hcard
  · rintro ⟨a, hload⟩
    let earlier (j : Job (shop xs d)) := univ.filter fun i => a i = a j ∧ i < j
    let start (j : Job (shop xs d)) := ∑ i ∈ earlier j, p i
    have finish (j : Job (shop xs d)) : start j + p j = ∑ i ∈ insert j (earlier j), p i := by
      rw [sum_insert (by simp [earlier]), add_comm]
    have before {i j : Job (shop xs d)} (hij : i < j) (ha : a i = a j) :
        start i + p i ≤ start j := by
      rw [finish]
      apply sum_le_sum_of_subset
      intro k hk
      simp only [mem_insert, earlier, mem_filter, mem_univ, true_and] at hk ⊢
      rcases hk with rfl | ⟨hk, hki⟩
      · exact ⟨ha, hij⟩
      · exact ⟨hk.trans ha, hki.trans hij⟩
    refine ⟨fun j _ => start j, fun j _ => a j, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro j s
      rw [stage_eq_zero s]
      change (a j : ℕ) ∈ [0, 1]
      have := (a j).isLt
      simp
      omega
    · intro _ s t hst
      exact (hst ((stage_eq_zero s).trans (stage_eq_zero t).symm)).elim
    · intro i s j t hne ha
      have hs := stage_eq_zero s
      have ht := stage_eq_zero t
      have hij : i ≠ j := fun e => hne (Prod.ext e (hs.trans ht.symm))
      rw [hs, ht]
      refine disjoint_left.mpr fun k hk hl => ?_
      obtain ⟨hki, hik⟩ := mem_Ico.mp hk
      obtain ⟨hkj, hjk⟩ := mem_Ico.mp hl
      rcases lt_or_gt_of_ne hij with h | h
      · exact (hik.trans_le (before h ha)).not_ge hkj
      · exact (hjk.trans_le (before h ha.symm)).not_ge hki
    · intro j
      rw [shop_completion, shop_dueDate]
      change start j + p j + 0 ≤ 0 + d
      rw [add_zero, zero_add, finish]
      refine (sum_le_sum_of_subset ?_).trans (hload (a j))
      intro i hi
      simp only [mem_insert, earlier, mem_filter, mem_univ, true_and] at hi ⊢
      rcases hi with rfl | ⟨hi, -⟩
      · rfl
      · exact hi

private lemma shop_iff_sublist (xs : List ℕ) (d : ℕ) (htotal : xs.sum = d * 2) :
    MultipurposeOpenShopTwoMachinesMaximumLatenessFeasible (shop xs d) ↔
      ∃ ys : List ℕ, ys.Sublist xs ∧ ys.sum = d := by
  let p (j : Job (shop xs d)) := processingTime (shop xs d) j 0
  have hlist : List.ofFn p = xs := by
    have hmap : List.ofFn p =
        (List.ofFn (fun j => (xs.map (fun x => [x])).get j)).map (fun l => l.getD 0 0) := by
      rw [List.map_ofFn]
      rfl
    rw [hmap, List.ofFn_get, List.map_map]
    simp [Function.comp_def]
  have hsum : ∑ j, p j = d * 2 := by rw [← List.sum_ofFn, hlist, htotal]
  have hsub := List.exists_sublist_map_sum_eq_iff (List.finRange _) (List.nodup_finRange _) p d
  rw [← List.ofFn_eq_map, hlist] at hsub
  rw [shop_iff_loads, hsub]
  constructor
  · rintro ⟨a, hload⟩
    let S := univ.filter fun j => a j = 0
    have hc : univ.filter (fun j => a j = 1) = Sᶜ := by
      ext j
      simp only [S, mem_compl, mem_filter, mem_univ, true_and]
      omega
    have h₀ := hload 0
    have h₁ := hload 1
    change ∑ j ∈ S, p j ≤ d at h₀
    change ∑ j ∈ univ.filter (fun j => a j = 1), p j ≤ d at h₁
    rw [hc] at h₁
    have h := (sum_add_sum_compl S p).trans (hsum.trans (Nat.mul_two d))
    have hlo : d + d ≤ (∑ j ∈ S, p j) + d := h.ge.trans (Nat.add_le_add_left h₁ _)
    exact ⟨S, fun _ _ => List.mem_finRange _, h₀.antisymm (Nat.le_of_add_le_add_right hlo)⟩
  · rintro ⟨S, -, hS⟩
    let a (j : Job (shop xs d)) : Fin 2 := if j ∈ S then 0 else 1
    refine ⟨a, fun m => ?_⟩
    have hC := (sum_add_sum_compl S p).trans (hsum.trans (Nat.mul_two d))
    rw [hS] at hC
    have hm : m = 0 ∨ m = 1 := by omega
    rcases hm with rfl | rfl
    · have hf : univ.filter (fun j => a j = 0) = S := by
        ext j
        by_cases hj : j ∈ S <;> simp [a, hj]
      change ∑ j ∈ univ.filter (fun j => a j = 0), p j ≤ d
      rw [hf, hS]
    · have hf : univ.filter (fun j => a j = 1) = Sᶜ := by
        ext j
        by_cases hj : j ∈ S <;> simp [a, hj]
      change ∑ j ∈ univ.filter (fun j => a j = 1), p j ≤ d
      rw [hf, Nat.add_left_cancel hC]

private lemma shop_doubled (xs : List ℕ) :
    multipurposeOpenShopTwoMachinesMaximumLatenessDec
      (bitEncode (shop (0 :: xs.map (· * 2)) xs.sum)) = true ↔ Partition.PartitionFeasible xs := by
  classical
  have ht : (0 :: xs.map (· * 2)).sum = xs.sum * 2 := by
    simpa using List.sum_map_mul_right xs id 2
  rw [multipurposeOpenShopTwoMachinesMaximumLatenessDec, bitDecode_bitEncode,
    decide_eq_true_eq, shop_iff_sublist _ _ ht, Partition.feasible_iff_doubled_sublist]
  simp only [shop_wellFormed (List.cons_ne_nil _ _) _, true_and]
  constructor
  · rintro ⟨ys, h, hsum⟩
    rcases List.sublist_cons_iff.mp h with h | ⟨zs, rfl, hz⟩
    · exact ⟨ys, h, hsum⟩
    · exact ⟨zs, hz, by simpa using hsum⟩
  · rintro ⟨ys, h, hsum⟩
    exact ⟨ys, h.cons 0, hsum⟩

private def encodeShop (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := ℕ × List ℕ) x).elim (shop [] 0) (fun q => shop (0 :: q.2) q.1))

private lemma polyEncodeShop : IsPolyTime encodeShop := by
  have hpad : PolyRaw (fun q : ℕ × List ℕ => 0 :: q.2) := PolyRaw.cons (PolyRaw.const 0) PolyRaw.snd
  have hj : PolyRaw (fun q : ℕ × List ℕ => (0 :: q.2).map fun x => [x]) :=
    PolyRaw.listMap hpad (PolyRaw.singleton PolyRaw.snd)
  have hd : PolyRaw (fun q : ℕ × List ℕ => (0 :: q.2).map fun _ => (0 : ℕ)) :=
    PolyRaw.listMap hpad (PolyRaw.const 0)
  have h : PolyRaw (fun q : ℕ × List ℕ => shop (0 :: q.2) q.1) :=
    PolyRaw.pair (PolyRaw.const [[0, 1]])
      (PolyRaw.pair hj (PolyRaw.pair hd (PolyRaw.pair PolyRaw.fst (PolyRaw.const 0))))
  exact (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat
    (polyCanonical_list polyCanonical_nat)) (polyDecodable_prod polyDecodable_nat
    (polyDecodable_list polyDecodable_nat)) h (shop [] 0)).comp polyEncode

private def reduce (x : List Bool) : List Bool :=
  if (bitDecode (α := List ℕ) x).isSome then encodeShop (Partition.reduceToSubsetSum x) else []

private lemma polyReduce : IsPolyTime reduce :=
  polyIte (polyDecodable_list polyDecodable_nat _ polyId)
    (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyEncodeShop) (polyConst [])

private lemma reduce_correct (x : List Bool) :
    Partition.partitionDec x = multipurposeOpenShopTwoMachinesMaximumLatenessDec (reduce x) := by
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    rw [Partition.partitionDec, reduce, hx]
    rfl
  | some xs =>
    have he (ys : List ℕ) (d : ℕ) : Cslib.Complexity.Karp.encodeSS ys d = bitEncode (d, ys) := by
      rw [Cslib.Complexity.Karp.encodeSS, PolyRaw.encode_pair,
        Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
      rfl
    rw [Bool.eq_iff_iff]
    simpa only [Partition.partitionDec, reduce, hx, Option.isSome_some, ite_true,
      Partition.reduceToSubsetSum, he, encodeShop, bitDecode_bitEncode, Option.elim_some,
      decide_eq_true_eq] using (shop_doubled xs).symm

/-- **SAT reduces to `OMPM2||L_max`.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification; Lawler, Lenstra, and
Rinnooy Kan (1981; erratum 1982). -/
public theorem satDec_polyManyOneRed_multipurposeOpenShopTwoMachinesMaximumLateness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeOpenShopTwoMachinesMaximumLatenessDec :=
  (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesMaximumLateness
