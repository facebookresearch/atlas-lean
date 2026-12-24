/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineOpenShopReleaseDatesDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Karp.FlowShop.Hardness
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to two-machine open shop with release dates

For a PARTITION input of total `b`, put the doubled weights on machine one and set the
deadline to `3 * b`. A job released at `b` needs `b` on each machine. A second job needs
`2 * b` on machine two and cannot fit after the released job there unless `b = 0`.
Thus the released job starts at `2 * b` on machine two and at `b` on machine one.
This leaves two windows of length `b` on machine one, one for each part of the partition.

This construction is derived here. As in `JobShopScheduling.Hardness`, we use the
window lemmas from `Karp.FlowShop.Hardness` and the PARTITION-to-SUBSET-SUM machine
for the total and doubled weights. `PolyRaw` handles the remaining changes of encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopReleaseDates

open TwoMachineFlowShopReleaseDates (TwoMachineFlowShopReleaseDatesInstance WellFormed)
open BitstringEncoding Partition

private def shop (xs : List ℕ) (b : ℕ) : TwoMachineFlowShopReleaseDatesInstance :=
  ((2, [b, b] :: [0, 2 * b] :: xs.map (fun a => [a, 0]), 3 * b), b :: 0 :: xs.map fun _ => 0)

private theorem extract {xs : List ℕ} {b : ℕ} (total : xs.sum = 2 * b)
    (h : TwoMachineOpenShopReleaseDatesFeasible (shop xs b)) :
    ∃ s : List ℕ, s.Sublist xs ∧ s.sum = b := by
  simp only [TwoMachineOpenShopReleaseDatesFeasible, FlowShopScheduling.len, shop,
    List.length_cons] at h
  rw [List.length_map] at h
  obtain ⟨σ, finish, machine, job, release⟩ := h
  let A : Fin (xs.length + 2) := ⟨0, by omega⟩
  let B : Fin (xs.length + 2) := ⟨1, by omega⟩
  have start : σ 0 A = b := by
    have h₁ : b ≤ σ 0 A := release 0 A
    have h₂ : b ≤ σ 1 A := release 1 A
    have h₃ : σ 1 A + b ≤ 3 * b := finish 1 A
    have h₄ : σ 1 B + 2 * b ≤ 3 * b := finish 1 B
    have h₅ : σ 1 A + b ≤ σ 1 B ∨ σ 1 B + 2 * b ≤ σ 1 A :=
      machine 1 A B (by simp [A, B])
    have h₆ : σ 0 A + b ≤ σ 1 A ∨ σ 1 A + b ≤ σ 0 A := job A 0 1 (by decide)
    have h₇ : σ 0 A + b ≤ 3 * b := finish 0 A
    omega
  let item (j : ℕ) (hj : j < xs.length) : Fin (xs.length + 2) := ⟨j + 2, by omega⟩
  let t (j : ℕ) := if hj : j < xs.length then σ 0 (item j hj) else 0
  have row (j : ℕ) (hj : j < xs.length) :
      (xs.map fun a => [a, 0]).getD j [] = [xs.getD j 0, 0] := by simp [hj]
  apply FlowShop.sublist_of_two_windows (r := 2 * b) total t
  · intro j hj
    have hm := machine 0 (item j hj) A (by simp [item, A])
    rw [start] at hm
    simp only [t, dite_eq_left hj, item, A, Fin.val_zero, List.getD_cons_succ,
      List.getD_cons_zero, row j hj] at hm ⊢
    omega
  · intro j hj
    have hf := finish 0 (item j hj)
    simp only [t, dite_eq_left hj, item, Fin.val_zero, List.getD_cons_succ,
      List.getD_cons_zero, row j hj] at hf ⊢
    omega
  · intro j hj k hk hjk
    have hm := machine 0 (item j hj) (item k hk) (by simp [item, hjk.ne])
    simpa only [t, dite_eq_left hj, dite_eq_left hk, item, Fin.val_zero, List.getD_cons_succ,
      List.getD_cons_zero, row j hj, row k hk] using hm

private theorem schedule {xs : List ℕ} {b : ℕ} (total : xs.sum = 2 * b)
    (h : ∃ s : List ℕ, s.Sublist xs ∧ s.sum = b) :
    TwoMachineOpenShopReleaseDatesFeasible (shop xs b) := by
  obtain ⟨s, hs, hb⟩ := h
  obtain ⟨t, -, win, sep⟩ := FlowShop.placeSublist hs (l := 0) (r := 2 * b) (b := b)
    (d := 3 * b) (by omega) (by omega) (by omega)
  simp only [TwoMachineOpenShopReleaseDatesFeasible, FlowShopScheduling.len, shop,
    List.length_cons]
  rw [List.length_map]
  -- Place the second job's first operation and the items' second operations at zero.
  -- These zero-duration tasks then lie strictly inside no processing interval.
  let σ (p : Fin 2) (j : Fin (xs.length + 2)) :=
    if p.val = 0 then (b :: 0 :: t).getD j 0 else if j.val = 0 then 2 * b else 0
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · rintro p ⟨_ | _ | j, hj⟩
    · fin_cases p <;> simp [σ] <;> omega
    · fin_cases p <;> simp [σ]
      omega
    · have hj' : j < xs.length := by omega
      have hw := win j hj'
      simp [hj'] at hw
      fin_cases p <;> simp [σ, hj']
      omega
  · rintro p ⟨_ | _ | j, hj⟩ ⟨_ | _ | k, hk⟩ hne
    · exact (hne rfl).elim
    · fin_cases p <;> simp [σ]
    · have hk' : k < xs.length := by omega
      have hw := win k hk'
      simp [hk'] at hw
      fin_cases p <;> simp [σ, hk']
      omega
    · fin_cases p <;> simp [σ]
    · exact (hne rfl).elim
    · have hk' : k < xs.length := by omega
      fin_cases p <;> simp [σ, hk']
    · have hj' : j < xs.length := by omega
      have hw := win j hj'
      simp [hj'] at hw
      fin_cases p <;> simp [σ, hj']
      omega
    · have hj' : j < xs.length := by omega
      fin_cases p <;> simp [σ, hj']
    · have hj' : j < xs.length := by omega
      have hk' : k < xs.length := by omega
      have hjk : j ≠ k := by intro he; subst k; exact hne rfl
      fin_cases p
      · rcases lt_or_gt_of_ne hjk with hlt | hgt
        · simpa [σ, hj', hk'] using sep j hj' k hk' hlt
        · simpa [σ, hj', hk'] using (sep k hk' j hj' hgt).symm
      · simp [σ, hj', hk']
  · rintro ⟨_ | _ | j, hj⟩ p q hpq
    · fin_cases p <;> fin_cases q <;> simp [σ] at hpq ⊢ <;> omega
    · fin_cases p <;> fin_cases q <;> simp [σ] at hpq ⊢
    · have hj' : j < xs.length := by omega
      fin_cases p <;> fin_cases q <;> simp [σ, hj'] at hpq ⊢
  · rintro p ⟨_ | _ | j, hj⟩
    · fin_cases p <;> simp [σ]
      omega
    · simp
    · have hj' : j < xs.length := by omega
      simp [hj']

open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private theorem polyShop : PolyRaw (fun p : ℕ × List ℕ => shop p.2 p.1) := by
  have b : PolyRaw (fun p : ℕ × List ℕ => p.1) := PolyRaw.fst
  have xs : PolyRaw (fun p : ℕ × List ℕ => p.2) := PolyRaw.snd
  have mul : PolyRaw (fun p : ℕ × ℕ => p.1 * p.2) := BinaryNatArith.natMul_raw
  have twice := ((PolyRaw.const 2).pair b).comp mul
  have deadline := ((PolyRaw.const 3).pair b).comp mul
  have items := xs.listMap (f := fun _ a => [a, 0]) (PolyRaw.snd.cons (PolyRaw.const [0]))
  have dates := xs.listMap (f := fun _ _ => 0) (PolyRaw.const 0)
  have jobs := (b.cons b.singleton).cons (((PolyRaw.const 0).cons twice.singleton).cons items)
  exact ((PolyRaw.const 2).pair (jobs.pair deadline)).pair (b.cons ((PolyRaw.const 0).cons dates))

private def reduce (x : List Bool) : List Bool :=
  match bitDecode (α := List ℕ) x with
  | none => []
  | some xs => bitEncode (shop (xs.map (· * 2)) xs.sum)

private theorem polyReduce : ComplexityTheory.IsPolyTime reduce := by
  obtain ⟨f, hf, he⟩ := polyShop
  have valid := polyDecodable_list polyDecodable_nat _ polyId
  convert polyIte valid (MembershipMachine.isPolyTime_reduceToSubsetSum.comp hf) (polyConst [])
    using 1
  funext x
  cases hd : bitDecode (α := List ℕ) x with
  | none => simp [reduce, hd]
  | some xs =>
    simp only [reduce, hd, Option.isSome_some, ite_true, Function.comp_apply, reduceToSubsetSum,
      ← Cslib.Complexity.Karp.SSVerify.bitEncode_cons_eq_encodeSS]
    exact (he (xs.sum, xs.map (· * 2))).symm

private theorem reduce_correct (x : List Bool) :
    partitionDec x = twoMachineOpenShopReleaseDatesDec (reduce x) := by
  cases hd : bitDecode (α := List ℕ) x with
  | none => simp only [partitionDec, reduce, hd]; rfl
  | some xs =>
    have total : (xs.map (· * 2)).sum = 2 * xs.sum := by
      simpa [Nat.mul_comm] using List.sum_map_mul_right xs id 2
    have wf : WellFormed (shop (xs.map (· * 2)) xs.sum) := by simp [WellFormed, shop]
    rw [Bool.eq_iff_iff]
    simp only [partitionDec, reduce, hd, twoMachineOpenShopReleaseDatesDec, bitDecode_bitEncode,
      decide_eq_true_eq, wf, true_and, feasible_iff_doubled_sublist]
    exact ⟨schedule total, extract total⟩

/-- **SAT reduces to OPEN SHOP O2|r_i|Cmax.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Lawler, Lenstra, and Rinnooy Kan (1981; erratum 1982);
Brucker and Knust's classification (`O2|r_i|C_max`, strongly NP-hard). -/
public theorem satDec_polyManyOneRed_twoMachineOpenShopReleaseDates :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoMachineOpenShopReleaseDatesDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopReleaseDates
