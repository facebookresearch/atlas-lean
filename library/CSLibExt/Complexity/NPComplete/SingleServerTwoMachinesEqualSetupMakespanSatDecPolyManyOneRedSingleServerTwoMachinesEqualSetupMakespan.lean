/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespanDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# SAT reduces to TWO PARALLEL MACHINES WITH A SINGLE SERVER, equal setups, makespan

This module proves `satDec_polyManyOneRed_singleServerTwoMachinesEqualSetupMakespan`: SAT has a
polynomial-time many-one reduction to `P2;S1|s_i=s|Cmax`.

The reduction goes through PARTITION, which is NP-complete (`partition_npComplete`). A PARTITION
instance `a₁, …, aₙ` becomes the instance with setup time `s = 0`, processing times
`2a₁, …, 2aₙ` and bound `K = a₁ + ⋯ + aₙ`. With zero setup times the server constraint is void,
and the jobs on one machine fit below `K` exactly when their total processing time is at most `K`
(the jobs can be run back to back). As the total is `2K`, a schedule exists exactly when the
doubled numbers split into two halves of equal sum. The map on bit strings first applies the
PARTITION-to-SUBSET-SUM map, which doubles the numbers, then reframes its output with
finite-state scans. Bit strings that do not decode to a PARTITION instance go to a fixed
no-instance.

The argument here is the classical PARTITION reduction for two parallel machines, specialised to
setup time `0`. For the NP-hardness of the problem with the server constraint see N. G. Hall,
C. N. Potts and C. Sriskandarajah, "Parallel machine scheduling with a common server", Discrete
Applied Mathematics 102 (2000), 223-243.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespan

section Helpers

open MetaMathlibExt.Complexity.NPComplete.Partition
open ComplexityTheory BitstringEncoding Computability Turing
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### Index sets and sublists -/

private theorem sum_range_getD (ws : List ℕ) :
    ∑ v ∈ Finset.range ws.length, ws.getD v 0 = ws.sum := by
  induction ws with
  | nil => simp
  | cons a ws ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.sum_cons, ih]
    omega

private theorem sum_cons_split (a : ℕ) (ws : List ℕ) (C : Finset ℕ)
    (hsub : C ⊆ Finset.range (ws.length + 1)) :
    ∑ v ∈ C, (a :: ws).getD v 0 =
      (∑ v ∈ (Finset.range ws.length).filter (fun i => i + 1 ∈ C), ws.getD v 0) +
        (if 0 ∈ C then a else 0) := by
  have h : ∑ v ∈ C, (a :: ws).getD v 0 =
      ∑ v ∈ Finset.range (ws.length + 1), if v ∈ C then (a :: ws).getD v 0 else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
  rw [h, Finset.sum_range_succ', Finset.sum_filter]
  simp

private theorem exists_finset_iff (ws : List ℕ) (t : ℕ) :
    (∃ C : Finset ℕ, (∀ v ∈ C, v < ws.length) ∧ ∑ v ∈ C, ws.getD v 0 = t) ↔
      ∃ s : List ℕ, s.Sublist ws ∧ s.sum = t := by
  induction ws generalizing t with
  | nil =>
    constructor
    · rintro ⟨C, hC, rfl⟩
      have hC0 : C = ∅ :=
        Finset.eq_empty_of_forall_notMem fun v hv => by simpa using hC v hv
      subst hC0
      exact ⟨[], List.Sublist.slnil, by simp⟩
    · rintro ⟨s, hs, rfl⟩
      rw [List.sublist_nil.mp hs]
      exact ⟨∅, by simp, by simp⟩
  | cons a ws ih =>
    constructor
    · rintro ⟨C, hC, rfl⟩
      have hsub : C ⊆ Finset.range (ws.length + 1) := fun v hv =>
        Finset.mem_range.mpr (by simpa using hC v hv)
      obtain ⟨s, hs, hsum⟩ := (ih _).mp
        ⟨(Finset.range ws.length).filter (fun i => i + 1 ∈ C), fun v hv => by
          simp only [Finset.mem_filter, Finset.mem_range] at hv
          exact hv.1, rfl⟩
      rw [sum_cons_split a ws C hsub, ← hsum]
      by_cases h0 : 0 ∈ C
      · exact ⟨a :: s, hs.cons_cons a, by simp [h0, Nat.add_comm]⟩
      · exact ⟨s, hs.cons a, by simp [h0]⟩
    · rintro ⟨s, hs, rfl⟩
      rcases List.sublist_cons_iff.mp hs with hs | ⟨r, rfl, hr⟩
      · obtain ⟨C, hC, hsum⟩ := (ih _).mpr ⟨s, hs, rfl⟩
        refine ⟨C.image (· + 1), ?_, ?_⟩
        · intro v hv
          simp only [Finset.mem_image] at hv
          obtain ⟨u, hu, rfl⟩ := hv
          simpa using hC u hu
        · rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ_injective h)]
          simpa using hsum
      · obtain ⟨C, hC, hsum⟩ := (ih _).mpr ⟨r, hr, rfl⟩
        refine ⟨insert 0 (C.image (· + 1)), ?_, ?_⟩
        · intro v hv
          simp only [Finset.mem_insert, Finset.mem_image] at hv
          rcases hv with rfl | ⟨u, hu, rfl⟩
          · simp
          · simpa using hC u hu
        · rw [Finset.sum_insert (by simp),
            Finset.sum_image (fun _ _ _ _ h => Nat.succ_injective h)]
          simp only [List.getD_cons_succ, List.getD_cons_zero, List.sum_cons, hsum]

private theorem sum_map_double (l : List ℕ) : (l.map (· * 2)).sum = l.sum * 2 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, Nat.add_mul]

private theorem partition_double (as : List ℕ) :
    PartitionFeasible (as.map (· * 2)) ↔ PartitionFeasible as := by
  constructor
  · rintro ⟨s', hs', he⟩
    obtain ⟨s, hs, rfl⟩ := List.sublist_map_iff.mp hs'
    refine ⟨s, hs, ?_⟩
    rw [sum_map_double, sum_map_double] at he
    omega
  · rintro ⟨s, hs, he⟩
    refine ⟨s.map (· * 2), hs.map _, ?_⟩
    rw [sum_map_double, sum_map_double]
    omega

private theorem get_eq_getD (ps : List ℕ) (j : Fin ps.length) : ps.get j = ps.getD j 0 := by
  simp

private theorem sum_fin_eq (ps : List ℕ) (S : Finset (Fin ps.length)) :
    ∑ j ∈ S, ps.get j = ∑ v ∈ S.map Fin.valEmbedding, ps.getD v 0 := by
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun j _ => get_eq_getD ps j

private theorem sum_univ_get (ps : List ℕ) : ∑ j : Fin ps.length, ps.get j = ps.sum := by
  rw [← sum_range_getD, ← Fin.sum_univ_eq_sum_range (fun v => ps.getD v 0)]
  exact Finset.sum_congr rfl fun j _ => get_eq_getD ps j

private theorem sum_two_machines (ps : List ℕ) (μ : Fin ps.length → Fin 2) :
    ∑ j ∈ Finset.univ.filter (fun j => μ j = 0), ps.get j +
      ∑ j ∈ Finset.univ.filter (fun j => μ j = 1), ps.get j = ps.sum := by
  have h1 : Finset.univ.filter (fun j => μ j = 1) =
      Finset.univ.filter (fun j => ¬ μ j = 0) := by
    refine Finset.filter_congr fun j _ => ?_
    have : ∀ a : Fin 2, a = 1 ↔ ¬ a = 0 := by decide
    exact this (μ j)
  rw [h1, Finset.sum_filter_add_sum_filter_not, sum_univ_get]

/-- Splitting the jobs onto two machines with load at most `K` each is PARTITION when the total
processing time is `2K`. -/
private theorem exists_split_iff (ps : List ℕ) (K : ℕ) (hK : ps.sum = 2 * K) :
    (∃ μ : Fin ps.length → Fin 2,
        ∀ m, ∑ j ∈ Finset.univ.filter (fun j => μ j = m), ps.get j ≤ K) ↔
      PartitionFeasible ps := by
  constructor
  · rintro ⟨μ, hμ⟩
    have h0 := hμ 0
    have h1 := hμ 1
    have htot := sum_two_machines ps μ
    obtain ⟨s, hs, hsum⟩ := (exists_finset_iff ps
      (∑ j ∈ Finset.univ.filter (fun j => μ j = 0), ps.get j)).mp
      ⟨(Finset.univ.filter (fun j => μ j = 0)).map Fin.valEmbedding, fun v hv => by
        simp only [Finset.mem_map, Fin.valEmbedding_apply] at hv
        obtain ⟨j, -, rfl⟩ := hv
        exact j.isLt, (sum_fin_eq ps _).symm⟩
    exact ⟨s, hs, by omega⟩
  · rintro ⟨s, hs, he⟩
    obtain ⟨C, hC, hCs⟩ := (exists_finset_iff ps s.sum).mpr ⟨s, hs, rfl⟩
    obtain ⟨μ, hμ⟩ : ∃ μ : Fin ps.length → Fin 2,
        μ = fun j : Fin ps.length => (if (j : ℕ) ∈ C then 0 else 1 : Fin 2) :=
      ⟨_, rfl⟩
    refine ⟨μ, ?_⟩
    have hmap : (Finset.univ.filter (fun j => μ j = 0)).map Fin.valEmbedding = C := by
      subst hμ
      ext v
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply]
      constructor
      · rintro ⟨j, hj, rfl⟩
        by_contra h
        simp [h] at hj
      · intro hv
        exact ⟨⟨v, hC v hv⟩, by simp [hv], rfl⟩
    have h0 : ∑ j ∈ Finset.univ.filter (fun j => μ j = 0), ps.get j = K := by
      rw [sum_fin_eq, hmap, hCs]
      omega
    have htot := sum_two_machines ps μ
    intro m
    have hm : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    rcases hm m with rfl | rfl <;> omega

/-! ### Schedules with zero setup times -/

/-- The start time of job `j` when every machine runs its jobs back to back in index order. -/
private def startTime (ps : List ℕ) (μ : Fin ps.length → Fin 2) (j : Fin ps.length) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => μ i = μ j ∧ i < j), ps.get i

private theorem startTime_add_le (ps : List ℕ) (μ : Fin ps.length → Fin 2) (j : Fin ps.length)
    (T : Finset (Fin ps.length))
    (hT : insert j (Finset.univ.filter (fun i => μ i = μ j ∧ i < j)) ⊆ T) :
    startTime ps μ j + ps.get j ≤ ∑ i ∈ T, ps.get i := by
  have h := Finset.sum_le_sum_of_subset (f := fun i => ps.get i) hT
  rw [Finset.sum_insert (by simp)] at h
  unfold startTime
  omega

private theorem startTime_add_le_of_lt (ps : List ℕ) (μ : Fin ps.length → Fin 2)
    {j k : Fin ps.length} (hjk : j < k) (hμ : μ j = μ k) :
    startTime ps μ j + ps.get j ≤ startTime ps μ k := by
  refine startTime_add_le ps μ j _ fun i hi => ?_
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  rcases hi with rfl | ⟨h1, h2⟩
  · exact ⟨hμ, hjk⟩
  · exact ⟨h1.trans hμ, h2.trans hjk⟩

private theorem disjoint_Ico_of_le {a b c d : ℕ} (h : b ≤ c) :
    Disjoint (Finset.Ico a b) (Finset.Ico c d) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_Ico] at hx hx'
  omega

/-- With zero setup times, a schedule of makespan at most `K` exists exactly when the jobs split
onto the two machines with total processing time at most `K` on each. -/
private theorem feasible_zero_iff (ps : List ℕ) (K : ℕ) :
    SingleServerTwoMachinesEqualSetupMakespanFeasible ((0, ps, K) :
        SingleServerTwoMachinesEqualSetupMakespanInstance) ↔
      ∃ μ : Fin ps.length → Fin 2,
        ∀ m, ∑ j ∈ Finset.univ.filter (fun j => μ j = m), ps.get j ≤ K := by
  constructor
  · rintro ⟨μ, t, ⟨-, hm⟩, hK⟩
    have hm' : ∀ j k, j ≠ k → μ j = μ k →
        Disjoint (Finset.Ico (t j) (t j + ps.get j)) (Finset.Ico (t k) (t k + ps.get k)) :=
      fun j k h1 h2 => hm j k h1 h2
    have hK' : ∀ j, t j + ps.get j ≤ K := hK
    refine ⟨μ, fun m => ?_⟩
    have hcard := Finset.card_biUnion
      (s := Finset.univ.filter (fun j => μ j = m))
      (t := fun j => Finset.Ico (t j) (t j + ps.get j)) (by
        intro j hj k hk hjk
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj hk
        exact hm' j k hjk (hj.trans hk.symm))
    have hsub : (Finset.univ.filter (fun j => μ j = m)).biUnion
        (fun j => Finset.Ico (t j) (t j + ps.get j)) ⊆ Finset.range K := by
      intro x hx
      simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_range] at hx ⊢
      obtain ⟨j, -, h1, h2⟩ := hx
      have := hK' j
      omega
    have hle := Finset.card_le_card hsub
    rw [hcard, Finset.card_range] at hle
    simpa using hle
  · rintro ⟨μ, hμ⟩
    refine ⟨μ, startTime ps μ, ⟨fun j k _ => ?_, fun j k hjk hμjk => ?_⟩, fun j => ?_⟩
    · simp
    · change Disjoint (Finset.Ico (startTime ps μ j) (startTime ps μ j + 0 + ps.get j))
        (Finset.Ico (startTime ps μ k) (startTime ps μ k + 0 + ps.get k))
      rcases lt_or_gt_of_ne hjk with h | h
      · exact disjoint_Ico_of_le (by simpa using startTime_add_le_of_lt ps μ h hμjk)
      · exact (disjoint_Ico_of_le
          (by simpa using startTime_add_le_of_lt ps μ h hμjk.symm)).symm
    · change startTime ps μ j + 0 + ps.get j ≤ K
      have h := startTime_add_le ps μ j (Finset.univ.filter (fun i => μ i = μ j)) (by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rcases hi with rfl | ⟨h1, -⟩
        · rfl
        · exact h1)
      have := hμ (μ j)
      omega

/-! ### The instances -/

/-- The instance with setup time `0`, processing times `ds` and bound `K`. -/
private def zeroSetup (ds : List ℕ) (K : ℕ) : SingleServerTwoMachinesEqualSetupMakespanInstance :=
  (0, ds, K)

private theorem zeroSetup_correct (as : List ℕ) :
    (WellFormed (zeroSetup (as.map (· * 2)) as.sum) ∧
        SingleServerTwoMachinesEqualSetupMakespanFeasible
          (zeroSetup (as.map (· * 2)) as.sum)) ↔ PartitionFeasible as := by
  unfold zeroSetup
  rw [WellFormed, true_and, feasible_zero_iff,
    exists_split_iff _ _ (by rw [sum_map_double]; ring), partition_double]

/-- The fixed no-instance: one job of processing time `1` and bound `0`. -/
private def noInst : SingleServerTwoMachinesEqualSetupMakespanInstance := (0, [1], 0)

private theorem not_noInst :
    ¬ (WellFormed noInst ∧ SingleServerTwoMachinesEqualSetupMakespanFeasible noInst) := by
  rintro ⟨-, μ, t, -, hK⟩
  have h : t ⟨0, by decide⟩ + 0 + 1 ≤ 0 := hK ⟨0, by decide⟩
  omega

/-! ### The map on bit strings -/

/-- Reframe a SUBSET-SUM encoding `(t, ds)` as the zero-setup instance `(0, ds, t)`. -/
private def frameOut (y : List Bool) : List Bool :=
  delimit (encodeNat 0) ++ (delimit (field false true y) ++ field true false y)

private theorem polyFrameOut : IsPolyTime frameOut :=
  polyAppend (polyConst _) (polyPack (polyField false true) (polyField true false))

private theorem bitEncode_listNat (T : List ℕ) :
    bitEncode T = T.flatMap fun a => delimit (encodeNat a) := by
  change ((T.map bitEncode).map delimit).flatten = _
  simp [List.flatMap, Function.comp_def]

private theorem frameOut_encodeSS (ds : List ℕ) (t : ℕ) :
    frameOut (encodeSS ds t) = bitEncode (zeroSetup ds t) := by
  have hf : field false true (encodeSS ds t) = bitEncode ds := by
    rw [encodeSS, field_delimit, bitEncode_listNat]
    simp
  have ht : field true false (encodeSS ds t) = encodeNat t := by
    rw [encodeSS, field_delimit]
    simp
  rw [frameOut, hf, ht]
  rfl

/-- The reduction from PARTITION on bit strings. -/
private def reduce (x : List Bool) : List Bool :=
  if (bitDecode (α := List ℕ) x).isSome then (frameOut ∘ reduceToSubsetSum) x
  else (fun _ => bitEncode noInst) x

private theorem isPolyTime_reduce : IsPolyTime reduce :=
  polyIte (polyDecodable_list polyDecodable_nat _ ⟨Turing.idComputableInPolyTime bitEncode⟩)
    (MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFrameOut)
    (polyConst (bitEncode noInst))

private theorem partitionDec_polyManyOneRed :
    PolyManyOneRed partitionDec singleServerTwoMachinesEqualSetupMakespanDec := by
  classical
  refine ⟨reduce, isPolyTime_reduce, fun x => ?_⟩
  cases h : bitDecode (α := List ℕ) x with
  | none =>
    have hr : reduce x = bitEncode noInst := by simp [reduce, h]
    rw [hr]
    simp only [partitionDec, h, singleServerTwoMachinesEqualSetupMakespanDec,
      bitDecode_bitEncode]
    exact (decide_eq_false not_noInst).symm
  | some as =>
    have hr : reduce x = bitEncode (zeroSetup (as.map (· * 2)) as.sum) := by
      simp only [reduce, h, Option.isSome_some, ↓reduceIte, Function.comp_apply,
        reduceToSubsetSum]
      exact frameOut_encodeSS _ _
    rw [hr]
    simp only [partitionDec, h, singleServerTwoMachinesEqualSetupMakespanDec,
      bitDecode_bitEncode]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, zeroSetup_correct]

end Helpers

/-- **SAT reduces to TWO PARALLEL MACHINES WITH A SINGLE SERVER, equal setups, makespan
(`P2;S1|s_i=s|Cmax`).** The reduction is polynomial-time and preserves the decision on every bit
string.

For the underlying NP-hardness result: Hall, Potts and Sriskandarajah (2000), as recorded in the
Brucker-Knust classification. -/
public theorem satDec_polyManyOneRed_singleServerTwoMachinesEqualSetupMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec singleServerTwoMachinesEqualSetupMakespanDec
    := by
  exact Cslib.Complexity.PolyManyOneRed.trans
    (MetaMathlibExt.Complexity.NPComplete.Partition.partition_npComplete.2 _
      Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    partitionDec_polyManyOneRed

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespan
