/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardinessDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardiness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# From single-machine weighted tardiness to two machines with one server

Use each task's positive length as its setup time, adding one to its due date to offset
unit processing. The server carries out the original schedule. Alternating machines in
start-time order lets a processing step overlap the next setup, but that setup takes at
least one unit, so the machine is free by the following setup. Conversely, the server
alone separates all the original tasks.

The source requires all numeric fields to be positive. Both a failed decode and a failed
positivity check map to the empty bit string, which cannot encode a target instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardiness

open SequencingToMinimizeWeightedTardiness Finset
open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Job := ℕ × ℕ × ℕ

private def shift (j : Job) : Job := (j.1, j.2.1, j.2.2 + 1)

private theorem server_iff {n : ℕ} {l t : Fin n → ℕ} (hl : ∀ j, 0 < l j) :
    IsOneProcessorSchedule l t ↔ ∃ μ, IsSingleServerSchedule 2 l (fun _ => 1) μ t := by
  constructor
  · intro ht
    let earlier (j : Fin n) := univ.filter fun k => t k < t j
    let μ (j : Fin n) : Fin 2 := ⟨(earlier j).card % 2, Nat.mod_lt _ (by decide)⟩
    -- If the two setups touch, no third job can start between them.
    have gap (j k : Fin n) (h : t j < t k) (he : μ j = μ k) : t j + l j < t k := by
      refine lt_of_le_of_ne (ht.2 k j h) fun htight => ?_
      have hstep : earlier k = insert j (earlier j) := by
        ext a
        simp only [earlier, mem_filter, mem_univ, true_and, mem_insert]
        constructor
        · intro ha
          rcases lt_trichotomy (t a) (t j) with hlt | heq | hgt
          · exact Or.inr hlt
          · exact Or.inl (ht.1 heq)
          · have := ht.2 a j hgt
            omega
        · rintro (rfl | ha)
          · exact h
          · exact ha.trans h
      have hc : (earlier k).card = (earlier j).card + 1 := by
        rw [hstep, card_insert_of_notMem (by simp [earlier])]
      have hm : (earlier j).card % 2 = (earlier k).card % 2 := congrArg Fin.val he
      omega
    have separate {a b c d : ℕ} (h : b ≤ c) : Disjoint (Ico a b) (Ico c d) :=
      disjoint_left.mpr fun _ hx hy => (mem_Ico.mp hx).2.not_ge (h.trans (mem_Ico.mp hy).1)
    refine ⟨μ, ?_, ?_⟩
    · intro j k hjk
      rcases (ht.1.ne hjk).lt_or_gt with h | h
      · exact separate (ht.2 k j h)
      · exact (separate (ht.2 j k h)).symm
    · intro j k hjk he
      rcases (ht.1.ne hjk).lt_or_gt with h | h
      · exact separate (gap j k h he)
      · exact (separate (gap k j h he.symm)).symm
  · rintro ⟨μ, hs, -⟩
    have sep (j k : Fin n) (hne : j ≠ k) (h : t j ≤ t k) : t j + l j ≤ t k := by
      by_contra! hlt
      exact disjoint_left.mp (hs j k hne) (mem_Ico.mpr ⟨h, hlt⟩)
        (mem_Ico.mpr ⟨le_rfl, Nat.lt_add_of_pos_right (hl k)⟩)
    constructor
    · intro j k he
      by_contra hne
      have := sep j k hne he.le
      have := hl j
      omega
    · intro k j h
      exact sep j k (fun e => h.ne (congrArg t e)) h.le

private theorem feasible_iff (i : TwoMachineSingleServerUnitInstance) (hw : WellFormed i) :
    SequencingToMinimizeWeightedTardinessFeasible i ↔
      TwoMachineSingleServerUnitWeightedTardinessFeasible (i.1.map shift, i.2) := by
  -- Transport the job indices along the length equality before comparing the two sums.
  suffices aux : ∀ (n : ℕ) (e : n = i.1.length),
      SequencingToMinimizeWeightedTardinessFeasible i ↔
        ∃ t : Fin n → ℕ, ∃ μ,
          IsSingleServerSchedule 2 (taskLength i ∘ Fin.cast e) (fun _ => 1) μ t ∧
          (∑ j, weight i (j.cast e) * (t j + taskLength i (j.cast e) - deadline i (j.cast e))) ≤
            i.2 by
    unfold TwoMachineSingleServerUnitWeightedTardinessFeasible
    rw [exists_comm]
    simpa only [taskLength, deadline, weight, Function.comp_def, List.get_eq_getElem,
      List.getElem_map, Fin.val_cast, shift, Nat.add_sub_add_right] using
      aux (i.1.map shift).length (List.length_map shift)
  intro n e
  subst n
  have hl : ∀ j, 0 < taskLength i j := fun j => (hw.1 _ (i.1.get_mem j)).1
  unfold SequencingToMinimizeWeightedTardinessFeasible
  refine exists_congr fun t => ?_
  rw [server_iff hl, exists_and_right]
  refine and_congr_right fun _ => ?_
  rw [sum_filter_of_ne (by
    intro j _ h
    exact lt_of_not_ge fun e => h (by rw [Nat.sub_eq_zero_of_le e, zero_mul]))]
  simp only [Fin.cast_refl, id_eq, mul_comm]

private def checkJob (b : Bool) (j : Job) : Bool :=
  b && decide (0 < j.1) && decide (0 < j.2.1) && decide (0 < j.2.2)

private def valid (i : TwoMachineSingleServerUnitInstance) : Bool :=
  i.1.foldl checkJob (decide (0 < i.2))

private theorem valid_iff (i : TwoMachineSingleServerUnitInstance) :
    valid i = true ↔ WellFormed i := by
  have aux (xs : List Job) (b : Bool) : xs.foldl checkJob b = true ↔
      (∀ j ∈ xs, 0 < j.1 ∧ 0 < j.2.1 ∧ 0 < j.2.2) ∧ b = true := by
    induction xs generalizing b with
    | nil => simp
    | cons j xs ih => simp [ih, checkJob, and_assoc, and_comm]
  simpa only [valid, WellFormed, decide_eq_true_eq] using aux i.1 (decide (0 < i.2))

private def emit (i : TwoMachineSingleServerUnitInstance) : List Bool :=
  if valid i then bitEncode (i.1.map shift, i.2) else []

private def reduce (x : List Bool) := (bitDecode x).elim [] emit

private theorem reduce_poly : IsPolyTime reduce := by
  have hpos : PolyRaw (fun n : ℕ => decide (0 < n)) :=
    ((PolyRaw.const 0).pair PolyRaw.id).comp PolyRaw.natLt
  have hs : PolyRaw (fun p : Bool × Job => checkJob p.1 p.2) := by
    have hj : PolyRaw (fun p : Bool × Job => p.2) := PolyRaw.snd
    have h := hj.comp PolyRaw.snd
    exact PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and
      (PolyRaw.boolOp Bool.and PolyRaw.fst ((hj.comp PolyRaw.fst).comp hpos))
      ((h.comp PolyRaw.fst).comp hpos)) ((h.comp PolyRaw.snd).comp hpos)
  have hv : PolyRaw valid := by
    have hf := hs.foldl 1 (by intro b xs; simp [PolyRaw.encode_bool])
    exact ((PolyRaw.snd.comp hpos).pair PolyRaw.fst).comp hf
  have hshift : PolyRaw shift :=
    PolyRaw.pair PolyRaw.fst (PolyRaw.pair (PolyRaw.snd.comp PolyRaw.fst)
      ((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.succ))
  have hm : PolyRaw (fun i : TwoMachineSingleServerUnitInstance => i.1.map shift) :=
    PolyRaw.listMap (f := fun _ => shift) PolyRaw.fst (PolyRaw.snd.comp hshift)
  have he : PolyRaw (bitEncode (α := TwoMachineSingleServerUnitInstance)) :=
    ⟨bitEncode, MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun _ => rfl⟩
  have ho : PolyRaw emit := hv.ite ((hm.pair PolyRaw.snd).comp he) PolyRaw.nil
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  exact PolyRaw.decodeElim
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod c (polyCanonical_prod c c))) c)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod d (polyDecodable_prod d d))) d)
    ho []

private theorem reduce_correct (x : List Bool) :
    sequencingToMinimizeWeightedTardinessDec x =
      twoMachineSingleServerUnitWeightedTardinessDec (reduce x) := by
  have hnil : twoMachineSingleServerUnitWeightedTardinessDec [] = false := rfl
  unfold sequencingToMinimizeWeightedTardinessDec reduce
  cases h : bitDecode (α := TwoMachineSingleServerUnitInstance) x with
  | none => rfl
  | some i =>
    by_cases hw : WellFormed i
    · simp [emit, valid_iff, hw, twoMachineSingleServerUnitWeightedTardinessDec,
        feasible_iff i hw]
    · simp [emit, valid_iff, hw, hnil]

/-- **SAT reduces to TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit processing times, total
weighted tardiness (`P2;S1|p_i=1|Σw_iT_i`).** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Hall, Potts and Sriskandarajah (2000), as recorded in the
Brucker-Knust classification. -/
public theorem satDec_polyManyOneRed_twoMachineSingleServerUnitWeightedTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoMachineSingleServerUnitWeightedTardinessDec :=
  satDec_polyManyOneRed_sequencingToMinimizeWeightedTardiness.trans
    ⟨reduce, reduce_poly, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardiness
