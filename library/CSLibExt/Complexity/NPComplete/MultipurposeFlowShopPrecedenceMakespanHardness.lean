/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceMakespanDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingDefs
import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingSatDecPolyManyOneRedPrecedenceConstrainedScheduling
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Finset.Card

/-!
# SAT reduces to `FMPM|prec; p_ij = 1|C_max`

This module proves `satDec_polyManyOneRed_multipurposeFlowShopPrecedenceMakespan`: SAT reduces to
the MPM flow shop with precedence constraints and unit processing times.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceMakespan

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open PrecedenceConstrainedScheduling
  (PrecedenceConstrainedSchedulingInstance PrecedenceConstrainedSchedulingFeasible)

/-! ### From unit tasks to a flow shop with one stage -/

-- Every task length is `1`.
private def unitLengths (ls : List ℕ) : Bool :=
  decide ((ls.flatMap fun l => if l = 1 then [] else [l]).length = 0)

-- The machine count, capped at one more than the number of tasks.
private def machines (i : PrecedenceConstrainedSchedulingInstance) : ℕ :=
  if i.2.1 < i.1.length + 1 then i.2.1 else i.1.length + 1

-- The flow shop with one stage on the capped machines, with a fixed no-instance when a task length
-- is not `1`, there is no machine or the deadline is `0`.
private def toFlowShop (i : PrecedenceConstrainedSchedulingInstance) :
    MultipurposeFlowShopPrecedenceMakespanInstance :=
  if unitLengths i.1 && decide (0 < i.2.1) && decide (0 < i.2.2.2) then
    (machines i, [List.range (machines i)], i.1.map fun _ => [1], i.2.2.1, i.2.2.2)
  else (0, [], [], [], 0)

private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := PrecedenceConstrainedSchedulingInstance) x).elim
    ((0, [], [], [], 0) : MultipurposeFlowShopPrecedenceMakespanInstance) toFlowShop)

private theorem unitLengths_iff {ls : List ℕ} : unitLengths ls = true ↔ ∀ l ∈ ls, l = 1 := by
  simp only [unitLengths, decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
  refine forall₂_congr fun l _ => ?_
  split_ifs with h <;> simp [h]

/-! ### Schedules of unit tasks -/

-- Start times of `k` unit tasks: at most `m` tasks start together, every task is done by `D`, and
-- for every listed pair `(t, t')` task `t` is done before task `t'` starts.
private def UnitSchedule (k m : ℕ) (prs : List (ℕ × ℕ)) (D : ℕ) : Prop :=
  ∃ σ : Fin k → ℕ, (∀ u, (Finset.univ.filter fun t => σ t = u).card ≤ m) ∧
    (∀ t, σ t + 1 ≤ D) ∧ ∀ t t' : Fin k, ((t : ℕ), (t' : ℕ)) ∈ prs → σ t + 1 ≤ σ t'

private theorem feasible_iff_unitSchedule {i : PrecedenceConstrainedSchedulingInstance}
    (h1 : ∀ l ∈ i.1, l = 1) :
    PrecedenceConstrainedSchedulingFeasible i ↔
      UnitSchedule i.1.length i.2.1 i.2.2.1 i.2.2.2 := by
  have hl : ∀ t, PrecedenceConstrainedScheduling.taskLength i t = 1 := fun t =>
    h1 _ (List.get_mem _ _)
  have hrun : ∀ (σ : PrecedenceConstrainedScheduling.Task i → ℕ) u,
      PrecedenceConstrainedScheduling.running i σ u = Finset.univ.filter fun t => σ t = u := by
    intro σ u
    ext t
    simp only [PrecedenceConstrainedScheduling.running, Finset.mem_filter, Finset.mem_univ,
      true_and, hl]
    constructor
    · rintro ⟨h₁, h₂⟩
      omega
    · intro h
      exact ⟨by omega, by omega⟩
  simp only [PrecedenceConstrainedSchedulingFeasible, UnitSchedule, hrun, hl]
  rfl

-- More machines than tasks change nothing.
private theorem unitSchedule_machines (i : PrecedenceConstrainedSchedulingInstance) :
    UnitSchedule i.1.length i.2.1 i.2.2.1 i.2.2.2 ↔
      UnitSchedule i.1.length (machines i) i.2.2.1 i.2.2.2 := by
  have hk : ∀ (σ : Fin i.1.length → ℕ) u,
      (Finset.univ.filter fun t => σ t = u).card ≤ i.1.length := fun σ u =>
    (Finset.card_filter_le _ _).trans (by simp)
  unfold machines
  constructor
  · rintro ⟨σ, hc, hD, hp⟩
    refine ⟨σ, fun u => ?_, hD, hp⟩
    have h₁ := hc u
    have h₂ := hk σ u
    split_ifs <;> omega
  · rintro ⟨σ, hc, hD, hp⟩
    refine ⟨σ, fun u => ?_, hD, hp⟩
    have h₁ := hc u
    split_ifs at h₁ <;> omega

/-! ### The flow shop with one stage -/

-- With one stage, a job is done one unit after its only operation starts.
private theorem completionTime_one {m n : ℕ} (σ : Fin n → Fin [List.range m].length → ℕ)
    (j : Fin n) : completionTime (fun _ _ => 1) σ j = σ j ⟨0, by simp⟩ + 1 := by
  have hs : ∀ s : Fin [List.range m].length, s = ⟨0, by simp⟩ := fun s =>
    Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq s.isLt List.length_singleton))
  apply le_antisymm
  · exact Finset.sup_le fun s _ => by rw [hs s]
  · exact Finset.le_sup (f := fun s => σ j s + 1) (Finset.mem_univ _)

-- A flow shop with one stage whose machine set is all `m` machines schedules unit jobs exactly as
-- `m` identical machines do: jobs starting together run on different machines.
private theorem flowShop_feasible_iff {m : ℕ} (J : List (List ℕ)) (prs : List (ℕ × ℕ)) (D : ℕ) :
    MultipurposeFlowShopPrecedenceMakespanFeasible (m, [List.range m], J, prs, D) ↔
      UnitSchedule J.length m prs D := by
  classical
  have hs : ∀ s : Fin [List.range m].length, s = ⟨0, by simp⟩ := fun s =>
    Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq s.isLt List.length_singleton))
  constructor
  · rintro ⟨σ, a, ⟨⟨-, -, hdis⟩, hprec⟩, hK⟩
    refine ⟨fun t => σ t ⟨0, by simp⟩, fun u => ?_, fun t => ?_, fun t t' h => ?_⟩
    · calc _ ≤ (Finset.univ : Finset (Fin m)).card := by
            refine Finset.card_le_card_of_injOn (fun t => a t ⟨0, by simp⟩)
              (fun _ _ => Finset.mem_univ _) fun t ht t' ht' heq => ?_
            by_contra hne
            have hd := hdis t ⟨0, by simp⟩ t' ⟨0, by simp⟩
              (fun h => hne (Prod.ext_iff.mp h).1) heq
            have hu : σ t ⟨0, by simp⟩ = u := by simpa using ht
            have hu' : σ t' ⟨0, by simp⟩ = u := by simpa using ht'
            exact Finset.disjoint_left.mp hd (Finset.mem_Ico.mpr ⟨hu.le, Nat.lt_succ_of_le hu.ge⟩)
              (Finset.mem_Ico.mpr ⟨hu'.le, Nat.lt_succ_of_le hu'.ge⟩)
        _ = m := Finset.card_fin m
    · have := hK t
      rwa [completionTime_one] at this
    · have := hprec t t' h ⟨0, by simp⟩
      rwa [completionTime_one] at this
  · rintro ⟨σ, hcap, hD, hprec⟩
    -- The rank of a job among the jobs that start with it.
    let rank : Fin J.length → ℕ := fun t =>
      (Finset.univ.filter fun t' => σ t' = σ t ∧ t' < t).card
    have hrank : ∀ t, rank t < m := fun t => by
      refine lt_of_lt_of_le (Finset.card_lt_card (Finset.ssubset_iff.mpr ⟨t, ?_, ?_⟩))
        (hcap (σ t))
      · simp
      · intro t' ht'
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at ht' ⊢
        rcases ht' with rfl | ht'
        · rfl
        · exact ht'.1
    have hlt : ∀ t t', σ t = σ t' → t < t' → rank t < rank t' := fun t t' hσ htt' => by
      refine Finset.card_lt_card (Finset.ssubset_iff.mpr ⟨t, ?_, ?_⟩)
      · simp
      · intro t'' ht''
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at ht'' ⊢
        rcases ht'' with rfl | ht''
        · exact ⟨hσ, htt'⟩
        · exact ⟨ht''.1.trans hσ, ht''.2.trans htt'⟩
    refine ⟨fun t _ => σ t, fun t _ => ⟨rank t, hrank t⟩, ⟨⟨fun t s => ?_, fun t s h => ?_,
      fun t s t' s' hne heq => ?_⟩, fun t t' h s => ?_⟩, fun t => ?_⟩
    · rw [hs s]
      exact List.mem_range.mpr (hrank t)
    · have := s.isLt
      simp only [List.length_singleton] at h
      omega
    · have htt' : t ≠ t' := fun h' => hne (by rw [h', hs s, hs s'])
      have hr : rank t = rank t' := congrArg Fin.val heq
      have hσ : σ t ≠ σ t' := fun hσ => by
        rcases lt_or_gt_of_ne htt' with h' | h'
        · exact absurd hr (hlt t t' hσ h').ne
        · exact absurd hr (hlt t' t hσ.symm h').ne'
      refine Finset.disjoint_left.mpr fun x hx hx' => hσ ?_
      simp only [Finset.mem_Ico] at hx hx'
      omega
    · rw [completionTime_one]
      exact hprec t t' h
    · rw [completionTime_one]
      exact hD t

/-! ### The reduction preserves the decision -/

private theorem pcsDec_eq_flowShopDec (x : List Bool) :
    PrecedenceConstrainedScheduling.precedenceConstrainedSchedulingDec x =
      multipurposeFlowShopPrecedenceMakespanDec (reduce x) := by
  have hdec : ∀ T : MultipurposeFlowShopPrecedenceMakespanInstance,
      multipurposeFlowShopPrecedenceMakespanDec (bitEncode T) = true ↔
        WellFormed T ∧ MultipurposeFlowShopPrecedenceMakespanFeasible T :=
    fun T => by simp [multipurposeFlowShopPrecedenceMakespanDec]
  rw [Bool.eq_iff_iff, reduce, hdec]
  unfold PrecedenceConstrainedScheduling.precedenceConstrainedSchedulingDec
  cases hx : bitDecode (α := PrecedenceConstrainedSchedulingInstance) x with
  | none => exact iff_of_false (by simp) fun h => h.1.1.1 rfl
  | some i =>
    obtain ⟨ls, m, prs, D⟩ := i
    simp only [Option.elim_some, decide_eq_true_eq]
    by_cases hg : (unitLengths ls && decide (0 < m) && decide (0 < D)) = true
    · have hl : toFlowShop (ls, m, prs, D) = (machines (ls, m, prs, D),
          [List.range (machines (ls, m, prs, D))], ls.map fun _ => [1], prs, D) := by
        simp only [toFlowShop, hg, ite_true]
      rw [hl]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      obtain ⟨⟨hu, hm⟩, hD⟩ := hg
      have h1 := unitLengths_iff.mp hu
      have hmach : 0 < machines (ls, m, prs, D) := by
        unfold machines
        split_ifs <;> omega
      have hwf : WellFormed (machines (ls, m, prs, D), [List.range (machines (ls, m, prs, D))],
          ls.map (fun _ => [1]), prs, D) ↔
          PrecedenceWellFormed (ls.map fun _ => [1]).length prs := by
        simp only [WellFormed, StagesWellFormed]
        refine ⟨fun h => h.2.2.2, fun h => ⟨⟨List.cons_ne_nil _ _, ?_, List.nodup_singleton _⟩,
          ?_, ?_, h⟩⟩
        · simp
        · simpa using hmach.ne'
        · simp
      -- The precedence pairs give a strict order on the jobs exactly when they do on the tasks.
      have hso : ∀ k k' : ℕ, k = k' → (IsStrictOrder (Fin k) (@Prec prs k) ↔
          IsStrictOrder (Fin k') fun t t' : Fin k' => ((t : ℕ), (t' : ℕ)) ∈ prs) := by
        intro k k' h
        subst h
        exact Iff.rfl
      rw [hwf, feasible_iff_unitSchedule h1, unitSchedule_machines, flowShop_feasible_iff]
      simp only [PrecedenceWellFormed]
      rw [hso _ _ (List.length_map _), List.length_map]
      constructor
      · rintro ⟨⟨-, -, hr, hso, -⟩, hus⟩
        exact ⟨⟨hr, hso⟩, hus⟩
      · rintro ⟨⟨hr, hso⟩, hus⟩
        exact ⟨⟨h1, hm, hr, hso, hD⟩, hus⟩
    · have hl : toFlowShop (ls, m, prs, D) = (0, [], [], [], 0) := by
        simp only [toFlowShop, hg]
        rfl
      rw [hl]
      refine iff_of_false (fun h => hg ?_) fun h => h.1.1.1 rfl
      obtain ⟨⟨h1, hm, -, -, hD⟩, -⟩ := h
      simp [unitLengths_iff.mpr h1, hm, hD]

/-! ### The reduction is polynomial-time -/

private theorem polyToFlowShop : PolyRaw toFlowShop := by
  -- Tests on two natural numbers computed from the same input.
  have eqN : ∀ {β : Type} [BitstringEncoding β] {f g : β → ℕ}, PolyRaw f → PolyRaw g →
      PolyRaw fun b => decide (f b = g b) := fun hf hg =>
    PolyRaw.comp (g := fun p : ℕ × ℕ => decide (p.1 = p.2)) (PolyRaw.pair hf hg) PolyRaw.natEq
  have ltN : ∀ {β : Type} [BitstringEncoding β] {f g : β → ℕ}, PolyRaw f → PolyRaw g →
      PolyRaw fun b => decide (f b < g b) := fun hf hg =>
    PolyRaw.comp (g := fun p : ℕ × ℕ => decide (p.1 < p.2)) (PolyRaw.pair hf hg) PolyRaw.natLt
  -- The four parts of an instance.
  have hls : PolyRaw fun i : PrecedenceConstrainedSchedulingInstance => i.1 := PolyRaw.fst
  have hm : PolyRaw fun i : PrecedenceConstrainedSchedulingInstance => i.2.1 :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hprs : PolyRaw fun i : PrecedenceConstrainedSchedulingInstance => i.2.2.1 :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd) PolyRaw.fst
  have hD : PolyRaw fun i : PrecedenceConstrainedSchedulingInstance => i.2.2.2 :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd) PolyRaw.snd
  -- The machine count and its range.
  have hn : PolyRaw fun i : PrecedenceConstrainedSchedulingInstance => i.1.length + 1 :=
    PolyRaw.comp (g := fun k : ℕ => k + 1)
      (PolyRaw.comp (g := fun l : List ℕ => l.length) hls PolyRaw.length) PolyRaw.succ
  have hmach : PolyRaw machines :=
    (PolyRaw.ite (ltN hm hn) hm hn).congr fun i => by simp only [machines, decide_eq_true_eq]
  have hrange : PolyRaw fun i : PrecedenceConstrainedSchedulingInstance =>
      List.range (machines i) :=
    PolyRaw.range hmach (Polynomial.X + Polynomial.C 1) fun i => by
      have h₁ : machines i ≤ i.1.length + 1 := by
        unfold machines
        split_ifs <;> omega
      have h₂ := PolyRaw.length_le_encode_list i.1
      have h₃ : (bitEncode i.1).length ≤ (bitEncode i).length := by
        rw [PolyRaw.encode_prod i, List.length_append, length_delimit]
        omega
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega
  -- The guard and the jobs.
  have hunit : PolyRaw fun i : PrecedenceConstrainedSchedulingInstance => unitLengths i.1 :=
    eqN (PolyRaw.comp (g := fun l : List ℕ => l.length)
      (PolyRaw.listFlatMap (h := fun i : PrecedenceConstrainedSchedulingInstance => i.1)
        (f := fun _ l => if l = 1 then [] else [l]) hls
        ((PolyRaw.ite (eqN PolyRaw.snd (PolyRaw.const 1)) PolyRaw.nil
          (PolyRaw.singleton PolyRaw.snd)).congr fun p => by simp only [decide_eq_true_eq]))
      PolyRaw.length) (PolyRaw.const 0)
  have hjobs : PolyRaw fun i : PrecedenceConstrainedSchedulingInstance => i.1.map fun _ => [1] :=
    PolyRaw.listMap (h := fun i : PrecedenceConstrainedSchedulingInstance => i.1)
      (f := fun _ _ => [1]) hls (PolyRaw.const [1])
  exact PolyRaw.ite (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) hunit
      (ltN (PolyRaw.const 0) hm)) (ltN (PolyRaw.const 0) hD))
    (PolyRaw.pair hmach (PolyRaw.pair (PolyRaw.singleton hrange) (PolyRaw.pair hjobs
      (PolyRaw.pair hprs hD))))
    (PolyRaw.const _)

private theorem polyReduce : IsPolyTime reduce := by
  have hc : PolyCanonical PrecedenceConstrainedSchedulingInstance :=
    polyCanonical_prod (polyCanonical_list polyCanonical_nat) (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
        polyCanonical_nat)) polyCanonical_nat))
  have hd : FrameLoop.PolyDecodable PrecedenceConstrainedSchedulingInstance :=
    FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat)
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod
        (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
          FrameLoop.polyDecodable_nat)) FrameLoop.polyDecodable_nat))
  exact (PolyRaw.decodeElim hc hd polyToFlowShop _).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

/-- **SAT reduces to `FMPM|prec; p_ij = 1|C_max`.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Brucker (2007), Chapter 10 and Table 5.3; Ullman (1975);
Brucker and Knust, *Complexity results for scheduling problems*. -/
public theorem satDec_polyManyOneRed_multipurposeFlowShopPrecedenceMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeFlowShopPrecedenceMakespanDec :=
  PrecedenceConstrainedScheduling.satDec_polyManyOneRed_precedenceConstrainedScheduling.trans
    ⟨reduce, polyReduce, pcsDec_eq_flowShopDec⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceMakespan
