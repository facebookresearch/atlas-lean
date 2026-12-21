/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.LongestMatchShifts
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Probability.Independence.SequenceConsequences

/-!
# Upper tail for the longest exact match with shifts

For fixed offsets, successive comparisons use disjoint pairs of letters. Their probabilities
multiply. A union bound then suffices, even though matches at different offsets can overlap.
-/

namespace WantedExt.Biology.ComputationalBiology.LongestMatchShiftsWanted

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.ComputationalBiology.SequenceComparisonShared (IIDLetters)

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

-- Each pair has the same product law, so its diagonal has the same mass.
private lemma measure_letter_eq [Countable α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ ⊕ ℕ → Ω → α} (hZ : IIDLetters P Z)
    (i j : ℕ) : P {ω | Z (.inl (i + 1)) ω = Z (.inr (j + 1)) ω} =
      P {ω | Z (.inl 1) ω = Z (.inr 1) ω} := by
  let X (a : ℕ ⊕ ℕ) := Z (Sum.map Nat.succ Nat.succ a)
  have law (a b : ℕ ⊕ ℕ) (hab : a ≠ b) :
      P {ω | X a ω = X b ω} = ((P.map (Z (.inl 1))).prod (P.map (Z (.inl 1))))
        (Set.diagonal α) := by
    have hind := hZ.indep.indepFun hab
    have hmap := hind.map_prod_eq_prod_map_map (hZ.measurable a).aemeasurable
      (hZ.measurable b).aemeasurable
    rw [(hZ.identDistrib a).map_eq, (hZ.identDistrib b).map_eq] at hmap
    rw [← hmap, Measure.map_apply ((hZ.measurable a).prodMk (hZ.measurable b))
      measurableSet_diagonal]
    rfl
  exact (law (.inl i) (.inr j) (by simp)).trans (law (.inl 0) (.inr 0) (by simp)).symm

private lemma prob_matchAt [Countable α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ ⊕ ℕ → Ω → α} (hZ : IIDLetters P Z)
    (i j m : ℕ) :
    P.real {ω | MatchAt (fun k => Z (.inl k) ω) (fun k => Z (.inr k) ω) i j m} =
      matchProb P Z ^ m := by
  let B (k : ℕ) : Set (ℕ ⊕ ℕ) := {.inl (i + k), .inr (j + k)}
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro k l hkl
    simp [B, Set.disjoint_left, hkl]
  have hind := CDIS.iIndep_biSup_of_pairwise_disjoint (fun a => (hZ.measurable a).comap_le)
    hZ.indep.iIndep hd
  let E (k : ℕ) := {ω | Z (.inl (i + k + 1)) ω = Z (.inr (j + k + 1)) ω}
  have hprod : P (⋂ k ∈ Finset.range m, E k) = ∏ k ∈ Finset.range m, P (E k) := by
    apply hind.meas_biInter
    intro k _
    exact measurableSet_eq_fun
      (.of_comap_le (le_iSup₂_of_le (.inl (i + k)) (by simp [B]) le_rfl))
      (.of_comap_le (le_iSup₂_of_le (.inr (j + k)) (by simp [B]) le_rfl))
  have hmatch : {ω | MatchAt (fun k => Z (.inl k) ω) (fun k => Z (.inr k) ω) i j m} =
      ⋂ k ∈ Finset.range m, E k := by
    ext ω
    simp only [Set.mem_ofPred_eq, MatchAt, Set.mem_iInter, Finset.mem_range, E, Nat.add_assoc]
    constructor
    · exact fun h k hk => h (k + 1) (by omega) hk
    · rintro h (_ | k) hk hkm
      · omega
      · exact h k hkm
  simp only [measureReal_def, matchProb, hmatch, hprod, E, measure_letter_eq hZ,
    Finset.prod_const, Finset.card_range, ENNReal.toReal_pow]

private lemma prob_longestMatch_ge_le [Countable α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ ⊕ ℕ → Ω → α} (hZ : IIDLetters P Z)
    (n m : ℕ) (hn : 1 ≤ n) :
    P.real {ω | m ≤ M Z n ω} ≤ (n : ℝ) ^ 2 * matchProb P Z ^ m := by
  let A (a : Fin n × Fin n) :=
    {ω | MatchAt (fun k => Z (.inl k) ω) (fun k => Z (.inr k) ω) a.1 a.2 m}
  have hsub : {ω | m ≤ M Z n ω} ⊆ ⋃ a, A a := by
    intro ω hω
    apply Set.mem_iUnion.mpr
    by_cases hm : m = 0
    · exact ⟨(⟨0, hn⟩, ⟨0, hn⟩), fun k hk hkm => by omega⟩
    let S := {r | ∃ i j, i + r ≤ n ∧ j + r ≤ n ∧
      MatchAt (fun k => Z (.inl k) ω) (fun k => Z (.inr k) ω) i j r}
    have hne : S.Nonempty := ⟨0, 0, 0, by simp, by simp, fun k hk hkr => by omega⟩
    have hbd : BddAbove S := by
      refine ⟨n, ?_⟩
      rintro r ⟨i, j, hi, -⟩
      omega
    change m ≤ sSup S at hω
    obtain ⟨i, j, hi, hj, h⟩ := Nat.sSup_mem hne hbd
    exact ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), fun k hk hkm => h k hk (hkm.trans hω)⟩
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le A).trans ?_)
  simp [A, prob_matchAt hZ, Fintype.card_prod, pow_two]

/-- **Tail bound for the longest match** (Arratia and Waterman 1985, Theorem 2 and equation (6)):
for i.i.d. letters `X₁, X₂, …, Y₁, Y₂, …` from a countable alphabet with measurable singletons,
under a probability measure, with `p = P(X₁ = Y₁)` and `0 < p < 1`, for every real `b` and every
`n ≥ 1`, `P(M_n - 2 log_{1/p} n ≥ b) ≤ p ^ b`.

Source: Arratia and Waterman (1985), Theorem 2. -/
public theorem prob_longestMatch_sub_ge_le [Countable α] [MeasurableSingletonClass α]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z)
    (hp₀ : 0 < matchProb P Z) (hp₁ : matchProb P Z < 1) (b : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    P.real {ω | b ≤ (M Z n ω : ℝ) - 2 * Real.logb (matchProb P Z)⁻¹ n} ≤ matchProb P Z ^ b := by
  set p := matchProb P Z
  let L := Real.logb p⁻¹ n
  let m := ⌈b + 2 * L⌉₊
  have hlog : (p ^ L)⁻¹ = (n : ℝ) := by
    rw [← Real.inv_rpow hp₀.le]
    exact Real.rpow_logb (inv_pos.mpr hp₀) (inv_ne_one.mpr hp₁.ne) (Nat.cast_pos.mpr hn)
  refine (measureReal_mono (s₂ := {ω | m ≤ M Z n ω})
    (fun ω h => Nat.ceil_le.mpr (le_sub_iff_add_le.mp h))).trans ?_
  refine (prob_longestMatch_ge_le hZ n m hn).trans ?_
  calc
    (n : ℝ) ^ 2 * p ^ m = p ^ ((m : ℝ) - 2 * L) := by
      rw [Real.rpow_sub hp₀, two_mul, Real.rpow_add hp₀, Real.rpow_natCast,
        div_eq_mul_inv, mul_inv_rev, hlog, pow_two, mul_comm]
    _ ≤ p ^ b := Real.rpow_le_rpow_of_exponent_ge hp₀ hp₁.le
      (le_sub_iff_add_le.mpr (Nat.le_ceil _))

end WantedExt.Biology.ComputationalBiology.LongestMatchShiftsWanted
