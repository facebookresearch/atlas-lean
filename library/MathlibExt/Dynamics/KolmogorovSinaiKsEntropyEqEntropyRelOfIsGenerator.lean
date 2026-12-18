/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
public import MathlibExt.Dynamics.Ergodic.BernoulliNonisomorphism
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.NumberTheory.Real.Irrational
public import MathlibExt.Dynamics.KolmogorovSinaiKsEntropyAddCircleRotationEqZero

import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Sinai's generator theorem

The theorem `ksEntropy_eq_entropyRel_of_isGenerator` computes Kolmogorov–Sinai entropy
from a finite two-sided generator.
-/

@[expose] public section

namespace MathlibExt.Dynamics.KolmogorovSinaiWanted

open MeasureTheory Filter Topology Finset
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy MathlibExt.Dynamics.Ergodic.BernoulliShift
open scoped ENNReal Topology symmDiff

section Helpers

-- The finite partition estimates are adapted from the circle-rotation entropy proof.
private lemma mul_negMulLog_div {q c : ℝ} (hc : 0 ≤ c) (hqc : c = 0 → q = 0) :
    c * Real.negMulLog (q / c) = Real.negMulLog q + q * Real.log c := by
  rcases eq_or_lt_of_le hc with h | h
  · subst h
    simp [hqc rfl]
  · rcases eq_or_ne q 0 with hq | hq
    · simp [hq]
    · have hcq : c * (q / c) = q := by field_simp
      simp only [Real.negMulLog, Real.log_div hq h.ne']
      calc c * (-(q / c) * (Real.log q - Real.log c))
          = -(c * (q / c)) * (Real.log q - Real.log c) := by ring
        _ = -q * Real.log q + q * Real.log c := by rw [hcq]; ring

private lemma sum_negMulLog_add_le {ι κ : Type*} [Fintype ι] [Fintype κ] (q : ι → κ → ℝ)
    (hq : ∀ i k, 0 ≤ q i k) :
    ∑ i, ∑ k, Real.negMulLog (q i k) + Real.negMulLog (∑ i, ∑ k, q i k) ≤
      ∑ i, Real.negMulLog (∑ k, q i k) + ∑ k, Real.negMulLog (∑ i, q i k) := by
  set c : κ → ℝ := fun k => ∑ i, q i k with hc_def
  set s := ∑ i, ∑ k, q i k with hs_def
  have hc0 : ∀ k, 0 ≤ c k := fun k => sum_nonneg fun i _ => hq i k
  have hs : s = ∑ k, c k := Finset.sum_comm
  have hqc : ∀ i k, c k = 0 → q i k = 0 := fun i k h =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hq j k)).1 h i (mem_univ _)
  rcases eq_or_lt_of_le (sum_nonneg fun k _ => hc0 k : 0 ≤ ∑ k, c k) with h0 | hpos
  · have hc : ∀ k, c k = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hc0 k)).1 h0.symm k (mem_univ _)
    have h : ∀ i k, q i k = 0 := fun i k => hqc i k (hc k)
    simp [s, h]
  rw [← hs] at hpos
  have key : ∀ i, ∑ k, (Real.negMulLog (q i k) + q i k * Real.log (c k)) ≤
      Real.negMulLog (∑ k, q i k) + (∑ k, q i k) * Real.log s := by
    intro i
    have hJ := Real.concaveOn_negMulLog.le_map_sum (t := univ) (w := fun k => c k / s)
      (p := fun k => q i k / c k) (fun k _ => div_nonneg (hc0 k) hpos.le)
      (by rw [← sum_div, ← hs, div_self hpos.ne'])
      (fun k _ => Set.mem_Ici.2 (div_nonneg (hq i k) (hc0 k)))
    have hsum : ∑ k, (c k / s) • (q i k / c k) = (∑ k, q i k) / s := by
      rw [sum_div]
      refine sum_congr rfl fun k _ => ?_
      rcases eq_or_ne (c k) 0 with h | h
      · simp [h, hqc i k h]
      · rw [smul_eq_mul]
        field_simp
    rw [hsum] at hJ
    have h1 : ∑ k, (Real.negMulLog (q i k) + q i k * Real.log (c k)) =
        s * ∑ k, (c k / s) • Real.negMulLog (q i k / c k) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [smul_eq_mul, ← mul_negMulLog_div (hc0 k) (hqc i k)]
      field_simp
    have h2 : Real.negMulLog (∑ k, q i k) + (∑ k, q i k) * Real.log s =
        s * Real.negMulLog ((∑ k, q i k) / s) :=
      (mul_negMulLog_div hpos.le fun h => absurd h hpos.ne').symm
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hJ hpos.le
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => key i
  simp only [sum_add_distrib] at hsum
  rw [← sum_mul] at hsum
  have h3 : ∑ i, ∑ k, q i k * Real.log (c k) = - ∑ k, Real.negMulLog (c k) := by
    rw [sum_comm]
    simp only [Real.negMulLog, ← sum_mul, c]
    simp
  have h4 : s * Real.log s = - Real.negMulLog s := by simp [Real.negMulLog]
  rw [h3, ← hs_def, h4] at hsum
  linarith

private lemma sum_negMulLog_le_log_card {κ : Type*} (S : Finset κ) (x : κ → ℝ)
    (hx : ∀ k ∈ S, 0 ≤ x k) :
    ∑ k ∈ S, Real.negMulLog (x k) ≤
      Real.negMulLog (∑ k ∈ S, x k) + (∑ k ∈ S, x k) * Real.log S.card := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have hN : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hJ := Real.concaveOn_negMulLog.le_map_sum (t := S) (w := fun _ => (S.card : ℝ)⁻¹)
    (p := x) (fun _ _ => inv_nonneg.2 hN.le) (by simp [hN.ne'])
    (fun k hk => Set.mem_Ici.2 (hx k hk))
  simp only [smul_eq_mul, ← mul_sum] at hJ
  have h := mul_le_mul_of_nonneg_left hJ hN.le
  rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul, inv_mul_eq_div,
    mul_negMulLog_div hN.le fun h => absurd h hN.ne'] at h
  exact h

private lemma negMulLog_sum_le {κ : Type*} (S : Finset κ) (x : κ → ℝ)
    (hx : ∀ k ∈ S, 0 ≤ x k) :
    Real.negMulLog (∑ k ∈ S, x k) ≤ ∑ k ∈ S, Real.negMulLog (x k) := by
  rw [Real.negMulLog, neg_mul, sum_mul, ← sum_neg_distrib]
  refine sum_le_sum fun k hk => ?_
  rcases eq_or_lt_of_le (hx k hk) with h | h
  · simp [← h]
  · rw [Real.negMulLog, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log h (single_le_sum hx hk)) h.le

section Partitions

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma sum_measure_inter [IsFiniteMeasure μ] {ι : Type*} [Fintype ι] {ξ : ι → Set Ω}
    (hξ : IsMeasurablePartition μ ξ) {B : Set Ω} (hB : MeasurableSet B) :
    ∑ i, (μ (ξ i ∩ B)).toReal = (μ B).toReal := by
  have h1 : μ (B ∩ ⋃ i, ξ i) = μ B := measure_inter_conull hξ.measure_compl_iUnion
  have h2 : μ (⋃ i, ξ i ∩ B) = ∑ i, μ (ξ i ∩ B) := by
    rw [measure_iUnion₀ ?_ ?_, tsum_fintype]
    · exact fun i j hij =>
        (hξ.aedisjoint hij).mono Set.inter_subset_left Set.inter_subset_left
    · exact fun i => ((hξ.measurableSet i).inter hB).nullMeasurableSet
  rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top μ _), ← h2, ← h1, Set.inter_iUnion]
  simp_rw [Set.inter_comm B]

private lemma isMeasurablePartition_join {ι κ : Type*} {ξ : ι → Set Ω} {η : κ → Set Ω}
    (hξ : IsMeasurablePartition μ ξ) (hη : IsMeasurablePartition μ η) :
    IsMeasurablePartition μ (fun p : ι × κ => ξ p.1 ∩ η p.2) where
  measurableSet p := (hξ.measurableSet p.1).inter (hη.measurableSet p.2)
  aedisjoint p q hpq := by
    by_cases h : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h h2)
      exact (hη.aedisjoint h2).mono Set.inter_subset_right Set.inter_subset_right
    · exact (hξ.aedisjoint h).mono Set.inter_subset_left Set.inter_subset_left
  measure_compl_iUnion := by
    refine measure_mono_null (t := (⋃ i, ξ i)ᶜ ∪ (⋃ j, η j)ᶜ) ?_
      (measure_union_null hξ.measure_compl_iUnion hη.measure_compl_iUnion)
    intro x hx
    by_contra h
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, Set.mem_iUnion] at h
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
    exact hx (Set.mem_iUnion.2 ⟨(i, j), hi, hj⟩)

private lemma isMeasurablePartition_iterateJoin {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {ι : Type*} [Countable ι] {ξ : ι → Set Ω} (hξ : IsMeasurablePartition μ ξ) (n : ℕ) :
    IsMeasurablePartition μ (iterateJoin T ξ n) where
  measurableSet w := measurableSet_iterateJoin hT.measurable hξ.measurableSet n w
  aedisjoint w w' hww' := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hww'
    change μ (_ ∩ _) = 0
    refine measure_mono_null (t := T^[k] ⁻¹' (ξ (w k) ∩ ξ (w' k))) ?_ ?_
    · intro x hx
      simp only [iterateJoin, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage] at hx ⊢
      exact ⟨hx.1 k, hx.2 k⟩
    · rw [(hT.iterate k).measure_preimage
        ((hξ.measurableSet _).inter (hξ.measurableSet _)).nullMeasurableSet]
      exact hξ.aedisjoint hk
  measure_compl_iUnion := by
    refine measure_mono_null (t := ⋃ k : Fin n, T^[k] ⁻¹' (⋃ i, ξ i)ᶜ) ?_
      (measure_iUnion_null fun k => ?_)
    · intro x hx
      by_contra h
      have h' : ∀ k : Fin n, ∃ i, T^[k] x ∈ ξ i := fun k => by
        by_contra hk
        push Not at hk
        exact h (Set.mem_iUnion.2 ⟨k, by simpa using hk⟩)
      choose w hw using h'
      exact hx (Set.mem_iUnion.2 ⟨w, Set.mem_iInter.2 hw⟩)
    · rw [(hT.iterate k).measure_preimage
        (MeasurableSet.iUnion hξ.measurableSet).compl.nullMeasurableSet]
      exact hξ.measure_compl_iUnion

variable [IsProbabilityMeasure μ]

private lemma partitionEntropy_congr {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ξ : ι → Set Ω} {η : κ → Set Ω} (e : ι ≃ κ) (h : ∀ i, μ (ξ i) = μ (η (e i))) :
    partitionEntropy μ ξ = partitionEntropy μ η := by
  unfold partitionEntropy
  exact Fintype.sum_equiv e _ _ fun i => by rw [h]

private lemma partitionEntropy_preimage {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {ι : Type*} [Fintype ι] {ξ : ι → Set Ω} (hξ : ∀ i, MeasurableSet (ξ i)) :
    partitionEntropy μ (fun i => T ⁻¹' ξ i) = partitionEntropy μ ξ := by
  unfold partitionEntropy
  simp only [hT.measure_preimage (hξ _).nullMeasurableSet]

private lemma partitionEntropy_submod {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    {A : ι → Set Ω} {B : κ → Set Ω} {C : ν → Set Ω} (hA : IsMeasurablePartition μ A)
    (hB : ∀ j, MeasurableSet (B j)) (hC : IsMeasurablePartition μ C) :
    partitionEntropy μ (fun p : ι × κ × ν => A p.1 ∩ B p.2.1 ∩ C p.2.2) +
        partitionEntropy μ B ≤
      partitionEntropy μ (fun p : ι × κ => A p.1 ∩ B p.2) +
        partitionEntropy μ (fun p : κ × ν => B p.1 ∩ C p.2) := by
  set p : κ → ι → ν → ℝ := fun j i k => (μ (A i ∩ B j ∩ C k)).toReal with hp
  have hk : ∀ j i, ∑ k, p j i k = (μ (A i ∩ B j)).toReal := fun j i => by
    rw [← sum_measure_inter hC ((hA.measurableSet i).inter (hB j))]
    simp only [p, Set.inter_comm (C _)]
  have hi : ∀ j k, ∑ i, p j i k = (μ (B j ∩ C k)).toReal := fun j k => by
    rw [← sum_measure_inter hA ((hB j).inter (hC.measurableSet k))]
    simp only [p, Set.inter_assoc]
  have hik : ∀ j, ∑ i, (μ (A i ∩ B j)).toReal = (μ (B j)).toReal := fun j =>
    sum_measure_inter hA (hB j)
  have hsum := sum_le_sum fun j (_ : j ∈ univ) =>
    sum_negMulLog_add_le (p j) (fun _ _ => ENNReal.toReal_nonneg)
  simp only [hk, hi, hik, sum_add_distrib, p] at hsum
  unfold partitionEntropy
  simp only [Fintype.sum_prod_type]
  have e1 : ∑ i, ∑ j, ∑ k, Real.negMulLog (μ (A i ∩ B j ∩ C k)).toReal =
      ∑ j, ∑ i, ∑ k, Real.negMulLog (μ (A i ∩ B j ∩ C k)).toReal := Finset.sum_comm
  have e2 : ∑ i, ∑ j, Real.negMulLog (μ (A i ∩ B j)).toReal =
      ∑ j, ∑ i, Real.negMulLog (μ (A i ∩ B j)).toReal := Finset.sum_comm
  rw [e1, e2]
  linarith

private lemma partitionEntropy_le_join {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ξ : ι → Set Ω} {η : κ → Set Ω} (hξ : ∀ i, MeasurableSet (ξ i))
    (hη : IsMeasurablePartition μ η) :
    partitionEntropy μ ξ ≤ partitionEntropy μ (fun p : ι × κ => ξ p.1 ∩ η p.2) := by
  unfold partitionEntropy
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_measure_inter hη (hξ i)]
  simp only [Set.inter_comm (η _)]
  exact negMulLog_sum_le _ _ fun _ _ => ENNReal.toReal_nonneg

end Partitions

section Chain

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [MeasurableSpace Ω] in
private lemma iterateJoin_cons (T : Ω → Ω) {ι : Type*} (ζ : ι → Set Ω) (n : ℕ) (a : ι)
    (w : Fin n → ι) :
    iterateJoin T ζ (n + 1) (Fin.cons a w) = ζ a ∩ T ⁻¹' iterateJoin T ζ n w := by
  ext x
  simp [iterateJoin, Fin.forall_fin_succ, Function.iterate_succ_apply]

omit [MeasurableSpace Ω] in
private lemma iterateJoin_join (T : Ω → Ω) {ι κ : Type*} (ξ : ι → Set Ω) (η : κ → Set Ω)
    (n : ℕ) (w : Fin n → ι × κ) :
    iterateJoin T (fun p : ι × κ => ξ p.1 ∩ η p.2) n w =
      iterateJoin T ξ n (fun k => (w k).1) ∩ iterateJoin T η n (fun k => (w k).2) := by
  ext x
  simp [iterateJoin, forall_and]

variable [IsProbabilityMeasure μ]

private lemma partitionEntropy_iterateJoin_succ (T : Ω → Ω) {ι : Type*} [Fintype ι]
    (ζ : ι → Set Ω) (n : ℕ) :
    partitionEntropy μ (fun p : ι × (Fin n → ι) => ζ p.1 ∩ T ⁻¹' iterateJoin T ζ n p.2) =
      partitionEntropy μ (iterateJoin T ζ (n + 1)) :=
  partitionEntropy_congr (Fin.consEquiv fun _ => ι) fun p => by
    rw [Fin.consEquiv_apply, iterateJoin_cons]

/-- The entropy of the refinements of `ξ` grows at most like those of `η` plus `n` times the
conditional entropy `H(ξ ∨ η) - H(η)`. -/
private lemma partitionEntropy_iterateJoin_le {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {ξ : ι → Set Ω} {η : κ → Set Ω}
    (hξ : IsMeasurablePartition μ ξ) (hη : IsMeasurablePartition μ η) (n : ℕ) :
    partitionEntropy μ (iterateJoin T ξ n) ≤ partitionEntropy μ (iterateJoin T η n) +
      n * (partitionEntropy μ (fun p : ι × κ => ξ p.1 ∩ η p.2) - partitionEntropy μ η) := by
  set ζ := fun p : ι × κ => ξ p.1 ∩ η p.2 with hζ_def
  have hζ : IsMeasurablePartition μ ζ := isMeasurablePartition_join hξ hη
  have hX := isMeasurablePartition_iterateJoin hT hξ
  have hE := isMeasurablePartition_iterateJoin hT hη
  have hZ := isMeasurablePartition_iterateJoin hT hζ
  have hZn : ∀ n, partitionEntropy μ (iterateJoin T ζ n) ≤
      partitionEntropy μ (iterateJoin T η n) +
        n * (partitionEntropy μ ζ - partitionEntropy μ η) := by
    intro n
    induction n with
    | zero =>
      simp [partitionEntropy, iterateJoin]
    | succ n ih =>
      have F1 : partitionEntropy μ
          (fun q : ι × κ × (Fin n → ι × κ) =>
            ξ q.1 ∩ η q.2.1 ∩ T ⁻¹' iterateJoin T ζ n q.2.2) =
          partitionEntropy μ (iterateJoin T ζ (n + 1)) := by
        rw [← partitionEntropy_iterateJoin_succ]
        exact partitionEntropy_congr (Equiv.prodAssoc _ _ _).symm fun _ => rfl
      have S1 := partitionEntropy_submod (μ := μ) hξ hη.measurableSet
        ((hZ n).preimage hT)
      have S2 := partitionEntropy_submod (μ := μ) hη
        (fun v => ((hE n).measurableSet v).preimage hT.measurable) ((hX n).preimage hT)
      have Fa : partitionEntropy μ
          (fun p : κ × (Fin n → ι × κ) => η p.1 ∩ T ⁻¹' iterateJoin T ζ n p.2) =
          partitionEntropy μ (fun p : κ × (Fin n → κ) × (Fin n → ι) =>
            η p.1 ∩ T ⁻¹' iterateJoin T η n p.2.1 ∩ T ⁻¹' iterateJoin T ξ n p.2.2) := by
        refine partitionEntropy_congr ((Equiv.refl κ).prodCongr
          ((Equiv.arrowProdEquivProdArrow _ _ _).trans (Equiv.prodComm _ _))) fun ⟨j, w⟩ => ?_
        change μ (η j ∩ T ⁻¹' iterateJoin T ζ n w) = μ (η j ∩
          T ⁻¹' iterateJoin T η n (fun k => (w k).2) ∩ T ⁻¹' iterateJoin T ξ n (fun k => (w k).1))
        rw [hζ_def, iterateJoin_join, Set.preimage_inter, Set.inter_assoc,
          Set.inter_comm (T ⁻¹' iterateJoin T ξ n _)]
      have Fb := partitionEntropy_preimage hT (hE n).measurableSet
      have Fc := partitionEntropy_iterateJoin_succ (μ := μ) T η n
      have Fd : partitionEntropy μ (fun p : (Fin n → κ) × (Fin n → ι) =>
            T ⁻¹' iterateJoin T η n p.1 ∩ T ⁻¹' iterateJoin T ξ n p.2) =
          partitionEntropy μ (iterateJoin T ζ n) := by
        refine partitionEntropy_congr
          ((Equiv.prodComm _ _).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm) fun p => ?_
        rw [← Set.preimage_inter, hT.measure_preimage
          (((hE n).measurableSet _).inter ((hX n).measurableSet _)).nullMeasurableSet,
          iterateJoin_join, Set.inter_comm]
        rfl
      rw [F1] at S1
      rw [Fb, Fc, Fd] at S2
      rw [Fa] at S1
      push_cast
      linarith
  calc partitionEntropy μ (iterateJoin T ξ n)
      ≤ partitionEntropy μ (fun p : (Fin n → ι) × (Fin n → κ) =>
          iterateJoin T ξ n p.1 ∩ iterateJoin T η n p.2) :=
        partitionEntropy_le_join (hX n).measurableSet (hE n)
    _ = partitionEntropy μ (iterateJoin T ζ n) :=
        partitionEntropy_congr (Equiv.arrowProdEquivProdArrow _ _ _).symm fun p => by
          rw [iterateJoin_join]
          rfl
    _ ≤ _ := hZn n

end Chain

section Fano

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma negMulLog_add_mul_log_le {q c : ℝ} (hq : 0 ≤ q) (hqc : q ≤ c) :
    Real.negMulLog q + q * Real.log c ≤ c - q := by
  rcases eq_or_lt_of_le hq with h | h
  · simp only [← h, Real.negMulLog_zero, zero_mul, add_zero, sub_zero]
    linarith
  · have hc : 0 < c := h.trans_le hqc
    have h1 := Real.log_le_sub_one_of_pos (div_pos hc h)
    rw [Real.log_div hc.ne' h.ne'] at h1
    have h2 : q * (Real.log c - Real.log q) ≤ q * (c / q - 1) := mul_le_mul_of_nonneg_left h1 hq
    have h3 : q * (c / q - 1) = c - q := by field_simp
    rw [Real.negMulLog]
    linarith

/-- **A Fano-type bound.** If `g` matches the atoms of `ξ` injectively with atoms of `η` and
`δ = ∑ μ(ξ i \ η (g i))`, then `H(ξ ∨ η) - H(η) ≤ δ - δ log δ + δ log |ι × κ|`. -/
private lemma partitionEntropy_join_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ξ : ι → Set Ω} {η : κ → Set Ω} (hξ : IsMeasurablePartition μ ξ)
    (hη : IsMeasurablePartition μ η) {g : ι → κ} (hg : Function.Injective g) :
    partitionEntropy μ (fun p : ι × κ => ξ p.1 ∩ η p.2) - partitionEntropy μ η ≤
      (∑ i, (μ (ξ i \ η (g i))).toReal) + Real.negMulLog (∑ i, (μ (ξ i \ η (g i))).toReal) +
        (∑ i, (μ (ξ i \ η (g i))).toReal) * Real.log (Fintype.card (ι × κ)) := by
  classical
  set q : ι × κ → ℝ := fun p => (μ (ξ p.1 ∩ η p.2)).toReal with hq_def
  set c : κ → ℝ := fun j => (μ (η j)).toReal with hc_def
  set δ := ∑ i, (μ (ξ i \ η (g i))).toReal with hδ_def
  have hq0 : ∀ p, 0 ≤ q p := fun p => ENNReal.toReal_nonneg
  have hcol : ∀ j, ∑ i, q (i, j) = c j := fun j => sum_measure_inter hξ (hη.measurableSet j)
  have hrow : ∀ i, ∑ j, q (i, j) = (μ (ξ i)).toReal := fun i => by
    rw [← sum_measure_inter hη (hξ.measurableSet i)]
    simp only [q, Set.inter_comm (η _)]
  have hdiag : ∀ i, (μ (ξ i)).toReal = q (i, g i) + (μ (ξ i \ η (g i))).toReal := fun i => by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_inter_add_sdiff _ (hη.measurableSet (g i))]
  have htot : ∑ i, (μ (ξ i)).toReal = 1 := by
    have := sum_measure_inter hξ (μ := μ) MeasurableSet.univ
    simpa using this
  have hctot : ∑ j, c j = 1 := by
    have := sum_measure_inter hη (μ := μ) MeasurableSet.univ
    simpa using this
  have hqc : ∀ p, q p ≤ c p.2 := fun p =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_right)
  have hc1 : ∀ j, c j ≤ 1 := fun j => by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := η j))
  set ψ : ι × κ → ℝ := fun p => Real.negMulLog (q p) + q p * Real.log (c p.2) with hψ_def
  have hsplit : partitionEntropy μ (fun p : ι × κ => ξ p.1 ∩ η p.2) -
      partitionEntropy μ η = ∑ p, ψ p := by
    have h1 : ∑ p, q p * Real.log (c p.2) = - ∑ j, Real.negMulLog (c j) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [← sum_mul, hcol, Real.negMulLog, neg_mul, sum_neg_distrib, neg_neg]
    simp only [partitionEntropy, ψ, sum_add_distrib, h1]
    ring
  set D := (univ : Finset (ι × κ)).filter fun p => p.2 = g p.1 with hD
  set O := (univ : Finset (ι × κ)).filter fun p => ¬ p.2 = g p.1 with hO
  have hsumD : ∀ f : ι × κ → ℝ, ∑ p ∈ D, f p = ∑ i, f (i, g i) := fun f => by
    rw [hD, sum_filter, Fintype.sum_prod_type]
    simp
  have hqO : ∑ p ∈ O, q p = δ := by
    have h := sum_filter_add_sum_filter_not (univ : Finset (ι × κ)) (fun p => p.2 = g p.1) q
    rw [← hD, ← hO, hsumD, Fintype.sum_prod_type] at h
    simp only [hrow, htot] at h
    have h2 : ∑ i, (μ (ξ i)).toReal = ∑ i, q (i, g i) + δ := by
      rw [hδ_def, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => hdiag i
    linarith
  have hDle : ∑ p ∈ D, ψ p ≤ δ := by
    rw [hsumD]
    have h1 : ∑ i, ψ (i, g i) ≤ ∑ i, (c (g i) - q (i, g i)) :=
      sum_le_sum fun i _ => negMulLog_add_mul_log_le (hq0 _) (hqc _)
    have h2 : ∑ i, c (g i) ≤ ∑ j, c j := by
      rw [← sum_image (f := c) (s := univ) (g := g) fun i _ j _ h => hg h]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => ENNReal.toReal_nonneg
    have h3 : ∑ i, (μ (ξ i)).toReal = ∑ i, q (i, g i) + δ := by
      rw [hδ_def, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => hdiag i
    rw [sum_sub_distrib] at h1
    linarith
  have hOle : ∑ p ∈ O, ψ p ≤ Real.negMulLog δ + δ * Real.log (Fintype.card (ι × κ)) := by
    have h1 : ∑ p ∈ O, ψ p ≤ ∑ p ∈ O, Real.negMulLog (q p) := sum_le_sum fun p _ => by
      have : q p * Real.log (c p.2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hq0 p) (Real.log_nonpos ENNReal.toReal_nonneg (hc1 _))
      simp only [ψ]
      linarith
    have h2 := sum_negMulLog_le_log_card O q fun p _ => hq0 p
    rw [hqO] at h2
    have h3 : δ * Real.log O.card ≤ δ * Real.log (Fintype.card (ι × κ)) := by
      rcases O.eq_empty_or_nonempty with hOe | hOne
      · rw [← hqO, hOe]
        simp
      · refine mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hOne.card_pos)
          (by exact_mod_cast card_le_univ O)) ?_
        rw [← hqO]
        exact sum_nonneg fun p _ => hq0 p
    linarith
  rw [hsplit, ← sum_filter_add_sum_filter_not univ (fun p : ι × κ => p.2 = g p.1), ← hD, ← hO]
  linarith

end Fano

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Membership in a set is determined by the partition observations at times in `[-m, m]`. -/
private def WindowDependent (T : Ω ≃ᵐ Ω) {ι : Type*} (ξ : ι → Set Ω)
    (m : ℕ) (s : Set Ω) : Prop :=
  ∀ ⦃x y : Ω⦄, (∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ (m : ℤ) → ∀ i,
    (T.toEquiv ^ k) x ∈ ξ i ↔ (T.toEquiv ^ k) y ∈ ξ i) → (x ∈ s ↔ y ∈ s)

private lemma WindowDependent.mono {T : Ω ≃ᵐ Ω} {ι : Type*} {ξ : ι → Set Ω}
    {m m' : ℕ} {s : Set Ω} (h : WindowDependent T ξ m s) (hm : m ≤ m') :
    WindowDependent T ξ m' s :=
  fun {_ _} hxy => h fun k h₁ h₂ => hxy k (by omega) (by omega)

private lemma perm_zpow_nat_apply (T : Ω ≃ᵐ Ω) (k : ℕ) (x : Ω) :
    (T.toEquiv ^ (k : ℤ)) x = T^[k] x := by
  rw [zpow_natCast]
  rfl

private lemma perm_zpow_neg_nat_apply (T : Ω ≃ᵐ Ω) (k : ℕ) (x : Ω) :
    (T.toEquiv ^ (-(k : ℤ))) x = T.symm^[k] x := by
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  rfl

/-- A set measurable modulo the orbit σ-algebra can be approximated in symmetric difference
by a measurable set determined by a finite window. -/
private lemma exists_window_approx {T : Ω ≃ᵐ Ω} {r : ℕ} {ξ : Fin r → Set Ω}
    (hξ : ∀ i, MeasurableSet (ξ i)) {s t : Set Ω}
    (ht : MeasurableSet[MeasurableSpace.generateFrom
      (Set.range (fun q : ℕ × Fin r => T^[q.1] ⁻¹' ξ q.2) ∪
        Set.range (fun q : ℕ × Fin r => T.symm^[q.1] ⁻¹' ξ q.2))] t)
    (hts : t =ᵐ[μ] s) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B, MeasurableSet B ∧ (∃ m, WindowDependent T ξ m B) ∧ μ (B ∆ s) < ε := by
  let C : Set (Set Ω) := {B | MeasurableSet B ∧ ∃ m, WindowDependent T ξ m B}
  have hC : IsSetRing C := by
    refine ⟨⟨MeasurableSet.empty, 0, fun {_ _} _ => Iff.rfl⟩, ?_, ?_⟩
    · rintro A B ⟨hA, m, hm⟩ ⟨hB, n, hn⟩
      refine ⟨hA.union hB, max m n, fun {_ _} hxy => ?_⟩
      exact or_congr (hm.mono (le_max_left m n) hxy) (hn.mono (le_max_right m n) hxy)
    · rintro A B ⟨hA, m, hm⟩ ⟨hB, n, hn⟩
      refine ⟨hA.diff hB, max m n, fun {_ _} hxy => ?_⟩
      exact and_congr (hm.mono (le_max_left m n) hxy)
        (not_congr (hn.mono (le_max_right m n) hxy))
  have hgenC : MeasurableSet[MeasurableSpace.generateFrom C] t := by
    refine MeasurableSpace.generateFrom_mono (t := C) ?_ t ht
    rintro _ (⟨⟨k, i⟩, rfl⟩ | ⟨⟨k, i⟩, rfl⟩)
    · refine ⟨(hξ i).preimage (T.measurable.iterate k), k, fun {_ _} hxy => ?_⟩
      simpa only [perm_zpow_nat_apply, Set.mem_preimage] using
        hxy (k : ℤ) (by omega) le_rfl i
    · refine ⟨(hξ i).preimage (T.symm.measurable.iterate k), k, fun {_ _} hxy => ?_⟩
      simpa only [perm_zpow_neg_nat_apply, Set.mem_preimage] using
        hxy (-(k : ℤ)) le_rfl (by omega) i
  have hle : MeasurableSpace.generateFrom C ≤ ‹MeasurableSpace Ω› :=
    MeasurableSpace.generateFrom_le fun _ hB => hB.1
  obtain ⟨B, hB, hlt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (mα := MeasurableSpace.generateFrom C) (μ := μ.trim hle) hC
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.2
      ⟨MeasurableSet.univ, 0, fun {_ _} _ => Iff.rfl⟩, by simp⟩ rfl hgenC hε
  rw [trim_measurableSet_eq hle
    ((MeasurableSpace.measurableSet_generateFrom hB).symmDiff hgenC)] at hlt
  refine ⟨B, hB.1, hB.2, ?_⟩
  rwa [← measure_congr (ae_eq_set_symmDiff (s := B) .rfl hts)]

/-- Approximate each atom by a window-dependent set and use their membership patterns
as the atoms of a common approximating partition. -/
private lemma exists_window_partition {T : Ω ≃ᵐ Ω} {r l : ℕ}
    {ξ : Fin r → Set Ω} {ζ : Fin l → Set Ω} (hζ : IsMeasurablePartition μ ζ)
    (happrox : ∀ {s : Set Ω}, MeasurableSet s → ∀ {δ : ℝ≥0∞}, 0 < δ →
      ∃ B, MeasurableSet B ∧ (∃ m, WindowDependent T ξ m B) ∧ μ (B ∆ s) < δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (η : (Fin l → Bool) → Set Ω),
      IsMeasurablePartition μ η ∧ (∀ x, ∃ j, x ∈ η j) ∧
      (∀ j, WindowDependent T ξ m (η j)) ∧
      partitionEntropy μ (fun p : Fin l × (Fin l → Bool) => ζ p.1 ∩ η p.2) -
        partitionEntropy μ η < ε := by
  classical
  set N : ℝ := (Fintype.card (Fin l × (Fin l → Bool)) : ℝ)
  set f : ℝ → ℝ := fun δ => δ + Real.negMulLog δ + δ * Real.log N
  have hf : Continuous f := by
    have := Real.continuous_negMulLog
    fun_prop
  have hf0 : f 0 = 0 := by simp [f]
  obtain ⟨δ₀, hδ₀, hδ₀f⟩ := Metric.continuous_iff.1 hf 0 ε hε
  set ε' := δ₀ / (l * l + 1) with hε'_def
  have hε' : 0 < ε' := by positivity
  have happrox' : ∀ i, ∃ B, MeasurableSet B ∧ (∃ m, WindowDependent T ξ m B) ∧
      μ (B ∆ ζ i) < ENNReal.ofReal ε' :=
    fun i => happrox (hζ.measurableSet i) (ENNReal.ofReal_pos.2 hε')
  choose B hB hBm hBε using happrox'
  choose m hm using hBm
  let M := univ.sup m
  set η : (Fin l → Bool) → Set Ω := fun s => ⋂ i, if s i then B i else (B i)ᶜ
  have hηm : ∀ s, MeasurableSet (η s) := fun s => MeasurableSet.iInter fun i => by
    split_ifs
    · exact hB i
    · exact (hB i).compl
  have hdisj : Pairwise fun s s' => Disjoint (η s) (η s') := fun s s' hss' => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hss'
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have h1 := Set.mem_iInter.1 hx i
    have h2 := Set.mem_iInter.1 hx' i
    cases hs : s i <;> cases hs' : s' i <;> simp_all
  have hcover : ∀ x, x ∈ η (fun i => decide (x ∈ B i)) := fun x =>
    Set.mem_iInter.2 fun i => by by_cases h : x ∈ B i <;> simp [h]
  have hη : IsMeasurablePartition μ η :=
    { measurableSet := hηm
      aedisjoint := fun s s' h => (hdisj h).aedisjoint
      measure_compl_iUnion := by
        rw [show (⋃ s, η s)ᶜ = ∅ from Set.compl_empty_iff.2
          (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨_, hcover x⟩)]
        exact measure_empty }
  have hcut : ∀ s, WindowDependent T ξ M (η s) := by
    intro s x y hxy
    simp only [η, Set.mem_iInter]
    refine forall_congr' fun i => ?_
    have hi := (hm i).mono (le_sup (f := m) (mem_univ i)) hxy
    split_ifs
    · exact hi
    · exact not_congr hi
  set g : Fin l → (Fin l → Bool) := fun i j => decide (j = i)
  have hg : Function.Injective g := fun i i' h => by
    have := congrFun h i
    simpa [g] using this
  have hsub : ∀ i, ζ i \ η (g i) ⊆
      (⋃ j, B j ∆ ζ j) ∪ ⋃ j, ⋃ (_ : j ≠ i), ζ i ∩ ζ j := by
    intro i x ⟨hxi, hxη⟩
    obtain ⟨j, hj⟩ : ∃ j, x ∉ (if g i j then B j else (B j)ᶜ) := by
      by_contra h
      push Not at h
      exact hxη (Set.mem_iInter.2 h)
    by_cases hji : j = i
    · subst hji
      simp only [g, decide_true, ite_true] at hj
      exact Or.inl (Set.mem_iUnion.2 ⟨j, Or.inr ⟨hxi, hj⟩⟩)
    · simp only [g, hji, decide_false, Bool.false_eq_true, ite_false, Set.mem_compl_iff,
        not_not] at hj
      by_cases hxj : x ∈ ζ j
      · exact Or.inr (Set.mem_iUnion₂.2 ⟨j, hji, hxi, hxj⟩)
      · exact Or.inl (Set.mem_iUnion.2 ⟨j, Or.inl ⟨hj, hxj⟩⟩)
  have hδi : ∀ i, (μ (ζ i \ η (g i))).toReal ≤ l * ε' := by
    intro i
    have hnull : μ (⋃ j, ⋃ (_ : j ≠ i), ζ i ∩ ζ j) = 0 :=
      measure_iUnion_null fun j => measure_iUnion_null fun hj => hζ.aedisjoint (Ne.symm hj)
    have h1 : μ (ζ i \ η (g i)) ≤ ∑ j, μ (B j ∆ ζ j) :=
      (measure_mono (hsub i)).trans ((measure_union_le _ _).trans
        (by rw [hnull, add_zero]; exact measure_iUnion_fintype_le _ _))
    have h2 : ∑ j, μ (B j ∆ ζ j) ≤ ENNReal.ofReal (l * ε') := by
      calc ∑ j, μ (B j ∆ ζ j) ≤ ∑ _j : Fin l, ENNReal.ofReal ε' :=
            sum_le_sum fun j _ => (hBε j).le
        _ = ENNReal.ofReal (l * ε') := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans h2)
  set δ := ∑ i, (μ (ζ i \ η (g i))).toReal with hδ_def
  have hδ0 : 0 ≤ δ := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hδle : δ ≤ l * (l * ε') := by
    calc δ ≤ ∑ _i : Fin l, (l * ε' : ℝ) := sum_le_sum fun i _ => hδi i
      _ = l * (l * ε') := by simp
  have hδlt : δ < δ₀ := by
    have h1 : (l : ℝ) * (l * ε') = (l * l) / (l * l + 1) * δ₀ := by
      rw [hε'_def]
      field_simp
    have h2 : (l * l : ℝ) / (l * l + 1) < 1 := (div_lt_one (by positivity)).2 (lt_add_one _)
    have h3 : (l * l : ℝ) / (l * l + 1) * δ₀ < δ₀ := mul_lt_of_lt_one_left hδ₀ h2
    linarith
  have hfδ : f δ < ε := by
    have := hδ₀f δ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ0]; exact hδlt)
    rw [hf0, Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  exact ⟨M, η, hη, fun x => ⟨_, hcover x⟩, hcut,
    (partitionEntropy_join_sub_le hζ hη hg).trans_lt hfδ⟩

/-- Entropy decreases when the label of one partition is determined by that of another. -/
private lemma partitionEntropy_le_of_refines {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Set Ω} {B : κ → Set Ω} (hA : IsMeasurablePartition μ A)
    (hB : IsMeasurablePartition μ B) (h : ∀ j, ∃ i, ∀ᵐ x ∂μ, x ∈ B j → x ∈ A i) :
    partitionEntropy μ A ≤ partitionEntropy μ B := by
  classical
  calc partitionEntropy μ A ≤ partitionEntropy μ (fun p : ι × κ => A p.1 ∩ B p.2) :=
        partitionEntropy_le_join hA.measurableSet hB
    _ = partitionEntropy μ B := by
      unfold partitionEntropy
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine sum_congr rfl fun j _ => ?_
      obtain ⟨i, hi⟩ := h j
      have hsame : A i ∩ B j =ᵐ[μ] B j := by
        filter_upwards [hi] with x hx
        exact ⟨fun hmem => hmem.2, fun hmem => ⟨hx hmem, hmem⟩⟩
      rw [Finset.sum_eq_single i, measure_congr hsame]
      · intro i' _ hne
        have hd := measure_eq_zero_iff_ae_notMem.1 (hA.aedisjoint hne)
        have hzero : μ (A i' ∩ B j) = 0 :=
          measure_eq_zero_iff_ae_notMem.2 <| by
            filter_upwards [hi, hd] with x hx hnot hmem
            exact hnot ⟨hmem.1, hx hmem.2⟩
        simp [hzero]
      · simp

/-- A name of length `n` in a window-dependent partition can be read from a generator
name of length `n + 2*m` starting at time `-m`. -/
private lemma partitionEntropy_iterateJoin_window_le {T : Ω ≃ᵐ Ω}
    (hT : MeasurePreserving T μ μ) {r m : ℕ} {ξ : Fin r → Set Ω}
    (hξ : IsMeasurablePartition μ ξ) {κ : Type*} [Fintype κ] [Nonempty κ]
    {η : κ → Set Ω} (hη : IsMeasurablePartition μ η) (hcover : ∀ x, ∃ i, x ∈ η i)
    (hwindow : ∀ i, WindowDependent T ξ m (η i)) (n : ℕ) :
    partitionEntropy μ (iterateJoin T η n) ≤
      partitionEntropy μ (iterateJoin T ξ (n + 2 * m)) := by
  classical
  let S : Ω → Ω := T.symm^[m]
  have hS : MeasurePreserving S μ μ := (hT.symm T).iterate m
  let A := iterateJoin T η n
  let B := fun w => S ⁻¹' iterateJoin T ξ (n + 2 * m) w
  have hB := (isMeasurablePartition_iterateJoin hT hξ (n + 2 * m)).preimage hS
  have hunique : ∀ᵐ x ∂μ, ∀ i j, x ∈ ξ i → x ∈ ξ j → i = j := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ _ => h
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hξ.aedisjoint h)] with x hx hi hj
      exact (hx ⟨hi, hj⟩).elim
  let good (x : Ω) := ∀ j : Fin (n + 2 * m), ∀ i i', T^[j] (S x) ∈ ξ i →
    T^[j] (S x) ∈ ξ i' → i = i'
  have hgood : ∀ᵐ x ∂μ, good x :=
    ae_all_iff.2 fun j =>
      ((hT.iterate j).comp hS).quasiMeasurePreserving.ae hunique
  have hcoord (x : Ω) (k : Fin n) (u : ℤ) (j : ℕ)
      (hj : (j : ℤ) = u + (k : ℕ) + m) :
      (T.toEquiv ^ u) (T^[k] x) = T^[j] (S x) := by
    dsimp only [S]
    rw [← perm_zpow_nat_apply T (k : ℕ), ← perm_zpow_nat_apply T j,
      ← perm_zpow_neg_nat_apply T m, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
      ← zpow_add, ← zpow_add, hj]
    congr 2
    omega
  have hrefine (w : Fin (n + 2 * m) → Fin r) :
      ∃ v, ∀ᵐ x ∂μ, x ∈ B w → x ∈ A v := by
    by_cases hw : ∃ y ∈ B w, good y
    · obtain ⟨y, hy, hygood⟩ := hw
      choose v hv using fun k : Fin n => hcover (T^[k] y)
      refine ⟨v, ?_⟩
      filter_upwards [hgood] with x hxgood hx
      refine Set.mem_iInter.2 fun k => ?_
      apply (hwindow (v k) (x := T^[k] x) (y := T^[k] y) ?_).2 (hv k)
      intro u hu₁ hu₂ i
      let j : Fin (n + 2 * m) := ⟨(u + (k : ℕ) + m).toNat, by omega⟩
      have hj : ((j : ℕ) : ℤ) = u + (k : ℕ) + m := by
        dsimp [j]
        omega
      rw [hcoord x k u j hj, hcoord y k u j hj]
      have hxw := Set.mem_iInter.1 (show S x ∈ iterateJoin T ξ (n + 2 * m) w from hx) j
      have hyw := Set.mem_iInter.1 (show S y ∈ iterateJoin T ξ (n + 2 * m) w from hy) j
      exact ⟨fun hi => (hxgood j _ _ hi hxw).symm ▸ hyw,
        fun hi => (hygood j _ _ hi hyw).symm ▸ hxw⟩
    · refine ⟨fun _ => Classical.choice ‹Nonempty κ›, ?_⟩
      filter_upwards [hgood] with x hxgood hx
      exact (hw ⟨x, hx, hxgood⟩).elim
  exact (partitionEntropy_le_of_refines
    (isMeasurablePartition_iterateJoin hT hη n) hB hrefine).trans_eq
      (partitionEntropy_preimage hS (measurableSet_iterateJoin hT.measurable hξ.measurableSet _))

/-- A fixed increase in the word length contributes a factor tending to one
when dividing the entropy by the original length. -/
private lemma limsup_entropy_le_of_window_bound {a b : ℕ → ℝ} {p : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ n, a n ≤ b (n + p) + n * ε) :
    limsup (fun n : ℕ => ENNReal.ofReal (a n / n)) atTop ≤
      limsup (fun n : ℕ => ENNReal.ofReal (b n / n)) atTop + ENNReal.ofReal ε := by
  let L := limsup (fun n : ℕ => ENNReal.ofReal (b n / n)) atTop
  change _ ≤ L + _
  by_cases hL : L = ∞
  · simp [hL]
  have hLe : ENNReal.ofReal L.toReal = L := ENNReal.ofReal_toReal hL
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  let c : ℝ := L.toReal + (δ : ℝ)
  have hc : 0 ≤ c := add_nonneg ENNReal.toReal_nonneg δ.coe_nonneg
  have hc_eq : ENNReal.ofReal c = L + (δ : ℝ≥0∞) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg δ.coe_nonneg, hLe, ENNReal.ofReal_coe_nnreal]
  have hsmall : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (b n / n) < ENNReal.ofReal c :=
    eventually_lt_of_limsup_lt (by
      rw [hc_eq]
      exact ENNReal.lt_add_right hL (ENNReal.coe_ne_zero.2 hδ.ne'))
  have hshift := (tendsto_add_atTop_nat p).eventually hsmall
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (c * (1 + (p : ℝ) / n) + ε))
      atTop (𝓝 (ENNReal.ofReal (c + ε))) := by
    apply ENNReal.tendsto_ofReal
    have hp := tendsto_const_div_atTop_nhds_zero_nat (p : ℝ)
    simpa using ((hp.const_add 1).const_mul c).add_const ε
  have hle : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (a n / n) ≤ ENNReal.ofReal (c * (1 + (p : ℝ) / n) + ε) := by
    filter_upwards [hshift, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
    have hnp : 0 < ((n + p : ℕ) : ℝ) := by positivity
    have hb := le_of_lt (ENNReal.ofReal_lt_ofReal_iff'.mp hn).1
    have hb' := (div_le_iff₀ hnp).1 hb
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ hnR).2
    calc a n ≤ b (n + p) + n * ε := h n
      _ ≤ c * ((n + p : ℕ) : ℝ) + n * ε := add_le_add hb' le_rfl
      _ = (c * (1 + (p : ℝ) / n) + ε) * n := by
        push_cast
        field_simp
  calc limsup (fun n : ℕ => ENNReal.ofReal (a n / n)) atTop
      ≤ ENNReal.ofReal (c + ε) := hlim.limsup_eq ▸ limsup_le_limsup hle
    _ = L + ENNReal.ofReal ε + δ := by
      rw [ENNReal.ofReal_add hc hε, hc_eq, add_right_comm]

end Helpers

/-- **Sinai's generator theorem.** Let `T` be an invertible measure-preserving transformation of
a probability space `(α, μ)` and let `ξ = {C₁, …, C_r}` be a finite measurable partition which is
a generator: the σ-algebra generated by all `Tⁿ Cⱼ`, `n ∈ ℤ`, is the whole σ-algebra modulo
`μ`. Then `h_μ(T) = h_μ(T, ξ)` (Ya. G. Sinai, *Kolmogorov–Sinai entropy*, Scholarpedia 4(3):2034,
Definition 2 and Theorem 1, proved in Sinai, Dokl. Akad. Nauk SSSR 124 (1959); O. Sarig,
*Lecture Notes on Ergodic Theory*, Definition 4.4 and Theorem 4.4, where finite partitions have
finite entropy). The integer powers are written as forward iterates of `T` and of `T.symm`. -/
public theorem ksEntropy_eq_entropyRel_of_isGenerator {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (T : α ≃ᵐ α) (hT : MeasurePreserving T μ μ)
    {r : ℕ} {ξ : Fin r → Set α} (hξ : IsMeasurablePartition μ ξ)
    (hgen : ∀ s : Set α, MeasurableSet s → ∃ t : Set α,
      MeasurableSet[MeasurableSpace.generateFrom
        (Set.range (fun q : ℕ × Fin r => T^[q.1] ⁻¹' ξ q.2) ∪
          Set.range (fun q : ℕ × Fin r => T.symm^[q.1] ⁻¹' ξ q.2))] t ∧ t =ᵐ[μ] s) :
    ksEntropy μ T = entropyRel μ T ξ
    := by
  refine le_antisymm ?_ (entropyRel_le_ksEntropy T hξ)
  refine iSup_le fun l => iSup_le fun ζ => iSup_le fun hζ => ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨m, η, hη, hcover, hwindow, hcond⟩ := exists_window_partition hζ
    (T := T) (ξ := ξ) (μ := μ) (ε := (ε : ℝ))
    (by
      intro s hs δ hδ
      obtain ⟨t, ht, hts⟩ := hgen s hs
      exact exists_window_approx hξ.measurableSet ht hts hδ) hεR
  rw [← ENNReal.ofReal_coe_nnreal]
  refine limsup_entropy_le_of_window_bound (p := 2 * m) hεR.le fun n => ?_
  have hchain := partitionEntropy_iterateJoin_le hT hζ hη n
  have hwindow' := partitionEntropy_iterateJoin_window_le hT hξ hη hcover hwindow n
  have hcond' := mul_le_mul_of_nonneg_left hcond.le (Nat.cast_nonneg (α := ℝ) n)
  linarith

end MathlibExt.Dynamics.KolmogorovSinaiWanted
