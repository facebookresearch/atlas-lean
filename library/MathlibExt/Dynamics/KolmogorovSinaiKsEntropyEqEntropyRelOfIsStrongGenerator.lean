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
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Sinai’s generator theorem for noninvertible transformations

This module proves the noninvertible generator theorem
`ksEntropy_eq_entropyRel_of_isStrongGenerator`.
-/

@[expose] public section

namespace MathlibExt.Dynamics.KolmogorovSinaiWanted

open MeasureTheory Filter Topology Finset
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
open scoped ENNReal symmDiff

section Helpers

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

section FiniteDetermination
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} {r : ℕ} {ξ : Fin r → Set Ω}
private def Determines (T : Ω → Ω) {r : ℕ} (ξ : Fin r → Set Ω) (n : ℕ)
    (B : Set Ω) : Prop :=
  ∀ x y, (∀ k < n, ∀ i, T^[k] x ∈ ξ i ↔ T^[k] y ∈ ξ i) → (x ∈ B ↔ y ∈ B)
omit [MeasurableSpace Ω] in
private lemma Determines.mono {n m : ℕ} {B : Set Ω} (h : Determines T ξ n B)
    (hnm : n ≤ m) : Determines T ξ m B :=
  fun x y hxy => h x y fun k hk i => hxy k (hk.trans_le hnm) i
omit [MeasurableSpace Ω] in
private lemma Determines.compl {n : ℕ} {B : Set Ω} (h : Determines T ξ n B) :
    Determines T ξ n Bᶜ :=
  fun x y hxy => not_congr (h x y hxy)
omit [MeasurableSpace Ω] in
private lemma Determines.union {n : ℕ} {B C : Set Ω}
    (hB : Determines T ξ n B) (hC : Determines T ξ n C) :
    Determines T ξ n (B ∪ C) :=
  fun x y hxy => or_congr (hB x y hxy) (hC x y hxy)
omit [MeasurableSpace Ω] in
private lemma Determines.inter {n : ℕ} {B C : Set Ω}
    (hB : Determines T ξ n B) (hC : Determines T ξ n C) :
    Determines T ξ n (B ∩ C) :=
  fun x y hxy => and_congr (hB x y hxy) (hC x y hxy)
omit [MeasurableSpace Ω] in
private lemma Determines.iInter {n : ℕ} {ι : Sort*} {B : ι → Set Ω}
    (hB : ∀ i, Determines T ξ n (B i)) : Determines T ξ n (⋂ i, B i) :=
  fun x y hxy => by
    simp only [Set.mem_iInter]
    exact forall_congr' fun i => hB i x y hxy
private lemma exists_determined_approx (hT : Measurable T)
    (hξ : ∀ i, MeasurableSet (ξ i))
    (hgen : ∀ s : Set Ω, MeasurableSet s → ∃ t : Set Ω,
      MeasurableSet[MeasurableSpace.generateFrom
        (Set.range (fun q : ℕ × Fin r => T^[q.1] ⁻¹' ξ q.2))] t ∧ t =ᵐ[μ] s)
    {A : Set Ω} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B, MeasurableSet B ∧ (∃ n, Determines T ξ n B) ∧ μ (B ∆ A) < ε := by
  let m := MeasurableSpace.generateFrom
    (Set.range (fun q : ℕ × Fin r => T^[q.1] ⁻¹' ξ q.2))
  have hle : m ≤ mΩ :=
    MeasurableSpace.generateFrom_le fun B ⟨q, hq⟩ => hq ▸ (hξ q.2).preimage (hT.iterate q.1)
  let C : Set (Set Ω) := {B | MeasurableSet[m] B ∧ ∃ n, Determines T ξ n B}
  have hC : IsSetRing C :=
    { empty_mem := ⟨MeasurableSet.empty, 0, fun _ _ _ => Iff.rfl⟩
      union_mem := by
        rintro B D ⟨hB, n, hn⟩ ⟨hD, k, hk⟩
        exact ⟨hB.union hD, max n k,
          (hn.mono (le_max_left _ _)).union (hk.mono (le_max_right _ _))⟩
      sdiff_mem := by
        rintro B D ⟨hB, n, hn⟩ ⟨hD, k, hk⟩
        exact ⟨hB.diff hD, max n k,
          (hn.mono (le_max_left _ _)).inter (hk.mono (le_max_right _ _)).compl⟩ }
  have hm : m = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · apply MeasurableSpace.generateFrom_mono
      rintro B ⟨⟨k, i⟩, rfl⟩
      exact ⟨MeasurableSpace.measurableSet_generateFrom ⟨(k, i), rfl⟩,
        k + 1, fun x y hxy => hxy k (Nat.lt_succ_self _) i⟩
    · exact MeasurableSpace.generateFrom_le fun B hB => hB.1
  obtain ⟨A', hA', hAA'⟩ := hgen A hA
  obtain ⟨B, hB, hBA'⟩ := @exists_measure_symmDiff_lt_of_generateFrom_isSetRing Ω m
    (μ.trim hle) (isFiniteMeasure_trim hle) C hC
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.2
      ⟨MeasurableSet.univ, 0, fun _ _ _ => Iff.rfl⟩, by simp⟩ hm A' hA' ε hε
  have hmeasure : (μ.trim hle) (B ∆ A') = μ (B ∆ A') :=
    trim_measurableSet_eq hle (hB.1.symmDiff hA')
  rw [hmeasure] at hBA'
  refine ⟨B, hle B hB.1, hB.2, ?_⟩
  have hdiff : B ∆ A' =ᵐ[μ] B ∆ A := by
    filter_upwards [hAA'] with x hx
    simp only [Set.mem_symmDiff]
    rw [hx]
  rwa [measure_congr hdiff] at hBA'
private lemma partitionEntropy_le_of_ae_refinement {ι κ : Type*}
    [Fintype ι] [Fintype κ] {A : ι → Set Ω} {B : κ → Set Ω}
    (hA : IsMeasurablePartition μ A) (hB : IsMeasurablePartition μ B)
    (h : ∀ j, ∃ i, B j ≤ᵐ[μ] A i) :
    partitionEntropy μ A ≤ partitionEntropy μ B := by
  classical
  choose f hf using h
  refine (partitionEntropy_le_join hA.measurableSet hB).trans_eq ?_
  unfold partitionEntropy
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (f j)]
  · congr 2
    apply measure_congr
    filter_upwards [hf j] with x hx
    exact ⟨fun h => h.2, fun h => ⟨hx h, h⟩⟩
  · intro i _ hi
    have hzero : μ (A i ∩ B j) = 0 := by
      refine measure_mono_null_ae ?_ (hA.aedisjoint hi)
      filter_upwards [hf j] with x hx
      exact fun h => ⟨h.1, hx h.2⟩
    simp [hzero]
  · simp
private lemma partitionEntropy_determined_iterateJoin_le (hT : MeasurePreserving T μ μ)
    (hξ : IsMeasurablePartition μ ξ) {κ : Type*} [Fintype κ] {η : κ → Set Ω}
    (hη : IsMeasurablePartition μ η) {N : ℕ} (hN : ∀ j, Determines T ξ N (η j))
    (n : ℕ) :
    partitionEntropy μ (iterateJoin T η n) ≤ partitionEntropy μ (iterateJoin T ξ (n + N)) := by
  classical
  have hgood : ∀ᵐ x ∂μ, ∀ k : ℕ, ∀ i j : Fin r,
      i ≠ j → ¬ (T^[k] x ∈ ξ i ∧ T^[k] x ∈ ξ j) := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    · have hz : μ (T^[k] ⁻¹' (ξ i ∩ ξ j)) = 0 := by
        rw [(hT.iterate k).measure_preimage
          ((hξ.measurableSet i).inter (hξ.measurableSet j)).nullMeasurableSet]
        exact hξ.aedisjoint hij
      exact (measure_eq_zero_iff_ae_notMem.1 hz).mono fun _ hx _ => hx
  have hcover : ∀ᵐ x ∂μ, ∀ k : ℕ, ∃ j, T^[k] x ∈ η j := by
    refine ae_all_iff.2 fun k => ?_
    have h := (hT.iterate k).quasiMeasurePreserving.ae
      (show ∀ᵐ y ∂μ, y ∈ ⋃ j, η j from ae_iff.2 hη.measure_compl_iUnion)
    exact h.mono fun _ hx => Set.mem_iUnion.1 hx
  apply partitionEntropy_le_of_ae_refinement (isMeasurablePartition_iterateJoin hT hη n)
    (isMeasurablePartition_iterateJoin hT hξ (n + N))
  intro w
  by_cases hw : ∃ x, x ∈ iterateJoin T ξ (n + N) w ∧
      (∀ k : ℕ, ∀ i j : Fin r, i ≠ j → ¬ (T^[k] x ∈ ξ i ∧ T^[k] x ∈ ξ j)) ∧
      (∀ k : ℕ, ∃ j, T^[k] x ∈ η j)
  · obtain ⟨x, hx, hxgood, hxcover⟩ := hw
    choose f hf using hxcover
    refine ⟨fun k => f k, ?_⟩
    filter_upwards [hgood] with y hygood hy
    refine Set.mem_iInter.2 fun k => ?_
    apply (hN (f k) (T^[k] x) (T^[k] y) ?_).1 (hf k)
    intro l hl i
    have hkl : (k : ℕ) + l < n + N := by omega
    have hxw := Set.mem_iInter.1 hx ⟨k + l, hkl⟩
    have hyw := Set.mem_iInter.1 hy ⟨k + l, hkl⟩
    have heq : ∀ z, T^[l] (T^[(k : ℕ)] z) = T^[(k : ℕ) + l] z := by
      intro z
      rw [Nat.add_comm, Function.iterate_add_apply]
    simp only [Set.mem_preimage] at hxw hyw
    rw [heq, heq]
    by_cases hi : i = w ⟨k + l, hkl⟩
    · subst i
      exact ⟨fun _ => hyw, fun _ => hxw⟩
    · exact ⟨fun h => (hxgood _ _ _ hi ⟨h, hxw⟩).elim,
        fun h => (hygood _ _ _ hi ⟨h, hyw⟩).elim⟩
  · have hz : μ (iterateJoin T ξ (n + N) w) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.2
      filter_upwards [hgood, hcover] with x hxgood hxcover hx
      exact hw ⟨x, hx, hxgood, hxcover⟩
    have hnonempty : Nonempty (Fin n → κ) := by
      obtain ⟨x, hx⟩ := hcover.exists
      choose f hf using hx
      exact ⟨fun k => f k⟩
    obtain ⟨v⟩ := hnonempty
    exact ⟨v, (measure_eq_zero_iff_ae_notMem.1 hz).mono fun _ hx h => (hx h).elim⟩
end FiniteDetermination
section Approximation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
private lemma exists_determined_partition {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {q : ℕ} {ζ : Fin q → Set Ω} (hζ : IsMeasurablePartition μ ζ)
    (hgen : ∀ s : Set Ω, MeasurableSet s → ∃ t : Set Ω,
      MeasurableSet[MeasurableSpace.generateFrom
        (Set.range (fun p : ℕ × Fin q => T^[p.1] ⁻¹' ζ p.2))] t ∧ t =ᵐ[μ] s)
    {r : ℕ} {ξ : Fin r → Set Ω} (hξ : IsMeasurablePartition μ ξ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (η : (Fin r → Bool) → Set Ω), IsMeasurablePartition μ η ∧
      (∀ s, Determines T ζ M (η s)) ∧
      partitionEntropy μ (fun p : Fin r × (Fin r → Bool) => ξ p.1 ∩ η p.2) -
        partitionEntropy μ η < ε := by
  classical
  set N : ℝ := (Fintype.card (Fin r × (Fin r → Bool)) : ℝ)
  set f : ℝ → ℝ := fun δ => δ + Real.negMulLog δ + δ * Real.log N with hf_def
  have hf : Continuous f := by
    have := Real.continuous_negMulLog
    fun_prop
  have hf0 : f 0 = 0 := by simp [f]
  obtain ⟨δ₀, hδ₀, hδ₀f⟩ := Metric.continuous_iff.1 hf 0 ε hε
  set ε' := δ₀ / (r * r + 1) with hε'_def
  have hε' : 0 < ε' := by positivity
  have happrox : ∀ i, ∃ B, MeasurableSet B ∧ (∃ n, Determines T ζ n B) ∧
      μ (symmDiff B (ξ i)) < ENNReal.ofReal ε' :=
    fun i => exists_determined_approx hT.measurable hζ.measurableSet hgen
      (hξ.measurableSet i) (ENNReal.ofReal_pos.2 hε')
  choose B hB hBΘ hBε using happrox
  choose Ns hNs using hBΘ
  set M := univ.sup Ns
  set η : (Fin r → Bool) → Set Ω := fun s => ⋂ i, if s i then B i else (B i)ᶜ with hη_def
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
  have hdet : ∀ s, Determines T ζ M (η s) := fun s => Determines.iInter fun i => by
    have h := (hNs i).mono (Finset.le_sup (f := Ns) (mem_univ i))
    split_ifs
    · exact h
    · exact h.compl
  set g : Fin r → (Fin r → Bool) := fun i j => decide (j = i) with hg_def
  have hg : Function.Injective g := fun i i' h => by
    have := congrFun h i
    simpa [g] using this
  have hsub : ∀ i, ξ i \ η (g i) ⊆
      (⋃ j, symmDiff (B j) (ξ j)) ∪ ⋃ j, ⋃ (_ : j ≠ i), ξ i ∩ ξ j := by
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
      by_cases hxj : x ∈ ξ j
      · exact Or.inr (Set.mem_iUnion₂.2 ⟨j, hji, hxi, hxj⟩)
      · exact Or.inl (Set.mem_iUnion.2 ⟨j, Or.inl ⟨hj, hxj⟩⟩)
  have hδi : ∀ i, (μ (ξ i \ η (g i))).toReal ≤ r * ε' := by
    intro i
    have hnull : μ (⋃ j, ⋃ (_ : j ≠ i), ξ i ∩ ξ j) = 0 :=
      measure_iUnion_null fun j => measure_iUnion_null fun hj => hξ.aedisjoint (Ne.symm hj)
    have h1 : μ (ξ i \ η (g i)) ≤ ∑ j, μ (symmDiff (B j) (ξ j)) :=
      (measure_mono (hsub i)).trans ((measure_union_le _ _).trans
        (by rw [hnull, add_zero]; exact measure_iUnion_fintype_le _ _))
    have h2 : ∑ j, μ (symmDiff (B j) (ξ j)) ≤ ENNReal.ofReal (r * ε') := by
      calc ∑ j, μ (symmDiff (B j) (ξ j)) ≤ ∑ _j : Fin r, ENNReal.ofReal ε' :=
            sum_le_sum fun j _ => (hBε j).le
        _ = ENNReal.ofReal (r * ε') := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans h2)
  set δ := ∑ i, (μ (ξ i \ η (g i))).toReal with hδ_def
  have hδ0 : 0 ≤ δ := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hδle : δ ≤ r * (r * ε') := by
    calc δ ≤ ∑ _i : Fin r, (r * ε' : ℝ) := sum_le_sum fun i _ => hδi i
      _ = r * (r * ε') := by simp
  have hδlt : δ < δ₀ := by
    have h1 : (r : ℝ) * (r * ε') = (r * r) / (r * r + 1) * δ₀ := by
      rw [hε'_def]
      field_simp
    have h2 : (r * r : ℝ) / (r * r + 1) < 1 := (div_lt_one (by positivity)).2 (lt_add_one _)
    have h3 : (r * r : ℝ) / (r * r + 1) * δ₀ < δ₀ := mul_lt_of_lt_one_left hδ₀ h2
    linarith
  have hfδ : f δ < ε := by
    have := hδ₀f δ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ0]; exact hδlt)
    rw [hf0, Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  exact ⟨M, η, hη, hdet, (partitionEntropy_join_sub_le hξ hη hg).trans_lt hfδ⟩

end Approximation
section EntropyComparison
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
private lemma entropyRel_le_of_shifted_bound {T : Ω → Ω} {ι κ : Type*}
    [Fintype ι] [Fintype κ] {η : ι → Set Ω} {ξ : κ → Set Ω} {N : ℕ} {ε : ℝ}
    (h : ∀ n, partitionEntropy μ (iterateJoin T η n) ≤
      partitionEntropy μ (iterateJoin T ξ (n + N)) + n * ε) :
    entropyRel μ T η ≤ entropyRel μ T ξ + ENNReal.ofReal ε := by
  let f := fun n : ℕ => ENNReal.ofReal (partitionEntropy μ (iterateJoin T ξ n) / n)
  let u := fun n : ℕ => ENNReal.ofReal (partitionEntropy μ (iterateJoin T ξ (n + N)) / n)
  let v := fun n : ℕ => ENNReal.ofReal ((n + N : ℝ) / n)
  have hv : Tendsto v atTop (𝓝 1) := by
    have hlim : Tendsto (fun n : ℕ => 1 + (N : ℝ) / n) atTop (𝓝 1) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (N : ℝ)).const_add 1
    have hlim' : Tendsto (fun n : ℕ => (n + N : ℝ) / n) atTop (𝓝 1) :=
      hlim.congr' <| by
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        field_simp
    simpa [v] using ENNReal.tendsto_ofReal hlim'
  have hu : limsup u atTop ≤ entropyRel μ T ξ := by
    have heq : u =ᶠ[atTop] fun n => v n * f (n + N) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hnN : (n + N : ℝ) ≠ 0 := by positivity
      dsimp [u, v, f]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      field_simp
    rw [limsup_congr heq]
    have hb := ENNReal.limsup_mul_le' (u := v) (v := fun n => f (n + N))
      (f := atTop) (Or.inl (by rw [hv.limsup_eq]; exact one_ne_zero))
      (Or.inl (by rw [hv.limsup_eq]; exact ENNReal.one_ne_top))
    rw [hv.limsup_eq, one_mul, limsup_nat_add] at hb
    exact hb
  unfold entropyRel
  calc limsup (fun n : ℕ => ENNReal.ofReal (partitionEntropy μ (iterateJoin T η n) / n)) atTop
      ≤ limsup (fun n => u n + ENNReal.ofReal ε) atTop := by
        refine limsup_le_limsup ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        refine (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (h n) hn'.le)).trans ?_
        rw [add_div, mul_div_cancel_left₀ _ hn'.ne']
        exact ENNReal.ofReal_add_le
    _ = limsup u atTop + ENNReal.ofReal ε :=
      limsup_add_const atTop u _ (by isBoundedDefault) (by isBoundedDefault)
    _ ≤ _ := add_le_add hu le_rfl
end EntropyComparison
end Helpers

/-- **Sinai's generator theorem, noninvertible case.** Let `T` be a measure-preserving
transformation of a probability space `(α, μ)` and let `ξ = {C₁, …, C_r}` be a finite measurable
partition which is a strong generator: the σ-algebra generated by all `T⁻ⁱ Cⱼ`, `i ≥ 0`, is the
whole σ-algebra modulo `μ`. Then `h_μ(T) = h_μ(T, ξ)` (O. Sarig, *Lecture Notes on Ergodic
Theory*, Definition 4.4 and the noninvertible statement of Theorem 4.4). -/
public theorem ksEntropy_eq_entropyRel_of_isStrongGenerator {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {T : α → α} (hT : MeasurePreserving T μ μ)
    {r : ℕ} {ξ : Fin r → Set α} (hξ : IsMeasurablePartition μ ξ)
    (hgen : ∀ s : Set α, MeasurableSet s → ∃ t : Set α,
      MeasurableSet[MeasurableSpace.generateFrom
        (Set.range (fun q : ℕ × Fin r => T^[q.1] ⁻¹' ξ q.2))] t ∧ t =ᵐ[μ] s) :
    ksEntropy μ T = entropyRel μ T ξ
    := by
  refine le_antisymm ?_ (entropyRel_le_ksEntropy T hξ)
  refine iSup_le fun s => iSup_le fun η => iSup_le fun hη => ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨N, ζ, hζ, hdet, hcond⟩ :=
    exists_determined_partition hT hξ hgen hη (ε := (ε : ℝ)) (by exact_mod_cast hε)
  rw [← ENNReal.ofReal_coe_nnreal]
  apply entropyRel_le_of_shifted_bound (N := N)
  intro n
  have h₁ := partitionEntropy_iterateJoin_le hT hη hζ n
  have h₂ := partitionEntropy_determined_iterateJoin_le hT hξ hζ hdet n
  have h₃ := mul_le_mul_of_nonneg_left hcond.le (Nat.cast_nonneg (α := ℝ) n)
  linarith


end MathlibExt.Dynamics.KolmogorovSinaiWanted
