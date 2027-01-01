/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
public import MathlibExt.Dynamics.KolmogorovSinaiKsEntropyAddCircleRotationEqZero
public import MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine
public import MathlibExt.MeasureTheory.Measure.MarkovKakutaniProbability.Internal.Averages
public import MathlibExt.Dynamics.Ergodic.VariationalPrinciple.Internal.NullFrontiers
public import MathlibExt.Dynamics.TopologicalEntropy.Compact

/-!
# Positive topological entropy gives a measure of positive entropy

A continuous map of a compact metrizable space with positive topological entropy has an invariant
Borel probability measure of positive Kolmogorov–Sinai entropy
(`exists_measure_of_topologicalEntropy_pos`): averages of uniform measures on large dynamical nets
accumulate at such a measure. This is a consequence of the variational principle, by which the
topological entropy is the supremum of the entropies of the invariant Borel probability measures;
that equality is not proved here.
-/

@[expose] public section

namespace MathlibExt.Dynamics.Ergodic.VariationalPrinciple

open MeasureTheory Filter Topology Set
open scoped ENNReal
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine.Internal
open MathlibExt.MarkovKakutaniProbability.Internal
open MathlibExt.Dynamics.Ergodic.VariationalPrinciple.Internal

section VariationalPrinciple

open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
open MathlibExt.Dynamics.KolmogorovSinaiWanted (partitionEntropy_congr sum_measure_inter
  sum_negMulLog_le_log_card)

variable {Y : Type*} [MeasurableSpace Y]

/-- Measurable, pairwise disjoint sets covering the whole space. -/
private def IsExactPartition {ι : Type*} (ξ : ι → Set Y) : Prop :=
  (∀ i, MeasurableSet (ξ i)) ∧ Pairwise (Function.onFun Disjoint ξ) ∧ (⋃ i, ξ i) = Set.univ

/-- An exact partition is a measurable partition for every measure. -/
private theorem IsExactPartition.isMeasurablePartition {ι : Type*} {ξ : ι → Set Y}
    (hξ : IsExactPartition ξ) (ρ : Measure Y) : IsMeasurablePartition ρ ξ :=
  isMeasurablePartition_of_exact ρ hξ.1 hξ.2.1 hξ.2.2

/-- Refinements under a measurable map of an exact partition are exact. -/
private theorem IsExactPartition.refine {T : Y → Y} (hT : Measurable T) {ι : Type*} {ξ : ι → Set Y}
    (hξ : IsExactPartition ξ) (n : ℕ) : IsExactPartition (iterateJoin T ξ n) :=
  ⟨measurableSet_iterateJoin hT hξ.1 n, pairwise_disjoint_iterateJoin hξ.2.1 n,
    iUnion_iterateJoin hξ.2.2 n⟩

/-- Preimages of an exact partition under a measurable map form an exact partition. -/
private theorem IsExactPartition.preimage {f : Y → Y} (hf : Measurable f) {ι : Type*}
    {ξ : ι → Set Y}
    (hξ : IsExactPartition ξ) : IsExactPartition (fun i ↦ f ⁻¹' ξ i) :=
  ⟨fun i ↦ (hξ.1 i).preimage hf, fun _ _ hij ↦ (hξ.2.1 hij).preimage f,
    by rw [← Set.preimage_iUnion, hξ.2.2, Set.preimage_univ]⟩

/-- For a finite measurable partition of a probability space, the entropy is at most the logarithm
of the number of indices. -/
private theorem partitionEntropy_le_log_card {ρ : Measure Y} [IsProbabilityMeasure ρ] {ι : Type*}
    [Fintype ι] {η : ι → Set Y} (hη : IsMeasurablePartition ρ η) :
    partitionEntropy ρ η ≤ Real.log (Fintype.card ι) := by
  have h := sum_negMulLog_le_log_card Finset.univ (fun i ↦ (ρ (η i)).toReal)
    (fun i _ ↦ ENNReal.toReal_nonneg)
  have hs : ∑ i, (ρ (η i)).toReal = 1 := by
    simpa using sum_measure_inter hη MeasurableSet.univ
  unfold partitionEntropy
  rw [hs, Real.negMulLog_one, zero_add, one_mul, Finset.card_univ] at h
  exact h

/-- For a measurable map and a probability measure, the `m`-step refinement of an exact partition
with `r` indices has entropy at most `m log r`. -/
private theorem partitionEntropy_iterateJoin_le_mul {T : Y → Y} (hT : Measurable T) {r : ℕ}
    {ξ : Fin r → Set Y} (hξ : IsExactPartition ξ) (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (m : ℕ) : partitionEntropy ρ (iterateJoin T ξ m) ≤ m * Real.log r := by
  have h := partitionEntropy_le_log_card ((hξ.refine hT m).isMeasurablePartition ρ)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h
  exact h

/-- Splitting in time the refinement of an exact finite partition under a measurable map, for a
probability measure that need not be invariant. -/
private theorem partitionEntropy_iterateJoin_add_le_map {T : Y → Y} (hT : Measurable T) {r : ℕ}
    {ξ : Fin r → Set Y} (hξ : IsExactPartition ξ) (σ : Measure Y) [IsProbabilityMeasure σ]
    (a b : ℕ) :
    partitionEntropy σ (iterateJoin T ξ (a + b)) ≤
      partitionEntropy σ (iterateJoin T ξ a) +
        partitionEntropy (σ.map T^[a]) (iterateJoin T ξ b) := by
  have hsplit : partitionEntropy σ (iterateJoin T ξ (a + b)) =
      partitionEntropy σ (fun p : (Fin a → Fin r) × (Fin b → Fin r) ↦
        iterateJoin T ξ a p.1 ∩ T^[a] ⁻¹' iterateJoin T ξ b p.2) :=
    (partitionEntropy_congr (Fin.appendEquiv a b)
      fun p ↦ congrArg σ (iterateJoin_append T ξ p.1 p.2).symm).symm
  have hA := (hξ.refine hT a).isMeasurablePartition σ
  have hC := ((hξ.refine hT b).preimage (hT.iterate a)).isMeasurablePartition σ
  rw [hsplit]
  refine (partitionEntropy_join_le hA hC).trans_eq ?_
  congr 1
  unfold partitionEntropy
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Measure.map_apply (hT.iterate a) ((hξ.refine hT b).1 w)]

/-- Splitting a refinement into blocks of length `q`. -/
private theorem partitionEntropy_iterateJoin_block_le {T : Y → Y} (hT : Measurable T) {r : ℕ}
    {ξ : Fin r → Set Y} (hξ : IsExactPartition ξ) (σ : Measure Y) [IsProbabilityMeasure σ]
    (j q t : ℕ) :
    partitionEntropy σ (iterateJoin T ξ (j + t * q)) ≤ partitionEntropy σ (iterateJoin T ξ j) +
      ∑ i ∈ Finset.range t, partitionEntropy (σ.map T^[j + i * q]) (iterateJoin T ξ q) := by
  induction t with
  | zero => rw [zero_mul, add_zero, Finset.range_zero, Finset.sum_empty, add_zero]
  | succ t ih =>
    rw [Finset.sum_range_succ, show j + (t + 1) * q = (j + t * q) + q by ring]
    calc _ ≤ partitionEntropy σ (iterateJoin T ξ (j + t * q)) +
          partitionEntropy (σ.map T^[j + t * q]) (iterateJoin T ξ q) :=
          partitionEntropy_iterateJoin_add_le_map hT hξ σ _ _
      _ ≤ _ := by linarith

/-- Averaging the block decompositions over all phases, for `q ≤ n`. -/
private theorem partitionEntropy_iterateJoin_le_sum {T : Y → Y} (hT : Measurable T) {r : ℕ}
    {ξ : Fin r → Set Y} (hξ : IsExactPartition ξ) (σ : Measure Y) [IsProbabilityMeasure σ]
    {q n : ℕ} (hqn : q ≤ n) :
    q * partitionEntropy σ (iterateJoin T ξ n) ≤ 2 * q ^ 2 * Real.log r +
      ∑ k ∈ Finset.range n, partitionEntropy (σ.map T^[k]) (iterateJoin T ξ q) := by
  set f : ℕ → ℝ := fun k ↦ partitionEntropy (σ.map T^[k]) (iterateJoin T ξ q) with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k ↦ partitionEntropy_nonneg _ _
  have hlogr : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have hj : ∀ j ∈ Finset.range q, partitionEntropy σ (iterateJoin T ξ n) ≤
      2 * q * Real.log r + ∑ i ∈ Finset.range ((n - j) / q), f (j + i * q) := by
    intro j hj
    have hjq : j < q := Finset.mem_range.1 hj
    set t := (n - j) / q with ht
    set rem := (n - j) % q with hrem_def
    have hn : n = (j + t * q) + rem := by
      have := Nat.div_add_mod (n - j) q
      rw [← ht, ← hrem_def] at this
      have h' : q * t = t * q := mul_comm _ _
      omega
    have hrem : rem < q := Nat.mod_lt _ (by omega)
    calc partitionEntropy σ (iterateJoin T ξ n)
        = partitionEntropy σ (iterateJoin T ξ ((j + t * q) + rem)) := by rw [← hn]
      _ ≤ partitionEntropy σ (iterateJoin T ξ (j + t * q)) +
          partitionEntropy (σ.map T^[j + t * q]) (iterateJoin T ξ rem) :=
          partitionEntropy_iterateJoin_add_le_map hT hξ σ _ _
      _ ≤ (partitionEntropy σ (iterateJoin T ξ j) + ∑ i ∈ Finset.range t, f (j + i * q)) +
          rem * Real.log r := by
          gcongr
          · exact partitionEntropy_iterateJoin_block_le hT hξ σ j q t
          · exact partitionEntropy_iterateJoin_le_mul hT hξ _ rem
      _ ≤ (j * Real.log r + ∑ i ∈ Finset.range t, f (j + i * q)) + rem * Real.log r := by
          gcongr
          exact partitionEntropy_iterateJoin_le_mul hT hξ σ j
      _ ≤ 2 * q * Real.log r + ∑ i ∈ Finset.range t, f (j + i * q) := by
          have h1 : (j : ℝ) ≤ q := by exact_mod_cast hjq.le
          have h2 : (rem : ℝ) ≤ q := by exact_mod_cast hrem.le
          nlinarith
  have hsum := Finset.sum_le_sum hj
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hinj : ∑ j ∈ Finset.range q, ∑ i ∈ Finset.range ((n - j) / q), f (j + i * q) ≤
      ∑ k ∈ Finset.range n, f k := by
    rw [Finset.sum_sigma']
    rw [← Finset.sum_image (f := f) (g := fun x : (_ : ℕ) × ℕ ↦ x.1 + x.2 * q)]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ ↦ hf0 k
      intro k hk
      obtain ⟨⟨j, i⟩, hji, rfl⟩ := Finset.mem_image.1 hk
      simp only [Finset.mem_sigma, Finset.mem_range] at hji ⊢
      have hq : 0 < q := by omega
      have h1 : (i + 1) * q ≤ n - j := (Nat.le_div_iff_mul_le hq).1 hji.2
      rw [add_mul, one_mul] at h1
      omega
    · rintro ⟨j₁, i₁⟩ h₁ ⟨j₂, i₂⟩ h₂ heq
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_range] at h₁ h₂
      simp only at heq
      have hj : j₁ = j₂ := by
        have e1 : (j₁ + i₁ * q) % q = j₁ := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₁.1]
        have e2 : (j₂ + i₂ * q) % q = j₂ := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₂.1]
        rw [← e1, ← e2, heq]
      subst hj
      have hq : 0 < q := by omega
      have h' : i₁ * q = i₂ * q := by omega
      have hi : i₁ = i₂ := Nat.eq_of_mul_eq_mul_right hq h'
      subst hi
      rfl
  have hq' : (0 : ℝ) ≤ q := q.cast_nonneg
  nlinarith [hsum, hinj]

/-- The average of `m + 1` pushforwards of a probability measure is a probability measure. -/
private theorem isProbabilityMeasure_avg (T : Y → Y) (σ : Measure Y) [IsProbabilityMeasure σ]
    (m : ℕ) :
    IsProbabilityMeasure (((m + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range (m + 1), σ.map T^[k]) :=
  ⟨by
    rw [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
    simp only [measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)⟩

/-- Concavity of partition entropy for finite averages of measures (Jensen). -/
private theorem sum_negMulLog_concave_finset {ι κ : Type*} [Fintype κ] (s : Finset ι) (w : ι → ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (x : ι → κ → ℝ) (hx : ∀ i k, 0 ≤ x i k) :
    ∑ i ∈ s, w i * ∑ k, Real.negMulLog (x i k) ≤
      ∑ k, Real.negMulLog (∑ i ∈ s, w i * x i k) := by
  rw [show ∑ i ∈ s, w i * ∑ k, Real.negMulLog (x i k) =
      ∑ k, ∑ i ∈ s, w i * Real.negMulLog (x i k) by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have := Real.concaveOn_negMulLog.le_map_sum hw0 hw1 (p := fun i ↦ x i k)
    (fun i _ ↦ Set.mem_Ici.2 (hx i k))
  simpa [smul_eq_mul] using this

/-- Jensen's inequality for the entropy of averaged pushforwards. -/
private theorem sum_partitionEntropy_map_le (T : Y → Y) (σ : Measure Y) [IsProbabilityMeasure σ]
    {κ : Type*} [Fintype κ] (η : κ → Set Y) (m : ℕ)
    [IsProbabilityMeasure (((m + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range (m + 1), σ.map T^[k])] :
    ∑ k ∈ Finset.range (m + 1), partitionEntropy (σ.map T^[k]) η ≤
      (m + 1) * partitionEntropy
        (((m + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range (m + 1), σ.map T^[k]) η := by
  set w : ℕ → ℝ := fun _ ↦ ((m : ℝ) + 1)⁻¹ with hw
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hw0 : ∀ k ∈ Finset.range (m + 1), 0 ≤ w k := fun k _ ↦ by positivity
  have hw1 : ∑ k ∈ Finset.range (m + 1), w k = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
  have hJ := sum_negMulLog_concave_finset (Finset.range (m + 1)) w hw0 hw1
    (fun k i ↦ ((σ.map T^[k]) (η i)).toReal) (fun k i ↦ ENNReal.toReal_nonneg)
  have hmeas : ∀ i, ((((m + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range (m + 1), σ.map T^[k])
      (η i)).toReal = ∑ k ∈ Finset.range (m + 1), w k * ((σ.map T^[k]) (η i)).toReal := by
    intro i
    rw [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_sum (fun k _ ↦ measure_ne_top _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hw, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    push_cast
    rfl
  unfold partitionEntropy
  simp_rw [hmeas]
  calc ∑ k ∈ Finset.range (m + 1), ∑ i, Real.negMulLog ((σ.map T^[k]) (η i)).toReal
      = (m + 1) * ∑ k ∈ Finset.range (m + 1),
          w k * ∑ i, Real.negMulLog ((σ.map T^[k]) (η i)).toReal := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hw, ← mul_assoc, mul_inv_cancel₀ hm1.ne', one_mul]
    _ ≤ (m + 1) * ∑ i, Real.negMulLog
          (∑ k ∈ Finset.range (m + 1), w k * ((σ.map T^[k]) (η i)).toReal) :=
        mul_le_mul_of_nonneg_left hJ hm1.le

/-- For `N > 0`, a finite measurable partition of a probability space with all atom masses at most
`N⁻¹` has entropy at least `log N`. -/
private theorem log_le_partitionEntropy {ρ : Measure Y} [IsProbabilityMeasure ρ] {ι : Type*}
    [Fintype ι] {η : ι → Set Y} (hη : IsMeasurablePartition ρ η) {N : ℝ} (hN : 0 < N)
    (hle : ∀ i, (ρ (η i)).toReal ≤ N⁻¹) : Real.log N ≤ partitionEntropy ρ η := by
  have hs : ∑ i, (ρ (η i)).toReal = 1 := by
    simpa using sum_measure_inter hη MeasurableSet.univ
  unfold partitionEntropy
  calc Real.log N = ∑ i, (ρ (η i)).toReal * Real.log N := by
        rw [← Finset.sum_mul, hs, one_mul]
    _ ≤ ∑ i, Real.negMulLog (ρ (η i)).toReal := Finset.sum_le_sum fun i _ ↦ by
        have hp0 : 0 ≤ (ρ (η i)).toReal := ENNReal.toReal_nonneg
        rcases hp0.eq_or_lt with h | h
        · rw [← h]
          simp
        · have hNp : N ≤ ((ρ (η i)).toReal)⁻¹ := (le_inv_comm₀ hN h).2 (hle i)
          have hlog : Real.log N ≤ Real.log ((ρ (η i)).toReal)⁻¹ := Real.log_le_log hN hNp
          rw [Real.log_inv] at hlog
          have := mul_le_mul_of_nonneg_left hlog h.le
          rw [Real.negMulLog]
          linarith

/-- The uniform probability measure on `E` when `E` is nonempty, and the zero measure otherwise. -/
private noncomputable def finUniform (E : Finset Y) : Measure Y :=
  (E.card : ℝ≥0∞)⁻¹ • ∑ x ∈ E, Measure.dirac x

/-- The uniform measure on a nonempty finite set is a probability measure. -/
private theorem isProbabilityMeasure_finUniform {E : Finset Y} (hE : E.Nonempty) :
    IsProbabilityMeasure (finUniform E) := ⟨by
  unfold finUniform
  rw [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
  simp only [measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hE))
    (ENNReal.natCast_ne_top _)⟩

/-- A measurable set containing at most one point of `E` has `finUniform E` mass at most
`(E.card : ℝ≥0∞)⁻¹`. -/
private theorem finUniform_le (E : Finset Y) {A : Set Y} (hA : MeasurableSet A)
    (h : ∀ x ∈ E, ∀ y ∈ E, x ∈ A → y ∈ A → x = y) :
    finUniform E A ≤ (E.card : ℝ≥0∞)⁻¹ := by
  classical
  unfold finUniform
  rw [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
  calc (E.card : ℝ≥0∞)⁻¹ * ∑ x ∈ E, Measure.dirac x A
      = (E.card : ℝ≥0∞)⁻¹ * (E.filter (· ∈ A)).card := by
        congr 1
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Measure.dirac_apply' x hA, Set.indicator_apply]
        split_ifs <;> simp
    _ ≤ (E.card : ℝ≥0∞)⁻¹ * 1 := by
        gcongr
        have : (E.filter (· ∈ A)).card ≤ 1 := Finset.card_le_one.2 fun x hx y hy ↦ by
          rw [Finset.mem_filter] at hx hy
          exact h x hx.1 y hy.1 hx.2 hy.2
        exact_mod_cast this
    _ = _ := mul_one _

end VariationalPrinciple

section VariationalNets

open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy

/-- For a measurable map, a nonempty finite dynamical net and a finite exact partition with all
pairs in each atom at distance `< ε`, where every pair at distance `< ε` belongs to the net
entourage, the refinement over the net's time horizon has uniform-measure entropy at least the
logarithm of the net size. -/
private theorem log_card_le_partitionEntropy {Z : Type*} [MetricSpace Z] [MeasurableSpace Z]
    {T : Z → Z} (hT : Measurable T) {U : SetRel Z Z} {ε : ℝ} (hε : 0 < ε)
    (hU : ∀ x y : Z, dist x y < ε → (x, y) ∈ U) {r : ℕ} {ξ : Fin r → Set Z}
    (hξ : IsExactPartition ξ) (hξd : ∀ i, ∀ x ∈ ξ i, ∀ y ∈ ξ i, dist x y < ε) {n : ℕ}
    {E : Finset Z} (hEne : E.Nonempty) (hE : Dynamics.IsDynNetIn T Set.univ U n E)
    [IsProbabilityMeasure (finUniform E)] :
    Real.log E.card ≤ partitionEntropy (finUniform E) (iterateJoin T ξ n) := by
  have hcard : (0 : ℝ) < E.card := by exact_mod_cast Finset.card_pos.2 hEne
  refine log_le_partitionEntropy ((hξ.refine hT n).isMeasurablePartition _) hcard fun w ↦ ?_
  have hle := finUniform_le E ((hξ.refine hT n).1 w) fun x hx y hy hxw hyw ↦ by
    by_contra hxy
    have hdisj := hE.2 (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) hxy
    have hxy' : (x, y) ∈ Dynamics.dynEntourage T U n := by
      rw [Dynamics.mem_dynEntourage]
      intro k hk
      exact hU _ _ (hξd _ _ (Set.mem_iInter.1 hxw ⟨k, hk⟩) _ (Set.mem_iInter.1 hyw ⟨k, hk⟩))
    have hyy : (y, y) ∈ Dynamics.dynEntourage T U n := by
      rw [Dynamics.mem_dynEntourage]
      intro k _
      exact hU _ _ (by rw [dist_self]; exact hε)
    exact Set.disjoint_left.1 hdisj (show y ∈ (Dynamics.dynEntourage T U n).inv.ball x from hxy')
      (show y ∈ (Dynamics.dynEntourage T U n).inv.ball y from hyy)
  have hne : (E.card : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hEne))
  have := ENNReal.toReal_mono hne hle
  rwa [ENNReal.toReal_inv, ENNReal.toReal_natCast] at this

end VariationalNets

open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy in
/-- A continuous map of a compact metrizable space with positive topological entropy has an
invariant Borel probability measure of positive Kolmogorov–Sinai entropy.

The variational principle says that the topological entropy is the supremum of the Kolmogorov–Sinai
entropies of the invariant Borel probability measures. Only the consequence stated here is proved,
not that equality. -/
theorem exists_measure_of_topologicalEntropy_pos {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [TopologicalSpace.MetrizableSpace Z] [MeasurableSpace Z] [BorelSpace Z] {T : Z → Z}
    (hT : Continuous T) (h : 0 < Dynamics.topologicalEntropy T) :
    ∃ μ : Measure Z, ∃ _ : IsProbabilityMeasure μ, MeasurePreserving T μ μ ∧
      0 < ksEntropy μ T := by
  classical
  let : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  have h1 : 0 < ⨆ U ∈ uniformity Z, Dynamics.netEntropyEntourage T Set.univ U := by
    rw [← Dynamics.coverEntropy_eq_iSup_netEntropyEntourage,
      Dynamics.coverEntropy_eq_topologicalEntropy _ rfl]
    exact h
  obtain ⟨U, hU, hUpos⟩ : ∃ U ∈ uniformity Z, 0 < Dynamics.netEntropyEntourage T Set.univ U := by
    obtain ⟨U, hU⟩ := lt_iSup_iff.1 h1
    obtain ⟨hUu, hUp⟩ := lt_iSup_iff.1 hU
    exact ⟨U, hUu, hUp⟩
  obtain ⟨ε, hε, hUε⟩ := Metric.mem_uniformity_dist.1 hU
  obtain ⟨c', hc'0, hc'⟩ := EReal.lt_iff_exists_real_btwn.1 hUpos
  have hc'0' : (0 : ℝ) < c' := by exact_mod_cast hc'0
  set c : ℝ := c' / 2 with hc
  have hc0 : 0 < c := by positivity
  have hfreq := ExpGrowth.frequently_exp_le hc'
  set G : Set ℕ := {n | ∃ E : Finset Z, Dynamics.IsDynNetIn T Set.univ U n E ∧
    Real.exp (c * n) < E.card} with hG
  have hGfreq : ∃ᶠ n in atTop, n ∈ G := by
    refine (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun n hn ↦ ?_
    obtain ⟨hn, hn1⟩ := hn
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hexp : ENNReal.ofReal (Real.exp (c * n)) <
        ((Dynamics.netMaxcard T Set.univ U n : ℕ∞) : ℝ≥0∞) := by
      refine lt_of_lt_of_le ?_ hn
      have : ((c' : EReal) * (n : EReal)) = ((c' * n : ℝ) : EReal) := by norm_cast
      rw [this, EReal.exp_coe, ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)]
      exact Real.exp_lt_exp.2 (by nlinarith)
    rw [Dynamics.netMaxcard, ENat.toENNReal_iSup] at hexp
    obtain ⟨E, hE⟩ := lt_iSup_iff.1 hexp
    rw [ENat.toENNReal_iSup] at hE
    obtain ⟨hEnet, hEc⟩ := lt_iSup_iff.1 hE
    refine ⟨E, hEnet, ?_⟩
    have hEc' : ENNReal.ofReal (Real.exp (c * n)) < ENNReal.ofReal E.card := by
      simpa using hEc
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 hEc').1
  set G' : Set ℕ := {m | m + 1 ∈ G} with hG'
  have hG'freq : ∃ᶠ m in atTop, m ∈ G' := by
    rw [Filter.frequently_atTop] at hGfreq ⊢
    intro a
    obtain ⟨b, hb, hbG⟩ := hGfreq (a + 1)
    refine ⟨b - 1, by omega, ?_⟩
    change b - 1 + 1 ∈ G
    rwa [show b - 1 + 1 = b by omega]
  obtain ⟨x₀⟩ : Nonempty Z := by
    obtain ⟨n, E, -, hE⟩ := hGfreq.exists
    have : 0 < E.card := by exact_mod_cast (Real.exp_pos (c * n)).trans hE
    obtain ⟨x, -⟩ := Finset.card_pos.1 this
    exact ⟨x⟩
  have hEx : ∀ n, ∃ E : Finset Z, E.Nonempty ∧ Dynamics.IsDynNetIn T Set.univ U n E ∧
      (n ∈ G → Real.exp (c * n) < E.card) := by
    intro n
    by_cases hn : n ∈ G
    · obtain ⟨E, hE, hEc⟩ := hn
      refine ⟨E, Finset.card_pos.1 ?_, hE, fun _ ↦ hEc⟩
      exact_mod_cast (Real.exp_pos (c * n)).trans hEc
    · refine ⟨{x₀}, Finset.singleton_nonempty _, ?_, fun h ↦ absurd h hn⟩
      rw [Finset.coe_singleton]
      exact Dynamics.isDynNetIn_singleton T U n (Set.mem_univ x₀)
  choose E hEne hEnet hEcard using hEx
  have hσ : ∀ n, IsProbabilityMeasure (finUniform (E n)) := fun n ↦
    isProbabilityMeasure_finUniform (hEne n)
  set P : ℕ → ProbabilityMeasure Z := fun m ↦
    ⟨pushAvg T (finUniform (E (m + 1))) m, by
      have := hσ (m + 1)
      exact isProbabilityMeasure_avg T _ m⟩ with hP
  set F : Filter ℕ := atTop ⊓ 𝓟 G' with hF
  have : F.NeBot := Filter.frequently_iff_neBot.1 hG'freq
  obtain ⟨μP, hμP⟩ := exists_clusterPt_of_compactSpace (Filter.map P F)
  have hμP' : ClusterPt μP (Filter.map P atTop) := hμP.mono (Filter.map_mono inf_le_left)
  have hinv : (μP : Measure Z).map T = μP :=
    map_eq_of_clusterPt_pushAvg (hσ := fun m ↦ hσ (m + 1)) hT
      (fun m ↦ finUniform (E (m + 1))) P (fun m ↦ rfl) hμP'
  have hTμ : MeasurePreserving T (μP : Measure Z) (μP : Measure Z) := ⟨hT.measurable, hinv⟩
  obtain ⟨r, ξ, hξm, hξd, hξu, hξdiam, hξfr⟩ :=
    exists_partition_null_frontier_of_isCompact (μP : Measure Z) isCompact_univ hε
  simp only [Set.inter_univ] at hξdiam
  have hξ : IsExactPartition ξ := ⟨hξm, hξd, hξu⟩
  have hkey : ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) * c ≤ partitionEntropy (μP : Measure Z) (iterateJoin T ξ q) := by
    intro q hq
    have hfr : ∀ w, (μP : Measure Z) (frontier (iterateJoin T ξ q w)) = 0 :=
      measure_frontier_iterateJoin hT hTμ hξfr q
    have hcont : Tendsto (fun ν : ProbabilityMeasure Z ↦ partitionEntropy (ν : Measure Z)
        (iterateJoin T ξ q)) (𝓝 μP)
          (𝓝 (partitionEntropy (μP : Measure Z) (iterateJoin T ξ q))) :=
      tendsto_partitionEntropy (μs := id) tendsto_id hfr
    have hL0 : 0 ≤ Real.log r := Real.log_natCast_nonneg r
    have hev : ∀ δ > 0, ∀ᶠ m in F, (q : ℝ) * c - δ ≤
        partitionEntropy (P m : Measure Z) (iterateJoin T ξ q) := by
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_ge (2 * q ^ 2 * Real.log r / δ)
      have h1 : ∀ᶠ m in F, max q N ≤ m := (eventually_ge_atTop _).filter_mono inf_le_left
      have h2 : ∀ᶠ m in F, m ∈ G' := Filter.mem_inf_of_right (Filter.mem_principal_self G')
      filter_upwards [h1, h2] with m hm hmG
      have hmq : q ≤ m + 1 := by have := le_max_left q N; omega
      have hmN : (N : ℝ) ≤ m := by exact_mod_cast (le_max_right q N).trans hm
      have := hσ (m + 1)
      have := isProbabilityMeasure_avg T (finUniform (E (m + 1))) m
      have hcardlt := hEcard (m + 1) hmG
      have hcpos : (0 : ℝ) < (E (m + 1)).card := (Real.exp_pos _).trans hcardlt
      have hlog1 : c * ((m + 1 : ℕ) : ℝ) < Real.log (E (m + 1)).card :=
        (Real.lt_log_iff_exp_lt hcpos).2 hcardlt
      have hlog2 := log_card_le_partitionEntropy hT.measurable hε (fun x y hxy ↦ hUε hxy) hξ
        hξdiam (hEne (m + 1)) (hEnet (m + 1))
      have hblock := partitionEntropy_iterateJoin_le_sum hT.measurable hξ
        (finUniform (E (m + 1))) hmq
      have hjensen := sum_partitionEntropy_map_le T (finUniform (E (m + 1)))
        (iterateJoin T ξ q) m
      have hHP : partitionEntropy (P m : Measure Z) (iterateJoin T ξ q) =
          partitionEntropy (((m + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range (m + 1),
            (finUniform (E (m + 1))).map T^[k]) (iterateJoin T ξ q) := rfl
      rw [hHP]
      have hq0 : (0 : ℝ) ≤ q := q.cast_nonneg
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      push_cast at hlog1
      have e1 := mul_le_mul_of_nonneg_left (hlog1.le.trans hlog2) hq0
      have e2 : 2 * (q : ℝ) ^ 2 * Real.log r ≤ δ * ((m : ℝ) + 1) := by
        have := (div_le_iff₀ hδ).1 (hN.trans hmN)
        nlinarith
      have e3 : ((m : ℝ) + 1) * ((q : ℝ) * c - δ) ≤ ((m : ℝ) + 1) *
          partitionEntropy (((m + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range (m + 1),
            (finUniform (E (m + 1))).map T^[k]) (iterateJoin T ξ q) := by
        nlinarith
      exact le_of_mul_le_mul_left e3 hm1
    have hcl : ClusterPt (partitionEntropy (μP : Measure Z) (iterateJoin T ξ q))
        (Filter.map (fun m ↦ partitionEntropy (P m : Measure Z) (iterateJoin T ξ q)) F) := by
      have := hμP.map hcont tendsto_map
      rwa [Filter.map_map] at this
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hmem : Set.Ici ((q : ℝ) * c - δ) ∈
        Filter.map (fun m ↦ partitionEntropy (P m : Measure Z) (iterateJoin T ξ q)) F :=
      hev δ hδ
    have := hcl.mem_closure_of_mem _ hmem
    rw [closure_Ici] at this
    linarith [Set.mem_Ici.1 this]
  obtain ⟨L, hL0, hLlim⟩ := exists_tendsto_partitionEntropy hTμ (hξ.isMeasurablePartition _)
  have hLc : c ≤ L := by
    refine ge_of_tendsto hLlim (eventually_atTop.2 ⟨1, fun q hq ↦ ?_⟩)
    have h' := hkey q hq
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    rw [le_div_iff₀ hq']
    linarith
  refine ⟨(μP : Measure Z), inferInstance, hTμ, ?_⟩
  calc (0 : ℝ≥0∞) < ENNReal.ofReal L := ENNReal.ofReal_pos.2 (by linarith)
    _ = entropyRel (μP : Measure Z) T ξ := (entropyRel_eq_ofReal_of_tendsto hLlim).symm
    _ ≤ ksEntropy (μP : Measure Z) T := entropyRel_le_ksEntropy T (hξ.isMeasurablePartition _)

end MathlibExt.Dynamics.Ergodic.VariationalPrinciple
