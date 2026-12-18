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
import all MathlibExt.Dynamics.KolmogorovSinaiKsEntropyAddCircleRotationEqZero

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
