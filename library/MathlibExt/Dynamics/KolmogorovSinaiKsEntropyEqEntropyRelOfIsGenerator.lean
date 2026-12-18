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
import all MathlibExt.Dynamics.KolmogorovSinaiKsEntropyAddCircleRotationEqZero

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
