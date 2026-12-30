/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.Ergodic.ZeroEntropyTail
public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.TrivialRoots

/-!
# Exceptions to Littlewood's conjecture: zero entropy and contracted root subgroups

Let a diagonal element map a compact set carrying a diagonal-invariant probability measure into
itself. If its entropy is zero, every root subgroup it contracts is trivial
(`isTrivialRoot_of_ksEntropy_eq_zero`). Integrating continuous functions bounded in absolute value
by one over root-parameter intervals gives functions that are `2`-Lipschitz along the root. For
almost every threshold, typical points on the same root orbit eventually have the same two-piece
itinerary; zero entropy lets the tail determine the present.
-/

@[expose] public section

namespace MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal

open MeasureTheory Filter Topology Set
open scoped ENNReal Matrix
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
open MathlibExt.Dynamics.Ergodic.ZeroEntropyTail
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine.Internal

/-- For a measurable function `g`, a map `T` preserving a probability measure and summable radii
`δ`, almost every level `c` is such that the values of `g` along almost every orbit eventually stay
at distance more than `δ n` from `c`. -/
private theorem ae_level_eventually_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {T : α → α} (hT : MeasurePreserving T μ μ) {g : α → ℝ}
    (hg : Measurable g) {δ : ℕ → ℝ} (hδ : ∑' n, ENNReal.ofReal (2 * δ n) ≠ ⊤) :
    ∀ᵐ c : ℝ, ∀ᵐ x ∂μ, ∀ᶠ n in atTop, δ n < |g (T^[n] x) - c| := by
  set A : ℕ → Set (α × ℝ) := fun n ↦ {p | |g p.1 - p.2| ≤ δ n} with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n ↦
    measurableSet_le ((hg.comp measurable_fst).sub measurable_snd).abs measurable_const
  have hprod : ∀ n, ∫⁻ c : ℝ, μ ((fun x ↦ (x, c)) ⁻¹' A n) = ENNReal.ofReal (2 * δ n) := by
    intro n
    rw [← Measure.prod_apply_symm (hAm n), Measure.prod_apply (hAm n)]
    have : ∀ x, volume (Prod.mk x ⁻¹' A n) = ENNReal.ofReal (2 * δ n) := by
      intro x
      have hset : Prod.mk x ⁻¹' A n = Metric.closedBall (g x) (δ n) := by
        ext c
        simp [hA, Metric.mem_closedBall, Real.dist_eq, abs_sub_comm]
      rw [hset, Real.volume_closedBall]
    simp [this]
  have hfin : ∀ᵐ c : ℝ, ∑' n, μ ((fun x ↦ (x, c)) ⁻¹' A n) < ⊤ := by
    have hm : ∀ n, Measurable fun c : ℝ ↦ μ ((fun x ↦ (x, c)) ⁻¹' A n) :=
      fun n ↦ measurable_measure_prodMk_right (hAm n)
    refine ae_lt_top (.tsum hm) ?_
    rw [lintegral_tsum fun n ↦ (hm n).aemeasurable]
    simpa only [hprod] using hδ
  filter_upwards [hfin] with c hc
  have hsum : ∑' n, μ (T^[n] ⁻¹' ((fun x ↦ (x, c)) ⁻¹' A n)) ≠ ⊤ := by
    have : ∀ n, μ (T^[n] ⁻¹' ((fun x ↦ (x, c)) ⁻¹' A n)) = μ ((fun x ↦ (x, c)) ⁻¹' A n) :=
      fun n ↦ (hT.iterate n).measure_preimage
        ((measurable_id.prodMk measurable_const) (hAm n)).nullMeasurableSet
    simpa only [this] using hc.ne
  filter_upwards [ae_eventually_notMem hsum] with x hx
  exact hx.mono fun n hn ↦ not_le.1 hn

/-- The root element `rootG hij r` depends continuously on `r`. -/
theorem continuous_rootG {i j : Fin 3} (hij : i ≠ j) : Continuous (rootG hij) := by
  refine Continuous.subtype_mk (continuous_matrix fun k l ↦ ?_) _
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
  split_ifs
  · exact continuous_const.add continuous_id
  · exact continuous_const.add continuous_const

/-- The oriented integral of `ψ (rootG hij v • x)` from `v = 0` to `v = L`, without normalization.
-/
private noncomputable def rootAvg {i j : Fin 3} (hij : i ≠ j) (ψ : X → ℝ) (L : ℝ) (x : X) : ℝ :=
  ∫ v in (0 : ℝ)..L, ψ (rootG hij v • x)

private theorem continuous_rootAvg {i j : Fin 3} (hij : i ≠ j) {ψ : X → ℝ} (hψ : Continuous ψ)
    (L : ℝ) : Continuous (rootAvg hij ψ L) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 L
  exact hψ.comp (((continuous_rootG hij).comp continuous_snd).smul continuous_fst)

private theorem abs_rootAvg_sub_le {i j : Fin 3} (hij : i ≠ j) {ψ : X → ℝ} (hψ : Continuous ψ)
    (hψ1 : ∀ x, |ψ x| ≤ 1) (L r : ℝ) (x : X) :
    |rootAvg hij ψ L (rootG hij r • x) - rootAvg hij ψ L x| ≤ 2 * |r| := by
  set h : ℝ → ℝ := fun v ↦ ψ (rootG hij v • x) with hh
  have hc : Continuous h := hψ.comp ((continuous_rootG hij).smul continuous_const)
  have hI : ∀ a b : ℝ, IntervalIntegrable h volume a b := fun a b ↦ hc.intervalIntegrable a b
  have h1 : rootAvg hij ψ L (rootG hij r • x) = ∫ v in (0 + r)..(L + r), h v := by
    rw [← intervalIntegral.integral_comp_add_right h r]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    simp only [hh]
    rw [← mul_smul, ← Matrix.SpecialLinearGroup.transvection_add]
  have h2 : (∫ v in (0 + r)..(L + r), h v) - ∫ v in (0 : ℝ)..L, h v =
      (∫ v in L..(L + r), h v) - ∫ v in (0 : ℝ)..(0 + r), h v := by
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hI 0 (0 + r)) (hI (0 + r) (L + r))
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hI 0 L) (hI L (L + r))
    linarith
  have hb : ∀ a : ℝ, |∫ v in a..(a + r), h v| ≤ |r| := by
    intro a
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + r) (C := 1)
      (f := h) fun v _ ↦ hψ1 _
    simpa using this
  change |rootAvg hij ψ L (rootG hij r • x) - ∫ v in (0 : ℝ)..L, h v| ≤ 2 * |r|
  rw [h1, h2]
  calc _ ≤ |∫ v in L..(L + r), h v| + |∫ v in (0 : ℝ)..(0 + r), h v| := abs_sub _ _
    _ ≤ 2 * |r| := by linarith [hb L, hb 0]

/-- For continuous `ψ`, the integrals over `[0, 1 / (l + 1)]` for all natural `l` determine its
value at the base point. -/
private theorem eq_of_rootAvg_eq {i j : Fin 3} (hij : i ≠ j) {ψ : X → ℝ} (hψ : Continuous ψ)
    {x y : X} (h : ∀ l : ℕ, rootAvg hij ψ (1 / (l + 1)) x = rootAvg hij ψ (1 / (l + 1)) y) :
    ψ x = ψ y := by
  have key : ∀ x y : X, (∀ l : ℕ, rootAvg hij ψ (1 / (l + 1)) x = rootAvg hij ψ (1 / (l + 1)) y) →
      ¬ ψ x < ψ y := by
    intro x y h hlt
    have hc : ∀ z : X, Continuous fun v ↦ ψ (rootG hij v • z) := fun z ↦
      hψ.comp ((continuous_rootG hij).smul continuous_const)
    have h0 : rootG hij 0 = 1 := Matrix.SpecialLinearGroup.transvection_coeff_zero hij
    have hev : ∀ᶠ v in 𝓝 (0 : ℝ), ψ (rootG hij v • x) < ψ (rootG hij v • y) :=
      (hc x).continuousAt.eventually_lt (hc y).continuousAt (by simpa [h0] using hlt)
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨l, hl⟩ := exists_nat_one_div_lt hη
    have hpos : (0 : ℝ) < 1 / (l + 1) := by positivity
    have hlt' : ∀ v ∈ Set.Icc (0 : ℝ) (1 / (l + 1)),
        ψ (rootG hij v • x) < ψ (rootG hij v • y) := fun v hv ↦ hball (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hv.1]
      exact hv.2.trans_lt hl)
    refine (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hpos
      (hc x).continuousOn (hc y).continuousOn (fun v hv ↦ (hlt' v (Set.Ioc_subset_Icc_self hv)).le)
      ⟨0, Set.left_mem_Icc.2 hpos.le, hlt' 0 (Set.left_mem_Icc.2 hpos.le)⟩).ne (h l)
  exact le_antisymm (not_lt.1 (key y x fun l ↦ (h l).symm)) (not_lt.1 (key x y h))

/-- If a diagonal element has zero entropy for a diagonal-invariant probability measure carried by a
compact set that it maps into itself, every root subgroup that it contracts is trivial. -/
theorem isTrivialRoot_of_ksEntropy_eq_zero (μ : Measure X) [IsProbabilityMeasure μ]
    (hinv : AInv μ) {K₀ : Set X} (hK₀ : IsCompact K₀) (hμK : μ K₀ = 1) {s t : ℝ}
    (hmaps : ∀ x ∈ K₀, aG s t • x ∈ K₀) (h : ksEntropy μ (fun x ↦ aG s t • x) = 0)
    {i j : Fin 3} (hij : i ≠ j) (hlt : ex s t i < ex s t j) : IsTrivialRoot μ hij := by
  classical
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have : Nonempty X := ⟨QuotientGroup.mk 1⟩
  set T : X → X := fun x ↦ aG s t • x with hT
  have hν : MeasurePreserving T μ μ := hinv s t
  set lam : ℝ := Real.exp (ex s t i - ex s t j) with hlam
  have hl0 : 0 < lam := Real.exp_pos _
  have hl1 : lam < 1 := (Real.exp_lt_exp.2 (sub_neg.2 hlt)).trans_eq Real.exp_zero
  have hTn : ∀ (n : ℕ) (r : ℝ) (x : X), T^[n] (rootG hij r • x) =
      rootG hij (lam ^ n * r) • T^[n] x := fun n r x ↦ by
    simp only [hT, smul_iterate_apply, aG_pow_smul_rootG, hlam]
  -- countably many bounded continuous functions separating points, and their averages
  set d : ℕ → X := TopologicalSpace.denseSeq X with hd
  set ψ : ℕ → X → ℝ := fun k x ↦ min 1 (dist x (d k)) with hψ
  have hψc : ∀ k, Continuous (ψ k) := fun k ↦
    continuous_const.min (continuous_id.dist continuous_const)
  have hψ1 : ∀ k x, |ψ k x| ≤ 1 := fun k x ↦ by
    rw [abs_of_nonneg (le_min zero_le_one dist_nonneg)]
    exact min_le_left _ _
  set g : ℕ × ℕ → X → ℝ := fun p ↦ rootAvg hij (ψ p.1) (1 / (p.2 + 1)) with hg
  have hgm : ∀ p, Measurable (g p) := fun p ↦ (continuous_rootAvg hij (hψc p.1) _).measurable
  -- good levels, between any two rationals
  have hlev : ∀ᵐ c : ℝ, ∀ p : ℕ × ℕ, ∀ R : ℕ, ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
      2 * (R * lam ^ n) < |g p (T^[n] x) - c| := by
    refine ae_all_iff.2 fun p ↦ ae_all_iff.2 fun R ↦ ae_level_eventually_lt hν (hgm p) ?_
    have hs : Summable fun n : ℕ ↦ 2 * (2 * ((R : ℝ) * lam ^ n)) :=
      (((summable_geometric_of_lt_one hl0.le hl1).mul_left _).mul_left _).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hs]
    exact ENNReal.ofReal_ne_top
  have hdense := Measure.dense_of_ae hlev
  have hc : ∀ q : ℚ × ℚ, ∃ c : ℝ, (∀ p : ℕ × ℕ, ∀ R : ℕ, ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
      2 * (R * lam ^ n) < |g p (T^[n] x) - c|) ∧
      (((q.1 : ℝ) < q.2) → (q.1 : ℝ) < c ∧ c < q.2) := by
    intro q
    by_cases hq : (q.1 : ℝ) < q.2
    · obtain ⟨c, hc1, hc2⟩ := hdense.exists_between hq
      exact ⟨c, hc1, fun _ ↦ hc2⟩
    · obtain ⟨c, hc1⟩ := hdense.nonempty
      exact ⟨c, hc1, fun h ↦ absurd h hq⟩
  choose c hcgood hcmid using hc
  -- the two-piece partitions
  set Q : (ℕ × ℕ) × (ℚ × ℚ) → Fin 2 → Set X := fun a b ↦
    if b = 0 then {x | g a.1 x ≤ c a.2} else {x | c a.2 < g a.1 x} with hQ
  have hQm : ∀ a b, MeasurableSet (Q a b) := by
    intro a b
    simp only [hQ]
    split_ifs
    · exact measurableSet_le (hgm _) measurable_const
    · exact measurableSet_lt measurable_const (hgm _)
  have hQd : ∀ a, Pairwise (Function.onFun Disjoint (Q a)) := by
    intro a b b' hbb
    refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
    fin_cases b <;> fin_cases b' <;> simp [hQ] at hbb hx hx' <;> linarith
  have hQu : ∀ a, (⋃ b, Q a b) = Set.univ := by
    intro a
    refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ?_
    rcases le_or_gt (g a.1 x) (c a.2) with h | h
    · exact ⟨0, by simpa [hQ] using h⟩
    · exact ⟨1, by simpa [hQ] using h⟩
  have hzero : ∀ a, entropyRel μ T (Q a) = 0 := by
    intro a
    refine le_antisymm (h ▸ entropyRel_le_ksEntropy T ?_) zero_le
    exact isMeasurablePartition_of_exact μ (hQm a) (hQd a) (hQu a)
  choose Z hZ0 hZ using fun a ↦
    exists_conull_tail_determines hν (by norm_num) (hQm a) (hQd a) (hQu a) (hzero a)
  have hgood : ∀ᵐ x ∂μ, ∀ a : (ℕ × ℕ) × (ℚ × ℚ), x ∈ Z a ∧ ∀ R : ℕ, ∀ᶠ n in atTop,
      2 * (R * lam ^ n) < |g a.1 (T^[n] x) - c a.2| :=
    ae_all_iff.2 fun a ↦ (ae_iff.2 (hZ0 a)).and (ae_all_iff.2 fun R ↦ hcgood a.2 a.1 R)
  have hK0 : ∀ᵐ x ∂μ, x ∈ K₀ :=
    ae_iff.2 ((prob_compl_eq_zero_iff hK₀.isClosed.measurableSet).2 hμK)
  refine ⟨{x | x ∈ K₀ ∧ ∀ a : (ℕ × ℕ) × (ℚ × ℚ), x ∈ Z a ∧ ∀ R : ℕ, ∀ᶠ n in atTop,
      2 * (R * lam ^ n) < |g a.1 (T^[n] x) - c a.2|}, ae_iff.1 (hK0.and hgood), ?_⟩
  rintro x ⟨hxK, hx⟩ r ⟨-, hy⟩
  set y := rootG hij r • x with hy'
  -- all averages agree at `x` and `y`
  have hside : ∀ a : (ℕ × ℕ) × (ℚ × ℚ), ∃ b, x ∈ Q a b ∧ y ∈ Q a b := by
    intro a
    obtain ⟨R, hR⟩ := exists_nat_ge |r|
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hx a).2 R)
    refine hZ a x (hx a).1 y (hy a).1 N fun n hn ↦ ?_
    have h1 := hN n hn
    have h2 := abs_rootAvg_sub_le hij (hψc a.1.1) (hψ1 a.1.1) (1 / (a.1.2 + 1)) (lam ^ n * r)
      (T^[n] x)
    rw [← hTn, abs_mul, abs_of_pos (pow_pos hl0 n)] at h2
    have h3 : 2 * (lam ^ n * |r|) ≤ 2 * (R * lam ^ n) := by
      have := mul_le_mul_of_nonneg_left hR (pow_pos hl0 n).le
      linarith
    have h4 : |g a.1 (T^[n] y) - g a.1 (T^[n] x)| < |g a.1 (T^[n] x) - c a.2| :=
      (h2.trans h3).trans_lt h1
    rcases le_or_gt (g a.1 (T^[n] x)) (c a.2) with h5 | h5
    · refine ⟨0, by simpa [hQ] using h5, ?_⟩
      rw [abs_of_nonpos (sub_nonpos.2 h5)] at h4
      have := (abs_lt.1 h4).2
      have h6 : g a.1 (T^[n] y) ≤ c a.2 := by linarith
      simpa [hQ] using h6
    · refine ⟨1, by simpa [hQ] using h5, ?_⟩
      rw [abs_of_pos (sub_pos.2 h5)] at h4
      have := (abs_lt.1 h4).1
      have h6 : c a.2 < g a.1 (T^[n] y) := by linarith
      simpa [hQ] using h6
  have hgeq : ∀ p, g p x = g p y := by
    intro p
    have hno : ∀ u v : X, (∀ a, ∃ b, u ∈ Q a b ∧ v ∈ Q a b) → ¬ g p u < g p v := by
      intro u v huv hlt'
      obtain ⟨q₁, hq₁, hq₁'⟩ := exists_rat_btwn hlt'
      obtain ⟨q₂, hq₂, hq₂'⟩ := exists_rat_btwn hq₁'
      obtain ⟨hc1, hc2⟩ := hcmid (q₁, q₂) hq₂
      obtain ⟨b, hb1, hb2⟩ := huv (p, (q₁, q₂))
      fin_cases b <;> simp [hQ] at hb1 hb2 hc1 hc2 <;> linarith
    exact le_antisymm (not_lt.1 (hno y x fun a ↦ (hside a).imp fun _ h ↦ h.symm))
      (not_lt.1 (hno x y hside))
  have hψeq : ∀ k, ψ k x = ψ k y := fun k ↦ eq_of_rootAvg_eq hij (hψc k) fun l ↦ hgeq (k, l)
  have hxy : x = y := by
    by_contra hne
    have hD : 0 < dist x y := dist_pos.2 hne
    obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt x
      (ε := min (1 / 2) (dist x y / 3)) (by positivity)
    have hk1 := hk.trans_le (min_le_left _ _)
    have hk2 := hk.trans_le (min_le_right _ _)
    have h1 := hψeq k
    simp only [hψ, hd] at h1
    rw [min_eq_right (by linarith : dist x (TopologicalSpace.denseSeq X k) ≤ 1)] at h1
    have h2 := dist_triangle x (TopologicalSpace.denseSeq X k) y
    rw [dist_comm (TopologicalSpace.denseSeq X k) y] at h2
    rcases min_choice 1 (dist y (TopologicalSpace.denseSeq X k)) with h3 | h3 <;>
      rw [h3] at h1 <;> linarith
  -- the action is locally free along the orbit
  obtain ⟨W, hW, hinj⟩ := exists_nhds_smul_injective hK₀
  have hroot0 : rootG hij 0 = 1 := Matrix.SpecialLinearGroup.transvection_coeff_zero hij
  have hlim : Tendsto (fun n : ℕ ↦ rootG hij (lam ^ n * r)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ lam ^ n * r) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hl0.le hl1).mul_const r
    have := ((continuous_rootG hij).tendsto 0).comp h1
    rwa [hroot0] at this
  obtain ⟨n, hn⟩ := (hlim.eventually hW).exists
  have hpow : ∀ l : ℕ, T^[l] x ∈ K₀ := fun l ↦
    Set.MapsTo.iterate (fun _ h ↦ hmaps _ h) l hxK
  have hone := hinj (T^[n] x) (hpow n) _ hn 1 (mem_of_mem_nhds hW)
    (by rw [← hTn, ← hy', ← hxy, one_smul])
  have hentry := congrFun (congrFun (congrArg
    (fun g : G ↦ (g : Matrix (Fin 3) (Fin 3) ℝ)) hone) i) j
  have h5 : (Matrix.transvection i j (lam ^ n * r) : Matrix (Fin 3) (Fin 3) ℝ) i j =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := hentry
  rw [Matrix.transvection, Matrix.add_apply, Matrix.single_apply_same, Matrix.one_apply_ne hij,
    zero_add] at h5
  exact (mul_eq_zero.1 h5).resolve_left (pow_pos hl0 n).ne'

end MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal
