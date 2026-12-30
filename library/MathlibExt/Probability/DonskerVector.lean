/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import MathlibExt.Probability.Donsker
import Mathlib.Probability.CramerWold
import MathlibExt.Probability.ContinuousPathConvergence
import MathlibExt.Probability.Distributions.GaussianIndependentCombination
import MathlibExt.Probability.LindebergFeller
import MathlibExt.Probability.Martingale.FunctionalCLT

/-!
# Donsker's invariance principle for random vectors

The polygonal partial-sum process of independent, identically distributed, square-integrable
random vectors with finitely many coordinates, mean zero and identity covariance converges in
distribution, in the uniform topology on paths over `[0, 1]`, to a vector of independent Brownian
motions:
`exists_tendstoInDistribution_donskerPath`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability.DonskerWanted
open scoped NNReal

namespace MathlibExt.Probability.DonskerVector

variable {ι : Type*}

/-- The path with values in `ι → ℝ` whose coordinate `k` is the polygonal partial-sum process
`donskerProcess N` of the sequence `X k`. -/
noncomputable def donskerPath {Ω : Type*} (N : ℕ) (X : ι → ℕ → Ω → ℝ) (ω : Ω) :
    C(Set.Icc (0 : ℝ) 1, ι → ℝ) :=
  ContinuousMap.pi fun k => donskerProcess N (X k) ω

/-- If the index set `ι` is countable and all the `X k j` are measurable, then `donskerPath N X` is
a measurable map to the space of continuous paths over `[0, 1]`. -/
theorem measurable_donskerPath [Countable ι] {Ω : Type*} [MeasurableSpace Ω] {X : ι → ℕ → Ω → ℝ}
    (hX : ∀ k j, Measurable (X k j)) (N : ℕ) : Measurable fun ω => donskerPath N X ω := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => measurable_pi_iff.2 fun k => ?_
  change Measurable fun ω => donskerProcess N (X k) ω t
  by_cases hN : N = 0
  · simp [donskerProcess, hN]
  · simp only [donskerProcess_apply_eq N (X k) _ t hN]
    refine Measurable.div_const (Measurable.add (Finset.measurable_sum _ fun i _ => hX k i) ?_) _
    split_ifs
    · exact (hX k _).mul_const _
    · exact measurable_const

/-- Combining finitely many real paths into one vector-valued path is continuous. -/
private lemma continuous_piPath :
    Continuous fun f : ι → C(Set.Icc (0 : ℝ) 1, ℝ) =>
      (ContinuousMap.pi f : C(Set.Icc (0 : ℝ) 1, ι → ℝ)) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ (continuous_pi fun k => ?_)
  exact continuous_eval.comp (((continuous_apply k).comp continuous_fst).prodMk continuous_snd)

/-- Vector-valued paths whose coordinates have tight laws have tight laws. -/
private lemma isTightMeasureSet_piPath [Finite ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : ι → ℕ → Ω → C(Set.Icc (0 : ℝ) 1, ℝ)) (hW : ∀ k N, Measurable (W k N))
    (h : ∀ k, IsTightMeasureSet (Set.range fun N => P.map (W k N))) :
    IsTightMeasureSet (Set.range fun N => P.map fun ω =>
      (ContinuousMap.pi fun k => W k N ω : C(Set.Icc (0 : ℝ) 1, ι → ℝ))) := by
  cases nonempty_fintype ι
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have hδ : 0 < ε / (Fintype.card ι + 1 : ℕ) :=
    ENNReal.div_pos hε.ne' (ENNReal.natCast_ne_top _)
  have hK : ∀ k, ∃ K : Set C(Set.Icc (0 : ℝ) 1, ℝ), IsCompact K ∧
      ∀ N, P.map (W k N) Kᶜ ≤ ε / (Fintype.card ι + 1 : ℕ) := fun k => by
    obtain ⟨K, hK, hle⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (h k) _ hδ
    exact ⟨K, hK, fun N => hle _ ⟨N, rfl⟩⟩
  choose K hK hle using hK
  have hcomp : IsCompact ((fun f : ι → C(Set.Icc (0 : ℝ) 1, ℝ) =>
      (ContinuousMap.pi f : C(Set.Icc (0 : ℝ) 1, ι → ℝ))) '' Set.univ.pi K) :=
    (isCompact_univ_pi hK).image continuous_piPath
  refine ⟨_, hcomp, ?_⟩
  rintro _ ⟨N, rfl⟩
  have hm : Measurable fun ω => (ContinuousMap.pi fun k => W k N ω :
      C(Set.Icc (0 : ℝ) 1, ι → ℝ)) :=
    ContinuousMap.measurable_iff_eval.2 fun t => measurable_pi_iff.2 fun k =>
      (ContinuousMap.measurable_eval t).comp (hW k N)
  rw [Measure.map_apply hm hcomp.isClosed.measurableSet.compl]
  calc P _ ≤ P (⋃ k, W k N ⁻¹' (K k)ᶜ) := by
        refine measure_mono fun ω hω => ?_
        by_contra hcon
        simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_compl_iff, not_exists, not_not] at hcon
        exact hω ⟨fun k => W k N ω, fun k _ => hcon k, rfl⟩
    _ ≤ ∑ k, P (W k N ⁻¹' (K k)ᶜ) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _k : ι, ε / (Fintype.card ι + 1 : ℕ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 := hle k N
        rwa [Measure.map_apply (hW k N) (hK k).isClosed.measurableSet.compl] at h1
    _ ≤ ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        calc (Fintype.card ι : ENNReal) * (ε / (Fintype.card ι + 1 : ℕ))
            ≤ (Fintype.card ι + 1 : ℕ) * (ε / (Fintype.card ι + 1 : ℕ)) := by
              gcongr; exact_mod_cast Nat.le_succ _
          _ ≤ ε := ENNReal.mul_div_le

private lemma donskerWeight_mem (N j : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    donskerWeight N j t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold donskerWeight donskerClamp
  exact ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

/-- The averaged products of interpolation weights converge to the Brownian covariance. -/
private lemma tendsto_average_donskerWeight (s t : Set.Icc (0 : ℝ) 1) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
      ∑ j ∈ Finset.range N, donskerWeight N j s * donskerWeight N j t) atTop
      (𝓝 (min (s : ℝ) t)) := by
  wlog hst : (s : ℝ) ≤ t generalizing s t
  · have := this t s (le_of_not_ge hst)
    simpa only [min_comm, mul_comm] using this
  rw [min_eq_left hst]
  -- The sum differs from `N * s` by at most one.
  have hbound : ∀ N : ℕ, |∑ j ∈ Finset.range N, donskerWeight N j s * donskerWeight N j t -
      N * s| ≤ 1 := by
    intro N
    set m := ⌊(N : ℝ) * s⌋₊ with hm
    have hNs : 0 ≤ (N : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) s.2.1
    have hNst : (N : ℝ) * s ≤ N * t := mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg _)
    have hm0 : (m : ℝ) ≤ N * s := Nat.floor_le hNs
    have hm1 : (N : ℝ) * s < m + 1 := Nat.lt_floor_add_one _
    have hmN : m ≤ N := Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) s.2.2)
    set u : ℕ → ℝ := fun j => donskerWeight N j s * donskerWeight N j t with hu
    have hu0 : ∀ j, 0 ≤ u j := fun j =>
      mul_nonneg (donskerWeight_mem N j s).1 (donskerWeight_mem N j t).1
    have hu1 : ∀ j, u j ≤ 1 := fun j =>
      (mul_le_of_le_one_right (donskerWeight_mem N j s).1 (donskerWeight_mem N j t).2).trans
        (donskerWeight_mem N j s).2
    have hone : ∀ j < m, u j = 1 := fun j hj => by
      have h1 : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
      have hw : ∀ r : Set.Icc (0 : ℝ) 1, (N : ℝ) * s ≤ N * r → donskerWeight N j r = 1 :=
        fun r hr => by
          unfold donskerWeight donskerClamp
          rw [max_eq_left (by linarith), min_eq_right (by linarith)]
      simp only [hu, hw s le_rfl, hw t hNst, mul_one]
    have hzero : ∀ j, m + 1 ≤ j → u j = 0 := fun j hj => by
      have h1 : (m : ℝ) + 1 ≤ j := by exact_mod_cast hj
      have hw : donskerWeight N j s = 0 := by
        unfold donskerWeight donskerClamp
        rw [max_eq_right (by linarith), min_eq_left zero_le_one]
      simp only [hu, hw, zero_mul]
    have hlow : (m : ℝ) ≤ ∑ j ∈ Finset.range N, u j := by
      calc (m : ℝ) = ∑ j ∈ Finset.range m, u j := by
            rw [Finset.sum_congr rfl fun j hj => hone j (Finset.mem_range.1 hj)]; simp
        _ ≤ ∑ j ∈ Finset.range N, u j := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.2 hmN) fun j _ _ => hu0 j
    have hupp : ∑ j ∈ Finset.range N, u j ≤ m + 1 := by
      calc ∑ j ∈ Finset.range N, u j ≤ ∑ j ∈ Finset.range (max N (m + 1)), u j :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_subset_range.2 (le_max_left _ _)) fun j _ _ => hu0 j
        _ = ∑ j ∈ Finset.range (m + 1), u j := (Finset.sum_subset
            (Finset.range_subset_range.2 (le_max_right _ _)) fun j _ hj =>
              hzero j (not_lt.1 fun h => hj (Finset.mem_range.2 h))).symm
        _ ≤ ∑ _j ∈ Finset.range (m + 1), (1 : ℝ) := Finset.sum_le_sum fun j _ => hu1 j
        _ = m + 1 := by simp
    rw [abs_le]
    constructor <;> linarith
  have hlim : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.norm_eq_abs, show (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
    donskerWeight N j s * donskerWeight N j t - s = (N : ℝ)⁻¹ * (∑ j ∈ Finset.range N,
      donskerWeight N j s * donskerWeight N j t - N * s) by field_simp, abs_mul,
    abs_of_pos (inv_pos.2 hNR)]
  exact mul_le_of_le_one_right (inv_pos.2 hNR).le (hbound N)

/-- Row sums of independent, centred, square-integrable rows that satisfy the Lindeberg condition
and whose variances converge to `v` converge in distribution to the centred normal law of
variance `v`; here `v` may be zero. -/
private lemma tendstoInDistribution_rowSum {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (Y : ℕ → ℕ → Ω → ℝ) (hm : ∀ N j, Measurable (Y N j)) (hind : ∀ N, iIndepFun (Y N) P)
    (h2 : ∀ N j, MemLp (Y N j) 2 P) (hmean : ∀ N j, ∫ ω, Y N j ω ∂P = 0) {v : ℝ} (hv : 0 ≤ v)
    (hvar : Tendsto (fun N => ∑ j ∈ Finset.range N, ∫ ω, Y N j ω ^ 2 ∂P) atTop (𝓝 v))
    (hL : LindebergConditionTriangular Y P) {G : Ω' → ℝ}
    (hG : HasLaw G (gaussianReal 0 v.toNNReal) P') :
    TendstoInDistribution (fun N ω => ∑ j ∈ Finset.range N, Y N j ω) atTop G (fun _ => P) P' := by
  have hSm : ∀ N, Measurable fun ω => ∑ j ∈ Finset.range N, Y N j ω := fun N =>
    Finset.measurable_sum _ fun j _ => hm N j
  rcases hv.lt_or_eq with hv | rfl
  · refine ⟨fun N => (hSm N).aemeasurable, hG.aemeasurable, ?_⟩
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
    have h := lindeberg_feller_clt_triangular (μ := P) Y
      (fun N => (hind N).restrict _) (fun N j _ => hm N j)
      (fun N j _ => hmean N j) (fun N j _ => (h2 N j).integrable_sq) (Real.sqrt v)
      (Real.sqrt_pos.2 hv) (by rwa [Real.sq_sqrt hv.le]) hL f
    have hvar' : (⟨Real.sqrt v ^ 2, sq_nonneg _⟩ : ℝ≥0) = v.toNNReal :=
      NNReal.eq (by
        change Real.sqrt v ^ 2 = (v.toNNReal : ℝ)
        rw [Real.sq_sqrt hv.le, Real.coe_toNNReal _ hv.le])
    rw [hvar', ← hG.map_eq] at h
    exact h
  · -- The row sums tend to zero in mean square.
    have hvarS : ∀ N, variance (fun ω => ∑ j ∈ Finset.range N, Y N j ω) P =
        ∑ j ∈ Finset.range N, ∫ ω, Y N j ω ^ 2 ∂P := fun N => by
      have h1 := IndepFun.variance_sum (s := Finset.range N) (fun j _ => h2 N j)
        fun i _ j _ hij => (hind N).indepFun hij
      have h3 : (∑ j ∈ Finset.range N, Y N j) = fun ω => ∑ j ∈ Finset.range N, Y N j ω := by
        funext ω; simp
      rw [← h3, h1]
      exact Finset.sum_congr rfl fun j _ =>
        variance_of_integral_eq_zero (hm N j).aemeasurable (hmean N j)
    have hmeanS : ∀ N, ∫ ω, ∑ j ∈ Finset.range N, Y N j ω ∂P = 0 := fun N => by
      rw [integral_finsetSum _ fun j _ => (h2 N j).integrable one_le_two]
      exact Finset.sum_eq_zero fun j _ => hmean N j
    have hS2 : ∀ N, MemLp (fun ω => ∑ j ∈ Finset.range N, Y N j ω) 2 P := fun N =>
      memLp_finsetSum _ fun j _ => h2 N j
    have hmeas : TendstoInMeasure P (fun N ω => ∑ j ∈ Finset.range N, Y N j ω) atTop
        fun _ => (0 : ℝ) := by
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have hlim : Tendsto (fun N => ENNReal.ofReal
          ((∑ j ∈ Finset.range N, ∫ ω, Y N j ω ^ 2 ∂P) / ε ^ 2)) atTop (𝓝 0) := by
        have := (ENNReal.continuous_ofReal.tendsto _).comp (hvar.div_const (ε ^ 2))
        simpa [Function.comp_def] using this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ => zero_le) fun N => ?_
      have h1 := meas_ge_le_variance_div_sq (hS2 N) hε
      rw [hvarS, hmeanS] at h1
      simpa [Real.norm_eq_abs] using h1
    have h1 := hmeas.tendstoInDistribution fun N => (hSm N).aemeasurable
    refine ⟨fun N => (hSm N).aemeasurable, hG.aemeasurable, ?_⟩
    have h3 : P'.map G = P.map fun _ => (0 : ℝ) := by
      rw [hG.map_eq]; simp [gaussianReal_zero_var]
    simp only [h3]
    exact h1.tendsto

/-- The Brownian quadratic form of the coefficients `c` at the times in `I`. -/
private noncomputable def brownianForm (I : Finset (Set.Icc (0 : ℝ) 1)) (c : I → ℝ) : ℝ :=
  ∑ s : I, ∑ u : I, c s * c u * (min (s : Set.Icc (0 : ℝ) 1) u).1

private lemma tendsto_average_sq_weights (I : Finset (Set.Icc (0 : ℝ) 1)) (c : I → ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
      ∑ j ∈ Finset.range N, (∑ s : I, c s * donskerWeight N j s) ^ 2) atTop
      (𝓝 (brownianForm I c)) := by
  have hexp : ∀ N : ℕ, (N : ℝ)⁻¹ *
      ∑ j ∈ Finset.range N, (∑ s : I, c s * donskerWeight N j s) ^ 2 =
      ∑ s : I, ∑ u : I, c s * c u * ((N : ℝ)⁻¹ *
        ∑ j ∈ Finset.range N, donskerWeight N j s * donskerWeight N j u) := by
    intro N
    have h1 : ∀ j, (∑ s : I, c s * donskerWeight N j s) ^ 2 =
        ∑ s : I, ∑ u : I, c s * c u * (donskerWeight N j s * donskerWeight N j u) := fun j => by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => by ring
    simp only [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_sum]
    ring
  simp only [hexp]
  refine tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun u _ => Tendsto.const_mul _ ?_
  have hmin : ((min (s : Set.Icc (0 : ℝ) 1) u : Set.Icc (0 : ℝ) 1) : ℝ) =
      min ((s : Set.Icc (0 : ℝ) 1) : ℝ) ((u : Set.Icc (0 : ℝ) 1) : ℝ) :=
    (Subtype.mono_coe _).map_min
  rw [hmin]
  exact tendsto_average_donskerWeight _ _

private lemma brownianForm_nonneg (I : Finset (Set.Icc (0 : ℝ) 1)) (c : I → ℝ) :
    0 ≤ brownianForm I c :=
  ge_of_tendsto' (tendsto_average_sq_weights I c) fun N =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Linear combinations, with bounded coefficients, of the coordinates of identically distributed
square-integrable vectors satisfy the Lindeberg condition after division by `√N`. -/
private lemma lindebergCondition_rows [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → ℕ → Ω → ℝ} (hMeas : ∀ k j, Measurable (X k j))
    (hIdent : ∀ j, IdentDistrib (fun ω k => X k j ω) (fun ω k => X k 0 ω) P P)
    (hL2 : ∀ k, MemLp (X k 0) 2 P) {β : ℕ → ℕ → ι → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hβ : ∀ N j k, |β N j k| ≤ A) :
    LindebergConditionTriangular
      (fun N j ω => (Real.sqrt N)⁻¹ * ∑ k, β N j k * X k j ω) P := by
  intro ε hε
  let T : (ι → ℝ) → ℝ := fun x => A * ∑ k, |x k|
  have hT0 : ∀ x, 0 ≤ T x := fun x => mul_nonneg hA (Finset.sum_nonneg fun k _ => abs_nonneg _)
  have hTm : Measurable T :=
    (Finset.measurable_sum _ fun k _ =>
      continuous_abs.measurable.comp (measurable_pi_apply k)).const_mul _
  let g : ℕ → (ι → ℝ) → ℝ := fun N x =>
    T x ^ 2 * Set.indicator {x | ε * Real.sqrt N < T x} 1 x
  have hgm : ∀ N, Measurable (g N) := fun N => (hTm.pow_const 2).mul
    (measurable_one.indicator (measurableSet_lt measurable_const hTm))
  have hg0 : ∀ N x, 0 ≤ g N x := fun N x =>
    mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hgT : ∀ N x, g N x ≤ T x ^ 2 := fun N x =>
    mul_le_of_le_one_right (sq_nonneg _) (Set.indicator_le_self' (fun _ _ => zero_le_one) _)
  have hX0 : Measurable fun ω k => X k 0 ω := measurable_pi_iff.2 fun k => hMeas k 0
  have hTint : Integrable (fun ω => T (fun k => X k 0 ω) ^ 2) P := by
    have h1 : MemLp (fun ω => T fun k => X k 0 ω) 2 P :=
      (memLp_finsetSum _ fun k _ => (hL2 k).abs).const_mul A
    exact h1.integrable_sq
  have hgint : ∀ N, Integrable (fun ω => g N fun k => X k 0 ω) P := fun N =>
    hTint.mono' ((hgm N).comp hX0).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _ _)]; exact hgT _ _)
  have hlim : Tendsto (fun N => ∫ ω, g N (fun k => X k 0 ω) ∂P) atTop (𝓝 0) := by
    have h1 := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun N ω => g N fun k => X k 0 ω) (f := fun _ => (0 : ℝ))
      (fun ω => T (fun k => X k 0 ω) ^ 2) (fun N => ((hgm N).comp hX0).aestronglyMeasurable) hTint
      (fun N => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _ _)]; exact hgT _ _)
      (ae_of_all _ fun ω => by
        refine tendsto_const_nhds.congr' ?_
        have hsqrt : Tendsto (fun N : ℕ => ε * Real.sqrt N) atTop atTop :=
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε
        filter_upwards [hsqrt.eventually_ge_atTop (T fun k => X k 0 ω)] with N hN
        simp [g, Set.indicator_of_notMem, not_lt.2 hN])
    simpa using h1
  refine squeeze_zero (fun N => Finset.sum_nonneg fun j _ => integral_nonneg fun ω =>
    mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) (fun N => ?_) hlim
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using integral_nonneg fun ω => hg0 0 fun k => X k 0 ω
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.2 hNR
  have hterm : ∀ j, ∫ ω, ((Real.sqrt N)⁻¹ * ∑ k, β N j k * X k j ω) ^ 2 *
      Set.indicator {ω' | ε < |(Real.sqrt N)⁻¹ * ∑ k, β N j k * X k j ω'|} 1 ω ∂P ≤
      (N : ℝ)⁻¹ * ∫ ω, g N (fun k => X k 0 ω) ∂P := by
    intro j
    have hid := (hIdent j).comp (hgm N)
    have hgj : Integrable (fun ω => g N fun k => X k j ω) P := hid.integrable_iff.2 (hgint N)
    have heq : ∫ ω, g N (fun k => X k j ω) ∂P = ∫ ω, g N (fun k => X k 0 ω) ∂P := hid.integral_eq
    rw [← heq, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) (hgj.const_mul _) (ae_of_all _ fun ω => ?_)
    have hZ : |∑ k, β N j k * X k j ω| ≤ T fun k => X k j ω := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      change _ ≤ A * ∑ k, |X k j ω|
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hβ N j k) (abs_nonneg _)
    dsimp only
    by_cases h : ε < |(Real.sqrt N)⁻¹ * ∑ k, β N j k * X k j ω|
    · have h1 : ε * Real.sqrt N < T fun k => X k j ω := by
        rw [abs_mul, abs_of_pos (inv_pos.2 hsq), inv_mul_eq_div, lt_div_iff₀ hsq] at h
        exact h.trans_le hZ
      rw [Set.indicator_of_mem (show ω ∈ {ω' | ε < |(Real.sqrt N)⁻¹ *
        ∑ k, β N j k * X k j ω'|} from h)]
      simp only [g]
      rw [Set.indicator_of_mem (show (fun k => X k j ω) ∈ {x | ε * Real.sqrt N < T x} from h1)]
      simp only [Pi.one_apply, mul_one]
      rw [mul_pow, inv_pow, Real.sq_sqrt hNR.le]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hNR).le
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hZ 2
    · rw [Set.indicator_of_notMem (show ω ∉ {ω' | ε < |(Real.sqrt N)⁻¹ *
        ∑ k, β N j k * X k j ω'|} from h), mul_zero]
      exact mul_nonneg (inv_pos.2 hNR).le (hg0 _ _)
  refine (Finset.sum_le_sum fun j _ => hterm j).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hNR.ne',
    one_mul]

private lemma donskerProcess_apply_sum {Ω : Type*} (N : ℕ) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (t : Set.Icc (0 : ℝ) 1) :
    donskerProcess N Y ω t =
      (Real.sqrt N)⁻¹ * ∑ j ∈ Finset.range N, Y j ω * donskerWeight N j t := by
  by_cases hN : N = 0
  · simp [donskerProcess, hN]
  · simp only [donskerProcess, hN, ↓reduceIte, ContinuousMap.smul_apply, ContinuousMap.sum_apply]
    rfl

/-- Linear combinations of the coordinates of the interpolated walk at finitely many times converge
in distribution to the same combinations of the Brownian coordinates. -/
private lemma tendstoInDistribution_linComb [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (X : ι → ℕ → Ω → ℝ) (hMeas : ∀ k j, Measurable (X k j))
    (hIndep : iIndepFun (fun j ω k => X k j ω) P)
    (hIdent : ∀ j, IdentDistrib (fun ω k => X k j ω) (fun ω k => X k 0 ω) P P)
    (hL2 : ∀ k, MemLp (X k 0) 2 P) (hMean : ∀ k, ∫ ω, X k 0 ω ∂P = 0)
    (hCov : ∀ k l, ∫ ω, X k 0 ω * X l 0 ω ∂P = if k = l then 1 else 0)
    (I : Finset (Set.Icc (0 : ℝ) 1)) (a : I → ι → ℝ) {G : ι → Ω' → ℝ}
    (hG : ∀ k, HasLaw (G k) (gaussianReal 0 (brownianForm I fun s => a s k).toNNReal) P')
    (hGind : iIndepFun G P') :
    TendstoInDistribution (fun N ω => ∑ s : I, ∑ k, a s k * donskerPath N X ω s k) atTop
      (fun ω => ∑ k, G k ω) (fun _ => P) P' := by
  set β : ℕ → ℕ → ι → ℝ := fun N j k => ∑ s : I, a s k * donskerWeight N j s with hβ
  set Y : ℕ → ℕ → Ω → ℝ := fun N j ω => (Real.sqrt N)⁻¹ * ∑ k, β N j k * X k j ω with hY
  have hident : ∀ k j, IdentDistrib (X k j) (X k 0) P P := fun k j =>
    (hIdent j).comp (measurable_pi_apply k)
  have hXL2 : ∀ k j, MemLp (X k j) 2 P := fun k j => (hident k j).memLp_iff.2 (hL2 k)
  have hYm : ∀ N j, Measurable (Y N j) := fun N j =>
    (Finset.measurable_sum _ fun k _ => (hMeas k j).const_mul _).const_mul _
  have hYind : ∀ N, iIndepFun (Y N) P := fun N =>
    hIndep.comp (fun j (x : ι → ℝ) => (Real.sqrt N)⁻¹ * ∑ k, β N j k * x k) fun j =>
      (Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).const_mul _).const_mul _
  have hYL2 : ∀ N j, MemLp (Y N j) 2 P := fun N j =>
    (memLp_finsetSum _ fun k _ => (hXL2 k j).const_mul (β N j k)).const_mul _
  have hYmean : ∀ N j, ∫ ω, Y N j ω ∂P = 0 := fun N j => by
    simp only [hY]
    rw [integral_const_mul, integral_finsetSum _ fun k _ =>
      ((hXL2 k j).integrable one_le_two).const_mul _]
    simp only [integral_const_mul, (hident _ j).integral_eq, hMean, mul_zero, Finset.sum_const_zero]
  have hYvar : ∀ N j, ∫ ω, Y N j ω ^ 2 ∂P = (N : ℝ)⁻¹ * ∑ k, β N j k ^ 2 := fun N j => by
    have hcov : ∀ k l, ∫ ω, X k j ω * X l j ω ∂P = if k = l then 1 else 0 := fun k l => by
      rw [← hCov k l]
      exact ((hIdent j).comp ((measurable_pi_apply k).mul (measurable_pi_apply l))).integral_eq
    have hint : ∀ k l, Integrable (fun ω => β N j k * X k j ω * (β N j l * X l j ω)) P :=
      fun k l => ((hXL2 k j).const_mul _).integrable_mul ((hXL2 l j).const_mul _)
    have hsq : ∀ ω, Y N j ω ^ 2 =
        (N : ℝ)⁻¹ * ∑ k, ∑ l, β N j k * X k j ω * (β N j l * X l j ω) := fun ω => by
      simp only [hY]
      rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq (∑ k, _), Finset.sum_mul_sum]
    simp only [hsq]
    rw [integral_const_mul, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      hint k l]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => hint k l, Finset.sum_eq_single k]
    · have h1 : ∀ ω, β N j k * X k j ω * (β N j k * X k j ω) =
          β N j k ^ 2 * (X k j ω * X k j ω) := fun ω => by ring
      simp only [h1]
      rw [integral_const_mul, hcov, ite_eq_left rfl, mul_one]
    · intro l _ hl
      have h1 : ∀ ω, β N j k * X k j ω * (β N j l * X l j ω) =
          β N j k * β N j l * (X k j ω * X l j ω) := fun ω => by ring
      simp only [h1]
      rw [integral_const_mul, hcov, ite_eq_right (Ne.symm hl), mul_zero]
    · simp
  have hv0 : 0 ≤ ∑ k, brownianForm I fun s => a s k :=
    Finset.sum_nonneg fun k _ => brownianForm_nonneg I _
  have hvar : Tendsto (fun N => ∑ j ∈ Finset.range N, ∫ ω, Y N j ω ^ 2 ∂P) atTop
      (𝓝 (∑ k, brownianForm I fun s => a s k)) := by
    have h1 : ∀ N : ℕ, ∑ j ∈ Finset.range N, ∫ ω, Y N j ω ^ 2 ∂P =
        ∑ k, (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, (∑ s : I, a s k * donskerWeight N j s) ^ 2 :=
      fun N => by
        simp only [hYvar]
        rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    simp only [h1]
    exact tendsto_finsetSum _ fun k _ => tendsto_average_sq_weights I fun s => a s k
  have hLind : LindebergConditionTriangular Y P := by
    refine lindebergCondition_rows hMeas hIdent hL2 (A := ∑ s : I, ∑ k, |a s k|)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) fun N j k => ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    have hw := donskerWeight_mem N j s
    rw [abs_mul, abs_of_nonneg hw.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hw.2).trans
      (Finset.single_le_sum (f := fun k => |a s k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
  have hlaw : HasLaw (fun ω => ∑ k, G k ω)
      (gaussianReal 0 (∑ k, brownianForm I fun s => a s k).toNNReal) P' := by
    rw [Real.toNNReal_sum_of_nonneg fun k _ => brownianForm_nonneg I _]
    simpa using hGind.hasLaw_sum_mul_gaussianReal hG fun _ => 1
  have h := tendstoInDistribution_rowSum Y hYm hYind hYL2 hYmean hv0 hvar hLind hlaw
  have heq : (fun (N : ℕ) ω => ∑ s : I, ∑ k, a s k * donskerPath N X ω s k) =
      fun N ω => ∑ j ∈ Finset.range N, Y N j ω := by
    funext N ω
    have h1 : ∀ (s : I) k, a s k * donskerPath N X ω s k =
        ∑ j ∈ Finset.range N, (Real.sqrt N)⁻¹ * (a s k * donskerWeight N j s * X k j ω) :=
      fun s k => by
        change a s k * donskerProcess N (X k) ω s = _
        rw [donskerProcess_apply_sum, ← Finset.mul_sum, mul_left_comm, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
    simp only [h1]
    rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    simp only [hY, hβ, Finset.sum_mul, Finset.mul_sum]
  rw [heq]
  exact h

/-- **Donsker's invariance principle for random vectors.** Let `ι` be finite and let the random
vectors `(X k j)_k`, `j = 0, 1, …`, be independent and identically distributed, with
square-integrable coordinates of mean zero and identity covariance matrix. Let `(B k)_k` be
independent real Brownian motions. Then the paths `donskerPath N X` converge in distribution in
`C([0,1], ι → ℝ)` to a random path that almost surely equals `t ↦ (B k t)_k` on `[0,1]`.

Source: S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley
(1986). The proof is formalized here via the real-valued case, due to M. D. Donsker (1951):
`MathlibExt.Probability.DonskerWanted.donsker_invariance_principle`. -/
theorem exists_tendstoInDistribution_donskerPath [Finite ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (X : ι → ℕ → Ω → ℝ) (hMeas : ∀ k j, Measurable (X k j))
    (hIndep : iIndepFun (fun j ω k => X k j ω) P)
    (hIdent : ∀ j, IdentDistrib (fun ω k => X k j ω) (fun ω k => X k 0 ω) P P)
    (hL2 : ∀ k, MemLp (X k 0) 2 P) (hMean : ∀ k, ∫ ω, X k 0 ω ∂P = 0)
    (hCov : ∀ k l, ∫ ω, X k 0 ω * X l 0 ω ∂P = if k = l then 1 else 0)
    (B : ι → ℝ≥0 → Ω' → ℝ) (hB : ∀ k, IsBrownianReal (B k) P')
    (hBind : iIndepFun (fun k ω t => B k t ω) P') :
    ∃ Z : Ω' → C(Set.Icc (0 : ℝ) 1, ι → ℝ),
      (∀ᵐ ω ∂P', ∀ (t : Set.Icc (0 : ℝ) 1) k, Z ω t k = B k (iccToNNReal t) ω) ∧
      TendstoInDistribution (fun N ω => donskerPath N X ω) atTop Z (fun _ => P) P' := by
  cases nonempty_fintype ι
  -- The limit path, one coordinate at a time.
  choose Zc hZm hZae hZlaw using fun k => exists_measurable_brownianPath_gaussian (B k) (hB k)
  let Z : Ω' → C(Set.Icc (0 : ℝ) 1, ι → ℝ) := fun ω => ContinuousMap.pi fun k => Zc k ω
  have hZmeas : Measurable Z := ContinuousMap.measurable_iff_eval.2 fun t =>
    measurable_pi_iff.2 fun k => (ContinuousMap.measurable_eval t).comp (hZm k)
  have hZae' : ∀ᵐ ω ∂P', ∀ (t : Set.Icc (0 : ℝ) 1) k, Z ω t k = B k (iccToNNReal t) ω := by
    filter_upwards [ae_all_iff.2 hZae] with ω hω t k
    exact hω k t
  have hWm := fun N => measurable_donskerPath hMeas N
  refine ⟨Z, hZae', fun N => (hWm N).aemeasurable, hZmeas.aemeasurable, ?_⟩
  -- Finite-dimensional convergence.
  have hfdd : ∀ I : Finset (Set.Icc (0 : ℝ) 1),
      TendstoInDistribution (fun N ω => I.restrict fun t => donskerPath N X ω t) atTop
        (fun ω => I.restrict fun t => Z ω t) (fun _ => P) P' := by
    intro I
    have hvec : TendstoInDistribution (fun N ω => (WithLp.toLp 2 fun p : I × ι =>
        donskerPath N X ω p.1 p.2 : EuclideanSpace ℝ (I × ι))) atTop
        (fun ω => WithLp.toLp 2 fun p : I × ι => Z ω p.1 p.2) (fun _ => P) P' := by
      have hto : Measurable (WithLp.toLp 2 : (I × ι → ℝ) → EuclideanSpace ℝ (I × ι)) :=
        (PiLp.continuous_toLp 2 _).measurable
      refine _root_.TendstoInDistribution.of_inner
        (hto.comp (measurable_pi_iff.2 fun p => (measurable_pi_apply p.2).comp
          ((ContinuousMap.measurable_eval _).comp hZmeas))).aemeasurable
        (fun N => (hto.comp (measurable_pi_iff.2 fun p => (measurable_pi_apply p.2).comp
          ((ContinuousMap.measurable_eval _).comp (hWm N)))).aemeasurable) fun c => ?_
      have hG : ∀ k, HasLaw (fun ω => ∑ s : I, c (s, k) * Zc k ω s)
          (gaussianReal 0 (brownianForm I fun s => c (s, k)).toNNReal) P' := fun k =>
        ⟨(Finset.measurable_sum _ fun s _ => ((ContinuousMap.measurable_eval _).comp
          (hZm k)).const_mul _).aemeasurable, hZlaw k I fun s => c (s, k)⟩
      have hGind : iIndepFun (fun k ω => ∑ s : I, c (s, k) * Zc k ω s) P' := by
        have h1 := hBind.comp (fun k (f : ℝ≥0 → ℝ) => ∑ s : I, c (s, k) * f (iccToNNReal s))
          fun k => Finset.measurable_sum _ fun s _ => (measurable_pi_apply _).const_mul _
        refine h1.congr fun k => ?_
        filter_upwards [hZae k] with ω hω
        simp only [Function.comp_apply, hω]
      have h := tendstoInDistribution_linComb X hMeas hIndep hIdent hL2 hMean hCov I
        (fun s k => c (s, k)) hG hGind
      refine h.congr (fun N => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
      · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
      · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
        exact Finset.sum_comm
    exact hvec.continuous_comp (g := fun (x : EuclideanSpace ℝ (I × ι)) (s : I) (k : ι) =>
      x (s, k)) (by fun_prop)
  -- Tightness, one coordinate at a time.
  have htight : IsTightMeasureSet (Set.range fun N => P.map fun ω => donskerPath N X ω) := by
    refine isTightMeasureSet_piPath (fun k N ω => donskerProcess N (X k) ω) (fun k N => ?_)
      fun k => ?_
    · have h1 := measurable_donskerPath (X := fun (_ : Unit) => X k) (fun _ => hMeas k) N
      refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
      exact (measurable_pi_apply ()).comp ((ContinuousMap.measurable_eval t).comp h1)
    · have hvar : variance (X k 0) P = 1 := by
        rw [variance_of_integral_eq_zero (hMeas k 0).aemeasurable (hMean k)]
        have := hCov k k
        simpa only [ite_true, ← sq] using this
      exact Martingale.isTightMeasureSet_donskerProcess_laws (X k) (hMeas k)
        (hIndep.comp (fun _ (x : ι → ℝ) => x k) fun _ => measurable_pi_apply k)
        (fun j => (hIdent j).comp (measurable_pi_apply k)) ((hL2 k).integrable one_le_two)
        (hL2 k) (hMean k) hvar (B k) (hB k)
  let μs : ℕ → ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, ι → ℝ) := fun N =>
    ⟨P.map fun ω => donskerPath N X ω, inferInstance⟩
  let μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, ι → ℝ) :=
    ⟨P'.map Z, inferInstance⟩
  change Tendsto μs atTop (𝓝 μ)
  refine ContinuousPathConvergence.tendsto_continuousPath_of_tight_of_finset_eval_metric 1 μs μ
    ?_ fun I => ?_
  · convert htight using 1
    ext ν
    constructor
    · rintro ⟨_, ⟨N, rfl⟩, rfl⟩
      exact ⟨N, rfl⟩
    · rintro ⟨N, rfl⟩
      exact ⟨μs N, ⟨N, rfl⟩, rfl⟩
  · have he : Measurable fun f : C(Set.Icc (0 : ℝ) 1, ι → ℝ) => I.restrict fun t => f t :=
      measurable_pi_iff.2 fun t => ContinuousMap.measurable_eval _
    have h1 : ∀ N, (μs N).map (fun f => I.restrict fun t => f t) =
        (⟨P.map fun ω => I.restrict fun t => donskerPath N X ω t, inferInstance⟩ :
          ProbabilityMeasure (I → ι → ℝ)) := fun N => by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      exact Measure.map_map he (hWm N)
    have h2 : μ.map (fun f => I.restrict fun t => f t) =
        (⟨P'.map fun ω => I.restrict fun t => Z ω t, inferInstance⟩ :
          ProbabilityMeasure (I → ι → ℝ)) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      exact Measure.map_map he hZmeas
    simp only [h1, h2]
    exact (hfdd I).tendsto

end MathlibExt.Probability.DonskerVector
