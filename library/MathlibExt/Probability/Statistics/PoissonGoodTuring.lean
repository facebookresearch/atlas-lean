/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.PoissonKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
# Good–Turing risk with independent Poisson occupancy counts

The exposure is the known mean sample size, not the realized sample size. Each label contributes
a centered error supported on two disjoint count events. Independence removes the off-diagonal
terms in every finite truncation. The Poisson total provides an integrable square dominating
the passage to a countably infinite alphabet.
-/

noncomputable section
open MeasureTheory Filter Finset Topology
open scoped NNReal ENNReal
namespace ProbabilityTheory
namespace GoodTuring

private abbrev hit (r k : ℕ) : ℝ := if k = r then 1 else 0

private lemma hit_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℕ}
    {m : ℝ≥0} (h : HasLaw Y (poissonMeasure m) P) (r : ℕ) :
    (∫ ω, hit r (Y ω) ∂P) = (poissonMeasure m).real {r} := by
  calc _ = ∫ k, hit r k ∂(poissonMeasure m) := h.integral_comp (f := hit r) .of_discrete
       _ = _ := by simpa only [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, hit]
                    using (integral_indicator_one (μ := poissonMeasure m)
                      (measurableSet_singleton r))

private lemma hit_summable {c : ℕ → ℕ} (k : ℕ) (hf : Function.HasFiniteSupport c) :
    Summable (fun i ↦ hit (k + 1) (c i)) := by
  apply summable_of_hasFiniteSupport; apply hf.subset
  intro i hi; change c i ≠ 0; intro hz; apply hi; simp [hit, hz]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {C : ℕ → Ω → ℕ} {m : ℕ → ℝ≥0} {t : ℝ≥0}

omit [IsProbabilityMeasure P] in
private lemma finite_counts (hm : HasSum (fun i ↦ (m i : ℝ)) (t : ℝ))
    (hC : ∀ i, HasLaw (C i) (poissonMeasure (m i)) P) :
    ∀ᵐ ω ∂P, Function.HasFiniteSupport (fun i ↦ C i ω) := by
  let E i := {ω | C i ω ≠ 0}
  have H (i) : P (E i) ≤ ENNReal.ofReal (m i) := by
    rw [(hC i).measure_eq (p := (· ≠ 0)) (.of_discrete)]
    change (poissonMeasure (m i)) ({0} : Set ℕ)ᶜ ≤ _
    rw [← ofReal_measureReal (measure_ne_top _ _), measureReal_compl (measurableSet_singleton _),
      probReal_univ, poissonMeasure_real_singleton]
    apply ENNReal.ofReal_le_ofReal
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    linarith [Real.add_one_le_exp (-(m i : ℝ))]
  exact ae_finite_setOfPred_mem ((tsum_le_tsum H).trans_lt (by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ (m i).coe_nonneg) hm.summable]; finiteness)).ne

private lemma total_law (hm : HasSum (fun i ↦ (m i : ℝ)) (t : ℝ))
    (hC : ∀ i, HasLaw (C i) (poissonMeasure (m i)) P) (hi : iIndepFun C P) :
    HasLaw (fun ω ↦ ∑' i, C i ω) (poissonMeasure t) P := by
  let T (n : ℕ) := ∑ i ∈ range n, C i
  let s (n : ℕ) := ∑ i ∈ range n, m i
  have H n : HasLaw (T n) (poissonMeasure (s n)) P := hi.hasLaw_sum_poissonMeasure hC _
  have ht : Tendsto (fun n ↦ (s n : ℝ)) atTop (𝓝 (t : ℝ)) := by
    simpa [s] using hm.tendsto_sum_nat
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ T n ω) atTop (𝓝 (∑' i, C i ω)) := by
    filter_upwards [finite_counts hm hC] with ω hω
    simpa [T, sum_apply] using (summable_of_hasFiniteSupport hω).hasSum.tendsto_sum_nat
  have ha := aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (H n).aemeasurable) hlim
  refine ⟨ha, Measure.ext_of_singleton fun k ↦ ?_⟩
  have e (n) := hit_mean (H n) k
  have hp : Tendsto (fun n ↦ ∫ ω, hit k (T n ω) ∂P) atTop
      (𝓝 ((poissonMeasure t).real {k})) := by
    simp only [e, poissonMeasure_real_singleton]
    exact (((Real.continuous_exp.tendsto _).comp ht.neg).mul (ht.pow k)).div_const _
  have hl := tendsto_integral_of_dominated_convergence (μ := P) (fun _ ↦ (1 : ℝ))
    (F := fun n ω ↦ hit k (T n ω))
    (fun n ↦
      ((measurable_of_countable (hit k)).comp_aemeasurable (H n).aemeasurable).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ by by_cases h : T n ω = k <;> simp [hit, h])
    (hlim.mono fun ω hh ↦
      (continuous_of_discreteTopology (f := hit k)).continuousAt.tendsto.comp hh)
  have he := tendsto_nhds_unique hl hp
  have he' : (P.map (fun ω ↦ ∑' i, C i ω)).real {k} = (poissonMeasure t).real {k} := by
    rw [← integral_indicator_one (measurableSet_singleton k), integral_map ha (by fun_prop)]
    simpa [hit, Set.indicator_apply] using he
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp he'

private abbrev residual (r : ℕ) (rate : ℝ) (k : ℕ) :=
  ((r : ℝ) + 1) * hit (r + 1) k - rate * hit r k
private abbrev proxy (r k : ℕ) :=
  ((r : ℝ) + 1) * (((r : ℝ) + 1) * hit (r + 1) k + ((r : ℝ) + 2) * hit (r + 2) k)

omit [IsProbabilityMeasure P] in
private lemma hit_memLp {Y : Ω → ℕ} {q : ℝ≥0} (hY : HasLaw Y (poissonMeasure q) P) (j : ℕ) :
    MemLp (hit j ∘ Y) 2 P := by
  apply hY.memLp_comp
  have eq : hit j = ({j} : Set ℕ).indicator (fun _ => (1 : ℝ)) := by
    funext k; simp [hit, Set.indicator_apply]
  rw [eq]
  exact (memLp_indicator_const (μ := poissonMeasure q) 2
      (measurableSet_singleton j).nullMeasurableSet
      (1 : ℝ) (Or.inr (measure_ne_top _ _)))

private lemma cell (r : ℕ) {Y : Ω → ℕ} {q : ℝ≥0} (hY : HasLaw Y (poissonMeasure q) P) :
    MemLp (residual r q ∘ Y) 2 P ∧ Integrable (proxy r ∘ Y) P ∧
    (∫ ω, residual r q (Y ω) ∂P) = 0 ∧
    variance (residual r q ∘ Y) P = ∫ ω, proxy r (Y ω) ∂P := by
  let h (j : ℕ) (ω : Ω) := hit j (Y ω)
  have hmem (j : ℕ) : MemLp (h j) 2 P := hit_memLp hY j
  have hint (j) := (hmem j).integrable (by simp)
  have step (k : ℕ) : ((k : ℝ) + 1) * (∫ ω, h (k + 1) ω ∂P) = q * ∫ ω, h k ω ∂P := by
    simp only [h, hit_mean hY, poissonMeasure_real_singleton, Nat.factorial_succ, pow_succ]
    push_cast; field_simp
  let a := (r : ℝ) + 1
  have hd : MemLp (residual r q ∘ Y) 2 P := ((hmem (r + 1)).const_mul a).sub ((hmem r).const_mul q)
  have hv := (((hint (r + 1)).const_mul a).add ((hint (r + 2)).const_mul ((r : ℝ) + 2))).const_mul a
  have h0 : (∫ ω, residual r q (Y ω) ∂P) = 0 := by
    dsimp only [residual]; rw [integral_sub ((hint _).const_mul _) ((hint _).const_mul _),
      integral_const_mul, integral_const_mul]; exact sub_eq_zero.2 (step r)
  refine ⟨hd, hv, h0, ?_⟩
  rw [variance_eq_sub hd]; change _ - (∫ ω, residual r q (Y ω) ∂P) ^ 2 = _; rw [h0]; norm_num
  have hs (ω) : ((residual r q ∘ Y) ^ 2) ω = a ^ 2 * h (r + 1) ω + (q : ℝ) ^ 2 * h r ω := by
    by_cases h₁ : Y ω = r + 1 <;> by_cases h₂ : Y ω = r <;> simp_all [residual, h, hit, a]
  change (∫ ω, ((residual r q ∘ Y) ^ 2) ω ∂P) = _
  simp_rw [hs]; dsimp only [proxy]; rw [integral_add ((hint _).const_mul _) ((hint _).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add ((hint _).const_mul _) ((hint _).const_mul _),
    integral_const_mul, integral_const_mul]
  have h₁ := step r; have h₂ := step (r + 1); push_cast at h₂; dsimp only [a, h] at *
  linear_combination - (q : ℝ) * h₁ - ((r : ℝ) + 1) * h₂

private lemma finite_moments (s : Finset ℕ) (r : ℕ)
    (hC : ∀ i, HasLaw (C i) (poissonMeasure (m i)) P)
    (hi : iIndepFun C P) :
    let f := fun ω ↦ ∑ i ∈ s, residual r (m i) (C i ω)
    (∫ ω, f ω ∂P) = 0 ∧ (∫ ω, (f ω) ^ 2 ∂P) = ∫ ω, ∑ i ∈ s, proxy r (C i ω) ∂P := by
  let D i := residual r (m i) ∘ C i
  have h i := cell r (hC i)
  have hS : MemLp (∑ i ∈ s, D i) 2 P := memLp_finsetSum' s (fun i _ ↦ (h i).1)
  have h₀ : (∫ ω, ∑ i ∈ s, D i ω ∂P) = 0 := by
    rw [integral_finsetSum _ (fun i _ ↦ (h i).1.integrable (by simp))]
    simp only [Function.comp_apply, (h _).2.2.1, sum_const_zero]
  refine ⟨h₀, ?_⟩
  have hV := IndepFun.variance_sum (s := s) (X := D) (fun i _ ↦ (h i).1)
    (fun i _ j _ hij ↦ (hi.indepFun hij).comp
      (measurable_of_countable _) (measurable_of_countable _))
  rw [variance_eq_sub hS] at hV
  simp only [Pi.pow_apply, Finset.sum_apply, h₀, zero_pow (by decide : 2 ≠ 0), sub_zero] at hV
  change _ = ∫ ω, ∑ i ∈ s, (proxy r ∘ C i) ω ∂P
  rw [integral_finsetSum s (fun i _ ↦ (h i).2.1)]
  exact hV.trans (sum_congr rfl (fun i _ ↦ (h i).2.2.2))

private lemma total_moments (hm : HasSum (fun i ↦ (m i : ℝ)) (t : ℝ))
    (hC : ∀ i, HasLaw (C i) (poissonMeasure (m i)) P) (hi : iIndepFun C P) (r : ℕ) :
    let a := (r : ℝ) + 1
    let K (k : ℕ) (ω : Ω) := ∑' i, hit k (C i ω)
    let D (ω : Ω) := a * K (r + 1) ω - ∑' i, (m i : ℝ) * hit r (C i ω)
    let V (ω : Ω) := a * (a * K (r + 1) ω + (a + 1) * K (r + 2) ω)
    MemLp D 2 P ∧ (∫ ω, D ω ∂P) = 0 ∧ (∫ ω, D ω ^ 2 ∂P) = ∫ ω, V ω ∂P ∧
      (∫ ω, V ω ∂P) ≤ a * t := by
  intro a K D V
  let N (ω : Ω) : ℝ := ↑(∑' i, C i ω)
  let B (ω : Ω) := N ω + t
  have hN := total_law hm hC hi
  have hNi : Integrable N P := hN.integrable_comp (integrable_natCast_poissonMeasure t)
  have hN₂ : MemLp N 2 P := (memLp_two_iff_integrable_sq hNi.1).2
    (hN.integrable_comp (integrable_natCast_sq_poissonMeasure t))
  have hB : MemLp B 2 P := hN₂.add (memLp_const _)
  let d (n : ℕ) (ω : Ω) := ∑ i ∈ range n, residual r (m i) (C i ω)
  let v (n : ℕ) (ω : Ω) := ∑ i ∈ range n, proxy r (C i ω)
  have dm n : AEStronglyMeasurable (d n) P := Finset.aestronglyMeasurable_fun_sum _
    (fun i _ ↦ (cell r (hC i)).1.aestronglyMeasurable)
  have vm n : AEStronglyMeasurable (v n) P := Finset.aestronglyMeasurable_fun_sum _
    (fun i _ ↦ (cell r (hC i)).2.1.1)
  have hfin := finite_counts hm hC
  have lims : ∀ᵐ ω ∂P, Tendsto (fun n ↦ d n ω) atTop (𝓝 (D ω)) ∧
      Tendsto (fun n ↦ v n ω) atTop (𝓝 (V ω)) := by
    filter_upwards [hfin] with ω hf
    have hk (k : ℕ) : HasSum (fun i ↦ hit (k + 1) (C i ω)) (K (k + 1) ω) :=
      (hit_summable k hf).hasSum
    have hmass : Summable (fun i ↦ (m i : ℝ) * hit r (C i ω)) :=
      hm.summable.of_nonneg_of_le (fun i ↦ by by_cases h : C i ω = r <;> simp [hit, h])
        (fun i ↦ by by_cases h : C i ω = r <;> simp [hit, h])
    refine ⟨(((hk r).mul_left a).sub hmass.hasSum).tendsto_sum_nat, ?_⟩
    have hh :=
      ((((hk r).mul_left a).add ((hk (r + 1)).mul_left (a + 1))).mul_left a).tendsto_sum_nat
    simpa only [V, v, proxy, a, show (r : ℝ) + 1 + 1 = r + 2 by ring] using hh
  have bds (n : ℕ) : ∀ᵐ ω ∂P, |d n ω| ≤ B ω ∧ 0 ≤ v n ω ∧ v n ω ≤ a * N ω := by
    filter_upwards [hfin] with ω hf
    have S : (∑ i ∈ range n, (C i ω : ℝ)) ≤ N ω := by
      dsimp only [N]
      exact_mod_cast (summable_of_hasFiniteSupport hf).sum_le_tsum (range n)
        (fun _ _ ↦ Nat.zero_le _)
    have T := hm.summable.sum_le_tsum (range n) (fun i _ ↦ (m i).coe_nonneg); rw [hm.tsum_eq] at T
    have hD (i) : |residual r (m i) (C i ω)| ≤ (C i ω : ℝ) + m i := by
      by_cases h₁ : C i ω = r + 1 <;> by_cases h₂ : C i ω = r <;>
        simp_all [residual, hit, add_nonneg, abs_of_nonneg (by positivity : 0 ≤ (r : ℝ) + 1)]
    have hV (k : ℕ) : 0 ≤ proxy r k ∧ proxy r k ≤ a * k := by
      by_cases h₁ : k = r + 1 <;> by_cases h₂ : k = r + 2 <;>
        simp_all [proxy, hit, a, mul_nonneg, add_nonneg]
    refine ⟨(Finset.abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ ↦ hD i)).trans ?_),
      sum_nonneg (fun i _ ↦ (hV _).1), (sum_le_sum (fun i _ ↦ (hV (C i ω)).2)).trans ?_⟩
    · rw [sum_add_distrib]; exact add_le_add S T
    · rw [← mul_sum]; exact mul_le_mul_of_nonneg_left S (by dsimp [a]; positivity)
  have dlim := lims.mono fun _ hh ↦ hh.1
  have vlim := lims.mono fun _ hh ↦ hh.2
  have hDbd : ∀ᵐ ω ∂P, |D ω| ≤ B ω := by
    filter_upwards [dlim, ae_all_iff.2 bds] with ω hh hb
    exact le_of_tendsto' hh.abs (fun n ↦ (hb n).1)
  have hVbd : ∀ᵐ ω ∂P, V ω ≤ a * N ω := by
    filter_upwards [vlim, ae_all_iff.2 bds] with ω hh hb
    exact le_of_tendsto' hh (fun n ↦ (hb n).2.2)
  have hD₂ := hB.mono (aestronglyMeasurable_of_tendsto_ae atTop dm dlim) (by
    filter_upwards [hDbd] with ω hω; exact hω.trans (le_abs_self _))
  have h1 := tendsto_integral_of_dominated_convergence B dm (hB.integrable (by simp))
    (fun n ↦ (bds n).mono fun _ hh ↦ hh.1) dlim
  have h2 := tendsto_integral_of_dominated_convergence (fun ω ↦ B ω ^ 2)
    (fun n ↦ (dm n).pow 2) hB.integrable_sq (fun n ↦ (bds n).mono fun ω hh ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.2 (hh.1.trans (le_abs_self _)))
    (dlim.mono fun _ hh ↦ hh.pow 2)
  have h3 := tendsto_integral_of_dominated_convergence (fun ω ↦ a * N ω) vm (hNi.const_mul _)
    (fun n ↦ (bds n).mono fun ω hh ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg hh.2.1] using hh.2.2) vlim
  have hF (n : ℕ) := finite_moments (range n) r hC hi
  have he : (∫ ω, D ω ^ 2 ∂P) = ∫ ω, V ω ∂P :=
    tendsto_nhds_unique h2 (h3.congr fun n ↦ (hF n).2.symm)
  have hNmean : ∫ ω, N ω ∂P = t := (hN.integral_comp (integrable_natCast_poissonMeasure t).1).trans
    (integral_natCast_poissonMeasure t)
  have hVnn : ∀ᵐ ω ∂P, 0 ≤ V ω := by
    filter_upwards [vlim, ae_all_iff.2 bds] with ω hh hb
    exact ge_of_tendsto' hh (fun n ↦ (hb n).2.1)
  have hVi : Integrable V P := (hNi.const_mul a).mono'
    (aestronglyMeasurable_of_tendsto_ae atTop vm vlim)
    (by
      filter_upwards [hVbd, hVnn] with ω hω hn
      simpa [Real.norm_eq_abs, abs_of_nonneg hn] using hω)
  refine ⟨hD₂, tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n ↦ (hF n).1.symm), he, ?_⟩
  have H := integral_mono_ae hVi (hNi.const_mul a) hVbd
  exact H.trans_eq ((integral_const_mul a N).trans (congrArg (a * ·) hNmean))

/-- **Mean-square risk of Poissonized Good–Turing estimation.**
Let $C_j$ be independent Poisson counts with means $t p_j$ on a countable alphabet, where
$t>0$ and the probabilities $p_j$ sum to one. For $r\ge0$, let $M_r$ be the total probability
of labels observed $r$ times and $K_s$ the number observed $s$ times ($s\ge1$). The error of
$G_r=(r+1)K_{r+1}/t$ has mean zero and a finite second moment. Its mean-square risk equals
the expectation of $(r+1)((r+1)K_{r+1}+(r+2)K_{r+2})/t^2$ and is at most $(r+1)/t$.

Sources:
- [I. J. Good, *The population frequencies of species and the estimation of population
  parameters* (§1, (6) and (9))][good1953population] credits A. M. Turing for the classical
  frequency estimator with a fixed sample size.
- [A. Ben-Hamou, S. Boucheron and M. I. Ohannessian, *Concentration inequalities in the infinite
  urn scheme for occupancy counts and the missing mass, with applications* (§5.2, after (5.2),
  and §5.2.1, (5.3), pp. 21–22)][benhamou2014concentration] state Poisson unbiasedness for all
  frequencies and the exact error variance for $r=0$.
- [J. Chang, M. Grabchak and J. Zhang, *Confidence Intervals Using Turing’s Estimator: Simulations
  and Applications*, arXiv:2503.14313v2 (§3, (2) and the display after it,
  p. 5)][chang2025arxiv250314313] give the same count statistic for the fixed-sample asymptotic
  variance, citing Chang and Grabchak. Its exact mean-risk interpretation at positive
  frequencies under Poisson sampling and the bound at known exposure are derived here. -/
public theorem poissonized_frequency_risk {p : ℕ → ℝ≥0} (hp : HasSum (fun j ↦ (p j : ℝ)) 1)
    (ht : 0 < t) (hC : ∀ j, HasLaw (C j) (poissonMeasure (t * p j)) P) (hi : iIndepFun C P)
    (r : ℕ) :
    let K (s : ℕ) (ω : Ω) := ∑' j, if C j ω = s then (1 : ℝ) else 0
    let M (ω : Ω) := ∑' j, if C j ω = r then (p j : ℝ) else 0
    let G (ω : Ω) := ((r : ℝ) + 1) * K (r + 1) ω / t
    let U (ω : Ω) :=
      ((r : ℝ) + 1) * (((r : ℝ) + 1) * K (r + 1) ω + ((r : ℝ) + 2) * K (r + 2) ω) / t ^ 2
    MemLp (G - M) 2 P ∧ (∫ ω, (G - M) ω ∂P) = 0 ∧
    (∫ ω, ((G - M) ω) ^ 2 ∂P) = ∫ ω, U ω ∂P ∧ (∫ ω, U ω ∂P) ≤ ((r : ℝ) + 1) / t := by
  intro K M G U
  let a := (r : ℝ) + 1
  let m (i : ℕ) := t * p i
  let D (ω : Ω) := a * K (r + 1) ω - ∑' i, (m i : ℝ) * hit r (C i ω)
  let V (ω : Ω) := a * (a * K (r + 1) ω + (a + 1) * K (r + 2) ω)
  have hm : HasSum (fun i ↦ (m i : ℝ)) (t : ℝ) := by simpa [m] using hp.mul_left (t : ℝ)
  obtain ⟨hD, h₀, h₂, hV⟩ := total_moments hm hC hi r
  change MemLp D 2 P at hD; change (∫ ω, D ω ∂P) = 0 at h₀
  change (∫ ω, D ω ^ 2 ∂P) = ∫ ω, V ω ∂P at h₂
  change (∫ ω, V ω ∂P) ≤ a * t at hV
  have ht' : 0 < (t : ℝ) := ht
  have hdiff : G - M = fun ω ↦ D ω / t := by
    funext ω
    have he (j) : (m j : ℝ) * hit r (C j ω) = t * (if C j ω = r then (p j : ℝ) else 0) := by
      by_cases h : C j ω = r <;> simp [m, hit, h]
    dsimp only [D, Pi.sub_apply, G]; simp_rw [he, tsum_mul_left]; dsimp only [M, a]; field_simp
  have hU (ω) : U ω = V ω / t ^ 2 := by dsimp [U, V, a]; ring
  rw [hdiff]; simp_rw [hU, div_pow, integral_div, h₀, h₂, zero_div]
  refine ⟨?_, trivial, trivial, ?_⟩
  · simpa only [div_eq_inv_mul] using hD.const_mul (t : ℝ)⁻¹
  · calc (∫ ω, V ω ∂P) / (t : ℝ) ^ 2 ≤ (a * t) / (t : ℝ) ^ 2 :=
             div_le_div_of_nonneg_right hV (sq_nonneg _)
         _ = _ := by dsimp only [a]; field_simp

/-- **Population formula for the Poissonized missing-mass risk.**
At exposure $t>0$, let $C_j$ be independent Poisson counts of means $tp_j$ for a probability
vector on a countable alphabet. The mean squared difference between the singleton estimate
$K_1/t$ and the unseen mass $\sum_{C_j=0}p_j$ is
$t^{-1}\sum_j p_j(1+tp_j)e^{-tp_j}$.

Source: [A. Ben-Hamou, S. Boucheron and M. I. Ohannessian, *Concentration inequalities in the
infinite urn scheme for occupancy counts and the missing mass, with applications* (§1, expected
occupancy counts, p. 3, and §5.2.1, (5.3), p. 22)][benhamou2014concentration].
The displayed probability-vector expression combines those two identities. -/
public theorem poissonized_missing_mass_risk {p : ℕ → ℝ≥0} (hp : HasSum (fun j ↦ (p j : ℝ)) 1)
    (ht : 0 < t) (hC : ∀ j, HasLaw (C j) (poissonMeasure (t * p j)) P) (hi : iIndepFun C P) :
    let G (ω : Ω) := (∑' j, if C j ω = 1 then (1 : ℝ) else 0) / t
    let M (ω : Ω) := ∑' j, if C j ω = 0 then (p j : ℝ) else 0
    (∫ ω, (G ω - M ω) ^ 2 ∂P) =
      (∑' j, (p j : ℝ) * (1 + t * p j) * Real.exp (-(t * p j : ℝ))) / t := by
  intro G M
  let W (i : ℕ) (ω : Ω) := hit 1 (C i ω) + 2 * hit 2 (C i ω)
  let w i := (p i : ℝ) * (1 + t * p i) * Real.exp (-(t * p i : ℝ))
  have hm : HasSum (fun i ↦ ((t * p i : ℝ≥0) : ℝ)) (t : ℝ) := by simpa using hp.mul_left (t : ℝ)
  have hiW i : Integrable (W i) P := by
    have hh := (cell 0 (hC i)).2.1
    change Integrable (fun ω ↦ proxy 0 (C i ω)) P at hh
    simpa only [proxy, W, Nat.cast_zero, zero_add, one_mul] using hh
  have hw (i) : ∫ ω, W i ω ∂P = t * w i := by
    have hint (k : ℕ) : Integrable (fun ω ↦ hit k (C i ω)) P :=
      (hit_memLp (hC i) k).integrable (by simp)
    simp only [W, integral_add (hint _) ((hint _).const_mul _), integral_const_mul, hit_mean (hC i),
      poissonMeasure_real_singleton, NNReal.coe_mul, w]; norm_num; ring
  have hnn (i) (ω : Ω) : 0 ≤ W i ω := by dsimp [W, hit]; split <;> split <;> norm_num
  have hs : Summable (fun i ↦ ∫ ω, ‖W i ω‖ ∂P) := by
    simp only [Real.norm_eq_abs, abs_of_nonneg (hnn _ _)]
    apply hm.summable.of_nonneg_of_le (fun i ↦ integral_nonneg (hnn i))
    intro i; rw [hw, NNReal.coe_mul]; apply mul_le_mul_of_nonneg_left _ t.coe_nonneg
    dsimp only [w]; rw [mul_assoc]; apply mul_le_of_le_one_right (p i).coe_nonneg
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp ((t : ℝ) * p i)]
  have hs' := (integral_tsum_of_summable_integral_norm hiW hs).symm
  have he : (∫ ω, ∑' j, W j ω ∂P) = (t : ℝ) * ∑' j, w j := by
    simpa only [hw, tsum_mul_left] using hs'
  have hu : (fun ω ↦ (∑' i, hit 1 (C i ω)) + 2 * (∑' i, hit 2 (C i ω))) =ᵐ[P]
      fun ω ↦ ∑' i, W i ω := by
    filter_upwards [finite_counts hm hC] with ω hf
    exact ((hit_summable 0 hf).hasSum.add ((hit_summable 1 hf).hasSum.mul_left 2)).tsum_eq.symm
  have h := (poissonized_frequency_risk hp ht hC hi 0).2.2.1
  change (∫ ω, (G ω - M ω) ^ 2 ∂P) = _
  have h' : (∫ ω, (G ω - M ω) ^ 2 ∂P) = (∫ ω, ∑' j, W j ω ∂P) / (t : ℝ) ^ 2 := by
    simpa only [Nat.cast_zero, zero_add, one_mul, Pi.sub_apply, integral_div, integral_congr_ae hu,
      G, M, hit] using h
  rw [h', he]; change _ = (∑' j, w j) / t; have ht' : (t : ℝ) ≠ 0 := (show 0 < (t : ℝ) from ht).ne'
  field_simp

end GoodTuring
end ProbabilityTheory
