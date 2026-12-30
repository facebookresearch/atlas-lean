/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.Families
public import MathlibExt.Probability.Queueing.TransformMoments
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Transforms of the intrinsic size process

Under `IsGeneralizedLogistic Λ ρ T`, every moment of the intrinsic martingale limit
tilted by a positive Laplace argument is integrable under the intrinsic step law.
The independent family law relates the Laplace transform to its rescaling across
any nonnegative time interval.
-/

public section

open MeasureTheory Filter Topology Finset MathlibExt.Probability
open scoped NNReal ENNReal

namespace ProbabilityTheory.SizeDependentBranching.Splitting

local notation "Pop" => Finset (List ℕ)
variable {Λ : ℕ → ℕ → ℕ → ℝ≥0} {ρ : ℕ → ℝ≥0} {T : ℕ → Steps → ℝ≥0}
variable (h : IsGeneralizedLogistic Λ ρ T) {v : ℝ}
local notation "L" => (fun _ : ℕ ↦ ρ)
local notation "P" => stepLaw L
local notation "W" => martingaleLimit ρ

/-- At each nonnegative time the intrinsic population size is a measurable function of
the driving steps. -/
lemma measurable_size (t : ℝ≥0) : Measurable (fun ω ↦ size L ω t) :=
  (measurable_of_countable card).comp (measurable_population L measurable_const)

/-- At a nonnegative time and `0 < v < 1`, the order-`k` derivative of the intrinsic size
generating function is nonnegative and equals the integral of the differentiated monomial. -/
lemma sizePGF_deriv (t : ℝ≥0) (k : ℕ) (hv : v ∈ Set.Ioo 0 1) :
    0 ≤ iteratedDeriv k (sizePGF ρ t) v ∧
      ENNReal.ofReal (iteratedDeriv k (sizePGF ρ t) v) =
        ∫⁻ ω, ((size L ω t).descFactorial k : ℝ≥0∞) *
          ENNReal.ofReal v ^ (size L ω t - k) ∂P := by
  obtain ⟨hi, he⟩ := iteratedDeriv_pgf (μ := P) (measurable_size t) k hv
  have hn (n : ℕ) : 0 ≤ (n.descFactorial k : ℝ) * v ^ (n - k) :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hv.1.le _)
  unfold sizePGF
  rw [he, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ hn _)]
  refine ⟨integral_nonneg fun _ ↦ hn _, lintegral_congr fun ω ↦ ?_⟩
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow hv.1.le]

include h

private lemma integrable_laplace (hv : 0 ≤ v) :
    Integrable (fun ω ↦ Real.exp (-v * W ω)) P := by
  have hm := (h.aemeasurable_martingaleLimit.const_mul (-v)).exp
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [h.ae_tendsto_martingaleLimit] with ω hw
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv) hw.1.le)

/-- Under `IsGeneralizedLogistic Λ ρ T`, the limit Laplace transform at a positive
argument lies strictly between zero and one. -/
lemma laplace_mem (hv : 0 < v) : laplaceLimit ρ v ∈ Set.Ioo 0 1 := by
  have hi := integrable_laplace h hv.le
  refine ⟨mgf_pos hi, ?_⟩
  let f := fun ω ↦ 1 - Real.exp (-v * W ω)
  have hp : ∀ᵐ ω ∂P, 0 < f ω := by
    filter_upwards [h.ae_tendsto_martingaleLimit] with ω hw
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hv) hw.1))
  have he : 0 < ∫ ω, f ω ∂P := by
    rw [integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h ↦ h.le)
      ((integrable_const 1).sub hi)]
    have hs : Function.support f =ᵐ[P] Set.univ := hp.mono fun ω hw ↦
      ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ hw.ne'⟩
    rw [measure_congr hs, measure_univ]
    exact zero_lt_one
  unfold f at he
  rw [integral_sub (integrable_const 1) hi] at he
  simpa [laplaceLimit, mgf] using sub_pos.mp he

/-- Under `IsGeneralizedLogistic Λ ρ T`, the value of the limit Laplace transform
at infinity is zero. -/
lemma laplaceAtTop_eq_zero : laplaceLimitAtTop ρ = 0 := by
  have ht : Tendsto (laplaceLimit ρ) atTop (𝓝 0) := by
    have hi := tendsto_integral_filter_of_dominated_convergence (μ := P)
      (F := fun v : ℝ ↦ fun ω ↦ Real.exp (-v * W ω)) (f := fun _ ↦ (0 : ℝ))
      (l := atTop) (fun _ ↦ 1)
      (Eventually.of_forall fun v ↦
        (h.aemeasurable_martingaleLimit.const_mul (-v)).exp.aestronglyMeasurable)
    rw [← integral_zero Steps ℝ (μ := P)]
    apply hi _ (integrable_const 1)
    · filter_upwards [h.ae_tendsto_martingaleLimit] with ω hw
      simp_rw [neg_mul]
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.atTop_mul_const hw.1))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
      filter_upwards [h.ae_tendsto_martingaleLimit] with ω hw
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv) hw.1.le)
  exact ht.limUnder_eq

/-- Under `IsGeneralizedLogistic Λ ρ T`, for `v > 0` the `k`th power of the martingale
limit tilted by `exp (-v * W)` is integrable under the intrinsic step law. Its expectation
is the order-`k` Laplace derivative at `v` multiplied by `(-1)^k`. -/
lemma laplace_deriv (hv : 0 < v) (k : ℕ) :
    Integrable (fun ω ↦ W ω ^ k * Real.exp (-v * W ω)) P ∧
      (-1 : ℝ) ^ k * iteratedDeriv k (laplaceLimit ρ) v =
        ∫ ω, W ω ^ k * Real.exp (-v * W ω) ∂P := by
  have hm : -v ∈ interior (integrableExpSet W P) := by
    refine interior_maximal (show Set.Iio (0 : ℝ) ⊆ integrableExpSet W P from ?_)
      isOpen_Iio (neg_lt_zero.mpr hv)
    intro x hx
    simpa [integrableExpSet] using integrable_laplace h (neg_nonneg.mpr (le_of_lt hx))
  refine ⟨integrable_pow_mul_exp_of_mem_interior_integrableExpSet hm k, ?_⟩
  unfold laplaceLimit
  rw [iteratedDeriv_comp_neg, smul_eq_mul, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_mul, iteratedDeriv_mgf hm]


/-- Under `IsGeneralizedLogistic Λ ρ T`, almost surely under the intrinsic step law
the one-founder population is nonempty and prefix-free at every nonnegative time. -/
lemma ae_root :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (population L ω s).Nonempty ∧
      IsAntichain (@List.IsPrefix ℕ) ↑(population L ω s) := by
  filter_upwards [ae_frontier h (singleton_nonempty []) (by simp [IsAntichain])] with ω hw
  intro s
  simpa [atTime, population] using And.intro (hw s).1 (hw s).2.1

/-- Under `IsGeneralizedLogistic Λ ρ T`, let `s, t ≥ 0` and take finitely many observations
in `[0, s]`. In the intrinsic expectation of a nonnegative test of these observations and
the populations at `s` and `s + t`, the last population can be integrated using the
transition over time `t` from the population at `s`. -/
lemma markov_at {r : ℕ} {s : ℝ≥0} (u : Fin r → ℝ≥0) (hu : ∀ i, u i ≤ s) (t : ℝ≥0)
    (F : (Fin r → Pop) → Pop → Pop → ℝ≥0∞) :
    (∫⁻ ω, F (population L ω ∘ u) (population L ω s) (population L ω (s + t)) ∂P) =
      ∫⁻ ω, value L (population L ω s) t (F (population L ω ∘ u) (population L ω s)) ∂P := by
  simpa [atTime, population, Function.comp_def, NNReal.coe_add] using
    markov L {[]} h.intrinsic_nonexplosion u s.coe_nonneg (fun i ↦ hu i) t.coe_nonneg F

private lemma power_cut (s t : ℝ≥0) (z : ℝ≥0∞) :
    (∫⁻ ω, z ^ size L ω (s + t) ∂P) =
      ∫⁻ ω, (∫⁻ η, z ^ size L η t ∂P) ^ size L ω s ∂P := by
  refine (markov_at h (r := 0) (s := s) (fun _ ↦ s) (fun _ ↦ le_rfl) t
    (fun _ _ Z ↦ z ^ Z.card)).trans ?_
  refine lintegral_congr_ae ?_
  filter_upwards [ae_root h] with ω hw
  have he := value_counts h (hw s).1 (hw s).2 t (fun _ n ↦ z ^ n)
  simp only [prod_const, card_univ, Fintype.card_coe] at he
  refine Eq.trans ?_ he
  refine lintegral_congr_ae ?_
  filter_upwards [ae_frontier h (hw s).1 (hw s).2] with η hη
  rw [prod_pow_eq_pow_sum, (hη t).2.2.sum_counts]

omit h in
private noncomputable def base (ρ : ℕ → ℝ≥0) (v : ℝ) (t : ℝ≥0) :=
  ENNReal.ofReal (Real.exp (-v * Real.exp (-(growthRate ρ * t))))

omit h in
private lemma base_le (hv : 0 < v) (t : ℝ≥0) : base ρ v t ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv.le) (Real.exp_pos _).le))

private lemma power_limit (hv : 0 < v) (U : ℕ → ℝ≥0) (hu : Tendsto U atTop atTop) :
    Tendsto (fun n ↦ ∫⁻ ω, base ρ v (U n) ^ size L ω (U n) ∂P) atTop
      (𝓝 (ENNReal.ofReal (laplaceLimit ρ v))) := by
  unfold laplaceLimit mgf
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_laplace h hv.le)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1)
    (fun n ↦ (measurable_of_countable (fun j : ℕ ↦ base ρ v (U n) ^ j)).comp
      (measurable_size (U n)))
    (fun n ↦ ae_of_all _ fun ω ↦ pow_le_one₀ zero_le (base_le hv _)) (by simp) ?_
  filter_upwards [h.ae_tendsto_martingaleLimit] with ω hw
  refine (ENNReal.tendsto_ofReal (Real.continuous_exp.continuousAt.tendsto.comp
    ((hw.2.comp hu).const_mul (-v)))).congr' ?_
  filter_upwards with n
  rw [base, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  simp only [Function.comp_apply]
  congr 2
  ring

/-- Under `IsGeneralizedLogistic Λ ρ T`, for `v > 0` and `s ≥ 0`, the intrinsic expectation
of the Laplace transform at `exp (-(growthRate ρ * s)) * v` raised to the population size
at time `s` equals the Laplace transform at `v`. -/
theorem laplace_power (hv : 0 < v) (s : ℝ≥0) :
    (∫⁻ ω, ENNReal.ofReal (laplaceLimit ρ (Real.exp (-(growthRate ρ * s)) * v)) ^
      size L ω s ∂P) = ENNReal.ofReal (laplaceLimit ρ v) := by
  let w := Real.exp (-(growthRate ρ * s)) * v
  have hw : 0 < w := mul_pos (Real.exp_pos _) hv
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ ↦ s + (n : ℝ≥0)) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_self) ht
  have he (n : ℕ) : base ρ v (s + n) = base ρ w n := by
    simp only [base, w, NNReal.coe_add, mul_add, neg_add, Real.exp_add]
    congr 2
    ring
  let z := fun n : ℕ ↦ ∫⁻ η, base ρ w n ^ size L η n ∂P
  have hz (n) : z n ≤ 1 := lintegral_le_const (ae_of_all _ fun _ ↦
    pow_le_one₀ zero_le (base_le hw _))
  have hl := power_limit h hw _ ht
  refine tendsto_nhds_unique (f := fun n ↦ ∫⁻ ω, z n ^ size L ω s ∂P) (l := atTop)
    (tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ (measurable_of_countable (fun j : ℕ ↦ z n ^ j)).comp (measurable_size s))
      (fun n ↦ ae_of_all _ fun _ ↦ pow_le_one₀ zero_le (hz n)) (by simp)
      (ae_of_all _ fun _ ↦ ENNReal.Tendsto.pow hl)) ((power_limit h hv _ hs).congr' ?_)
  filter_upwards with n
  rw [he, power_cut h]

end ProbabilityTheory.SizeDependentBranching.Splitting
