/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import MathlibExt.Probability.Statistics.Sufficiency.RaoBlackwell

/-!
# Conditional importance sampling

To estimate a mean under a target law `P` from samples of another law `Q`, importance sampling
multiplies the quantity of interest `f` by the density `ρ = dP/dQ`. When `f` depends only on
the information in a sub-σ-algebra `𝒢`, the density may be replaced by its conditional
expectation `E_Q[ρ | 𝒢]`: the estimate keeps its mean and its variance can only decrease, and
less information gives a smaller variance. Per-decision importance sampling is the case of the
products of the ratios of the first decisions.

* `conditional_importance_sampling`: the means, the exact variance decomposition and the
  ordering of the variances along the σ-algebras, with variances in `[0, ∞]` and no second moment
  assumed.
* `per_decision_importance_sampling`: weighting a quantity known at time `t` by the product of
  the first `t` ratios instead of the first `n ≥ t` keeps the mean and does not increase the
  variance.

Both rest on the law of total variance in `[0, ∞]` for an integrable random variable
(`evariance_eq_evariance_condExp_add`) and its consequence `evariance_condExp_le`.

## References

* [M. Rowland, A. Harutyunyan, H. van Hasselt, D. Borsa, T. Schaul, R. Munos and W. Dabney,
  *Conditional Importance Sampling for Off-Policy Learning*, Proceedings of the 23rd International
  Conference on Artificial Intelligence and Statistics, PMLR 108, 45–55,
  2020][rowland2020conditional] (read: Sections 3 and 4 and Appendices A and C.1).
-/

@[expose] public section

namespace MathlibExt.Probability.ConditionalImportanceSampling

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure Q] in
-- A function whose square has a finite integral is square-integrable.
private theorem memLp_two_of_lintegral {g : Ω → ℝ} (hg : AEStronglyMeasurable g Q)
    (h : ∫⁻ ω, ‖g ω‖ₑ ^ 2 ∂Q < ∞) : MemLp g 2 Q := by
  refine (memLp_two_iff_integrable_sq hg).2 ⟨hg.pow 2, ?_⟩
  simpa [HasFiniteIntegral, eNorm_pow] using h

-- The law of total variance in `[0, ∞]`, for an integrable random variable `Z`: the variance
-- of `Z` is the variance of `E[Z | m]` plus the mean square of `Z - E[Z | m]`. No second moment
-- is assumed: both sides are infinite when `Z` is not square-integrable.
theorem evariance_eq_evariance_condExp_add {m : MeasurableSpace Ω} (hm : m ≤ m0)
    {Z : Ω → ℝ} (hZ : Integrable Z Q) :
    eVar[Z; Q] = eVar[Q[Z | m]; Q] + ∫⁻ ω, ‖Z ω - Q[Z | m] ω‖ₑ ^ 2 ∂Q := by
  by_cases h2 : MemLp Z 2 Q
  · have hY : MemLp (Q[Z | m]) 2 Q := h2.condExp one_le_two
    have hD : MemLp (fun ω => Z ω - Q[Z | m] ω) 2 Q := h2.sub hY
    have h := MathlibExt.Probability.Statistics.Sufficiency.integral_sq_sub_eq_add hm Q h2
      (∫ ω, Z ω ∂Q)
    have hmean : ∫ ω, Q[Z | m] ω ∂Q = ∫ ω, Z ω ∂Q := integral_condExp hm
    rw [← ofReal_variance h2, ← ofReal_variance hY, variance_eq_integral h2.aemeasurable,
      variance_eq_integral hY.aemeasurable, hmean, h,
      ENNReal.ofReal_add (integral_nonneg fun _ => sq_nonneg _)
        (integral_nonneg fun _ => sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hD.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
    congr 1
    refine lintegral_congr fun ω => ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  · rw [evariance_eq_top hZ.aestronglyMeasurable h2]
    symm
    by_contra hne
    rw [← Ne, ← lt_top_iff_ne_top, ENNReal.add_lt_top] at hne
    have hY : MemLp (Q[Z | m]) 2 Q :=
      (evariance_lt_top_iff_memLp integrable_condExp.aestronglyMeasurable).1 hne.1
    have hD : MemLp (fun ω => Z ω - Q[Z | m] ω) 2 Q :=
      memLp_two_of_lintegral (hZ.aestronglyMeasurable.sub integrable_condExp.aestronglyMeasurable)
        hne.2
    have hsum : (Q[Z | m] + fun ω => Z ω - Q[Z | m] ω) = Z := by
      funext ω
      simp
    exact h2 (hsum ▸ hY.add hD)

-- Conditioning an integrable random variable does not increase its variance in `[0, ∞]`; for a
-- square-integrable variable this is the real inequality `Var[E[Z | m]] ≤ Var[Z]`.
theorem evariance_condExp_le {m : MeasurableSpace Ω} (hm : m ≤ m0) {Z : Ω → ℝ}
    (hZ : Integrable Z Q) : eVar[Q[Z | m]; Q] ≤ eVar[Z; Q] := by
  rw [evariance_eq_evariance_condExp_add hm hZ]
  exact le_self_add

/-- **Conditioning the importance weight keeps the mean and does not increase the variance.** Let
$Q$ be a probability measure and $P$ a finite measure on a measurable space $\Omega$ with $P \ll Q$,
and let $\rho = dP/dQ$ be the density of $P$ with respect to $Q$. For a σ-algebra $\mathcal G$ of
events, let $\rho_{\mathcal G} = \mathbb E_Q[\rho \mid \mathcal G]$. Let $f$ be a
$\mathcal G$-measurable real function, integrable with respect to $P$. Variances are taken with
respect to $Q$, with values in $[0, \infty]$.

1. $\mathbb E_Q[\rho_{\mathcal G} f] = \mathbb E_Q[\rho f] = \int f \, dP$.
2. $\operatorname{Var}(\rho f) = \operatorname{Var}(\rho_{\mathcal G} f) +
   \mathbb E_Q\bigl[f^2 (\rho - \rho_{\mathcal G})^2\bigr]$.
3. If $\mathcal G_1 \subseteq \mathcal G$ is a σ-algebra for which $f$ is measurable, then
   $\operatorname{Var}(\rho_{\mathcal G_1} f) \le \operatorname{Var}(\rho_{\mathcal G} f)$.

Source: [M. Rowland, A. Harutyunyan, H. van Hasselt, D. Borsa, T. Schaul, R. Munos and W. Dabney,
*Conditional Importance Sampling for Off-Policy Learning*, Proceedings of the 23rd International
Conference on Artificial Intelligence and Statistics, PMLR 108, 45–55, 2020][rowland2020conditional]
(read: Sections 3 and 4 and Appendices A and C.1). For trajectories of a Markov decision process,
item 1 and the inequality $\operatorname{Var}(\rho_{\mathcal G} f) \le \operatorname{Var}(\rho f)$
are its Proposition 4.2 (p. 5). Item 2 is the decomposition (9) (p. 4) of the variance applied to
$\rho f$ and $\mathcal G$, by the argument of the proof of Proposition 4.2 in Appendix A, for
variables with finite second moments. Its Proposition 4.3 (p. 5) is the case $f = 1$ of item 3, and
its Proposition 4.4 (p. 5) is item 3 with $\mathcal G_1$ generated by $f$. Appendix C.1 restates the
framework with σ-algebras. Derived here: a general measurable space, and variances in $[0, \infty]$,
so that only $f \in L^1(P)$ is assumed. -/
theorem conditional_importance_sampling {P : Measure Ω} [IsFiniteMeasure P] (hPQ : P ≪ Q)
    {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ m0) {f : Ω → ℝ} (hf : StronglyMeasurable[𝒢] f)
    (hfP : Integrable f P) :
    (∫ ω, Q[fun ω => (P.rnDeriv Q ω).toReal | 𝒢] ω * f ω ∂Q =
        ∫ ω, (P.rnDeriv Q ω).toReal * f ω ∂Q ∧
      ∫ ω, (P.rnDeriv Q ω).toReal * f ω ∂Q = ∫ ω, f ω ∂P) ∧
    eVar[fun ω => (P.rnDeriv Q ω).toReal * f ω; Q] =
      eVar[fun ω => Q[fun ω => (P.rnDeriv Q ω).toReal | 𝒢] ω * f ω; Q] +
        ∫⁻ ω, ‖f ω * ((P.rnDeriv Q ω).toReal -
          Q[fun ω => (P.rnDeriv Q ω).toReal | 𝒢] ω)‖ₑ ^ 2 ∂Q ∧
    ∀ 𝒢₁ : MeasurableSpace Ω, 𝒢₁ ≤ 𝒢 → StronglyMeasurable[𝒢₁] f →
      eVar[fun ω => Q[fun ω => (P.rnDeriv Q ω).toReal | 𝒢₁] ω * f ω; Q] ≤
        eVar[fun ω => Q[fun ω => (P.rnDeriv Q ω).toReal | 𝒢] ω * f ω; Q] := by
  set ρ : Ω → ℝ := fun ω => (P.rnDeriv Q ω).toReal with hρ
  have hρint : Integrable ρ Q := Measure.integrable_toReal_rnDeriv
  have hρf : Integrable (fun ω => ρ ω * f ω) Q := (integrable_toReal_rnDeriv_mul_iff hPQ).2 hfP
  -- Pulling `f` out of the conditional expectation, for every σ-algebra for which `f` is
  -- measurable.
  have hpull : ∀ 𝒢' : MeasurableSpace Ω, 𝒢' ≤ m0 → StronglyMeasurable[𝒢'] f →
      Q[fun ω => ρ ω * f ω | 𝒢'] =ᵐ[Q] fun ω => Q[ρ | 𝒢'] ω * f ω := by
    intro 𝒢' _ hf'
    have h := condExp_mul_of_stronglyMeasurable_left (μ := Q) hf'
      (show Integrable (f * ρ) Q from hρf.congr (ae_of_all _ fun ω => by simp [mul_comm]))
      hρint
    have hfg : (fun ω => ρ ω * f ω) = f * ρ := by
      funext ω
      simp [mul_comm]
    rw [hfg]
    filter_upwards [h] with ω hω
    rw [hω]
    simp [mul_comm]
  refine ⟨⟨?_, integral_toReal_rnDeriv_mul hPQ⟩, ?_, fun 𝒢₁ h𝒢₁ hf₁ => ?_⟩
  · rw [← integral_congr_ae (hpull 𝒢 h𝒢 hf), integral_condExp h𝒢]
  · rw [evariance_eq_evariance_condExp_add h𝒢 hρf, evariance_congr (hpull 𝒢 h𝒢 hf)]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hpull 𝒢 h𝒢 hf] with ω hω
    rw [hω]
    congr 2
    ring
  · -- The weight conditioned on `𝒢₁` is the conditional expectation of the weight conditioned
    -- on `𝒢`, times `f`.
    have hZ : Integrable (fun ω => Q[ρ | 𝒢] ω * f ω) Q :=
      integrable_condExp.congr (hpull 𝒢 h𝒢 hf)
    have htower : Q[fun ω => Q[ρ | 𝒢] ω * f ω | 𝒢₁] =ᵐ[Q] fun ω => Q[ρ | 𝒢₁] ω * f ω := by
      have h1 := condExp_congr_ae (m := 𝒢₁) (hpull 𝒢 h𝒢 hf)
      have h2 := condExp_condExp_of_le (μ := Q) (f := fun ω => ρ ω * f ω) h𝒢₁ h𝒢
      have h3 := hpull 𝒢₁ (h𝒢₁.trans h𝒢) hf₁
      filter_upwards [h1, h2, h3] with ω h1 h2 h3
      rw [← h1, h2, h3]
    rw [← evariance_congr htower]
    exact evariance_condExp_le (h𝒢₁.trans h𝒢) hZ

/-- **Per-decision importance sampling does not increase the variance.** Let $Q$ be a probability
measure, let $\mathcal F_0 \subseteq \mathcal F_1 \subseteq \cdots$ be σ-algebras of events, and let
$t \le n$ be natural numbers. Let $w_0, w_1, \dots, w_{n-1}$ be real random variables such that
$w_s$ is $\mathcal F_{s+1}$-measurable for every $s < n$, and
$\mathbb E_Q[w_s \mid \mathcal F_s] = 1$ almost surely for $t \le s < n$. Write
$W_k = w_0 w_1 \cdots w_{k-1}$, with $W_0 = 1$. Let $R$ be an $\mathcal F_t$-measurable real random
variable such that $W_n R$ is integrable. Then $\mathbb E_Q[W_t R] = \mathbb E_Q[W_n R]$ and, with
variances with respect to $Q$ in $[0, \infty]$,
$\operatorname{Var}(W_t R) \le \operatorname{Var}(W_n R)$.

Source: [M. Rowland, A. Harutyunyan, H. van Hasselt, D. Borsa, T. Schaul, R. Munos and W. Dabney,
*Conditional Importance Sampling for Off-Policy Learning*, Proceedings of the 23rd International
Conference on Artificial Intelligence and Statistics, PMLR 108, 45–55, 2020][rowland2020conditional]
(read: Section 3.2). For the ratios $w_s = \pi(A_{s+1} \mid X_{s+1}) / \mu(A_{s+1} \mid X_{s+1})$ of
a target and a behaviour policy along a trajectory, the inequality is its Proposition 3.2 (p. 4),
proved by the argument given after it in Section 3.2: $W_t R$ is the conditional expectation of
$W_n R$ given the past up to time $t$. Derived here: ratios that only need conditional mean $1$, and
the integrability of $W_n R$ as the only integrability assumption. -/
theorem per_decision_importance_sampling {ℱ : Filtration ℕ m0} {w : ℕ → Ω → ℝ} {t n : ℕ}
    (htn : t ≤ n) (hw : ∀ s < n, StronglyMeasurable[ℱ (s + 1)] (w s))
    (hmean : ∀ s, t ≤ s → s < n → Q[w s | ℱ s] =ᵐ[Q] 1) {R : Ω → ℝ}
    (hR : StronglyMeasurable[ℱ t] R)
    (hint : Integrable (fun ω => (∏ s ∈ Finset.range n, w s ω) * R ω) Q) :
    ∫ ω, (∏ s ∈ Finset.range t, w s ω) * R ω ∂Q =
        ∫ ω, (∏ s ∈ Finset.range n, w s ω) * R ω ∂Q ∧
      eVar[fun ω => (∏ s ∈ Finset.range t, w s ω) * R ω; Q] ≤
        eVar[fun ω => (∏ s ∈ Finset.range n, w s ω) * R ω; Q] := by
  set Z : ℕ → Ω → ℝ := fun k ω => (∏ s ∈ Finset.range k, w s ω) * R ω with hZ
  -- Each ratio with a conditional mean is integrable.
  have hwint : ∀ s, t ≤ s → s < n → Integrable (w s) Q := fun s hts hsn => by
    by_contra hni
    have h := hmean s hts hsn
    rw [condExp_of_not_integrable hni] at h
    obtain ⟨ω, hω⟩ := h.exists
    simp at hω
  -- The weighted variable at time `k` is `ℱ k`-measurable.
  have hZm : ∀ k, t ≤ k → k ≤ n → StronglyMeasurable[ℱ k] (Z k) := fun k htk hkn => by
    refine StronglyMeasurable.mul ?_ (hR.mono (ℱ.mono htk))
    refine Finset.stronglyMeasurable_fun_prod (f := fun s ω => w s ω) _ fun s hs => ?_
    have hs' := Finset.mem_range.1 hs
    exact (hw s (by omega)).mono (ℱ.mono (by omega))
  -- Downward induction: `E[Z n | ℱ k] = Z k` and `Z k` is integrable, for `t ≤ k ≤ n`.
  have key : ∀ j, j ≤ n - t →
      Integrable (Z (n - j)) Q ∧ Q[Z n | ℱ (n - j)] =ᵐ[Q] Z (n - j) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨hint, ?_⟩
      simp only [Nat.sub_zero]
      exact (condExp_of_stronglyMeasurable (ℱ.le n) (hZm n htn le_rfl) hint).eventuallyEq
    | succ j ih =>
      intro hj
      obtain ⟨hint', hce⟩ := ih (by omega)
      set k := n - (j + 1) with hk
      have hk1 : n - j = k + 1 := by omega
      rw [hk1] at hint' hce
      have hsplit : Z (k + 1) = (Z k) * w k := by
        funext ω
        simp only [hZ, Finset.prod_range_succ, Pi.mul_apply]
        ring
      have hpull := condExp_mul_of_stronglyMeasurable_left (μ := Q) (m := ℱ k)
        (hZm k (by omega) (by omega)) (hsplit ▸ hint') (hwint k (by omega) (by omega))
      have hmk := hmean k (by omega) (by omega)
      have heq : Q[Z n | ℱ k] =ᵐ[Q] Z k := by
        have h1 := condExp_condExp_of_le (μ := Q) (f := Z n) (ℱ.mono (Nat.le_succ k))
          (ℱ.le (k + 1))
        have h2 := condExp_congr_ae (m := ℱ k) hce
        filter_upwards [h1, h2, hpull, hmk] with ω h1 h2 h3 h4
        rw [← h1, h2, hsplit, h3, Pi.mul_apply, h4]
        simp
      exact ⟨integrable_condExp.congr heq, heq⟩
  obtain ⟨-, hce⟩ := key (n - t) le_rfl
  have hnt : n - (n - t) = t := by omega
  rw [hnt] at hce
  refine ⟨?_, ?_⟩
  · rw [← integral_congr_ae hce, integral_condExp (ℱ.le t)]
  · rw [← evariance_congr hce]
    exact evariance_condExp_le (ℱ.le t) hint

end MathlibExt.Probability.ConditionalImportanceSampling
