/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.CanonicalModel
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
import CSLibExt.MachineLearning.Bandit.DivergenceDecomposition
import CSLibExt.MachineLearning.Bandit.GaussianCommitComparison.Analysis
import CSLibExt.MachineLearning.Bandit.RegretDecomposition
import CSLibExt.MachineLearning.Bandit.ThompsonSamplingPullCharges
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import MathlibExt.InformationTheory.BretagnolleHuber
import MathlibExt.InformationTheory.ScalarGaussianKL
import MathlibExt.Probability.Moments.SubGaussianMaximal

/-!
# Two arms with opposite means: bounded regret

Two arms have means `θ` and `-θ`, with `θ` unknown. Every reward then informs on both arms: a
reward `x` of arm `0` estimates `θ` by `x`, and a reward `x` of arm `1` estimates it by `-x`.

* `oppositeMeans_regret_le`: the rule that plays arm `0` when the sum of the rewards of arm `0`
  minus the sum of the rewards of arm `1` is nonnegative, and arm `1` otherwise, has regret at
  most `2|θ| ∑_{t<n} exp (-t θ² / 2) ≤ 2|θ| + 4/|θ|` after `n` rounds, for sub-Gaussian rewards
  with variance factor `1`: the regret stays bounded as `n` grows.
* `oppositeMeans_regret_ge`: with Gaussian rewards of variance `1`, for every policy and every
  `θ`, the larger of the regrets for the means `(θ, -θ)` and `(-θ, θ)` is at least
  `(|θ|/2) ∑_{t<n} exp (-2t θ²) ≥ (1 - exp (-2n θ²)) / (4|θ|)`.

## Proof outline

For the upper bound, the signed reward of each round (the reward if arm `0` is played, its
opposite otherwise) has, given the past, mean `θ` and a sub-Gaussian exponential moment, whatever
the arm; so the signed sum `S_t` after `t` rounds satisfies `E exp (λ (t θ - S_t)) ≤ exp (t λ² / 2)`
and the rule plays the worse arm with probability at most `exp (-t θ² / 2)`. For the lower bound,
the regret decomposition, the Bretagnolle–Huber inequality for the law of the history of `t`
rounds and the next arm, and the divergence decomposition, by which this law has relative entropy
`2t θ²` between the two bandits.

## References

* [T. Lattimore and R. Munos, *Bounded regret for finite-armed structured bandits*, Advances in
  Neural Information Processing Systems 27, 2014][lattimore2014bounded] (read: Sections 4 to 6).
* [S. Bubeck, V. Perchet and P. Rigollet, *Bounded regret in stochastic multi-armed bandits*,
  Proceedings of the 26th Annual Conference on Learning Theory, 2013][bubeck2013bounded] (read:
  Section 4).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.Bandit

-- The signed sum of a history: the rewards of arm `0` minus the rewards of arm `1`.
private noncomputable def signedSum {t : ℕ} (h : History 2 t) : ℝ :=
  ∑ s, if (h s).1 = 0 then (h s).2 else -(h s).2

private theorem measurable_signedSum (t : ℕ) :
    Measurable (signedSum : History 2 t → ℝ) := by
  unfold signedSum
  refine Finset.measurable_sum _ fun s _ => ?_
  exact Measurable.ite ((measurable_pi_apply s).fst (measurableSet_singleton 0))
    (measurable_pi_apply s).snd (measurable_pi_apply s).snd.neg

private theorem signedSum_snoc {t : ℕ} (h : History 2 t) (a : Fin 2) (x : ℝ) :
    signedSum (Fin.snoc h (a, x) : History 2 (t + 1)) =
      signedSum h + if a = 0 then x else -x := by
  simp [signedSum, Fin.sum_univ_castSucc]

-- One round: the signed reward of either arm has a sub-Gaussian exponential moment around `θ`.
private theorem lintegral_exp_signed_le (ν : StochasticBandit 2) {θ : ℝ}
    (h0 : HasSubgaussianMGF (fun x => x - θ) 1 (ν.law 0))
    (h1 : HasSubgaussianMGF (fun x => x + θ) 1 (ν.law 1)) (l : ℝ) (a : Fin 2) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (l * (θ - if a = 0 then x else -x))) ∂ν.law a ≤
      ENNReal.ofReal (Real.exp (l ^ 2 / 2)) := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  · have e : (fun x : ℝ => ENNReal.ofReal (Real.exp (l * (θ - if (0 : Fin 2) = 0 then x else -x))))
        = fun x => ENNReal.ofReal (Real.exp (-l * (x - θ))) := by
      funext x
      simp only [↓reduceIte]
      ring_nf
    rw [e, ← ofReal_integral_eq_lintegral_ofReal (h0.integrable_exp_mul (-l))
      (ae_of_all _ fun x => (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := h0.mgf_le (-l)
    simpa [mgf] using this
  · have e : (fun x : ℝ => ENNReal.ofReal (Real.exp (l * (θ - if (1 : Fin 2) = 0 then x else -x))))
        = fun x => ENNReal.ofReal (Real.exp (l * (x + θ))) := by
      funext x
      simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
      ring_nf
    rw [e, ← ofReal_integral_eq_lintegral_ofReal (h1.integrable_exp_mul l)
      (ae_of_all _ fun x => (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := h1.mgf_le l
    simpa [mgf] using this

-- Whatever the policy, the signed sum of `t` rounds has the exponential moments of a sum of `t`
-- sub-Gaussian variables with mean `θ`.
private theorem lintegral_exp_signedSum_le (ν : StochasticBandit 2) (π : Policy 2) {θ : ℝ}
    (h0 : HasSubgaussianMGF (fun x => x - θ) 1 (ν.law 0))
    (h1 : HasSubgaussianMGF (fun x => x + θ) 1 (ν.law 1)) (l : ℝ) (t : ℕ) :
    ∫⁻ h, ENNReal.ofReal (Real.exp (l * (t * θ - signedSum h))) ∂canonicalLaw ν π t ≤
      ENNReal.ofReal (Real.exp (t * l ^ 2 / 2)) := by
  induction t with
  | zero => simp [signedSum]
  | succ t ih =>
    set F : History 2 t → ℝ≥0∞ := fun h => ENNReal.ofReal (Real.exp (l * (t * θ - signedSum h)))
    set C := ENNReal.ofReal (Real.exp (l ^ 2 / 2))
    have hF : Measurable F := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (measurable_const.sub (measurable_signedSum t))))
    have hG : Measurable fun h : History 2 (t + 1) =>
        ENNReal.ofReal (Real.exp (l * (((t + 1 : ℕ) : ℝ) * θ - signedSum h))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (measurable_const.sub (measurable_signedSum (t + 1)))))
    -- The integrand after appending a round splits as a product.
    have hsplit : ∀ p : (History 2 t × Fin 2) × ℝ,
        ENNReal.ofReal (Real.exp (l * (((t + 1 : ℕ) : ℝ) * θ -
          signedSum (Fin.snoc p.1.1 (p.1.2, p.2) : History 2 (t + 1))))) =
        F p.1.1 * ENNReal.ofReal (Real.exp (l * (θ - if p.1.2 = 0 then p.2 else -p.2))) := by
      intro p
      rw [signedSum_snoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      push_cast
      ring
    have hE : Measurable fun p : (History 2 t × Fin 2) × ℝ =>
        ENNReal.ofReal (Real.exp (l * (θ - if p.1.2 = 0 then p.2 else -p.2))) := by
      refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (measurable_const.sub ?_)))
      exact Measurable.ite (measurable_fst.snd (measurableSet_singleton 0)) measurable_snd
        measurable_snd.neg
    set E : (History 2 t × Fin 2) × ℝ → ℝ≥0∞ :=
      fun p => ENNReal.ofReal (Real.exp (l * (θ - if p.1.2 = 0 then p.2 else -p.2)))
    rw [canonicalLaw_succ, lintegral_map hG (History.measurable_snoc t)]
    simp_rw [hsplit]
    rw [Measure.lintegral_compProd (show Measurable fun p : (History 2 t × Fin 2) × ℝ =>
      F p.1.1 * E p from (hF.comp measurable_fst.fst).mul hE)]
    calc _ ≤ ∫⁻ q, F q.1 * C ∂(canonicalLaw ν π t ⊗ₘ π.kernel t) := by
          refine lintegral_mono fun q => ?_
          change ∫⁻ b, F q.1 * E (q, b) ∂(ν.rewardKernel t q) ≤ F q.1 * C
          rw [lintegral_const_mul _ (show Measurable fun b => E (q, b) from
            hE.comp measurable_prodMk_left)]
          gcongr
          exact lintegral_exp_signed_le ν h0 h1 l q.2
      _ = ∫⁻ h, F h * C ∂canonicalLaw ν π t := by
          rw [Measure.lintegral_compProd (show Measurable fun q : History 2 t × Fin 2 =>
            F q.1 * C from (hF.comp measurable_fst).mul_const C)]
          refine lintegral_congr fun h => ?_
          change ∫⁻ _b, F h * C ∂(π.kernel t h) = F h * C
          rw [lintegral_const, measure_univ, mul_one]
      _ = (∫⁻ h, F h ∂canonicalLaw ν π t) * C := lintegral_mul_const _ hF
      _ ≤ ENNReal.ofReal (Real.exp (t * l ^ 2 / 2)) * C := by gcongr
      _ = ENNReal.ofReal (Real.exp (((t + 1 : ℕ) : ℝ) * l ^ 2 / 2)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2
          push_cast
          ring

-- Chernoff: after `t` rounds, `θ S_t ≤ 0` has probability at most `exp (-t θ² / 2)`.
private theorem measure_signedSum_le (ν : StochasticBandit 2) (π : Policy 2) {θ : ℝ}
    (h0 : HasSubgaussianMGF (fun x => x - θ) 1 (ν.law 0))
    (h1 : HasSubgaussianMGF (fun x => x + θ) 1 (ν.law 1)) (t : ℕ) :
    canonicalLaw ν π t {h | θ * signedSum h ≤ 0} ≤
      ENNReal.ofReal (Real.exp (-(t * θ ^ 2 / 2))) := by
  set f : History 2 t → ℝ≥0∞ := fun h => ENNReal.ofReal (Real.exp (θ * (t * θ - signedSum h)))
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul (measurable_const.sub (measurable_signedSum t))))
  have hsub : {h : History 2 t | θ * signedSum h ≤ 0} ⊆
      {h | ENNReal.ofReal (Real.exp (t * θ ^ 2)) ≤ f h} := by
    intro h hh
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    simp only [Set.mem_ofPred_eq] at hh
    nlinarith
  have hM := mul_meas_ge_le_lintegral₀ hf.aemeasurable (ENNReal.ofReal (Real.exp (t * θ ^ 2)))
    (μ := canonicalLaw ν π t)
  have hle : ENNReal.ofReal (Real.exp (t * θ ^ 2)) * canonicalLaw ν π t {h | θ * signedSum h ≤ 0}
      ≤ ENNReal.ofReal (Real.exp (t * θ ^ 2 / 2)) := by
    calc _ ≤ ENNReal.ofReal (Real.exp (t * θ ^ 2)) *
          canonicalLaw ν π t {h | ENNReal.ofReal (Real.exp (t * θ ^ 2)) ≤ f h} := by
          gcongr
      _ ≤ _ := hM
      _ ≤ _ := lintegral_exp_signedSum_le ν π h0 h1 θ t
  have hone : ENNReal.ofReal (Real.exp (-(t * θ ^ 2))) *
      ENNReal.ofReal (Real.exp (t * θ ^ 2)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp
  calc canonicalLaw ν π t {h | θ * signedSum h ≤ 0}
      = ENNReal.ofReal (Real.exp (-(t * θ ^ 2))) *
          (ENNReal.ofReal (Real.exp (t * θ ^ 2)) *
            canonicalLaw ν π t {h | θ * signedSum h ≤ 0}) := by
        rw [← mul_assoc, hone, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-(t * θ ^ 2))) * ENNReal.ofReal (Real.exp (t * θ ^ 2 / 2)) := by
        gcongr
    _ = ENNReal.ofReal (Real.exp (-(t * θ ^ 2 / 2))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        ring

-- For means `θ` and `-θ`, the regret is `2|θ|` times the expected number of pulls of the worse
-- arm, the sum over the rounds of the expected chance that the policy pulls it.
private theorem regret_oppositeMeans (ν : StochasticBandit 2) (π : Policy 2) {θ : ℝ}
    (hν : ν.HasFiniteMeans) (hm0 : ν.mean 0 = θ) (hm1 : ν.mean 1 = -θ) (n : ℕ) :
    regret ν π n = 2 * |θ| * (∑ t : Fin n,
      ∫⁻ h, π.kernel t h {if 0 < θ then 1 else 0} ∂canonicalLaw ν π t).toReal := by
  have hT : ∀ i : Fin 2, ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν π n =
      (∑ t : Fin n, ∫⁻ h, π.kernel t h {i} ∂canonicalLaw ν π t).toReal := by
    intro i
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun h => Nat.cast_nonneg _)
      ((measurable_of_countable _).comp (measurable_pullCount i)).aestronglyMeasurable]
    simp_rw [ENNReal.ofReal_natCast]
    rw [lintegral_pullCount_eq_sum_policy_singleton]
  rcases lt_trichotomy θ 0 with hθ | rfl | hθ
  · rw [GaussianCommitComparison.regret_two_eq ν π n 1 0 (by rw [hm0, hm1]; linarith) hν,
      hm0, hm1, hT, abs_of_neg hθ]
    simp only [show ¬ 0 < θ by linarith, ↓reduceIte]
    ring
  · have hmax : ν.maxMean = 0 := le_antisymm (Finset.sup'_le _ _ fun i _ => by
        fin_cases i
        · simp [hm0]
        · simp [hm1]) (by simpa [hm0] using ν.mean_le_maxMean 0)
    rw [regret_eq_sum_sub_mul_integral_pullCount ν π hν n, Fin.sum_univ_two, hmax, hm0, hm1]
    simp
  · rw [GaussianCommitComparison.regret_two_eq ν π n 0 1 (by rw [hm0, hm1]; linarith) hν,
      hm0, hm1, hT, abs_of_pos hθ]
    simp only [hθ, ↓reduceIte]
    ring

-- A geometric sum: `∑_{t<n} exp (-t c) ≤ 1 + 1/c` for `c > 0`.
private theorem sum_exp_neg_le {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ∑ t ∈ range n, Real.exp (-(t * c)) ≤ 1 + 1 / c := by
  set r := Real.exp (-c)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    have := Real.exp_lt_exp.2 (show -c < 0 by linarith)
    rwa [Real.exp_zero] at this
  have e : ∀ t : ℕ, Real.exp (-(t * c)) = r ^ t := fun t => by
    rw [← Real.exp_nat_mul]
    ring_nf
  simp_rw [e]
  have hgeom := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hr0 hr1
  rw [← Finset.range_eq_Ico, pow_zero] at hgeom
  refine hgeom.trans ?_
  have hrc : r * (1 + c) ≤ 1 := by
    have h1 := Real.add_one_le_exp c
    have h2 : r * Real.exp c = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  rw [div_le_iff₀ (by linarith)]
  field_simp
  nlinarith

/-- **The sign of the signed sum gives bounded regret on two arms with opposite means.** Let a
two-armed bandit have reward laws $P_0$ and $P_1$ on $\mathbb R$ and let $\theta \in \mathbb R$ be
such that $P_0$ has mean $\theta$, $P_1$ has mean $-\theta$, and the centred rewards are
sub-Gaussian with variance factor $1$:
$\int e^{\lambda (x - \theta)} \, dP_0(x) \le e^{\lambda^2/2}$ and
$\int e^{\lambda (x + \theta)} \, dP_1(x) \le e^{\lambda^2/2}$ for every real $\lambda$. After $t$
rounds, let $S_t$ be the sum of the rewards received from arm $0$ minus the sum of the rewards
received from arm $1$, and consider the rule that plays arm $0$ in round $t + 1$ if $S_t \ge 0$ and
arm $1$ otherwise. Then for every $n$ its regret after $n$ rounds, $n$ times the larger mean minus
the expected sum of the rewards, satisfies
$$R_n \le 2|\theta| \sum_{t=0}^{n-1} e^{-t\theta^2/2},$$
and the right-hand side is at most $2|\theta| + 4/|\theta|$ if $\theta \ne 0$.

Source: derived here. Background: [T. Lattimore and R. Munos, *Bounded regret for finite-armed
structured bandits*, Advances in Neural Information Processing Systems 27, 2014]
[lattimore2014bounded] (read: Theorem 3 and item (a) after Figure 2, which give regret
$O(\log(1/|\theta|)/|\theta|)$ for their algorithm UCB-S on this bandit). -/
theorem oppositeMeans_regret_le (ν : StochasticBandit 2) (π : Policy 2) (θ : ℝ)
    (h0 : HasSubgaussianMGF (fun x => x - θ) 1 (ν.law 0))
    (h1 : HasSubgaussianMGF (fun x => x + θ) 1 (ν.law 1))
    (hπ : ∀ t (h : History 2 t), π.kernel t h =
      Measure.dirac (if 0 ≤ ∑ s, (if (h s).1 = 0 then (h s).2 else -(h s).2) then 0 else 1))
    (n : ℕ) :
    regret ν π n ≤ 2 * |θ| * ∑ t ∈ range n, Real.exp (-(t * θ ^ 2 / 2)) ∧
      2 * |θ| * ∑ t ∈ range n, Real.exp (-(t * θ ^ 2 / 2)) ≤ 2 * |θ| + 4 / |θ| := by
  -- The means.
  have hi0 : Integrable (fun x : ℝ => x) (ν.law 0) :=
    (h0.integrable.add (integrable_const θ)).congr (ae_of_all _ fun x => by simp)
  have hi1 : Integrable (fun x : ℝ => x) (ν.law 1) :=
    (h1.integrable.sub (integrable_const θ)).congr (ae_of_all _ fun x => by simp)
  have hν : ν.HasFiniteMeans := fun i => by fin_cases i; exacts [hi0, hi1]
  have hm0 : ν.mean 0 = θ := by
    have := h0.integral_eq_zero
    rw [integral_sub hi0 (integrable_const θ)] at this
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this
    rw [StochasticBandit.mean]
    linarith
  have hm1 : ν.mean 1 = -θ := by
    have := h1.integral_eq_zero
    rw [integral_add hi1 (integrable_const θ)] at this
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this
    rw [StochasticBandit.mean]
    linarith
  refine ⟨?_, ?_⟩
  · rw [regret_oppositeMeans ν π hν hm0 hm1 n]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set w : Fin 2 := if 0 < θ then 1 else 0
    -- The rule plays the worse arm only where `θ S_t ≤ 0`.
    have hchoice : ∀ {t : ℕ} (h : History 2 t),
        (if 0 ≤ ∑ s, (if (h s).1 = 0 then (h s).2 else -(h s).2) then (0 : Fin 2) else 1) = w →
          θ * signedSum h ≤ 0 := by
      intro t h hw
      change (if 0 ≤ signedSum h then (0 : Fin 2) else 1) = w at hw
      simp only [w] at hw
      split_ifs at hw with h1' h2'
      · exact absurd hw (by decide)
      · nlinarith
      · nlinarith
      · exact absurd hw (by decide)
    have hround : ∀ t : ℕ, ∫⁻ h, π.kernel t h {w} ∂canonicalLaw ν π t ≤
        ENNReal.ofReal (Real.exp (-(t * θ ^ 2 / 2))) := by
      intro t
      refine le_trans ?_ (measure_signedSum_le ν π h0 h1 t)
      calc ∫⁻ h, π.kernel t h {w} ∂canonicalLaw ν π t
          ≤ ∫⁻ h, {h : History 2 t | θ * signedSum h ≤ 0}.indicator 1 h ∂canonicalLaw ν π t := by
            refine lintegral_mono fun h => ?_
            rw [hπ t h, Measure.dirac_apply]
            set g : Fin 2 := if 0 ≤ ∑ s, (if (h s).1 = 0 then (h s).2 else -(h s).2) then 0
              else 1 with hg
            by_cases hw : g = w
            · rw [Set.indicator_of_mem (show h ∈ {h : History 2 t | θ * signedSum h ≤ 0} from
                hchoice h hw), Set.indicator_of_mem (show g ∈ ({w} : Set (Fin 2)) from hw)]
              exact le_rfl
            · rw [Set.indicator_of_notMem (show g ∉ ({w} : Set (Fin 2)) from hw)]
              exact zero_le
        _ = canonicalLaw ν π t {h | θ * signedSum h ≤ 0} :=
            lintegral_indicator_one (measurableSet_le (measurable_const.mul
              (measurable_signedSum t)) measurable_const)
    refine ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun t _ => (Real.exp_pos _).le) ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun t _ => (Real.exp_pos _).le,
      ← Fin.sum_univ_eq_sum_range (fun t => ENNReal.ofReal (Real.exp (-(t * θ ^ 2 / 2))))]
    exact Finset.sum_le_sum fun t _ => hround t
  · rcases eq_or_ne θ 0 with hθ | hθ
    · simp [hθ]
    · have hc : 0 < θ ^ 2 / 2 := by positivity
      have hs := sum_exp_neg_le hc n
      have habs : 0 < |θ| := abs_pos.2 hθ
      calc 2 * |θ| * ∑ t ∈ range n, Real.exp (-(t * θ ^ 2 / 2))
          = 2 * |θ| * ∑ t ∈ range n, Real.exp (-(t * (θ ^ 2 / 2))) := by
            congr 1; refine Finset.sum_congr rfl fun t _ => ?_; ring_nf
        _ ≤ 2 * |θ| * (1 + 1 / (θ ^ 2 / 2)) := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 2 * |θ| + 4 / |θ| := by
            rw [← sq_abs θ]
            field_simp
            ring

-- A Gaussian bandit with variance `1` has finite means, equal to the means of its laws.
private theorem gaussian_means (ν : StochasticBandit 2) {a b : ℝ}
    (hν : ν.law 0 = gaussianReal a 1 ∧ ν.law 1 = gaussianReal b 1) :
    ν.HasFiniteMeans ∧ ν.mean 0 = a ∧ ν.mean 1 = b := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [hν.1]; exact memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
    · rw [hν.2]; exact memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  · rw [StochasticBandit.mean, hν.1]; exact integral_id_gaussianReal
  · rw [StochasticBandit.mean, hν.2]; exact integral_id_gaussianReal

-- The relative entropy of the laws of `t` rounds is `2 t θ²` between the Gaussian bandits with
-- means `(θ, -θ)` and `(-θ, θ)`: each round contributes `(2θ)² / 2`, whatever the arm.
private theorem klDiv_oppositeMeans (ν ν' : StochasticBandit 2) (π : Policy 2) (θ : ℝ)
    (hν : ν.law 0 = gaussianReal θ 1 ∧ ν.law 1 = gaussianReal (-θ) 1)
    (hν' : ν'.law 0 = gaussianReal (-θ) 1 ∧ ν'.law 1 = gaussianReal θ 1) (t : ℕ) :
    klDiv (canonicalLaw ν π t) (canonicalLaw ν' π t) = ENNReal.ofReal (2 * t * θ ^ 2) := by
  obtain ⟨hdec, -⟩ := klDiv_canonicalLaw_eq_sum ν ν' π t
  have hkl : ∀ i, klDiv (ν.law i) (ν'.law i) = ENNReal.ofReal (2 * θ ^ 2) := by
    intro i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [hν.1, hν'.1,
        MathlibExt.InformationTheory.ScalarGaussianKL.klDiv_gaussianReal_same_variance _ _ _
          one_pos]
      congr 1
      push_cast
      ring
    · rw [hν.2, hν'.2,
        MathlibExt.InformationTheory.ScalarGaussianKL.klDiv_gaussianReal_same_variance _ _ _
          one_pos]
      congr 1
      push_cast
      ring
  have hone : ∀ s : Fin t, ∑ i : Fin 2, canonicalLaw ν π t {h | (h s).1 = i} = 1 := by
    intro s
    have hs : MeasurableSet {h : History 2 t | (h s).1 = 0} :=
      (measurable_pi_apply s).fst (measurableSet_singleton 0)
    have hc : {h : History 2 t | (h s).1 = 1} = {h | (h s).1 = 0}ᶜ := by
      ext h
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      obtain ⟨a, ha⟩ : ∃ a, (h s).1 = a := ⟨_, rfl⟩
      rw [ha]
      fin_cases a <;> simp
    rw [Fin.sum_univ_two, hc, measure_add_measure_compl hs, measure_univ]
  rw [hdec]
  simp_rw [hkl]
  rw [← Finset.sum_mul, Finset.sum_comm]
  simp_rw [hone]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

-- Bretagnolle–Huber for round `t + 1`: arm `1` under the first bandit or arm `0` under the
-- second has total expected chance at least `exp (-D) / 2`, where `D` is the relative entropy of
-- the laws of the first `t` rounds; the arm itself is drawn from the same kernel.
private theorem lintegral_kernel_add_ge (ν ν' : StochasticBandit 2) (π : Policy 2) (t : ℕ) :
    2⁻¹ * EReal.exp (-(klDiv (canonicalLaw ν π t) (canonicalLaw ν' π t) : EReal)) ≤
      ∫⁻ h, π.kernel t h {1} ∂canonicalLaw ν π t +
        ∫⁻ h, π.kernel t h {0} ∂canonicalLaw ν' π t := by
  have hA : MeasurableSet {p : History 2 t × Fin 2 | p.2 = 1} :=
    measurable_snd (measurableSet_singleton 1)
  have e1 : ∫⁻ h, π.kernel t h {1} ∂canonicalLaw ν π t =
      (canonicalLaw ν π t ⊗ₘ π.kernel t) {p | p.2 = 1} := (Measure.compProd_apply hA).symm
  have e0 : ∫⁻ h, π.kernel t h {0} ∂canonicalLaw ν' π t =
      (canonicalLaw ν' π t ⊗ₘ π.kernel t) {p | p.2 = 0} :=
    (Measure.compProd_apply (measurable_snd (measurableSet_singleton 0))).symm
  have hc : {p : History 2 t × Fin 2 | p.2 = 0} = {p : History 2 t × Fin 2 | p.2 = 1}ᶜ := by
    ext ⟨h, a⟩
    fin_cases a <;> simp
  rw [e1, e0, hc, ← klDiv_compProd_left (canonicalLaw ν π t) (canonicalLaw ν' π t) (π.kernel t)]
  exact inv_two_mul_exp_neg_klDiv_le_measure_add_measure_compl _ _ hA

-- The expected chance of an arm is at most `1`.
private theorem lintegral_kernel_le_one (π : Policy 2) {t : ℕ} (μ : Measure (History 2 t))
    [IsProbabilityMeasure μ] (i : Fin 2) : ∫⁻ h, π.kernel t h {i} ∂μ ≤ 1 :=
  (lintegral_mono fun _ => prob_le_one).trans (by simp)

-- The lower bound for `θ > 0`: the two regrets add up to at least `θ ∑_{t<n} exp (-2tθ²)`.
private theorem regret_add_ge (π : Policy 2) {θ : ℝ} (hθ : 0 < θ) (ν ν' : StochasticBandit 2)
    (hν : ν.law 0 = gaussianReal θ 1 ∧ ν.law 1 = gaussianReal (-θ) 1)
    (hν' : ν'.law 0 = gaussianReal (-θ) 1 ∧ ν'.law 1 = gaussianReal θ 1) (n : ℕ) :
    θ * ∑ t ∈ range n, Real.exp (-(2 * t * θ ^ 2)) ≤ regret ν π n + regret ν' π n := by
  obtain ⟨hf, hm0, hm1⟩ := gaussian_means ν hν
  obtain ⟨hf', hm0', hm1'⟩ := gaussian_means ν' hν'
  rw [regret_oppositeMeans ν π hf hm0 hm1 n,
    regret_oppositeMeans ν' π hf' hm0' (by rw [hm1', neg_neg]) n]
  simp only [abs_of_pos hθ, abs_neg, hθ, show ¬ 0 < -θ by linarith, ↓reduceIte]
  set a : ℕ → ℝ≥0∞ := fun t => ∫⁻ h, π.kernel t h {1} ∂canonicalLaw ν π t
  set b : ℕ → ℝ≥0∞ := fun t => ∫⁻ h, π.kernel t h {0} ∂canonicalLaw ν' π t
  have hpt : ∀ t : ℕ, ENNReal.ofReal (2⁻¹ * Real.exp (-(2 * t * θ ^ 2))) ≤ a t + b t := by
    intro t
    have h := lintegral_kernel_add_ge ν ν' π t
    have hD := klDiv_oppositeMeans ν ν' π θ hν hν' t
    have hD_ne : klDiv (canonicalLaw ν π t) (canonicalLaw ν' π t) ≠ ∞ := by
      rw [hD]; exact ENNReal.ofReal_ne_top
    rw [← EReal.coe_ennreal_toReal hD_ne, ← EReal.coe_neg, EReal.exp_coe, hD,
      ENNReal.toReal_ofReal (by positivity)] at h
    rwa [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]
  have hA : ∑ t : Fin n, a t ≠ ∞ := ENNReal.sum_ne_top.2 fun t _ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (lintegral_kernel_le_one π _ 1)
  have hB : ∑ t : Fin n, b t ≠ ∞ := ENNReal.sum_ne_top.2 fun t _ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (lintegral_kernel_le_one π _ 0)
  have hsum : ∑ t : Fin n, 2⁻¹ * Real.exp (-(2 * (t : ℕ) * θ ^ 2)) ≤
      (∑ t : Fin n, a t).toReal + (∑ t : Fin n, b t).toReal := by
    have h := Finset.sum_le_sum (s := (univ : Finset (Fin n))) fun t _ => hpt t
    rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => by positivity, Finset.sum_add_distrib] at h
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA, hB⟩) h
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun t _ => by positivity),
      ENNReal.toReal_add hA hB] at h2
  rw [← Fin.sum_univ_eq_sum_range (fun t => Real.exp (-(2 * t * θ ^ 2)))]
  calc θ * ∑ t : Fin n, Real.exp (-(2 * (t : ℕ) * θ ^ 2))
      = 2 * θ * ∑ t : Fin n, 2⁻¹ * Real.exp (-(2 * (t : ℕ) * θ ^ 2)) := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ 2 * θ * ((∑ t : Fin n, a t).toReal + (∑ t : Fin n, b t).toReal) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- **On two arms with opposite means, every policy has regret of order $1/|\theta|$ for one of the
two signs.** Let $\theta \in \mathbb R$, let $\nu_\theta$ be the two-armed bandit whose arm $0$ has
the Gaussian law $\mathcal N(\theta, 1)$ and whose arm $1$ has the law $\mathcal N(-\theta, 1)$, and
let $\nu_{-\theta}$ be the bandit with the two laws exchanged. For a policy, which chooses the arm
of each round from the arms and rewards of the earlier rounds, possibly at random, let $R_n(\nu)$ be
its regret after $n$ rounds on $\nu$: $n$ times the larger mean minus the expected sum of the
rewards. Then for every policy and every $n$,
$$\max(R_n(\nu_\theta), R_n(\nu_{-\theta})) \ge \frac{|\theta|}{2}
  \sum_{t=0}^{n-1} e^{-2t\theta^2} \ge \frac{1 - e^{-2n\theta^2}}{4|\theta|},$$
the last term being read as $0$ when $\theta = 0$.

Source: [S. Bubeck, V. Perchet and P. Rigollet, *Bounded regret in stochastic multi-armed bandits*,
Proceedings of the 26th Annual Conference on Learning Theory, 2013][bubeck2013bounded] (read: Lemma
4 and Theorem 5 with its proof, p. 8, for the means $0$ and $-\Delta$ with observations of both
arms), and [T. Lattimore and R. Munos, *Bounded regret for finite-armed structured bandits*,
Advances in Neural Information Processing Systems 27, 2014][lattimore2014bounded] (read: Theorem 8
and its proof, p. 7), whose argument is followed here. Theorem 8 there states that the maximum is at
least $1/(8\theta)$ for $\theta > 0$ and $n$ large enough, which follows from the bound here; in its
proof the relative entropy of one round is taken as $4\theta^2$ instead of $2\theta^2$. Theorem 5
there states the bound $1/(4\Delta)$ for every $n \ge 1$, while the sum in its proof is below
$1/(4\Delta)$ for every $n$; the bound is therefore kept here as a sum. Derived here: the relative
entropy $2t\theta^2$ of the laws of $t$ rounds and the bound for every $n$. -/
theorem oppositeMeans_regret_ge (π : Policy 2) (θ : ℝ) (ν ν' : StochasticBandit 2)
    (hν : ν.law 0 = gaussianReal θ 1 ∧ ν.law 1 = gaussianReal (-θ) 1)
    (hν' : ν'.law 0 = gaussianReal (-θ) 1 ∧ ν'.law 1 = gaussianReal θ 1) (n : ℕ) :
    |θ| / 2 * ∑ t ∈ range n, Real.exp (-(2 * t * θ ^ 2)) ≤ max (regret ν π n) (regret ν' π n) ∧
      (1 - Real.exp (-(2 * n * θ ^ 2))) / (4 * |θ|) ≤
        |θ| / 2 * ∑ t ∈ range n, Real.exp (-(2 * t * θ ^ 2)) := by
  refine ⟨?_, ?_⟩
  · have hsum : |θ| * ∑ t ∈ range n, Real.exp (-(2 * t * θ ^ 2)) ≤
        regret ν π n + regret ν' π n := by
      rcases lt_trichotomy θ 0 with hθ | hθ | hθ
      · have h := regret_add_ge π (neg_pos.2 hθ) ν' ν ⟨hν'.1, by rw [neg_neg]; exact hν'.2⟩
          ⟨by rw [neg_neg]; exact hν.1, hν.2⟩ n
        rw [abs_of_neg hθ, add_comm]
        simpa only [neg_sq] using h
      · subst hθ
        simp only [abs_zero, zero_mul]
        exact add_nonneg (regret_nonneg ν π (gaussian_means ν hν).1 n)
          (regret_nonneg ν' π (gaussian_means ν' hν').1 n)
      · rw [abs_of_pos hθ]
        exact regret_add_ge π hθ ν ν' hν hν' n
    have hmax : (regret ν π n + regret ν' π n) / 2 ≤ max (regret ν π n) (regret ν' π n) := by
      rcases le_total (regret ν π n) (regret ν' π n) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    calc |θ| / 2 * ∑ t ∈ range n, Real.exp (-(2 * t * θ ^ 2))
        = (|θ| * ∑ t ∈ range n, Real.exp (-(2 * t * θ ^ 2))) / 2 := by ring
      _ ≤ (regret ν π n + regret ν' π n) / 2 := by gcongr
      _ ≤ _ := hmax
  · rcases eq_or_ne θ 0 with hθ | hθ
    · simp [hθ]
    · set r := Real.exp (-(2 * θ ^ 2))
      have hθ2 : 0 < θ ^ 2 := by positivity
      have hr0 : 0 ≤ r := (Real.exp_pos _).le
      have hr1 : r < 1 := by
        have := Real.exp_lt_exp.2 (show -(2 * θ ^ 2) < 0 by linarith)
        rwa [Real.exp_zero] at this
      have hlin : 1 - r ≤ 2 * θ ^ 2 := by
        have := Real.add_one_le_exp (-(2 * θ ^ 2))
        linarith
      have e : ∀ t : ℕ, Real.exp (-(2 * t * θ ^ 2)) = r ^ t := fun t => by
        rw [← Real.exp_nat_mul]
        ring_nf
      simp_rw [e]
      have hrn : r ^ n ≤ 1 := pow_le_one₀ hr0 hr1.le
      have hgeom : ∑ t ∈ range n, r ^ t = (1 - r ^ n) / (1 - r) := by
        rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq]
        ring_nf
      rw [hgeom]
      have hq : (1 - r ^ n) / (2 * θ ^ 2) ≤ (1 - r ^ n) / (1 - r) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) hlin
      have habs : 0 < |θ| := abs_pos.2 hθ
      calc (1 - r ^ n) / (4 * |θ|) = |θ| / 2 * ((1 - r ^ n) / (2 * θ ^ 2)) := by
            rw [← sq_abs θ]
            field_simp
            ring
        _ ≤ |θ| / 2 * ((1 - r ^ n) / (1 - r)) := by gcongr

end Cslib.MachineLearning.Bandit
