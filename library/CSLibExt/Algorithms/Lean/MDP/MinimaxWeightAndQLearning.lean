/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.OffPolicyDensityRatio
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Minimax weight and Q-function learning bound the error of off-policy evaluation

Off-policy evaluation estimates the normalized return $R_\pi = (1 - \gamma) \sum_s \mu(s) V^\pi(s)$
of a target policy $\pi$ in a finite Markov decision process, from an initial law $\mu$ and data
collected otherwise: a law $d$ on state-action pairs, with next states drawn from the transition law
and rewards of conditional mean $r(s, a)$. Minimax weight learning fits a weight function $w$, whose
estimate is $R_{\mathrm w}[w] = \sum_{(s, a)} d(s, a) w(s, a) r(s, a)$, by making small the losses
$L_{\mathrm w}(w, f)$ over a class $\mathcal F$ of discriminators $f$. Minimax Q-function learning
fits a function $q$, whose estimate is $R_{\mathrm q}[q] = (1 - \gamma) \sum_s \mu(s) q(s, \pi)$, by
making small the losses $L_{\mathrm q}(q, g)$ over a class $\mathcal G$ of weights $g$. Here
$q(s, \pi) = \sum_a \pi(s, a) q(s, a)$. The identities and bounds hold for any real weights $\mu$
and $d$ in place of these laws; $R_\pi$ is a normalized return when $\mu$ is a law.

Both losses are linear in the discriminator, and the weight loss vanishes at the discounted
state-action density ratio $w_{\pi/d}$ under coverage. More useful,
$L_{\mathrm w}(w, Q^\pi) = R_\pi - R_{\mathrm w}[w]$ for every $w$, and under coverage
$L_{\mathrm q}(q, w_{\pi/d}) = R_\pi - R_{\mathrm q}[q]$ for every $q$. So if $Q^\pi$ lies in the
convex hull of $\mathcal F$, the error of any $w$ is at most
$\sup_{f \in \mathcal F} |L_{\mathrm w}(w, f)|$, and the minimax estimator has the smallest such
guarantee over its class; symmetrically for $q$ when $w_{\pi/d}$ lies in the convex hull of
$\mathcal G$.

* `weightLoss`, `weightValue`, `qLoss`, `qValueEstimate`, their sample forms and `worstSq`: the
  two methods.
* `weightLoss_qValue`, `weightLoss_offPolicyDensityRatio`, `qLoss_offPolicyDensityRatio`: the
  identities behind them.
* `abs_sub_weightValue_le`, `abs_sub_qValueEstimate_le` and their `_of_isMinOn` forms: the error
  bounds, for every candidate and for the minimax estimators.
* `combinedEstimate`, with `combinedEstimate_qValue`, `combinedEstimate_offPolicyDensityRatio` and
  two error bounds: the estimate that adds the weighted Bellman residuals of $q$ to
  $R_{\mathrm q}[q]$; it is exact at $q = Q^\pi$, and under coverage at $w = w_{\pi/d}$.

## References

* M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy
  Evaluation*, ICML, PMLR 119, 2020.
-/

@[expose] public section

open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision.MinimaxLearning

open Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A]

/-- **Average of a function under a policy.** For a policy $\pi$ that gives each state $s$ the
weights $\pi(s, a)$ on finitely many actions and a function $f$ of state-action pairs, the number
$f(s, \pi) = \sum_a \pi(s, a) f(s, a)$.

Source: introduced here, as notation; M. Uehara, J. Huang and N. Jiang, *Minimax Weight and
Q-Function Learning for Off-Policy Evaluation*, ICML 2020, §4, in substance. -/
noncomputable def policyAverage (π : S → A → ℝ) (f : S × A → ℝ) (s : S) : ℝ :=
  ∑ a, π s a * f (s, a)

/-- **Loss of minimax weight learning.** For a finite Markov decision process with transition
probabilities $P(s' \mid s, a)$, a discount $\gamma$, a target policy $\pi$, initial weights $\mu$,
data weights $d$ on state-action pairs, a weight function $w$ and a discriminator $f$, the number
$$
L_{\mathrm w}(w, f) = \sum_{(s, a)} d(s, a)
  \Bigl(\gamma w(s, a) \sum_{s'} P(s' \mid s, a) f(s', \pi) - w(s, a) f(s, a)\Bigr)
  + (1 - \gamma) \sum_s \mu(s) f(s, \pi),
$$
the population loss for tuples $(s, a, r, s')$ drawn from $d$ and the transition law, when $d$ is a
probability law.

Source: M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy
Evaluation*, ICML, PMLR 119, 2020, §4, equations (5)–(10), in substance. -/
noncomputable def weightLoss (M : MDP S A ℝ) (γ : ℝ) (π : S → A → ℝ) (μ : S → ℝ)
    (d : S × A → ℝ) (w f : S × A → ℝ) : ℝ :=
  ∑ p, d p * (γ * w p * ∑ s', M.prob p.1 p.2 s' * policyAverage π f s' - w p * f p) +
    (1 - γ) * ∑ s, μ s * policyAverage π f s

/-- **Estimate of minimax weight learning.** For a finite Markov decision process with mean rewards
$r(s, a)$, data weights $d$ on state-action pairs and a weight function $w$, the number
$R_{\mathrm w}[w] = \sum_{(s, a)} d(s, a) w(s, a) r(s, a)$.

Source: M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy
Evaluation*, ICML 2020, §4, in substance. -/
noncomputable def weightValue (M : MDP S A ℝ) (d : S × A → ℝ) (w : S × A → ℝ) : ℝ :=
  ∑ p, d p * w p * M.reward p.1 p.2

/-- **Sample loss of minimax weight learning.** For a discount $\gamma$, a target policy $\pi$,
initial weights $\mu$, $n$ tuples $(s_i, a_i, r_i, s'_i)$, a weight function $w$ and a discriminator
$f$, the number
$$
L_{\mathrm w, n}(w, f) =
  \frac1n \sum_{i < n} \bigl(\gamma w(s_i, a_i) f(s'_i, \pi) - w(s_i, a_i) f(s_i, a_i)\bigr)
  + (1 - \gamma) \sum_s \mu(s) f(s, \pi),
$$
the term in $\mu$ being computed exactly; it is $0$ divided by $0$ in the first term when $n = 0$.

Source: M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy
Evaluation*, ICML 2020, §4, in substance. -/
noncomputable def weightLossEmp {n : ℕ} (γ : ℝ) (π : S → A → ℝ) (μ : S → ℝ)
    (D : Fin n → (S × A) × ℝ × S) (w f : S × A → ℝ) : ℝ :=
  (∑ i, (γ * w (D i).1 * policyAverage π f (D i).2.2 - w (D i).1 * f (D i).1)) / n +
    (1 - γ) * ∑ s, μ s * policyAverage π f s

/-- **Sample estimate of minimax weight learning.** For $n$ tuples $(s_i, a_i, r_i, s'_i)$ and a
weight function $w$, the number $R_{\mathrm w, n}[w] = \frac1n \sum_{i < n} w(s_i, a_i) r_i$.

Source: M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy
Evaluation*, ICML 2020, §4, in substance. -/
noncomputable def weightValueEmp {n : ℕ} (D : Fin n → (S × A) × ℝ × S) (w : S × A → ℝ) : ℝ :=
  (∑ i, w (D i).1 * (D i).2.1) / n

/-- **Loss of minimax Q-function learning.** For a finite Markov decision process with mean rewards
$r(s, a)$ and transition probabilities $P(s' \mid s, a)$, a discount $\gamma$, a target policy
$\pi$, data weights $d$ on state-action pairs, a function $q$ and a weight $g$, the number
$$
L_{\mathrm q}(q, g) = \sum_{(s, a)} d(s, a) g(s, a)
  \Bigl(r(s, a) + \gamma \sum_{s'} P(s' \mid s, a) q(s', \pi) - q(s, a)\Bigr),
$$
the population loss for tuples $(s, a, r, s')$ drawn from $d$ and the transition law, when $d$ is a
probability law.

Source: M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy
Evaluation*, ICML, PMLR 119, 2020, §5, equation (12), in substance. -/
noncomputable def qLoss (M : MDP S A ℝ) (γ : ℝ) (π : S → A → ℝ) (d : S × A → ℝ)
    (q g : S × A → ℝ) : ℝ :=
  ∑ p, d p * g p *
    (M.reward p.1 p.2 + γ * ∑ s', M.prob p.1 p.2 s' * policyAverage π q s' - q p)

/-- **Estimate of minimax Q-function learning.** For a discount $\gamma$, a target policy $\pi$,
initial weights $\mu$ and a function $q$ of state-action pairs, the number
$R_{\mathrm q}[q] = (1 - \gamma) \sum_s \mu(s) q(s, \pi)$.

Source: M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy
Evaluation*, ICML 2020, §5, in substance. -/
noncomputable def qValueEstimate (γ : ℝ) (π : S → A → ℝ) (μ : S → ℝ) (q : S × A → ℝ) : ℝ :=
  (1 - γ) * ∑ s, μ s * policyAverage π q s

/-- **Sample loss of minimax Q-function learning.** For a discount $\gamma$, a target policy $\pi$,
$n$ tuples $(s_i, a_i, r_i, s'_i)$, a function $q$ and a weight $g$, the number
$$
L_{\mathrm q, n}(q, g) =
  \frac1n \sum_{i < n} g(s_i, a_i) \bigl(r_i + \gamma q(s'_i, \pi) - q(s_i, a_i)\bigr).
$$

Source: M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy
Evaluation*, ICML 2020, §5, in substance. -/
noncomputable def qLossEmp {n : ℕ} (γ : ℝ) (π : S → A → ℝ) (D : Fin n → (S × A) × ℝ × S)
    (q g : S × A → ℝ) : ℝ :=
  (∑ i, g (D i).1 * ((D i).2.1 + γ * policyAverage π q (D i).2.2 - q (D i).1)) / n

/-- **Combined estimate of a weight function and a Q-function.** For a finite Markov decision
process with mean rewards $r(s, a)$ and transition probabilities $P(s' \mid s, a)$, a discount
$\gamma$, a target policy $\pi$, initial weights $\mu$, data weights $d$ on state-action pairs, a
weight function $w$ and a function $q$, the estimate of $q$ plus its weighted Bellman residuals,
that is $R_{\mathrm q}[q] + L_{\mathrm q}(q, w)$.

Source: M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy
Evaluation*, ICML 2020, in substance. -/
noncomputable def combinedEstimate (M : MDP S A ℝ) (γ : ℝ) (π : S → A → ℝ) (μ : S → ℝ)
    (d : S × A → ℝ) (w q : S × A → ℝ) : ℝ :=
  qValueEstimate γ π μ q + qLoss M γ π d q w

/-- **Worst squared violation over a class.** For a loss $L(a, f)$ and a set $\mathcal F$ of
discriminators, the number $\sup_{f \in \mathcal F} L(a, f)^2$ in $[0, \infty]$, possibly infinite.
With the weight loss it is the criterion $\Phi(w)$ of minimax weight learning, with the Q-function
loss the criterion $\Psi(q)$; the estimators are the minimizers over a class.

Source: M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy
Evaluation*, ICML 2020, §4 and §5, which write the maximum, in substance. -/
noncomputable def worstSq {α β : Type*} (L : α → β → ℝ) (F : Set β) (a : α) : ℝ≥0∞ :=
  ⨆ f ∈ F, ENNReal.ofReal (L a f ^ 2)

-- the supremum of the squares is the square of the supremum of the absolute values
private theorem worstSq_eq {α β : Type*} (L : α → β → ℝ) (F : Set β) (a : α) :
    worstSq L F a = (⨆ f ∈ F, ENNReal.ofReal |L a f|) ^ 2 := by
  have hsq : ∀ f, ENNReal.ofReal (L a f ^ 2) = ENNReal.ofReal |L a f| ^ 2 := fun f => by
    rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  apply le_antisymm
  · refine iSup₂_le fun f hf => ?_
    rw [hsq]
    exact pow_le_pow_left' (le_iSup₂ (f := fun f _ => ENNReal.ofReal |L a f|) f hf) 2
  · set T := worstSq L F a
    have hle : (⨆ f ∈ F, ENNReal.ofReal |L a f|) ≤ T ^ ((2 : ℕ)⁻¹ : ℝ) := by
      refine iSup₂_le fun f hf => ?_
      rw [← ENNReal.pow_rpow_inv_natCast two_ne_zero (ENNReal.ofReal |L a f|), ← hsq]
      exact ENNReal.rpow_le_rpow (le_iSup₂ (f := fun f _ => ENNReal.ofReal (L a f ^ 2)) f hf)
        (by positivity)
    calc (⨆ f ∈ F, ENNReal.ofReal |L a f|) ^ 2 ≤ (T ^ ((2 : ℕ)⁻¹ : ℝ)) ^ 2 :=
          pow_le_pow_left' hle 2
      _ = T := ENNReal.rpow_inv_natCast_pow two_ne_zero T

-- a linear functional is bounded on the convex hull of a set by its supremum on the set
private theorem ofReal_abs_le_of_mem_convexHull {β : Type*} [AddCommGroup β] [Module ℝ β]
    {L : β → ℝ} (hadd : ∀ f g, L (f + g) = L f + L g) (hsmul : ∀ (c : ℝ) f, L (c • f) = c * L f)
    {F : Set β} {c : β} (hc : c ∈ convexHull ℝ F) :
    ENNReal.ofReal |L c| ≤ ⨆ f ∈ F, ENNReal.ofReal |L f| := by
  set B := ⨆ f ∈ F, ENNReal.ofReal |L f|
  rcases eq_or_ne B ⊤ with hB | hB
  · rw [hB]; exact le_top
  have hK : Convex ℝ {g | |L g| ≤ B.toReal} := by
    intro g hg h hh a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hg hh ⊢
    rw [hadd, hsmul, hsmul]
    calc |a * L g + b * L h| ≤ a * |L g| + b * |L h| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * B.toReal + b * B.toReal := by gcongr
      _ = B.toReal := by rw [← add_mul, hab, one_mul]
  have hF : F ⊆ {g | |L g| ≤ B.toReal} := fun f hf => by
    simp only [Set.mem_ofPred_eq]
    exact (ENNReal.ofReal_le_iff_le_toReal hB).1
      (le_iSup₂ (f := fun f _ => ENNReal.ofReal |L f|) f hf)
  exact (ENNReal.ofReal_le_iff_le_toReal hB).2 (convexHull_min hF hK hc)

omit [Fintype S] in
-- the policy average is linear
private theorem policyAverage_add (π : S → A → ℝ) (f g : S × A → ℝ) (s : S) :
    policyAverage π (f + g) s = policyAverage π f s + policyAverage π g s := by
  simp only [policyAverage, Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [Fintype S] in
-- the policy average commutes with scalars
private theorem policyAverage_smul (π : S → A → ℝ) (c : ℝ) (f : S × A → ℝ) (s : S) :
    policyAverage π (c • f) s = c * policyAverage π f s := by
  simp only [policyAverage, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

-- the weight loss is additive in the discriminator
private theorem weightLoss_add (M : MDP S A ℝ) (γ : ℝ) (π : S → A → ℝ) (μ : S → ℝ)
    (d w f g : S × A → ℝ) :
    weightLoss M γ π μ d w (f + g) = weightLoss M γ π μ d w f + weightLoss M γ π μ d w g := by
  simp only [weightLoss, policyAverage_add, Pi.add_apply, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

-- the weight loss commutes with scalars in the discriminator
private theorem weightLoss_smul (M : MDP S A ℝ) (γ : ℝ) (π : S → A → ℝ) (μ : S → ℝ)
    (d w : S × A → ℝ) (c : ℝ) (f : S × A → ℝ) :
    weightLoss M γ π μ d w (c • f) = c * weightLoss M γ π μ d w f := by
  simp only [weightLoss, policyAverage_smul, Pi.smul_apply, smul_eq_mul, mul_add, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm c]

-- the Q-function loss is additive in the discriminator
private theorem qLoss_add (M : MDP S A ℝ) (γ : ℝ) (π : S → A → ℝ) (d q g h : S × A → ℝ) :
    qLoss M γ π d q (g + h) = qLoss M γ π d q g + qLoss M γ π d q h := by
  simp only [qLoss, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

-- the Q-function loss commutes with scalars in the discriminator
private theorem qLoss_smul (M : MDP S A ℝ) (γ : ℝ) (π : S → A → ℝ) (d q : S × A → ℝ) (c : ℝ)
    (g : S × A → ℝ) : qLoss M γ π d q (c • g) = c * qLoss M γ π d q g := by
  simp only [qLoss, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

section Policy

variable [DecidableEq S] {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
  {π : S → A → ℝ} (hπ : IsRowStochastic π)

-- the flow identity of the occupancy measure, tested on a function of state-action pairs
private theorem sum_occupancy_mul_sub (μ : S → ℝ) (q : S × A → ℝ) :
    ∑ p, occupancy M γ hM hγ0 hγ1 π hπ μ p *
        (q p - γ * ∑ s', M.prob p.1 p.2 s' * policyAverage π q s') =
      (1 - γ) * ∑ s, μ s * policyAverage π q s := by
  have hV : chainValue (stateKernel M π) (isRowStochastic_stateKernel hM hπ) γ hγ0 hγ1
      (fun s => ∑ a, π s a * (q (s, a) - γ * ∑ s', M.prob s a s' * policyAverage π q s')) =
      policyAverage π q := by
    refine (eq_chainValue _ hγ0 hγ1 fun s => ?_).symm
    have hk : ∑ s', stateKernel M π s s' * policyAverage π q s' =
        ∑ a, π s a * ∑ s', M.prob s a s' * policyAverage π q s' := by
      simp only [stateKernel, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hk, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h := sum_mul_chainValue_stateKernel hM hγ0 hγ1 hπ μ
    (fun p => q p - γ * ∑ s', M.prob p.1 p.2 s' * policyAverage π q s')
  simp only at h
  rw [hV] at h
  have h1 : (1 - γ) ≠ 0 := by linarith
  rw [h, ← mul_assoc, mul_inv_cancel₀ h1, one_mul]

omit [DecidableEq S] in
-- the action value of `π` averaged under `π` is its value
private theorem policyAverage_qValue (s : S) :
    policyAverage π (fun p => qValue M γ (stochPolicyValue M γ hM hγ0 hγ1 π hπ) p.1 p.2) s =
      stochPolicyValue M γ hM hγ0 hγ1 π hπ s :=
  (stochPolicyValue_eq hM hγ0 hγ1 hπ s).symm

-- the density ratio times the data weight is the occupancy, under coverage
private theorem mul_offPolicyDensityRatio {μ : S → ℝ} {d : S × A → ℝ}
    (hcover : ∀ p, d p = 0 → occupancy M γ hM hγ0 hγ1 π hπ μ p = 0) (p : S × A) :
    d p * offPolicyDensityRatio M γ hM hγ0 hγ1 π hπ μ d p = occupancy M γ hM hγ0 hγ1 π hπ μ p := by
  by_cases hp : d p = 0
  · rw [hp, zero_mul, hcover p hp]
  · rw [offPolicyDensityRatio, mul_div_cancel₀ _ hp]

omit [DecidableEq S] in
/-- **For a stochastic finite Markov decision process, $0 \le \gamma < 1$ and a row-stochastic
target policy, the weight loss at the action value of the target policy is the error of the weight
estimate.** For all data weights $d$, initial weights $\mu$ and weight functions $w$,
$L_{\mathrm w}(w, Q^\pi) = R_\pi - R_{\mathrm w}[w]$, where $Q^\pi$ is the action value and
$R_\pi = (1 - \gamma) \sum_s \mu(s) V^\pi(s)$, the normalized return of $\pi$ when $\mu$ is a
probability law.

Source: M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy
Evaluation*, ICML 2020, proof of Theorem 2, in substance. -/
theorem weightLoss_qValue (μ : S → ℝ) (d w : S × A → ℝ) :
    weightLoss M γ π μ d w (fun p => qValue M γ (stochPolicyValue M γ hM hγ0 hγ1 π hπ) p.1 p.2) =
      (1 - γ) * ∑ s, μ s * stochPolicyValue M γ hM hγ0 hγ1 π hπ s - weightValue M d w := by
  simp only [weightLoss, weightValue]
  simp only [policyAverage_qValue hM hγ0 hγ1 hπ]
  simp only [qValue]
  have h : ∀ p : S × A, d p * (γ * w p * ∑ s', M.prob p.1 p.2 s' *
      stochPolicyValue M γ hM hγ0 hγ1 π hπ s' - w p * (M.reward p.1 p.2 + γ * ∑ s',
      M.prob p.1 p.2 s' * stochPolicyValue M γ hM hγ0 hγ1 π hπ s')) =
      -(d p * w p * M.reward p.1 p.2) := fun p => by ring
  simp only [h, Finset.sum_neg_distrib]
  ring

/-- **For a stochastic finite Markov decision process, $0 \le \gamma < 1$, a row-stochastic target
policy and data weights that vanish only where the occupancy vanishes, the density ratio is a zero
of the weight loss.** For every discriminator $f$, $L_{\mathrm w}(w_{\pi/d}, f) = 0$, where
$w_{\pi/d}$ is the discounted state-action density ratio of $\pi$ from $\mu$ to $d$.

Source: M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy
Evaluation*, ICML 2020, Lemma 1, in substance. -/
theorem weightLoss_offPolicyDensityRatio {μ : S → ℝ} {d : S × A → ℝ}
    (hcover : ∀ p, d p = 0 → occupancy M γ hM hγ0 hγ1 π hπ μ p = 0) (f : S × A → ℝ) :
    weightLoss M γ π μ d (offPolicyDensityRatio M γ hM hγ0 hγ1 π hπ μ d) f = 0 := by
  have hflow := sum_occupancy_mul_sub hM hγ0 hγ1 hπ μ f
  have h : ∀ p : S × A, d p * (γ * offPolicyDensityRatio M γ hM hγ0 hγ1 π hπ μ d p *
      ∑ s', M.prob p.1 p.2 s' * policyAverage π f s' -
      offPolicyDensityRatio M γ hM hγ0 hγ1 π hπ μ d p * f p) =
      -(occupancy M γ hM hγ0 hγ1 π hπ μ p *
        (f p - γ * ∑ s', M.prob p.1 p.2 s' * policyAverage π f s')) := fun p => by
    rw [← mul_offPolicyDensityRatio hM hγ0 hγ1 hπ hcover p]
    ring
  simp only [weightLoss, h, Finset.sum_neg_distrib, hflow]
  ring

/-- **For a stochastic finite Markov decision process, $0 \le \gamma < 1$, a row-stochastic target
policy and data weights that vanish only where the occupancy vanishes, the Q-function loss at the
density ratio is the error of the Q-function estimate.** For every function $q$,
$L_{\mathrm q}(q, w_{\pi/d}) = R_\pi - R_{\mathrm q}[q]$, where $w_{\pi/d}$ is the discounted
state-action density ratio and $R_\pi = (1 - \gamma) \sum_s \mu(s) V^\pi(s)$.

Source: M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy
Evaluation*, ICML 2020, proof of Theorem 5, in substance. -/
theorem qLoss_offPolicyDensityRatio {μ : S → ℝ} {d : S × A → ℝ}
    (hcover : ∀ p, d p = 0 → occupancy M γ hM hγ0 hγ1 π hπ μ p = 0) (q : S × A → ℝ) :
    qLoss M γ π d q (offPolicyDensityRatio M γ hM hγ0 hγ1 π hπ μ d) =
      (1 - γ) * ∑ s, μ s * stochPolicyValue M γ hM hγ0 hγ1 π hπ s - qValueEstimate γ π μ q := by
  have hflow := sum_occupancy_mul_sub hM hγ0 hγ1 hπ μ q
  have hval := sum_mul_stochPolicyValue hM hγ0 hγ1 hπ μ
  have h1 : (1 - γ) ≠ 0 := by linarith
  have h : ∀ p : S × A, d p * offPolicyDensityRatio M γ hM hγ0 hγ1 π hπ μ d p *
      (M.reward p.1 p.2 + γ * ∑ s', M.prob p.1 p.2 s' * policyAverage π q s' - q p) =
      occupancy M γ hM hγ0 hγ1 π hπ μ p * M.reward p.1 p.2 -
        occupancy M γ hM hγ0 hγ1 π hπ μ p *
          (q p - γ * ∑ s', M.prob p.1 p.2 s' * policyAverage π q s') := fun p => by
    rw [mul_offPolicyDensityRatio hM hγ0 hγ1 hπ hcover p]
    ring
  simp only [qLoss, qValueEstimate, h, Finset.sum_sub_distrib, hflow, hval]
  rw [← mul_assoc, mul_inv_cancel₀ h1, one_mul]


-- the bound for a minimizer, from the bound for every candidate
private theorem minimizer_bound {α β : Type*} {L : α → β → ℝ} {F : Set β} {W : Set α} {e : α → ℝ}
    (he : ∀ a, ENNReal.ofReal |e a| ≤ ⨆ f ∈ F, ENNReal.ofReal |L a f|) {a₀ : α} (ha₀ : a₀ ∈ W)
    (hmin : IsMinOn (worstSq L F) W a₀) :
    ENNReal.ofReal |e a₀| ≤ ⨆ f ∈ F, ENNReal.ofReal |L a₀ f| ∧
      (⨆ f ∈ F, ENNReal.ofReal |L a₀ f|) = ⨅ a ∈ W, ⨆ f ∈ F, ENNReal.ofReal |L a f| := by
  refine ⟨he a₀, le_antisymm (le_iInf₂ fun a ha => ?_) (iInf₂_le a₀ ha₀)⟩
  have h := hmin ha
  simp only [Set.mem_ofPred_eq, worstSq_eq] at h
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h

omit [DecidableEq S] in
/-- **For a stochastic finite Markov decision process, $0 \le \gamma < 1$, a row-stochastic target
policy and a class $\mathcal F$ whose convex hull contains $Q^\pi$, every weight function $w$ has
error $|R_\pi - R_{\mathrm w}[w]| \le \sup_{f \in \mathcal F} |L_{\mathrm w}(w, f)|$**, in
$[0, \infty]$, for all data weights and initial weights.

Source: M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy
Evaluation*, ICML, PMLR 119, 2020, Theorem 2, first bound, in substance. -/
theorem abs_sub_weightValue_le {F : Set (S × A → ℝ)}
    (hQ : (fun p => qValue M γ (stochPolicyValue M γ hM hγ0 hγ1 π hπ) p.1 p.2) ∈ convexHull ℝ F)
    (μ : S → ℝ) (d w : S × A → ℝ) :
    ENNReal.ofReal |(1 - γ) * ∑ s, μ s * stochPolicyValue M γ hM hγ0 hγ1 π hπ s -
        weightValue M d w| ≤ ⨆ f ∈ F, ENNReal.ofReal |weightLoss M γ π μ d w f| := by
  rw [← weightLoss_qValue hM hγ0 hγ1 hπ μ d w]
  exact ofReal_abs_le_of_mem_convexHull (weightLoss_add M γ π μ d w) (weightLoss_smul M γ π μ d w)
    hQ

omit [DecidableEq S] in
/-- **For a stochastic finite Markov decision process, $0 \le \gamma < 1$, a row-stochastic target
policy and a class $\mathcal F$ whose convex hull contains $Q^\pi$, a minimizer $\hat w$ of
$\Phi(w) = \sup_{f \in \mathcal F} L_{\mathrm w}(w, f)^2$ over a class $\mathcal W$ has error at
most $\min_{w \in \mathcal W} \sup_{f \in \mathcal F} |L_{\mathrm w}(w, f)|$**:
$|R_\pi - R_{\mathrm w}[\hat w]| \le \sup_{f \in \mathcal F} |L_{\mathrm w}(\hat w, f)|$, and this
supremum is the infimum over $\mathcal W$, attained at $\hat w$; values in $[0, \infty]$.

Source: M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy
Evaluation*, ICML, PMLR 119, 2020, Theorem 2, second bound, in substance. -/
theorem abs_sub_weightValue_le_of_isMinOn {F W : Set (S × A → ℝ)}
    (hQ : (fun p => qValue M γ (stochPolicyValue M γ hM hγ0 hγ1 π hπ) p.1 p.2) ∈ convexHull ℝ F)
    (μ : S → ℝ) (d : S × A → ℝ) {w₀ : S × A → ℝ} (hw₀ : w₀ ∈ W)
    (hmin : IsMinOn (worstSq (weightLoss M γ π μ d) F) W w₀) :
    ENNReal.ofReal |(1 - γ) * ∑ s, μ s * stochPolicyValue M γ hM hγ0 hγ1 π hπ s -
        weightValue M d w₀| ≤ ⨆ f ∈ F, ENNReal.ofReal |weightLoss M γ π μ d w₀ f| ∧
      (⨆ f ∈ F, ENNReal.ofReal |weightLoss M γ π μ d w₀ f|) =
        ⨅ w ∈ W, ⨆ f ∈ F, ENNReal.ofReal |weightLoss M γ π μ d w f| :=
  minimizer_bound (abs_sub_weightValue_le hM hγ0 hγ1 hπ hQ μ d) hw₀ hmin

/-- **For a stochastic finite Markov decision process, $0 \le \gamma < 1$, a row-stochastic target
policy, data weights that vanish only where the occupancy vanishes and a class $\mathcal G$ whose
convex hull contains the density ratio, every $q$ has error
$|R_\pi - R_{\mathrm q}[q]| \le \sup_{g \in \mathcal G} |L_{\mathrm q}(q, g)|$**, in $[0, \infty]$.

Source: M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy
Evaluation*, ICML, PMLR 119, 2020, Theorem 5, first bound, in substance. -/
theorem abs_sub_qValueEstimate_le {μ : S → ℝ} {d : S × A → ℝ}
    (hcover : ∀ p, d p = 0 → occupancy M γ hM hγ0 hγ1 π hπ μ p = 0) {G : Set (S × A → ℝ)}
    (hG : offPolicyDensityRatio M γ hM hγ0 hγ1 π hπ μ d ∈ convexHull ℝ G) (q : S × A → ℝ) :
    ENNReal.ofReal |(1 - γ) * ∑ s, μ s * stochPolicyValue M γ hM hγ0 hγ1 π hπ s -
        qValueEstimate γ π μ q| ≤ ⨆ g ∈ G, ENNReal.ofReal |qLoss M γ π d q g| := by
  rw [← qLoss_offPolicyDensityRatio hM hγ0 hγ1 hπ hcover q]
  exact ofReal_abs_le_of_mem_convexHull (qLoss_add M γ π d q) (qLoss_smul M γ π d q) hG

/-- **For a stochastic finite Markov decision process, $0 \le \gamma < 1$, a row-stochastic target
policy, data weights that vanish only where the occupancy vanishes and a class $\mathcal G$ whose
convex hull contains the density ratio, a minimizer $\hat q$ of
$\Psi(q) = \sup_{g \in \mathcal G} L_{\mathrm q}(q, g)^2$ over a class $\mathcal Q$ has error at
most $\min_{q \in \mathcal Q} \sup_{g \in \mathcal G} |L_{\mathrm q}(q, g)|$**:
$|R_\pi - R_{\mathrm q}[\hat q]| \le \sup_{g \in \mathcal G} |L_{\mathrm q}(\hat q, g)|$, and this
supremum is the infimum over $\mathcal Q$, attained at $\hat q$; values in $[0, \infty]$.

Source: M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy
Evaluation*, ICML, PMLR 119, 2020, Theorem 5, second bound, in substance. -/
theorem abs_sub_qValueEstimate_le_of_isMinOn {μ : S → ℝ} {d : S × A → ℝ}
    (hcover : ∀ p, d p = 0 → occupancy M γ hM hγ0 hγ1 π hπ μ p = 0) {G Q : Set (S × A → ℝ)}
    (hG : offPolicyDensityRatio M γ hM hγ0 hγ1 π hπ μ d ∈ convexHull ℝ G) {q₀ : S × A → ℝ}
    (hq₀ : q₀ ∈ Q) (hmin : IsMinOn (worstSq (qLoss M γ π d) G) Q q₀) :
    ENNReal.ofReal |(1 - γ) * ∑ s, μ s * stochPolicyValue M γ hM hγ0 hγ1 π hπ s -
        qValueEstimate γ π μ q₀| ≤ ⨆ g ∈ G, ENNReal.ofReal |qLoss M γ π d q₀ g| ∧
      (⨆ g ∈ G, ENNReal.ofReal |qLoss M γ π d q₀ g|) =
        ⨅ q ∈ Q, ⨆ g ∈ G, ENNReal.ofReal |qLoss M γ π d q g| :=
  minimizer_bound (abs_sub_qValueEstimate_le hM hγ0 hγ1 hπ hcover hG) hq₀ hmin

omit [DecidableEq S] in
/-- **For a stochastic finite Markov decision process, $0 \le \gamma < 1$ and a row-stochastic
target policy, the action value of the target policy is a zero of the Q-function loss.** For all
data weights $d$ and every weight $g$, $L_{\mathrm q}(Q^\pi, g) = 0$.

Source: M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy
Evaluation*, ICML 2020, Lemma 4, first half, in substance. -/
theorem qLoss_qValue (d g : S × A → ℝ) :
    qLoss M γ π d (fun p => qValue M γ (stochPolicyValue M γ hM hγ0 hγ1 π hπ) p.1 p.2) g = 0 := by
  simp only [qLoss, policyAverage_qValue hM hγ0 hγ1 hπ]
  exact Finset.sum_eq_zero fun p _ => by simp only [qValue]; ring

omit [DecidableEq S] in
-- the combined estimate is the weight estimate plus the weight loss at `q`
private theorem combinedEstimate_eq (M : MDP S A ℝ) (γ : ℝ) (π : S → A → ℝ) (μ : S → ℝ)
    (d w q : S × A → ℝ) :
    combinedEstimate M γ π μ d w q = weightValue M d w + weightLoss M γ π μ d w q := by
  simp only [combinedEstimate, qValueEstimate, qLoss, weightValue, weightLoss]
  rw [← add_assoc, ← Finset.sum_add_distrib, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

omit [DecidableEq S] in
/-- **For a stochastic finite Markov decision process, $0 \le \gamma < 1$ and a row-stochastic
target policy, the combined estimate at the action value of the target policy is exact.** For all
data weights $d$, initial weights $\mu$ and weight functions $w$, it equals
$R_\pi = (1 - \gamma) \sum_s \mu(s) V^\pi(s)$ at $q = Q^\pi$.

Source: M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy
Evaluation*, ICML 2020, Lemma 7, in substance. -/
theorem combinedEstimate_qValue (μ : S → ℝ) (d w : S × A → ℝ) :
    combinedEstimate M γ π μ d w
        (fun p => qValue M γ (stochPolicyValue M γ hM hγ0 hγ1 π hπ) p.1 p.2) =
      (1 - γ) * ∑ s, μ s * stochPolicyValue M γ hM hγ0 hγ1 π hπ s := by
  rw [combinedEstimate, qLoss_qValue, add_zero, qValueEstimate]
  simp only [policyAverage_qValue hM hγ0 hγ1 hπ]

/-- **For a stochastic finite Markov decision process, $0 \le \gamma < 1$, a row-stochastic target
policy and data weights that vanish only where the occupancy vanishes, the combined estimate at the
density ratio is exact.** For every function $q$, it equals
$R_\pi = (1 - \gamma) \sum_s \mu(s) V^\pi(s)$ at $w = w_{\pi/d}$.

Source: M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy
Evaluation*, ICML 2020, Lemma 7, in substance. -/
theorem combinedEstimate_offPolicyDensityRatio {μ : S → ℝ} {d : S × A → ℝ}
    (hcover : ∀ p, d p = 0 → occupancy M γ hM hγ0 hγ1 π hπ μ p = 0) (q : S × A → ℝ) :
    combinedEstimate M γ π μ d (offPolicyDensityRatio M γ hM hγ0 hγ1 π hπ μ d) q =
      (1 - γ) * ∑ s, μ s * stochPolicyValue M γ hM hγ0 hγ1 π hπ s := by
  rw [combinedEstimate, qLoss_offPolicyDensityRatio hM hγ0 hγ1 hπ hcover]
  ring

omit [DecidableEq S] in
/-- **For a stochastic finite Markov decision process, $0 \le \gamma < 1$ and a row-stochastic
target policy, the combined estimate satisfies the bound of weight learning when the convex hull of
$\mathcal F$ contains $Q^\pi - q$.** For every weight function $w$, its error is at most
$\sup_{f \in \mathcal F} |L_{\mathrm w}(w, f)|$, in $[0, \infty]$.

Source: M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy
Evaluation*, ICML 2020, Theorem 8, in substance. -/
theorem abs_sub_combinedEstimate_le_weightLoss {F : Set (S × A → ℝ)} {q : S × A → ℝ}
    (hQ : (fun p => qValue M γ (stochPolicyValue M γ hM hγ0 hγ1 π hπ) p.1 p.2) - q ∈
      convexHull ℝ F) (μ : S → ℝ) (d w : S × A → ℝ) :
    ENNReal.ofReal |(1 - γ) * ∑ s, μ s * stochPolicyValue M γ hM hγ0 hγ1 π hπ s -
        combinedEstimate M γ π μ d w q| ≤ ⨆ f ∈ F, ENNReal.ofReal |weightLoss M γ π μ d w f| := by
  have h := weightLoss_add M γ π μ d w
    ((fun p => qValue M γ (stochPolicyValue M γ hM hγ0 hγ1 π hπ) p.1 p.2) - q) q
  rw [sub_add_cancel, weightLoss_qValue hM hγ0 hγ1 hπ μ d w] at h
  rw [combinedEstimate_eq, ← sub_sub, h, add_sub_cancel_right]
  exact ofReal_abs_le_of_mem_convexHull (weightLoss_add M γ π μ d w) (weightLoss_smul M γ π μ d w)
    hQ

/-- **For a stochastic finite Markov decision process, $0 \le \gamma < 1$, a row-stochastic target
policy and data weights that vanish only where the occupancy vanishes, the combined estimate
satisfies the bound of Q-function learning when the convex hull of $\mathcal G$ contains
$w_{\pi/d} - w$.** For every function $q$, its error is at most
$\sup_{g \in \mathcal G} |L_{\mathrm q}(q, g)|$, in $[0, \infty]$.

Source: M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy
Evaluation*, ICML 2020, Theorem 8, in substance. -/
theorem abs_sub_combinedEstimate_le_qLoss {μ : S → ℝ} {d : S × A → ℝ}
    (hcover : ∀ p, d p = 0 → occupancy M γ hM hγ0 hγ1 π hπ μ p = 0) {G : Set (S × A → ℝ)}
    {w : S × A → ℝ} (hG : offPolicyDensityRatio M γ hM hγ0 hγ1 π hπ μ d - w ∈ convexHull ℝ G)
    (q : S × A → ℝ) :
    ENNReal.ofReal |(1 - γ) * ∑ s, μ s * stochPolicyValue M γ hM hγ0 hγ1 π hπ s -
        combinedEstimate M γ π μ d w q| ≤ ⨆ g ∈ G, ENNReal.ofReal |qLoss M γ π d q g| := by
  have h := qLoss_add M γ π d q (offPolicyDensityRatio M γ hM hγ0 hγ1 π hπ μ d - w) w
  rw [sub_add_cancel, qLoss_offPolicyDensityRatio hM hγ0 hγ1 hπ hcover q] at h
  rw [combinedEstimate, ← sub_sub, h, add_sub_cancel_right]
  exact ofReal_abs_le_of_mem_convexHull (qLoss_add M γ π d q) (qLoss_smul M γ π d q) hG

end Policy

end Cslib.Algorithms.Lean.MarkovDecision.MinimaxLearning
