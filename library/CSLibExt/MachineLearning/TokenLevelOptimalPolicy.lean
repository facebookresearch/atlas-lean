/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
public import CSLibExt.MachineLearning.TokenLevelKL

/-!
# The token-level form of the KL-regularized optimal policy

A language model answers with a sequence $o = (o_0, \dots, o_{T-1})$ of tokens from a finite
vocabulary $\mathcal{V}$, drawn one token at a time. For a reference autoregressive policy
$\pi_{\mathrm{ref}}$, a reward $R$ of whole sequences and $\beta > 0$, the KL-regularized optimal
law of sequences is the tilted law $\pi_{\mathrm{ref}}(o)\, e^{R(o)/\beta} / Z$. It is generated
token by token: with the soft values $V_T = R$ and
$V_t(h) = \beta \log \sum_v \pi_{\mathrm{ref}}(v \mid h)\, e^{V_{t+1}(h v)/\beta}$ for a prefix $h$
of length $t < T$, the token policy
$\pi(v \mid h) = \pi_{\mathrm{ref}}(v \mid h)\, e^{(V_{t+1}(h v) - V_t(h))/\beta}$ has the tilted
law as its law of sequences, $V_0 = \beta \log Z$, and $\beta$ times the sum of the per-token
log-ratios of a sequence $o$ is $R(o) - V_0$.

## Implementation notes

Tokens are counted from $0$. At a prefix of length $t < T$, the soft value and the next-token law
are $\beta$ times the logarithm of the partition function and the tilted policy of the one-step
problem whose prompts are the prefixes of length $t$, whose responses are the next token and whose
reward is the next soft value. Both are defined for every real $\beta$, with $a / 0 = 0$; after the
horizon, the token policy is the reference policy and the soft value is the reward of the first
$T$ tokens.

## References

* R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023 (not read;
  unverified), as background for the tilted optimal policy.
* R. Rafailov, J. Hejna, R. Park and C. Finn, *From $r$ to $Q^*$: Your Language Model is
  Secretly a Q-Function*, Conference on Language Modeling (COLM), 2024 (not read; unverified),
  as background for the token-level view.
-/

@[expose] public section

open Finset Cslib.MachineLearning.TokenLevelKL Cslib.MachineLearning.KLRegularizedReward

namespace Cslib.MachineLearning.TokenLevelOptimalPolicy

variable {V : Type*} [Fintype V]

/-- **Soft values of a reward of token sequences.** Let $\mathcal{V}$ be a finite vocabulary,
$\pi_{\mathrm{ref}}$ an autoregressive policy, giving a probability mass function
$\pi_{\mathrm{ref}}(\cdot \mid h)$ on $\mathcal{V}$ after every prefix $h \in \mathcal{V}^t$,
$\beta$ a real number, $T \ge 0$ an integer and $R : \mathcal{V}^T \to \mathbb{R}$ a reward of whole
sequences. The soft values are defined by backward recursion: for a prefix $h$ of length $t < T$,

$$V_t(h) = \beta \log \sum_{v \in \mathcal{V}} \pi_{\mathrm{ref}}(v \mid h)\,
  e^{V_{t+1}(h v)/\beta},$$

where $h v \in \mathcal{V}^{t+1}$ is $h$ followed by $v$, and for a prefix $h$ of length $t \ge T$,
$V_t(h) = R(h_0, \dots, h_{T-1})$, so that $V_T = R$. Here $\log$ is the natural logarithm and
$a / 0 = 0$.

Source: introduced here. Background: R. Rafailov, J. Hejna, R. Park and C. Finn, *From $r$ to $Q^*$:
Your Language Model is Secretly a Q-Function*, Conference on Language Modeling (COLM), 2024 (not
read; unverified). -/
noncomputable def softValue (πref : (t : ℕ) → (Fin t → V) → PMF V) (β : ℝ) {T : ℕ}
    (R : (Fin T → V) → ℝ) (t : ℕ) (h : Fin t → V) : ℝ :=
  if ht : t < T then
    β * Real.log (partitionFunction (fun p : (Fin t → V) × V =>
      softValue πref β R (t + 1) (Fin.snoc (α := fun _ => V) p.1 p.2)) (πref t) β h)
  else R (Fin.take T (not_lt.1 ht) h)
termination_by T - t
decreasing_by omega

/-- **Token policy of the soft values.** Let $\mathcal{V}$ be a finite vocabulary,
$\pi_{\mathrm{ref}}$ an autoregressive policy, giving a probability mass function
$\pi_{\mathrm{ref}}(\cdot \mid h)$ on $\mathcal{V}$ after every prefix $h \in \mathcal{V}^t$,
$\beta$ a real number, $T \ge 0$ an integer and $R : \mathcal{V}^T \to \mathbb{R}$ a reward of whole
sequences, with soft values $V_T = R$ and
$V_t(h) = \beta \log \sum_{v} \pi_{\mathrm{ref}}(v \mid h)\, e^{V_{t+1}(h v)/\beta}$ for a prefix
$h$ of length $t < T$, $h v$ being $h$ followed by $v$. The token policy $\pi$ gives, after a prefix
$h$ of length $t < T$, the next-token law

$$\pi(v \mid h) = \frac{\pi_{\mathrm{ref}}(v \mid h)\, e^{V_{t+1}(h v)/\beta}}
{\sum_{w \in \mathcal{V}} \pi_{\mathrm{ref}}(w \mid h)\, e^{V_{t+1}(h w)/\beta}},$$

and after a prefix $h$ of length $t \ge T$ the law $\pi_{\mathrm{ref}}(\cdot \mid h)$. Here
$a / 0 = 0$.

Source: introduced here. Background: R. Rafailov, J. Hejna, R. Park and C. Finn, *From $r$ to $Q^*$:
Your Language Model is Secretly a Q-Function*, Conference on Language Modeling (COLM), 2024 (not
read; unverified). -/
noncomputable def tokenPolicy (πref : (t : ℕ) → (Fin t → V) → PMF V) (β : ℝ) {T : ℕ}
    (R : (Fin T → V) → ℝ) (t : ℕ) : (Fin t → V) → PMF V :=
  if t < T then
    optimalPolicy (fun p : (Fin t → V) × V =>
      softValue πref β R (t + 1) (Fin.snoc (α := fun _ => V) p.1 p.2)) (πref t) β
  else πref t

section

variable (πref : (t : ℕ) → (Fin t → V) → PMF V) (β : ℝ) {T : ℕ} (R : (Fin T → V) → ℝ)

-- The recursion of the soft values before the horizon.
theorem softValue_of_lt {t : ℕ} (ht : t < T) (h : Fin t → V) :
    softValue πref β R t h = β * Real.log (partitionFunction (fun p : (Fin t → V) × V =>
      softValue πref β R (t + 1) (Fin.snoc (α := fun _ => V) p.1 p.2)) (πref t) β h) := by
  rw [softValue, dite_eq_left ht]

-- At the horizon, the soft value is the reward.
theorem softValue_self (o : Fin T → V) : softValue πref β R T o = R o := by
  rw [softValue, dite_eq_right (lt_irrefl T), Fin.take_eq_self]

-- `exp (V_t(h) / β)` is the partition function of the next soft values, for every `β`.
theorem exp_softValue_div {t : ℕ} (ht : t < T) (h : Fin t → V) :
    Real.exp (softValue πref β R t h / β) = partitionFunction (fun p : (Fin t → V) × V =>
      softValue πref β R (t + 1) (Fin.snoc (α := fun _ => V) p.1 p.2)) (πref t) β h := by
  rw [softValue_of_lt πref β R ht]
  rcases eq_or_ne β 0 with rfl | hβ
  · have h1 : ∑ v, (πref t h v).toReal = 1 := by
      have h := (πref t h).tsum_coe
      rw [tsum_fintype] at h
      rw [← ENNReal.toReal_sum fun v _ => PMF.apply_ne_top _ _, h, ENNReal.toReal_one]
    simp [partitionFunction, h1]
  · rw [mul_div_cancel_left₀ _ hβ, Real.exp_log (partitionFunction_pos _ _ _ _)]

/-- **The token policy exponentiates the soft advantage.** Let $\mathcal{V}$ be a finite vocabulary,
$\pi_{\mathrm{ref}}$ an autoregressive policy, giving a probability mass function
$\pi_{\mathrm{ref}}(\cdot \mid h)$ on $\mathcal{V}$ after every prefix $h \in \mathcal{V}^t$,
$\beta$ a real number, $T \ge 0$ an integer and $R : \mathcal{V}^T \to \mathbb{R}$ a reward of whole
sequences, with soft values $V_T = R$ and
$V_t(h) = \beta \log \sum_{v} \pi_{\mathrm{ref}}(v \mid h)\, e^{V_{t+1}(h v)/\beta}$ for a prefix
$h$ of length $t < T$, $h v$ being $h$ followed by $v$, and $\pi$ the token policy, with
$\pi(v \mid h) \propto \pi_{\mathrm{ref}}(v \mid h)\, e^{V_{t+1}(h v)/\beta}$ for such $h$. Then,
for every prefix $h$ of length $t < T$ and every token $v$, with $a / 0 = 0$,

$$\pi(v \mid h) = \pi_{\mathrm{ref}}(v \mid h)\, e^{(V_{t+1}(h v) - V_t(h))/\beta}.$$

Source: derived here. Background: R. Rafailov, J. Hejna, R. Park and C. Finn, *From $r$ to $Q^*$:
Your Language Model is Secretly a Q-Function*, Conference on Language Modeling (COLM), 2024 (not
read; unverified). -/
theorem tokenPolicy_toReal {t : ℕ} (ht : t < T) (h : Fin t → V) (v : V) :
    (tokenPolicy πref β R t h v).toReal = (πref t h v).toReal * Real.exp
      ((softValue πref β R (t + 1) (Fin.snoc (α := fun _ => V) h v) -
        softValue πref β R t h) / β) := by
  rw [tokenPolicy, ite_eq_left ht, optimalPolicy_toReal, ← exp_softValue_div πref β R ht, sub_div,
    Real.exp_sub, mul_div_assoc]

-- For `t ≤ T`, the token policy gives a prefix `h` of length `t` its reference probability
-- times `exp ((V_t(h) - V_0) / β)`.
theorem toReal_seqLaw_tokenPolicy : ∀ {t : ℕ}, t ≤ T → ∀ h : Fin t → V,
    (seqLaw (tokenPolicy πref β R) t h).toReal = (seqLaw πref t h).toReal *
      Real.exp ((softValue πref β R t h - softValue πref β R 0 Fin.elim0) / β)
  | 0, _, h => by
    obtain rfl : h = Fin.elim0 := Subsingleton.elim _ _
    rw [sub_self, zero_div, Real.exp_zero, mul_one]
    rfl
  | t + 1, ht, h => by
    rw [seqLaw_succ_apply, seqLaw_succ_apply, ENNReal.toReal_mul, ENNReal.toReal_mul,
      toReal_seqLaw_tokenPolicy (Nat.le_of_succ_le ht), tokenPolicy_toReal πref β R ht,
      Fin.snoc_init_self, mul_mul_mul_comm, ← Real.exp_add]
    congr 2
    ring

end

variable {X : Type*} (πref : X → (t : ℕ) → (Fin t → V) → PMF V) (β : ℝ) {T : ℕ}
  (r : X × (Fin T → V) → ℝ) (x : X)

-- `exp (V_0 / β)` is the partition function of the tilted law of sequences, for every `β`.
theorem exp_softValue_zero_div :
    Real.exp (softValue (πref x) β (fun o => r (x, o)) 0 Fin.elim0 / β) =
      partitionFunction r (fun x => seqLaw (πref x) T) β x := by
  have hone : ∑ o, (seqLaw (tokenPolicy (πref x) β fun o => r (x, o)) T o).toReal = 1 := by
    have h := (seqLaw (tokenPolicy (πref x) β fun o => r (x, o)) T).tsum_coe
    rw [tsum_fintype] at h
    rw [← ENNReal.toReal_sum fun o _ => PMF.apply_ne_top _ _, h, ENNReal.toReal_one]
  simp_rw [toReal_seqLaw_tokenPolicy (πref x) β _ le_rfl, softValue_self, sub_div, Real.exp_sub,
    ← mul_div_assoc, ← sum_div] at hone
  exact ((div_eq_one_iff_eq (Real.exp_pos _).ne').1 hone).symm

/-- **The token policy generates the KL-regularized optimal policy.** Let $X$ be a type of prompts,
$\mathcal{V}$ a finite vocabulary, $T \ge 0$ an integer, $\beta$ a real number and
$r : X \times \mathcal{V}^T \to \mathbb{R}$ a reward. For a prompt $x$, let
$\pi_{\mathrm{ref}}(\cdot \mid x)$ be an autoregressive policy, giving a probability mass function
$\pi_{\mathrm{ref}}(\cdot \mid x, h)$ on $\mathcal{V}$ after every prefix $h$, with law
$\pi_{\mathrm{ref}, T}(o \mid x) = \prod_{t<T} \pi_{\mathrm{ref}}(o_t \mid x, o_0, \dots, o_{t-1})$
of the first $T$ tokens; let $V_t(\cdot \mid x)$ be the soft values of $o \mapsto r(x, o)$, with
$V_T(o \mid x) = r(x, o)$ and
$V_t(h \mid x) = \beta \log \sum_v \pi_{\mathrm{ref}}(v \mid x, h)\, e^{V_{t+1}(h v \mid x)/\beta}$
for a prefix $h$ of length $t < T$, $h v$ being $h$ followed by $v$, and let $\pi(\cdot \mid x)$ be
the token policy, with
$\pi(v \mid x, h) \propto \pi_{\mathrm{ref}}(v \mid x, h)\, e^{V_{t+1}(h v \mid x)/\beta}$ for such
$h$. Then the law of the first $T$ tokens drawn from $\pi(\cdot \mid x)$, each from the next-token
law after the tokens drawn before it, is the tilted law

$$\pi_T(o \mid x) = \frac{\pi_{\mathrm{ref}, T}(o \mid x)\, e^{r(x, o)/\beta}}{Z(x)}, \qquad
Z(x) = \sum_{o \in \mathcal{V}^T} \pi_{\mathrm{ref}, T}(o \mid x)\, e^{r(x, o)/\beta},$$

with $a / 0 = 0$.

Source: derived here. Background: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and
C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS
2023 (not read; unverified); R. Rafailov, J. Hejna, R. Park and C. Finn, *From $r$ to $Q^*$: Your
Language Model is Secretly a Q-Function*, Conference on Language Modeling (COLM), 2024 (not read;
unverified). -/
theorem seqLaw_tokenPolicy :
    seqLaw (tokenPolicy (πref x) β fun o => r (x, o)) T =
      optimalPolicy r (fun x => seqLaw (πref x) T) β x := by
  ext o
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    toReal_seqLaw_tokenPolicy (πref x) β _ le_rfl, softValue_self, optimalPolicy_toReal,
    ← exp_softValue_zero_div πref β r x, sub_div, Real.exp_sub, mul_div_assoc]

/-- **The soft value of the empty prefix is the regularized value.** Let $X$ be a type of prompts,
$\mathcal{V}$ a finite vocabulary, $T \ge 0$ an integer, $\beta \ne 0$ a real number and
$r : X \times \mathcal{V}^T \to \mathbb{R}$ a reward. For a prompt $x$, let
$\pi_{\mathrm{ref}}(\cdot \mid x)$ be an autoregressive policy, giving a probability mass function
$\pi_{\mathrm{ref}}(\cdot \mid x, h)$ on $\mathcal{V}$ after every prefix $h$, with law
$\pi_{\mathrm{ref}, T}(o \mid x) = \prod_{t<T} \pi_{\mathrm{ref}}(o_t \mid x, o_0, \dots, o_{t-1})$
of the first $T$ tokens; let $V_t(\cdot \mid x)$ be the soft values of $o \mapsto r(x, o)$, with
$V_T(o \mid x) = r(x, o)$ and
$V_t(h \mid x) = \beta \log \sum_v \pi_{\mathrm{ref}}(v \mid x, h)\, e^{V_{t+1}(h v \mid x)/\beta}$
for a prefix $h$ of length $t < T$, $h v$ being $h$ followed by $v$. Then

$$V_0(\emptyset \mid x) = \beta \log Z(x), \qquad
Z(x) = \sum_{o \in \mathcal{V}^T} \pi_{\mathrm{ref}, T}(o \mid x)\, e^{r(x, o)/\beta},$$

where $\log$ is the natural logarithm.

Source: derived here. Background: R. Rafailov, J. Hejna, R. Park and C. Finn, *From $r$ to $Q^*$:
Your Language Model is Secretly a Q-Function*, Conference on Language Modeling (COLM), 2024 (not
read; unverified). -/
theorem softValue_zero_eq_mul_log {β : ℝ} (hβ : β ≠ 0) :
    softValue (πref x) β (fun o => r (x, o)) 0 Fin.elim0 =
      β * Real.log (partitionFunction r (fun x => seqLaw (πref x) T) β x) := by
  rw [← exp_softValue_zero_div πref β r x, Real.log_exp]
  field_simp

/-- **The per-token log-ratios sum to the reward minus the soft value.** Let $X$ be a type of
prompts, $\mathcal{V}$ a finite vocabulary, $T \ge 0$ an integer, $\beta \ne 0$ a real number and
$r : X \times \mathcal{V}^T \to \mathbb{R}$ a reward. For a prompt $x$, let
$\pi_{\mathrm{ref}}(\cdot \mid x)$ be an autoregressive policy, giving a probability mass function
$\pi_{\mathrm{ref}}(\cdot \mid x, h)$ on $\mathcal{V}$ after every prefix $h$, with law
$\pi_{\mathrm{ref}, T}(o \mid x) = \prod_{t<T} \pi_{\mathrm{ref}}(o_t \mid x, o_0, \dots, o_{t-1})$
of the first $T$ tokens; let $V_t(\cdot \mid x)$ be the soft values of $o \mapsto r(x, o)$, with
$V_T(o \mid x) = r(x, o)$ and
$V_t(h \mid x) = \beta \log \sum_v \pi_{\mathrm{ref}}(v \mid x, h)\, e^{V_{t+1}(h v \mid x)/\beta}$
for a prefix $h$ of length $t < T$, $h v$ being $h$ followed by $v$, and let $\pi(\cdot \mid x)$ be
the token policy, with
$\pi(v \mid x, h) \propto \pi_{\mathrm{ref}}(v \mid x, h)\, e^{V_{t+1}(h v \mid x)/\beta}$ for such
$h$. Then for every sequence $o = (o_0, \dots, o_{T-1})$ with $\pi_{\mathrm{ref}, T}(o \mid x) > 0$,

$$\beta \sum_{t=0}^{T-1} \log
\frac{\pi(o_t \mid x, o_0, \dots, o_{t-1})}{\pi_{\mathrm{ref}}(o_t \mid x, o_0, \dots, o_{t-1})}
= r(x, o) - V_0(\emptyset \mid x).$$

Source: derived here. Background: R. Rafailov, J. Hejna, R. Park and C. Finn, *From $r$ to $Q^*$:
Your Language Model is Secretly a Q-Function*, Conference on Language Modeling (COLM), 2024 (not
read; unverified). -/
theorem mul_sum_tokenLogRatio_tokenPolicy {β : ℝ} (hβ : β ≠ 0) {o : Fin T → V}
    (ho : seqLaw (πref x) T o ≠ 0) :
    β * ∑ t, tokenLogRatio (tokenPolicy (πref x) β fun o => r (x, o)) (πref x) o t =
      r (x, o) - softValue (πref x) β (fun o => r (x, o)) 0 Fin.elim0 := by
  have href : ∀ t : Fin T, (πref x t (Fin.take t t.isLt.le o) (o t)).toReal ≠ 0 := by
    rw [seqLaw_apply, prod_ne_zero_iff] at ho
    exact fun t => ENNReal.toReal_ne_zero.2 ⟨ho t (mem_univ _), PMF.apply_ne_top _ _⟩
  have hπ : ∀ t : Fin T, (tokenPolicy (πref x) β (fun o => r (x, o)) t
      (Fin.take t t.isLt.le o) (o t)).toReal ≠ 0 := fun t => by
    rw [tokenPolicy_toReal _ _ _ t.isLt]
    exact mul_ne_zero (href t) (Real.exp_pos _).ne'
  have hsum : ∑ t, tokenLogRatio (tokenPolicy (πref x) β fun o => r (x, o)) (πref x) o t =
      Real.log (seqLaw (tokenPolicy (πref x) β fun o => r (x, o)) T o).toReal -
        Real.log (seqLaw (πref x) T o).toReal := by
    rw [seqLaw_apply, seqLaw_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
      Real.log_prod fun t _ => hπ t, Real.log_prod fun t _ => href t, ← sum_sub_distrib]
    exact sum_congr rfl fun t _ => Real.log_div (hπ t) (href t)
  rw [hsum, toReal_seqLaw_tokenPolicy (πref x) β _ le_rfl, softValue_self,
    Real.log_mul (ENNReal.toReal_ne_zero.2 ⟨ho, PMF.apply_ne_top _ _⟩) (Real.exp_pos _).ne',
    Real.log_exp, add_sub_cancel_left]
  field_simp

end Cslib.MachineLearning.TokenLevelOptimalPolicy
