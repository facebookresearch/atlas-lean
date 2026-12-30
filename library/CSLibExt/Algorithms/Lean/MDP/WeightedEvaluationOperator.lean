/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.QBellmanFixedPoint

/-! # The exact error factor of off-policy evaluation with weights on the temporal differences

For a finite stochastic Markov decision process `M`, a stochastic policy `π` and a discount
`0 ≤ γ < 1`, let `P` be the matrix of `π` on state–action pairs (`stateActionKernel`), `Q^π` the
action value of `π` (`stochQValue`) and `δ_Q = r + γ P Q - Q` the temporal differences of an action
value `Q` (`stochQBellman M γ π Q - Q`). For any real matrix `N` on pairs, the evaluation update
`𝒪 Q = Q + N δ_Q` (`weightedEvaluation`) moves `Q` by weighted temporal differences; its error
matrix is `E = I - N (I - γ P)` (`errorMatrix`), and `G = (I - γ P)⁻¹ = ∑_t γ^t P^t` is the matrix
of discounted visits of `π`.

* `weightedEvaluation_sub_stochQValue`: `𝒪 Q - Q^π = E (Q - Q^π)`, so `Q^π` is a fixed point for
  every `N`; `Q^π - 𝒪 Q = (G - N) δ_Q` and `E = (G - N) (I - γ P)`; and `𝒪 Q = Q^π` for every `Q`
  exactly when `N = G`.
* `weightedEvaluation_rate`: for the largest absolute value, the error at the pair `p` is at most
  `∑_q |E(p, q)|` times the error before the update, with equality for a vector of signs; so a
  constant `c` works for every `Q` exactly when it is at least every row sum of `|E|`. When `E`
  has no negative entry, the row sum is `1 - (1 - γ) ∑_q N(p, q)`, the total weight of a row is at
  most `1 / (1 - γ)` with equality only for the row of `G`, and total weights at least `1` make
  `𝒪` a `γ`-contraction.

With `N = I` the update is the Bellman operator of `π`. Data of law `d_p` with weights `w_p` on the
temporal differences correspond to `N(p, q) = w_p(q) d_p(q) / (1 - γ)`; Tang, Rowland, Munos and
Valko take `d_p` to be the discounted visits of a behavior policy from `p` and weights relative to
them.

The proofs are algebraic. The action value satisfies `r = (I - γ P) Q^π`
(`stochQValue_unique_fixedPoint`), so `δ_Q = (I - γ P) (Q^π - Q)`, which gives the identities, and
`I - γ P` is invertible. When there is at least one state–action pair, the matrix norm induced by
the sup norm is the largest row sum of the absolute values of its entries (Mathlib's
`Matrix.linfty_opNorm_def` and `Matrix.linfty_opNorm_eq_opNorm`); here the bound is needed row by
row, with the vector of signs of a row that attains it. Since `P` is row-stochastic, `E 1 = 1 - (1 -
γ) N 1`; if a row of `E` has no negative entry and sums to `0`, it vanishes, and then so does the
same row of `G - N`.

## References

* [Y. Tang, M. Rowland, R. Munos and M. Valko, *Marginalized Operators for Off-Policy Reinforcement
  Learning*, AISTATS 2022, PMLR 151, 655–679][tang2022marginalized]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Finset Matrix

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {M : MDP S A ℝ} {γ : ℝ}

/-- **Evaluation update with weights on the temporal differences.** Let a Markov decision process
have finitely many states and actions, real rewards $r(x, a)$ and real transition weights $P(y \mid
x, a)$, let $\pi$ be a stochastic policy and $\gamma \in \mathbb{R}$. On state–action pairs $p = (x,
a)$ and $q = (y, b)$ let $P(p, q) = P(y \mid x, a) \pi(b \mid y)$, and let $N$ be a real matrix on
pairs. For an action value $Q$, $$(\mathcal{O} Q)(p) = Q(p) + \sum_q N(p, q) \bigl(r(q) + \gamma (P
Q)(q) - Q(q)\bigr),$$ where $(P Q)(q) = \sum_{q'} P(q, q') Q(q')$.

Source: [Tang, Rowland, Munos and Valko, AISTATS 2022, Section 3][tang2022marginalized] (not read;
unverified), for weights relative to the discounted visits of a behavior policy; here $N$ is any
real matrix, including entries where those visits are zero. -/
noncomputable def weightedEvaluation (M : MDP S A ℝ) (γ : ℝ) (π : StochasticPolicy S A)
    (N : Matrix (S × A) (S × A) ℝ) (Q : S × A → ℝ) : S × A → ℝ :=
  Q + N *ᵥ (stochQBellman M γ π Q - Q)

/-- **Error matrix of an evaluation update with weights on the temporal differences.** Let a Markov
decision process have finitely many states and actions, real rewards $r(x, a)$ and real transition
weights $P(y \mid x, a)$, let $\pi$ be a stochastic policy and $\gamma \in \mathbb{R}$. On
state–action pairs $p = (x, a)$ and $q = (y, b)$ let $P(p, q) = P(y \mid x, a) \pi(b \mid y)$, and
let $N$ be a real matrix on pairs. The error matrix is $E = I - N (I - \gamma P)$.

Source: [Tang, Rowland, Munos and Valko, AISTATS 2022, Section 3][tang2022marginalized] (not read;
unverified), for weights relative to the discounted visits of a behavior policy; here $N$ is any
real matrix, including entries where those visits are zero. -/
noncomputable def errorMatrix (M : MDP S A ℝ) (γ : ℝ) (π : StochasticPolicy S A)
    (N : Matrix (S × A) (S × A) ℝ) : Matrix (S × A) (S × A) ℝ :=
  1 - N * (1 - γ • stateActionKernel M π)

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : StochasticPolicy S A)
  (N : Matrix (S × A) (S × A) ℝ)

include hM hγ0 hγ1 in
-- The temporal differences are `δ_Q = (I - γ P^π) (Q^π - Q)`.
private theorem stochQBellman_sub_eq (Q : S × A → ℝ) :
    stochQBellman M γ π Q - Q = (1 - γ • stateActionKernel M π) *ᵥ
      (Function.uncurry (stochQValue hM hγ0 hγ1 π) - Q) := by
  have hfix := (stochQValue_unique_fixedPoint hM hγ0 hγ1 π).1
  set Qπ := Function.uncurry (stochQValue hM hγ0 hγ1 π)
  rw [sub_mulVec, one_mulVec, smul_mulVec, mulVec_sub, smul_sub]
  have h : stochQBellman M γ π Q - stochQBellman M γ π Qπ =
      γ • (stateActionKernel M π *ᵥ Q) - γ • (stateActionKernel M π *ᵥ Qπ) := by
    simp only [stochQBellman]
    abel
  rw [hfix] at h
  have e : stochQBellman M γ π Q - Q =
      (stochQBellman M γ π Q - Qπ) + (Qπ - Q) := by abel
  rw [e, h]
  abel

include hM hγ0 hγ1 in
-- The update is affine: `𝒪 Q - Q^π = E (Q - Q^π)`.
private theorem weightedEvaluation_sub_eq (Q : S × A → ℝ) :
    weightedEvaluation M γ π N Q - Function.uncurry (stochQValue hM hγ0 hγ1 π) =
      errorMatrix M γ π N *ᵥ (Q - Function.uncurry (stochQValue hM hγ0 hγ1 π)) := by
  rw [weightedEvaluation, stochQBellman_sub_eq hM hγ0 hγ1 π Q, errorMatrix, mulVec_mulVec,
    sub_mulVec, one_mulVec]
  have : Function.uncurry (stochQValue hM hγ0 hγ1 π) - Q =
      -(Q - Function.uncurry (stochQValue hM hγ0 hγ1 π)) := by abel
  rw [this, mulVec_neg]
  abel

/-- **On a finite Markov decision process with $0 \le \gamma < 1$, for any weights on the temporal
differences, the error of an evaluation update is a fixed matrix times the error before it, and one
update gives $Q^\pi$ for every action value exactly for the discounted visits.** Let a Markov
decision process have finitely many states and actions, rewards $r(x, a)$ and transition
probabilities $P(y \mid x, a)$, let $\pi$ be a stochastic policy and let $0 \le \gamma < 1$. On
state–action pairs $p = (x, a)$ and $q = (y, b)$ let $P(p, q) = P(y \mid x, a) \pi(b \mid y)$, let
$Q^\pi$ be the action value of $\pi$, and let $G = (I - \gamma P)^{-1} = \sum_{t \ge 0} \gamma^t
P^t$, the discounted numbers of visits of the pairs under $\pi$. For an action value $Q$ let
$\delta_Q(q) = r(q) + \gamma (P Q)(q) - Q(q)$ be its temporal differences. Let $N$ be any real
matrix on pairs, let the evaluation update with weights $N$ on the temporal differences be
$$(\mathcal{O} Q)(p) = Q(p) + \sum_q N(p, q) \, \delta_Q(q),$$ and let $E = I - N (I - \gamma P)$ be
its error matrix. Then:

1. $\mathcal{O} Q - Q^\pi = E (Q - Q^\pi)$ for every $Q$; in particular $\mathcal{O} Q^\pi = Q^\pi$;
2. $Q^\pi - \mathcal{O} Q = (G - N) \, \delta_Q$ for every $Q$, and $E = (G - N)(I - \gamma P)$;
3. $\mathcal{O} Q = Q^\pi$ for every $Q$ exactly when $N = G$.

With $N = I$ the update is the Bellman operator of $\pi$. The second item says that the error after
one update is the product of the error of the weights, $G - N$, and the temporal differences.

Source: [Y. Tang, M. Rowland, R. Munos and M. Valko, *Marginalized Operators for Off-Policy
Reinforcement Learning*, AISTATS 2022][tang2022marginalized], who
define the operator for weights relative to the discounted visits of a behavior policy and prove in
Section 3 that $Q^\pi$ is a fixed point, with the matrix of the first item. Their Section 3.1 notes
that the ratios of the discounted visits of $\pi$ to those of the behavior policy give $Q^\pi$ in
one update, for a behavior policy that visits every pair visited by $\pi$, and states that the
discounted visits of $\pi$ are the only solution of the balance equations (not read; unverified),
the counterpart in their setting of the necessity in item 3. The proof of their Proposition 3.1 in
Appendix A uses no property of the matrix of weights (not read; unverified); here $N$ is any real
matrix, including entries at pairs where the discounted visits of the behavior policy are $0$.
Derived here: the second item and the form of item 3 for every real matrix $N$, with their
proofs. -/
theorem weightedEvaluation_sub_stochQValue :
    (∀ Q, weightedEvaluation M γ π N Q - Function.uncurry (stochQValue hM hγ0 hγ1 π) =
      errorMatrix M γ π N *ᵥ (Q - Function.uncurry (stochQValue hM hγ0 hγ1 π))) ∧
    weightedEvaluation M γ π N (Function.uncurry (stochQValue hM hγ0 hγ1 π)) =
      Function.uncurry (stochQValue hM hγ0 hγ1 π) ∧
    (∀ Q, Function.uncurry (stochQValue hM hγ0 hγ1 π) - weightedEvaluation M γ π N Q =
      ((1 - γ • stateActionKernel M π)⁻¹ - N) *ᵥ (stochQBellman M γ π Q - Q)) ∧
    errorMatrix M γ π N =
      ((1 - γ • stateActionKernel M π)⁻¹ - N) * (1 - γ • stateActionKernel M π) ∧
    ((∀ Q, weightedEvaluation M γ π N Q = Function.uncurry (stochQValue hM hγ0 hγ1 π)) ↔
      N = (1 - γ • stateActionKernel M π)⁻¹) := by
  set Qπ := Function.uncurry (stochQValue hM hγ0 hγ1 π)
  set K := 1 - γ • stateActionKernel M π
  have hK : IsUnit K := (stochQValue_unique_fixedPoint hM hγ0 hγ1 π).2.2.1
  have hdet : IsUnit K.det := (isUnit_iff_isUnit_det _).1 hK
  have hKinv : K⁻¹ * K = 1 := nonsing_inv_mul _ hdet
  have hKinv' : K * K⁻¹ = 1 := mul_nonsing_inv _ hdet
  have hE : errorMatrix M γ π N = (K⁻¹ - N) * K := by
    rw [errorMatrix, sub_mul, hKinv]
  have h1 := weightedEvaluation_sub_eq hM hγ0 hγ1 π N
  refine ⟨h1, ?_, fun Q ↦ ?_, hE, ⟨fun h ↦ ?_, fun h ↦ fun Q ↦ ?_⟩⟩
  · have := h1 Qπ
    rw [sub_self, mulVec_zero, sub_eq_zero] at this
    exact this
  · rw [stochQBellman_sub_eq hM hγ0 hγ1 π Q, mulVec_mulVec, sub_mul, hKinv, sub_mulVec,
      one_mulVec, weightedEvaluation, stochQBellman_sub_eq hM hγ0 hγ1 π Q, mulVec_mulVec]
    abel
  · -- `E v = 0` for every `v`, so `E = 0` and `N K = 1`.
    have hE0 : errorMatrix M γ π N = 0 := by
      refine Matrix.ext fun p q ↦ ?_
      have := h1 (Qπ + Pi.single q 1)
      rw [h, sub_self, add_sub_cancel_left] at this
      have h2 := congrFun this p
      simp only [Pi.zero_apply, mulVec_single] at h2
      simpa using h2.symm
    have hNK : N * K = 1 := by
      have : (1 : Matrix (S × A) (S × A) ℝ) - N * K = 0 := hE0
      exact (sub_eq_zero.1 this).symm
    calc N = N * K * K⁻¹ := by rw [mul_assoc, hKinv', mul_one]
      _ = K⁻¹ := by rw [hNK, one_mul]
  · have hE0 : errorMatrix M γ π N = 0 := by rw [hE, h, sub_self, zero_mul]
    have := h1 Q
    rw [hE0, zero_mulVec, sub_eq_zero] at this
    exact this

/-! ### Rates -/

omit [DecidableEq S] [DecidableEq A] in
-- A row of a matrix against a vector: `|(E v)(p)| ≤ (∑ q, |E p q|) ‖v‖`.
private theorem abs_mulVec_apply_le (E : Matrix (S × A) (S × A) ℝ) (v : S × A → ℝ) (p : S × A) :
    |(E *ᵥ v) p| ≤ (∑ q, |E p q|) * ‖v‖ := by
  simp only [mulVec, dotProduct]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun q _ ↦ ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm v q

omit [DecidableEq S] [DecidableEq A] in
-- The vector of signs of row `p` of `E` (with `+1` where the entry is `0`) has norm `1` and
-- turns the row into its sum of absolute values.
private theorem exists_sign_vector (E : Matrix (S × A) (S × A) ℝ) (p : S × A) :
    ∃ v : S × A → ℝ, ‖v‖ = 1 ∧ (E *ᵥ v) p = ∑ q, |E p q| := by
  refine ⟨fun q ↦ if 0 ≤ E p q then 1 else -1, le_antisymm ?_ ?_, ?_⟩
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun q ↦ ?_
    split_ifs <;> simp
  · have := norm_le_pi_norm (fun q ↦ if 0 ≤ E p q then (1 : ℝ) else -1) p
    refine le_trans ?_ this
    split_ifs <;> simp
  · simp only [mulVec, dotProduct]
    refine sum_congr rfl fun q _ ↦ ?_
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (not_le.1 h)]

include hM in
-- The rows of `E` sum to `1 - (1 - γ) ∑ q N p q`, because `P^π` is row-stochastic.
private theorem sum_errorMatrix (p : S × A) :
    ∑ q, errorMatrix M γ π N p q = 1 - (1 - γ) * ∑ q, N p q := by
  have hP := stateActionKernel_mem hM π
  have hrow : ∀ j, ∑ q, (1 - γ • stateActionKernel M π) j q = 1 - γ := fun j ↦ by
    have e : ∀ q, (1 - γ • stateActionKernel M π) j q =
        (1 : Matrix (S × A) (S × A) ℝ) j q - γ * stateActionKernel M π j q := fun q ↦ rfl
    rw [sum_congr rfl fun q _ ↦ e q, sum_sub_distrib, ← mul_sum,
      sum_row_of_mem_rowStochastic hP j, mul_one]
    simp [Matrix.one_apply]
  have e : ∀ q, errorMatrix M γ π N p q = (1 : Matrix (S × A) (S × A) ℝ) p q -
      ∑ j, N p j * (1 - γ • stateActionKernel M π) j q := fun q ↦ rfl
  rw [sum_congr rfl fun q _ ↦ e q, sum_sub_distrib, sum_comm]
  simp only [← mul_sum, hrow]
  rw [← sum_mul]
  simp [Matrix.one_apply]
  ring

/-- **On a finite Markov decision process with discount $0 \le \gamma < 1$ and at least one
state–action pair, the best sup-norm error factor of a weighted policy evaluation update is the
largest sum of absolute values in a row of its error matrix. If the error matrix has no negative
entries, more total weight in a row makes its factor smaller.** Let a Markov decision process have
finitely many states and actions, rewards $r(x, a)$ and transition probabilities $P(y \mid x, a)$,
let $\pi$ be a stochastic policy and let $0 \le \gamma < 1$. On state–action pairs $p = (x, a)$ and
$q = (y, b)$ let $P(p, q) = P(y \mid x, a) \pi(b \mid y)$, let $Q^\pi$ be the action value of $\pi$,
and let $G = (I - \gamma P)^{-1} = \sum_{t \ge 0} \gamma^t P^t$, the discounted numbers of visits of
the pairs under $\pi$. For an action value $Q$ let $\delta_Q(q) = r(q) + \gamma (P Q)(q) - Q(q)$ be
its temporal differences. Let $N$ be any real matrix on pairs, let the evaluation update with
weights $N$ on the temporal differences be $$(\mathcal{O} Q)(p) = Q(p) + \sum_q N(p, q) \,
\delta_Q(q),$$ and let $E = I - N (I - \gamma P)$ be its error matrix. Write $\|v\|$ for the sup
norm, equal to $\max_p |v(p)|$ when there is a pair and to $0$ otherwise.

1. For every $Q$ and every pair $p$,
   $|(\mathcal{O} Q)(p) - Q^\pi(p)| \le \sum_q |E(p, q)| \, \|Q - Q^\pi\|$, and for every $p$ some
   $Q$ with $\|Q - Q^\pi\| = 1$ has $(\mathcal{O} Q)(p) - Q^\pi(p) = \sum_q |E(p, q)|$.
2. A number $c$ satisfies $\|\mathcal{O} Q - Q^\pi\| \le c \, \|Q - Q^\pi\|$ for every $Q$ exactly
   when $c \ge \sum_q |E(p, q)|$ for every $p$: if there is a pair, the best constant is the
   largest row sum of $|E|$.
3. If no entry of $E$ is negative, then for every $p$:
   $\sum_q |E(p, q)| = 1 - (1 - \gamma) \sum_q N(p, q)$; the total weight $\sum_q N(p, q)$ is at
   most $1/(1 - \gamma)$, with equality exactly when $N(p, q) = G(p, q)$ for every $q$; and if
   moreover every total weight is at least $1$, then
   $\|\mathcal{O} Q - \mathcal{O} Q'\| \le \gamma \, \|Q - Q'\|$ for all $Q$ and $Q'$.

So when $E$ has no negative entry, the more weight the temporal differences get in total, the
smaller the factor of the row, and the largest possible total $1/(1 - \gamma)$ is reached only by
the discounted visits of $\pi$, for which one update gives $Q^\pi$.

Source: [Y. Tang, M. Rowland, R. Munos and M. Valko, *Marginalized Operators for Off-Policy
Reinforcement Learning*, AISTATS 2022][tang2022marginalized], who
define the operator for weights relative to the discounted visits of a behavior policy. Their
Proposition 3.1 and equation (5) give the local rate at a pair by the sum of the absolute values in
the corresponding row of the error matrix, for any weights on the temporal differences (not read;
unverified); the proof of Proposition 3.1 in Appendix A derives the identity of a row for a general
matrix of weights and concludes that the contraction rate is the largest row sum (not read;
unverified); and the proof of Proposition 5.3 in Appendix A gives the vector of signs of a row,
which attains it (not read; unverified). These give items 1 and 2; the proofs use no property of the
weights, and here $N$ is any real matrix, including entries at pairs where the discounted visits of
the behavior policy are $0$. Derived here: the third item, with its proof. -/
theorem weightedEvaluation_rate :
    (∀ Q p, |weightedEvaluation M γ π N Q p - Function.uncurry (stochQValue hM hγ0 hγ1 π) p| ≤
      (∑ q, |errorMatrix M γ π N p q|) *
        ‖Q - Function.uncurry (stochQValue hM hγ0 hγ1 π)‖) ∧
    (∀ p, ∃ Q, ‖Q - Function.uncurry (stochQValue hM hγ0 hγ1 π)‖ = 1 ∧
      weightedEvaluation M γ π N Q p - Function.uncurry (stochQValue hM hγ0 hγ1 π) p =
        ∑ q, |errorMatrix M γ π N p q|) ∧
    (∀ c : ℝ, (∀ Q, ‖weightedEvaluation M γ π N Q - Function.uncurry (stochQValue hM hγ0 hγ1 π)‖ ≤
        c * ‖Q - Function.uncurry (stochQValue hM hγ0 hγ1 π)‖) ↔
      ∀ p, ∑ q, |errorMatrix M γ π N p q| ≤ c) ∧
    ((∀ p q, 0 ≤ errorMatrix M γ π N p q) →
      (∀ p, ∑ q, |errorMatrix M γ π N p q| = 1 - (1 - γ) * ∑ q, N p q) ∧
      (∀ p, ∑ q, N p q ≤ 1 / (1 - γ)) ∧
      (∀ p, ∑ q, N p q = 1 / (1 - γ) ↔ ∀ q, N p q = (1 - γ • stateActionKernel M π)⁻¹ p q) ∧
      ((∀ p, 1 ≤ ∑ q, N p q) →
        ∀ Q Q', ‖weightedEvaluation M γ π N Q - weightedEvaluation M γ π N Q'‖ ≤
          γ * ‖Q - Q'‖)) := by
  set Qπ := Function.uncurry (stochQValue hM hγ0 hγ1 π)
  set E := errorMatrix M γ π N
  have h1 := weightedEvaluation_sub_eq hM hγ0 hγ1 π N
  have h1γ : 0 < 1 - γ := by linarith
  have hrow : ∀ Q p, |weightedEvaluation M γ π N Q p - Qπ p| ≤ (∑ q, |E p q|) * ‖Q - Qπ‖ :=
    fun Q p ↦ by
      have := congrFun (h1 Q) p
      rw [Pi.sub_apply] at this
      rw [this]
      exact abs_mulVec_apply_le E _ p
  have hatt : ∀ p, ∃ Q, ‖Q - Qπ‖ = 1 ∧ weightedEvaluation M γ π N Q p - Qπ p = ∑ q, |E p q| := by
    intro p
    obtain ⟨v, hv1, hv⟩ := exists_sign_vector E p
    refine ⟨Qπ + v, by rw [add_sub_cancel_left]; exact hv1, ?_⟩
    have := congrFun (h1 (Qπ + v)) p
    rw [Pi.sub_apply, add_sub_cancel_left] at this
    rw [this, hv]
  refine ⟨hrow, hatt, fun c ↦ ⟨fun h p ↦ ?_, fun h Q ↦ ?_⟩, fun hE0 ↦ ?_⟩
  · obtain ⟨Q, hQ1, hQ⟩ := hatt p
    have := h Q
    rw [hQ1, mul_one] at this
    calc ∑ q, |E p q| = weightedEvaluation M γ π N Q p - Qπ p := hQ.symm
      _ ≤ |(weightedEvaluation M γ π N Q - Qπ) p| := le_abs_self _
      _ = ‖(weightedEvaluation M γ π N Q - Qπ) p‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖weightedEvaluation M γ π N Q - Qπ‖ := norm_le_pi_norm _ p
      _ ≤ c := this
  · rcases isEmpty_or_nonempty (S × A) with hSA | ⟨⟨p₀⟩⟩
    · simp [Subsingleton.elim (weightedEvaluation M γ π N Q - Qπ) 0,
        Subsingleton.elim (Q - Qπ) 0]
    · have hc : 0 ≤ c := (sum_nonneg fun q _ ↦ abs_nonneg (E p₀ q)).trans (h p₀)
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p ↦ ?_
      rw [Real.norm_eq_abs]
      exact (hrow Q p).trans (mul_le_mul_of_nonneg_right (h p) (norm_nonneg _))
  -- Nonnegative error matrices.
  have hsum : ∀ p, ∑ q, |E p q| = 1 - (1 - γ) * ∑ q, N p q := fun p ↦ by
    rw [← sum_errorMatrix hM π N p]
    exact sum_congr rfl fun q _ ↦ abs_of_nonneg (hE0 p q)
  have hle : ∀ p, ∑ q, N p q ≤ 1 / (1 - γ) := fun p ↦ by
    have h0 : 0 ≤ ∑ q, |E p q| := sum_nonneg fun q _ ↦ abs_nonneg _
    rw [hsum p] at h0
    rw [le_div_iff₀ h1γ]
    linarith
  set K := 1 - γ • stateActionKernel M π
  have hK : IsUnit K := (stochQValue_unique_fixedPoint hM hγ0 hγ1 π).2.2.1
  have hdet : IsUnit K.det := (isUnit_iff_isUnit_det _).1 hK
  have hE : E = (K⁻¹ - N) * K := (weightedEvaluation_sub_stochQValue hM hγ0 hγ1 π N).2.2.2.1
  refine ⟨hsum, hle, fun p ↦ ⟨fun hN q ↦ ?_, fun hN ↦ ?_⟩, fun hN1 Q Q' ↦ ?_⟩
  · -- A total weight `1 / (1 - γ)` makes row `p` of `E` vanish, hence row `p` of `K⁻¹ - N`.
    have hz : ∀ j, E p j = 0 := by
      have h0 : ∑ q, E p q = 0 := by
        rw [sum_errorMatrix hM π N p, hN]
        field_simp
        ring
      exact fun j ↦ (sum_eq_zero_iff_of_nonneg fun q _ ↦ hE0 p q).1 h0 j (mem_univ j)
    have hrowz : ∀ j, (E * K⁻¹) p j = 0 := fun j ↦ by
      change ∑ i, E p i * K⁻¹ i j = 0
      exact sum_eq_zero fun i _ ↦ by rw [hz i, zero_mul]
    have hEK : E * K⁻¹ = K⁻¹ - N := by
      rw [hE, mul_assoc, mul_nonsing_inv _ hdet, mul_one]
    have := hrowz q
    rw [hEK] at this
    have h2 : (K⁻¹ - N) p q = K⁻¹ p q - N p q := rfl
    rw [h2, sub_eq_zero] at this
    exact this.symm
  · -- The rows of `K⁻¹` sum to `1 / (1 - γ)`.
    have hP := stateActionKernel_mem hM π
    have hK1 : K *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 - γ := by
      funext j
      rw [sub_mulVec, one_mulVec, smul_mulVec]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, mul_one,
        sum_row_of_mem_rowStochastic hP j]
    have hG1 : K⁻¹ *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 / (1 - γ) := by
      have h := congrArg (fun v ↦ K⁻¹ *ᵥ v) hK1
      simp only [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec] at h
      funext j
      have hj := congrFun h j
      have hlin : (K⁻¹ *ᵥ fun _ ↦ 1 - γ) j = (1 - γ) * (K⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) j := by
        simp only [mulVec, dotProduct, mul_sum]
        exact sum_congr rfl fun q _ ↦ by ring
      rw [hlin] at hj
      field_simp
      linarith
    have := congrFun hG1 p
    simp only [mulVec, dotProduct, mul_one] at this
    rw [← this]
    exact sum_congr rfl fun q _ ↦ hN q
  · -- `𝒪 Q - 𝒪 Q' = E (Q - Q')`, and every row of `|E|` sums to at most `γ`.
    have hdiff : weightedEvaluation M γ π N Q - weightedEvaluation M γ π N Q' = E *ᵥ (Q - Q') := by
      have e1 := h1 Q
      have e2 := h1 Q'
      have : weightedEvaluation M γ π N Q - weightedEvaluation M γ π N Q' =
          (weightedEvaluation M γ π N Q - Qπ) - (weightedEvaluation M γ π N Q' - Qπ) := by abel
      rw [this, e1, e2, ← mulVec_sub]
      congr 1
      abel
    rw [hdiff]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p ↦ ?_
    rw [Real.norm_eq_abs]
    refine (abs_mulVec_apply_le E _ p).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hsum p]
    have := hN1 p
    nlinarith

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
