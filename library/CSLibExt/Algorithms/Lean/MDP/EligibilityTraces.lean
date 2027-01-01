/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# True online TD(λ)

Temporal-difference learning with eligibility traces, TD(λ), has an online forward view: the
online λ-return algorithm restarts from the initial weights at every new horizon and recomputes
all past updates, each towards a λ-return built from the data seen so far. Its cost per step
grows with time. True online TD(λ) keeps one weight vector and one trace, the dutch trace, and
costs the same at every step.

* `eq_onlineLambdaReturn_of_trueOnline`: the equations of the online λ-return algorithm have a
  solution, unique on the updates they describe, and the weights of true online TD(λ) are those
  of the online λ-return algorithm at every step.

Everything is algebra in a real inner product space: no probability, and no condition on the
signs of the step sizes, of the discount or of λ.

## References

* H. van Seijen, A. R. Mahmood, P. M. Pilarski, M. C. Machado and R. S. Sutton, *True Online
  Temporal-Difference Learning*, Journal of Machine Learning Research 17(145), 1–40, 2016:
  Section 3.1, Section 6.1 and Appendix B.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.TrueOnline

open Finset

/-! ### Returns -/

/-- **$n$-step return.** For a real $\gamma$, rewards $R_1, R_2, \dots$, values $b_0, b_1, \dots$
used for the states and natural numbers $k$ and $n$, $G_k^{(n)} = \sum_{i < n} \gamma^i R_{k+i+1} +
\gamma^n b_{k+n}$.

Source: the $n$-step return of H. van Seijen, A. R. Mahmood, P. M. Pilarski, M. C. Machado and R. S.
Sutton, *True Online Temporal-Difference Learning*, Journal of Machine Learning Research 17(145),
1–40, 2016, Section 3.1, with given values $b_j$. -/
def nStepReturn (γ : ℝ) (R b : ℕ → ℝ) (k n : ℕ) : ℝ :=
  ∑ i ∈ range n, γ ^ i * R (k + i + 1) + γ ^ n * b (k + n)

/-- **λ-return cut at a horizon.** For reals $\gamma$ and $\lambda$, rewards $R$, values $b$ and
natural numbers $k$ and $h$, $G_k^{\lambda|h} = (1 - \lambda) \sum_{n=1}^{h-k-1} \lambda^{n-1}
G_k^{(n)} + \lambda^{h-k-1} G_k^{(h-k)}$, with the $n$-step returns $G_k^{(n)}$, $0^0 = 1$, and $h -
k - 1$ and $h - k$ read as $0$ when they are negative.

Source: the λ-return truncated at the horizon of H. van Seijen, A. R. Mahmood, P. M. Pilarski, M. C.
Machado and R. S. Sutton, *True Online Temporal-Difference Learning*, Journal of Machine Learning
Research 17(145), 1–40, 2016, Section 3.1. -/
def lambdaReturn (γ lam : ℝ) (R b : ℕ → ℝ) (k h : ℕ) : ℝ :=
  (1 - lam) * ∑ n ∈ range (h - k - 1), lam ^ n * nStepReturn γ R b k (n + 1) +
    lam ^ (h - k - 1) * nStepReturn γ R b k (h - k)

-- The λ-return with the horizon one step after `k` is the one-step return.
private theorem lambdaReturn_succ_self (γ lam : ℝ) (R b : ℕ → ℝ) (k : ℕ) :
    lambdaReturn γ lam R b k (k + 1) = R (k + 1) + γ * b (k + 1) := by
  simp [lambdaReturn, nStepReturn, show k + 1 - k = 1 by omega]

-- One more step in an `n`-step return.
private theorem nStepReturn_succ (γ : ℝ) (R b : ℕ → ℝ) (k n : ℕ) :
    nStepReturn γ R b k (n + 1) =
      nStepReturn γ R b k n + γ ^ n * (R (k + n + 1) + γ * b (k + n + 1) - b (k + n)) := by
  simp only [nStepReturn, Finset.sum_range_succ, show k + (n + 1) = k + n + 1 by omega]
  ring

-- Moving the horizon from `h` to `h + 1` adds `(γλ)^{h-k} (R_{h+1} + γ b_{h+1} - b_h)`.
private theorem lambdaReturn_succ_sub (γ lam : ℝ) (R b : ℕ → ℝ) {k h : ℕ} (hkh : k < h) :
    lambdaReturn γ lam R b k (h + 1) - lambdaReturn γ lam R b k h =
      (γ * lam) ^ (h - k) * (R (h + 1) + γ * b (h + 1) - b h) := by
  obtain ⟨m, rfl⟩ : ∃ m, h = k + m + 1 := ⟨h - k - 1, by omega⟩
  have h1 : k + m + 1 + 1 - k - 1 = m + 1 := by omega
  have h2 : k + m + 1 + 1 - k = m + 1 + 1 := by omega
  have h3 : k + m + 1 - k - 1 = m := by omega
  have h4 : k + m + 1 - k = m + 1 := by omega
  rw [lambdaReturn, lambdaReturn, h1, h2, h3, h4, Finset.sum_range_succ, nStepReturn_succ γ R b k
    (m + 1), show k + (m + 1) = k + m + 1 by omega, mul_pow]
  ring

/-! ### The two algorithms -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Equations of the online λ-return algorithm.** Let $E$ be a real inner product space, $\gamma$
and $\lambda$ reals, $\alpha_k$ step sizes, $R$ rewards, $\varphi_k \in E$ features, $\theta_0 \in
E$ initial weights and $\theta^h_k \in E$ weights for every horizon $h$ and step $k$. The equations
are $\theta^h_0 = \theta_0$ for every $h$ and, for $k < h$, $\theta^h_{k+1} = \theta^h_k + \alpha_k
(G_k^{\lambda|h} - \langle \theta^h_k, \varphi_k \rangle) \varphi_k$, where the λ-return cut at $h$
uses the values $\langle \theta^{j-1}_{j-1}, \varphi_j \rangle$ at the times $j$, with $j - 1$ read
as $0$ for $j = 0$.

Source: the online λ-return algorithm of H. van Seijen, A. R. Mahmood, P. M. Pilarski, M. C. Machado
and R. S. Sutton, *True Online Temporal-Difference Learning*, Journal of Machine Learning Research
17(145), 1–40, 2016, Section 3.1, equations (6) and (7). -/
def IsOnlineLambdaReturn (γ lam : ℝ) (α R : ℕ → ℝ) (φ : ℕ → E) (θ₀ : E) (Θ : ℕ → ℕ → E) :
    Prop :=
  (∀ h, Θ h 0 = θ₀) ∧ ∀ h k, k < h → Θ h (k + 1) = Θ h k + (α k *
    (lambdaReturn γ lam R (fun j => inner ℝ (Θ (j - 1) (j - 1)) (φ j)) k h -
      inner ℝ (Θ h k) (φ k))) • φ k

-- The updates of the online λ-return algorithm with given values `b` of the visited states.
private noncomputable def rows (γ lam : ℝ) (α R : ℕ → ℝ) (φ : ℕ → E) (θ₀ : E) (b : ℕ → ℝ)
    (h : ℕ) : ℕ → E
  | 0 => θ₀
  | k + 1 => rows γ lam α R φ θ₀ b h k +
      (α k * (lambdaReturn γ lam R b k h - inner ℝ (rows γ lam α R φ θ₀ b h k) (φ k))) • φ k

-- The dutch traces of true online TD(λ).
private noncomputable def traces (γ lam : ℝ) (α : ℕ → ℝ) (φ : ℕ → E) : ℕ → E
  | 0 => α 0 • φ 0
  | t + 1 => (γ * lam) • traces γ lam α φ t + α (t + 1) • φ (t + 1) -
      (α (t + 1) * (γ * lam) * inner ℝ (traces γ lam α φ t) (φ (t + 1))) • φ (t + 1)

-- The pairs `(θ_t, θ_{t+1})` of weights of true online TD(λ).
private noncomputable def weightPairs (γ lam : ℝ) (α R : ℕ → ℝ) (φ : ℕ → E) (θ₀ : E) :
    ℕ → E × E
  | 0 => (θ₀, θ₀ + (R 1 + γ * inner ℝ θ₀ (φ 1) - inner ℝ θ₀ (φ 0)) • traces γ lam α φ 0 +
      (α 0 * (inner ℝ θ₀ (φ 0) - inner ℝ θ₀ (φ 0))) • φ 0)
  | t + 1 => ((weightPairs γ lam α R φ θ₀ t).2, (weightPairs γ lam α R φ θ₀ t).2 +
      (R (t + 1 + 1) + γ * inner ℝ (weightPairs γ lam α R φ θ₀ t).2 (φ (t + 1 + 1)) -
        inner ℝ (weightPairs γ lam α R φ θ₀ t).1 (φ (t + 1))) • traces γ lam α φ (t + 1) +
      (α (t + 1) * (inner ℝ (weightPairs γ lam α R φ θ₀ t).1 (φ (t + 1)) -
        inner ℝ (weightPairs γ lam α R φ θ₀ t).2 (φ (t + 1)))) • φ (t + 1))

-- The diagonal of a family of updates with values `b` is the sequence of true online weights, as
-- soon as each value `b (j + 1)` is given by the weights of the previous horizon.
private theorem diag_eq {γ lam : ℝ} {α R b : ℕ → ℝ} {φ : ℕ → E} {Θ : ℕ → ℕ → E}
    {θ e : ℕ → E} (hΘ0 : ∀ h, Θ h 0 = θ 0)
    (hΘ : ∀ h k, k < h → Θ h (k + 1) = Θ h k +
      (α k * (lambdaReturn γ lam R b k h - inner ℝ (Θ h k) (φ k))) • φ k)
    (hb : ∀ j, Θ j j = θ j → b (j + 1) = inner ℝ (θ j) (φ (j + 1)))
    (he0 : e 0 = α 0 • φ 0)
    (he : ∀ t, e (t + 1) = (γ * lam) • e t + α (t + 1) • φ (t + 1) -
      (α (t + 1) * (γ * lam) * inner ℝ (e t) (φ (t + 1))) • φ (t + 1))
    (hθ : ∀ t, θ (t + 1) = θ t +
      (R (t + 1) + γ * inner ℝ (θ t) (φ (t + 1)) - inner ℝ (θ (t - 1)) (φ t)) • e t +
        (α t * (inner ℝ (θ (t - 1)) (φ t) - inner ℝ (θ t) (φ t))) • φ t) :
    ∀ t, Θ t t = θ t := by
  -- The trace before its last feature: `c 0 = 0` and `c (k + 1) = γ λ e k`.
  set c : ℕ → E := fun k => if k = 0 then 0 else (γ * lam) • e (k - 1)
  have hc0 : c 0 = 0 := by simp [c]
  have hcs : ∀ k, c (k + 1) = (γ * lam) • e k := fun k => by simp [c]
  have hec : ∀ k, e k = c k + α k • φ k - (α k * inner ℝ (c k) (φ k)) • φ k := fun k => by
    cases k with
    | zero => simp [hc0, he0]
    | succ k =>
      rw [he, hcs, real_inner_smul_left]
      congr 2
      ring
  suffices H : ∀ h, ∀ j ≤ h, Θ j j = θ j from fun t => H t t le_rfl
  intro h
  induction h with
  | zero => intro j hj; obtain rfl : j = 0 := by omega
            exact hΘ0 0
  | succ h ih =>
    intro j hj
    rcases Nat.lt_or_ge j (h + 1) with hjh | hjh
    · exact ih j (by omega)
    obtain rfl : j = h + 1 := by omega
    set δ := R (h + 1) + γ * inner ℝ (θ h) (φ (h + 1)) - inner ℝ (θ (h - 1)) (φ h)
    have hbh : b (h + 1) = inner ℝ (θ h) (φ (h + 1)) := hb h (ih h le_rfl)
    -- The weights of horizons `h + 1` and `h` differ along the trace.
    have hdiff : ∀ k ≤ h, Θ (h + 1) k = Θ h k + ((γ * lam) ^ (h - k) * δ) • c k := by
      intro k hk
      induction k with
      | zero => rw [hΘ0, hΘ0, hc0, smul_zero, add_zero]
      | succ k ihk =>
        have hkh : k < h := by omega
        have hbδ : R (h + 1) + γ * b (h + 1) - b h = δ := by
          have h' := hb (h - 1) (ih (h - 1) (by omega))
          rw [show h - 1 + 1 = h by omega] at h'
          rw [hbh, h']
        have ih' := ihk (by omega)
        have hG := lambdaReturn_succ_sub γ lam R b hkh
        rw [hbδ] at hG
        obtain ⟨m, hm⟩ : ∃ m, h - k = m + 1 := ⟨h - k - 1, by omega⟩
        have hm' : h - (k + 1) = m := by omega
        rw [hΘ (h + 1) k (by omega), hΘ h k hkh, ih', hm', hcs, hec k]
        rw [hm] at ih' hG ⊢
        have hG' : lambdaReturn γ lam R b k (h + 1) =
            lambdaReturn γ lam R b k h + (γ * lam) ^ (m + 1) * δ := by linarith
        rw [hG', inner_add_left, real_inner_smul_left, pow_succ]
        module
    have hh := hdiff h le_rfl
    rw [Nat.sub_self, pow_zero, one_mul, ih h le_rfl] at hh
    rw [hθ h, hΘ (h + 1) h (by omega), hh, lambdaReturn_succ_self, hec h, inner_add_left,
      real_inner_smul_left, hbh]
    simp only [δ]
    module

/-- **True online TD(λ) computes the online λ-return algorithm.** Let $E$ be a real inner product
space, let $\gamma$ and $\lambda$ be real numbers, let $\alpha_0, \alpha_1, \dots$ be real step
sizes, let $R_1, R_2, \dots$ be real rewards, let $\varphi_0, \varphi_1, \dots \in E$ be features
and let $\theta_0 \in E$ be initial weights. The online λ-return algorithm restarts from
$\theta_0$ at every horizon $h$ and performs $h$ updates: with $\theta^h_0 = \theta_0$,
$$\theta^h_{k+1} = \theta^h_k + \alpha_k \bigl(G_k^{\lambda|h} - \langle \theta^h_k, \varphi_k
\rangle\bigr) \varphi_k \quad (k < h),$$
where the λ-return cut at $h$,
$G_k^{\lambda|h} = (1 - \lambda) \sum_{n=1}^{h-k-1} \lambda^{n-1} G_k^{(n)} +
\lambda^{h-k-1} G_k^{(h-k)}$ (with $0^0 = 1$), is built from the $n$-step returns
$G_k^{(n)} = \sum_{i < n} \gamma^i R_{k+i+1} + \gamma^n \langle \theta^{k+n-1}_{k+n-1},
\varphi_{k+n} \rangle$, which use the latest weights available at each time.
1. These equations have a solution, and any two solutions agree on all $\theta^h_k$ with
   $k \le h$.
2. Let $\theta_t$ and $e_t$ be the weights and the traces of true online TD(λ): $\theta_0$ as
   above, $e_0 = \alpha_0 \varphi_0$ and, for $t \ge 1$,
   $e_t = \gamma\lambda\, e_{t-1} + \alpha_t \varphi_t -
   \alpha_t \gamma\lambda \langle e_{t-1}, \varphi_t \rangle \varphi_t$;
   with $\theta_{-1} = \theta_0$ (any value gives the same $\theta_1$) and
   $\delta_t = R_{t+1} + \gamma \langle \theta_t, \varphi_{t+1} \rangle -
   \langle \theta_{t-1}, \varphi_t \rangle$, the weights are updated by
   $$\theta_{t+1} = \theta_t + \delta_t e_t + \alpha_t \bigl(\langle \theta_{t-1}, \varphi_t
   \rangle - \langle \theta_t, \varphi_t \rangle\bigr) \varphi_t.$$
   Then $\theta_t = \theta^t_t$ for every $t$.

Source: H. van Seijen, A. R. Mahmood, P. M. Pilarski, M. C. Machado and R. S. Sutton, *True Online
Temporal-Difference Learning*, Journal of Machine Learning Research 17(145), 1–40, 2016: the online
λ-return algorithm is its Section 3.1, equations (6) and (7), and true online TD(λ) with step sizes
that vary is its Section 6.1, equations (15)–(17); its Appendix B derives the equations for a
constant step size, with products of matrices. Here the features lie in any real inner product space
and the step sizes vary. The increment of the λ-return from one horizon to the next is equation (26)
of its Appendix B (p. 32); the induction on the horizon, which replaces the products of matrices,
and item 1 are derived here. True online TD(λ) and its equality with the online λ-return algorithm
are the subject of H. van Seijen and R. S. Sutton, *True Online TD(λ)*, Proceedings of the 31st
International Conference on Machine Learning, PMLR 32(1), 692–700, 2014 (not read; unverified). -/
theorem eq_onlineLambdaReturn_of_trueOnline (γ lam : ℝ) (α R : ℕ → ℝ) (φ : ℕ → E) (θ₀ : E) :
    ((∃ Θ, IsOnlineLambdaReturn γ lam α R φ θ₀ Θ) ∧
      ∀ Θ Θ', IsOnlineLambdaReturn γ lam α R φ θ₀ Θ → IsOnlineLambdaReturn γ lam α R φ θ₀ Θ' →
        ∀ h k, k ≤ h → Θ h k = Θ' h k) ∧
    ∀ Θ, IsOnlineLambdaReturn γ lam α R φ θ₀ Θ → ∀ θ e : ℕ → E, θ 0 = θ₀ →
      e 0 = α 0 • φ 0 →
      (∀ t, e (t + 1) = (γ * lam) • e t + α (t + 1) • φ (t + 1) -
        (α (t + 1) * (γ * lam) * inner ℝ (e t) (φ (t + 1))) • φ (t + 1)) →
      (∀ t, θ (t + 1) = θ t +
        (R (t + 1) + γ * inner ℝ (θ t) (φ (t + 1)) - inner ℝ (θ (t - 1)) (φ t)) • e t +
          (α t * (inner ℝ (θ (t - 1)) (φ t) - inner ℝ (θ t) (φ t))) • φ t) →
      ∀ t, θ t = Θ t t := by
  -- The diagonal of every solution is given by true online TD(λ).
  have hmain : ∀ Θ, IsOnlineLambdaReturn γ lam α R φ θ₀ Θ → ∀ θ e : ℕ → E, θ 0 = θ₀ →
      e 0 = α 0 • φ 0 →
      (∀ t, e (t + 1) = (γ * lam) • e t + α (t + 1) • φ (t + 1) -
        (α (t + 1) * (γ * lam) * inner ℝ (e t) (φ (t + 1))) • φ (t + 1)) →
      (∀ t, θ (t + 1) = θ t +
        (R (t + 1) + γ * inner ℝ (θ t) (φ (t + 1)) - inner ℝ (θ (t - 1)) (φ t)) • e t +
          (α t * (inner ℝ (θ (t - 1)) (φ t) - inner ℝ (θ t) (φ t))) • φ t) →
      ∀ t, θ t = Θ t t := by
    rintro Θ ⟨hΘ0, hΘ⟩ θ e hθ0 he0 he hθ t
    refine (diag_eq (fun h => (hΘ0 h).trans hθ0.symm) hΘ (fun j hj => ?_) he0 he hθ t).symm
    simp only [Nat.add_sub_cancel, hj]
  -- True online TD(λ) has a solution.
  set e := traces γ lam α φ
  set θ : ℕ → E := fun t => (weightPairs γ lam α R φ θ₀ t).1
  have he0 : e 0 = α 0 • φ 0 := rfl
  have he : ∀ t, e (t + 1) = (γ * lam) • e t + α (t + 1) • φ (t + 1) -
      (α (t + 1) * (γ * lam) * inner ℝ (e t) (φ (t + 1))) • φ (t + 1) := fun t => rfl
  have hθ : ∀ t, θ (t + 1) = θ t +
      (R (t + 1) + γ * inner ℝ (θ t) (φ (t + 1)) - inner ℝ (θ (t - 1)) (φ t)) • e t +
        (α t * (inner ℝ (θ (t - 1)) (φ t) - inner ℝ (θ t) (φ t))) • φ t := fun t => by
    cases t with
    | zero => rfl
    | succ t =>
      cases t with
      | zero => rfl
      | succ t => rfl
  refine ⟨⟨?_, fun Θ Θ' hΘ hΘ' h k hk => ?_⟩, hmain⟩
  · -- A solution: the updates with the values given by true online TD(λ).
    set b : ℕ → ℝ := fun j => inner ℝ (θ (j - 1)) (φ j)
    set Θ := rows γ lam α R φ θ₀ b
    have hdiag : ∀ t, Θ t t = θ t := diag_eq (fun h => rfl) (fun h k _ => rfl)
      (fun j _ => by simp only [b, Nat.add_sub_cancel]) he0 he hθ
    have hval : (fun j => inner ℝ (Θ (j - 1) (j - 1)) (φ j)) = b := funext fun j => by
      simp only [b, hdiag]
    exact ⟨Θ, fun h => rfl, fun h k _ => by rw [hval]; rfl⟩
  · -- Uniqueness: both diagonals are those of true online TD(λ), so the values agree.
    have hd : ∀ t, Θ t t = Θ' t t := fun t =>
      ((hmain Θ hΘ θ e rfl he0 he hθ t).symm).trans (hmain Θ' hΘ' θ e rfl he0 he hθ t)
    have hval : (fun j => inner ℝ (Θ (j - 1) (j - 1)) (φ j)) =
        fun j => inner ℝ (Θ' (j - 1) (j - 1)) (φ j) := funext fun j => by rw [hd]
    induction k with
    | zero => rw [hΘ.1, hΘ'.1]
    | succ k ih =>
      rw [hΘ.2 h k (by omega), hΘ'.2 h k (by omega), hval, ih (by omega)]

end Cslib.Algorithms.Lean.MarkovDecision.TrueOnline
