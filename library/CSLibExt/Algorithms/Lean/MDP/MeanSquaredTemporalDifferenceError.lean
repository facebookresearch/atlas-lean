/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Stationary

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The minimizer of the mean squared temporal-difference error

Temporal-difference learning looks for the value $V^\pi$ of a Markov reward process, the solution
of $V = r + \gamma P V$. A natural idea is to make the temporal-difference error
$r(s) + \gamma V(s') - V(s)$ of each observed transition small, by minimizing its mean square. What
does this find?

Let $P$ be a row-stochastic matrix on a finite set $S$ of states, $r : S \to \mathbb R$ a reward,
$\gamma$ a discount and $d \ge 0$ weights on the states, stationary for $P$:
$\sum_s d(s) P(s, s') = d(s')$ for every state $s'$. The loss is
$$L(V) = \sum_s d(s) \sum_{s'} P(s, s') \bigl(r(s) + \gamma V(s') - V(s)\bigr)^2,$$
with $(PV)(s) = \sum_{s'} P(s, s') V(s')$.

* `meanSquaredTDError`: the loss $L$.
* `isMinOn_iff`: for every real $\gamma$, the minimizers of $L$ are the solutions of a linear
  equation.
* `exists_unique_minimizer`: for positive weights and $|\gamma| < 1$, $L$ has exactly one
  minimizer.
* `minimizer_sum_eq`: for $0 \le \gamma < 1$, a minimizer has the same $d$-weighted sum as the
  value.
* `value_isMinOn_iff`: for $0 < \gamma < 1$ and any weights $d \ge 0$, the value minimizes $L$
  exactly when $V^\pi(s') = (PV^\pi)(s)$ for every transition from $s$ to $s'$ with $d(s) \ne 0$
  and $P(s, s') \ne 0$, that is, when the value is the same at all successors of each state of
  positive weight.
* `isMinOn_iff_of_detailedBalance`: for positive weights with $d(s) P(s, s') = d(s') P(s', s)$, the
  minimizers solve $(1 + \gamma^2) V - 2\gamma P V = r - \gamma P r$.

**Reading.** The value need not minimize $L$. On two states whose next state is uniform, with
weights $d = (1/2, 1/2)$, $r = (1, 0)$ and $\gamma = 1/2$, the minimizer is $(7/5, 3/5)$ and the
value is $(3/2, 1/2)$; the two have the same weighted sum. The value minimizes $L$ for the chain on
three states that moves from the first state to the second or the third with probability $1/2$ each
and from both back to the first, with weights $1$, rewards $(1, 2, 2)$ and $\gamma = 1/2$.

## References

* R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, 2nd edition, MIT Press,
  2018.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.MeanSquaredTDError

open Finset Matrix
open Cslib.Algorithms.Lean.MarkovDecision.Simplex (mrpValue mrpValue_eq)

variable {S : Type*} [Fintype S]

/-- **Mean squared temporal-difference error.** For a real matrix $P$ on a finite set $S$ of states,
a reward $r : S \to \mathbb R$, a real number $\gamma$, weights $d : S \to \mathbb R$ and values
$V : S \to \mathbb R$, the number
$$L(V) = \sum_s d(s) \sum_{s'} P(s, s') \bigl(r(s) + \gamma V(s') - V(s)\bigr)^2.$$
When $P$ is row-stochastic and $d$ is a probability vector, it is the mean of the square of the
temporal-difference error $r(s) + \gamma V(s') - V(s)$ of one transition, when the state $s$ has law
$d$ and the next state $s'$ has law $P(s, \cdot)$.

Source: the mean squared temporal-difference error of R. S. Sutton and A. G. Barto, *Reinforcement
Learning: An Introduction*, 2nd edition, MIT Press, 2018, Section 11.5, in substance; written here
for tabular values and a reward that depends on the state. -/
def meanSquaredTDError (P : Matrix S S ℝ) (r : S → ℝ) (γ : ℝ) (d V : S → ℝ) : ℝ :=
  ∑ s, d s * ∑ s', P s s' * (r s + γ * V s' - V s) ^ 2

/-! ### The gradient -/

section Gradient

variable {P : Matrix S S ℝ} {d : S → ℝ} {γ : ℝ}

-- Half the gradient of the loss at `V`, coordinate `u`.
private def grad (P : Matrix S S ℝ) (r : S → ℝ) (γ : ℝ) (d V : S → ℝ) (u : S) : ℝ :=
  γ * ∑ s, d s * P s u * (r s + γ * V u - V s) - d u * ∑ s', P u s' * (r u + γ * V s' - V u)

-- The loss along `V + W` is the loss at `V`, plus twice the pairing of `W` with half the gradient,
-- plus the loss of `W` without reward.
private lemma expand (P : Matrix S S ℝ) (r : S → ℝ) (γ : ℝ) (d V W : S → ℝ) :
    meanSquaredTDError P r γ d (V + W) = meanSquaredTDError P r γ d V +
      2 * ∑ u, W u * grad P r γ d V u + meanSquaredTDError P 0 γ d W := by
  have hA : ∑ s, ∑ s', d s * P s s' * (r s + γ * V s' - V s) * γ * W s' =
      ∑ u, W u * (γ * ∑ s, d s * P s u * (r s + γ * V u - V s)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hB : ∑ s, ∑ s', W s * (d s * (P s s' * (r s + γ * V s' - V s))) =
      ∑ u, W u * (d u * ∑ s', P u s' * (r u + γ * V s' - V u)) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have hcross : ∑ s, ∑ s', (d s * P s s' * (r s + γ * V s' - V s) * γ * W s' -
      W s * (d s * (P s s' * (r s + γ * V s' - V s)))) = ∑ u, W u * grad P r γ d V u := by
    unfold grad
    simp only [Finset.sum_sub_distrib]
    rw [hA, hB, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  have key : ∀ s s', d s * (P s s' * (r s + γ * (V + W) s' - (V + W) s) ^ 2) =
      d s * (P s s' * (r s + γ * V s' - V s) ^ 2) +
      2 * (d s * P s s' * (r s + γ * V s' - V s) * γ * W s' -
        W s * (d s * (P s s' * (r s + γ * V s' - V s)))) +
      d s * (P s s' * ((0 : S → ℝ) s + γ * W s' - W s) ^ 2) := by
    intro s s'
    simp only [Pi.add_apply, Pi.zero_apply]
    ring
  rw [← hcross]
  unfold meanSquaredTDError
  simp only [Finset.mul_sum, key, Finset.sum_add_distrib]

-- The gradient is affine in the values.
private lemma grad_add_smul (P : Matrix S S ℝ) (r : S → ℝ) (γ : ℝ) (d V W : S → ℝ) (c : ℝ)
    (u : S) : grad P r γ d (V + c • W) u = grad P r γ d V u + c * grad P 0 γ d W u := by
  have h1 : ∑ s, d s * P s u * (r s + γ * (V + c • W) u - (V + c • W) s) =
      ∑ s, d s * P s u * (r s + γ * V u - V s) +
        c * ∑ s, d s * P s u * ((0 : S → ℝ) s + γ * W u - W s) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  have h2 : ∑ s', P u s' * (r u + γ * (V + c • W) s' - (V + c • W) u) =
      ∑ s', P u s' * (r u + γ * V s' - V u) +
        c * ∑ s', P u s' * ((0 : S → ℝ) u + γ * W s' - W u) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s' _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  unfold grad
  rw [h1, h2]
  ring

-- The loss without reward is homogeneous of degree two.
private lemma loss_smul (P : Matrix S S ℝ) (γ : ℝ) (d W : S → ℝ) (c : ℝ) :
    meanSquaredTDError P 0 γ d (c • W) = c ^ 2 * meanSquaredTDError P 0 γ d W := by
  unfold meanSquaredTDError
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  ring

-- With nonnegative weights and a nonnegative matrix the loss is nonnegative.
private lemma loss_nonneg (hP : ∀ s s', 0 ≤ P s s') (hd : ∀ s, 0 ≤ d s) (r V : S → ℝ) :
    0 ≤ meanSquaredTDError P r γ d V :=
  Finset.sum_nonneg fun s _ => mul_nonneg (hd s)
    (Finset.sum_nonneg fun s' _ => mul_nonneg (hP s s') (sq_nonneg _))

-- The minimizers are the zeros of the gradient.
private lemma isMinOn_iff_grad (hP : ∀ s s', 0 ≤ P s s') (hd : ∀ s, 0 ≤ d s) (r V : S → ℝ) :
    IsMinOn (meanSquaredTDError P r γ d) Set.univ V ↔ ∀ u, grad P r γ d V u = 0 := by
  constructor
  · intro hmin
    set g : S → ℝ := grad P r γ d V
    set q := meanSquaredTDError P 0 γ d g
    set G := ∑ u, g u * g u
    have hq : 0 ≤ q := loss_nonneg hP hd 0 g
    set t := -G / (q + 1)
    have ht : t * (q + 1) = -G := by
      simp only [t]
      field_simp
    have h := isMinOn_iff.1 hmin (V + t • g) (Set.mem_univ _)
    rw [expand, loss_smul] at h
    have hlin : ∑ u, (t • g) u * g u = t * G := by
      simp only [G, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [hlin] at h
    have ht0 : t = 0 := by nlinarith [sq_nonneg t]
    have hG : G = 0 := by rw [← neg_eq_zero, ← ht, ht0, zero_mul]
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => mul_self_nonneg (g u)).1 hG
    exact fun u => mul_self_eq_zero.1 (hsq u (Finset.mem_univ u))
  · intro hg
    refine isMinOn_iff.2 fun x _ => ?_
    have h := expand P r γ d V (x - V)
    rw [add_sub_cancel] at h
    rw [h]
    simp only [hg, mul_zero, Finset.sum_const_zero, add_zero]
    linarith [loss_nonneg hP hd (γ := γ) 0 (x - V)]

-- A stationary weight vector sums the columns of the matrix.
private lemma sum_mul_col (hstat : d ᵥ* P = d) (u : S) : ∑ s, d s * P s u = d u := by
  have h := congrFun hstat u
  simpa [vecMul, dotProduct] using h

end Gradient

/-! ### The normal equation -/

section NormalEquation

variable [DecidableEq S] {P : Matrix S S ℝ} {d : S → ℝ} {γ : ℝ}

-- With stationary weights, half the gradient is the residual of the normal equation.
private lemma grad_eq (hP : P ∈ rowStochastic ℝ S) (hstat : d ᵥ* P = d) (r V : S → ℝ)
    (u : S) : grad P r γ d V u =
      (1 + γ ^ 2) * d u * V u - γ * d u * (P *ᵥ V) u - γ * ((fun s => d s * V s) ᵥ* P) u -
        (d u * r u - γ * ((fun s => d s * r s) ᵥ* P) u) := by
  have h1 : ∑ s, d s * P s u * (r s + γ * V u - V s) =
      ((fun s => d s * r s) ᵥ* P) u + γ * V u * d u - ((fun s => d s * V s) ᵥ* P) u := by
    rw [← sum_mul_col hstat u]
    simp only [vecMul, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have h2 : ∑ s', P u s' * (r u + γ * V s' - V u) = r u + γ * (P *ᵥ V) u - V u := by
    have hrow := sum_row_of_mem_rowStochastic hP u
    calc ∑ s', P u s' * (r u + γ * V s' - V u)
        = (r u - V u) * ∑ s', P u s' + γ * ∑ s', P u s' * V s' := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s' _ => by ring
      _ = r u + γ * (P *ᵥ V) u - V u := by
          rw [hrow]
          simp only [mulVec, dotProduct]
          ring
  unfold grad
  rw [h1, h2]
  ring

end NormalEquation

/-- **For a stochastic matrix with stationary weights $d \ge 0$, the minimizers of the mean squared
temporal-difference error are the solutions of a linear equation.** Let $P$ be a row-stochastic
matrix on a finite set $S$, $d \ge 0$ weights on $S$ with $\sum_s d(s) P(s, s') = d(s')$ for every
$s'$, $\gamma$ a real number, $r : S \to \mathbb R$ a reward and
$L(V) = \sum_s d(s) \sum_{s'} P(s, s') (r(s) + \gamma V(s') - V(s))^2$. Then a function $V$ on $S$
minimizes $L$ over all functions on $S$ if and only if, for every state $s$,
$$(1 + \gamma^2) d(s) V(s) - \gamma d(s) (PV)(s) - \gamma \sum_u d(u) V(u) P(u, s)
  = d(s) r(s) - \gamma \sum_u d(u) r(u) P(u, s),$$
where $(PV)(s) = \sum_{s'} P(s, s') V(s')$.

Source: derived here. -/
theorem isMinOn_iff [DecidableEq S] {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {d : S → ℝ} (hd : ∀ s, 0 ≤ d s) (hstat : d ᵥ* P = d) (γ : ℝ) (r V : S → ℝ) :
    IsMinOn (meanSquaredTDError P r γ d) Set.univ V ↔ ∀ s,
      (1 + γ ^ 2) * d s * V s - γ * d s * (P *ᵥ V) s - γ * ((fun u => d u * V u) ᵥ* P) s =
        d s * r s - γ * ((fun u => d u * r u) ᵥ* P) s := by
  rw [isMinOn_iff_grad (fun s s' => nonneg_of_mem_rowStochastic hP) hd]
  refine forall_congr' fun s => ?_
  rw [grad_eq hP hstat, sub_eq_zero]

/-! ### Existence and uniqueness -/

section Unique

variable [DecidableEq S] {P : Matrix S S ℝ} {d : S → ℝ} {γ : ℝ}

-- The loss without reward bounds the weighted squares of the values.
private lemma sq_le_loss (hP : P ∈ rowStochastic ℝ S) (hd : ∀ s, 0 ≤ d s)
    (hstat : d ᵥ* P = d) (W : S → ℝ) :
    (1 - |γ|) ^ 2 * ∑ s, d s * W s ^ 2 ≤ meanSquaredTDError P 0 γ d W := by
  have hpt : ∀ s s', d s * (P s s' * ((γ ^ 2 - |γ|) * W s' ^ 2 + (1 - |γ|) * W s ^ 2)) ≤
      d s * (P s s' * ((0 : S → ℝ) s + γ * W s' - W s) ^ 2) := by
    intro s s'
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (nonneg_of_mem_rowStochastic hP)) (hd s)
    have h2 : 2 * (γ * W s' * W s) ≤ |γ| * (W s' ^ 2 + W s ^ 2) := by
      rcases abs_cases γ with ⟨hg, hpos⟩ | ⟨hg, hneg⟩
      · rw [hg]
        nlinarith [mul_nonneg hpos (sq_nonneg (W s' - W s))]
      · rw [hg]
        nlinarith [mul_nonneg (neg_nonneg.2 hneg.le) (sq_nonneg (W s' + W s))]
    simp only [Pi.zero_apply]
    nlinarith [h2, sq_abs γ]
  have hrow := sum_row_of_mem_rowStochastic hP
  calc (1 - |γ|) ^ 2 * ∑ s, d s * W s ^ 2
      = ∑ s, ∑ s', d s * (P s s' * ((γ ^ 2 - |γ|) * W s' ^ 2 + (1 - |γ|) * W s ^ 2)) := by
        have hA : ∑ s, ∑ s', d s * P s s' * W s' ^ 2 = ∑ s, d s * W s ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← sum_mul_col hstat u, Finset.sum_mul]
        have hB : ∑ s, ∑ s', d s * W s ^ 2 * P s s' = ∑ s, d s * W s ^ 2 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.mul_sum, hrow, mul_one]
        rw [show ∑ s, ∑ s', d s * (P s s' * ((γ ^ 2 - |γ|) * W s' ^ 2 + (1 - |γ|) * W s ^ 2)) =
            (γ ^ 2 - |γ|) * ∑ s, ∑ s', d s * P s s' * W s' ^ 2 +
              (1 - |γ|) * ∑ s, ∑ s', d s * W s ^ 2 * P s s' by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s' _ => by ring, hA, hB, ← sq_abs γ]
        ring
    _ ≤ ∑ s, ∑ s', d s * (P s s' * ((0 : S → ℝ) s + γ * W s' - W s) ^ 2) :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ => hpt s s'
    _ = meanSquaredTDError P 0 γ d W := by
        unfold meanSquaredTDError
        simp only [Finset.mul_sum]

-- With positive weights and `|γ| < 1`, only zero has loss zero without reward.
private lemma eq_zero_of_loss_eq_zero (hP : P ∈ rowStochastic ℝ S) (hd : ∀ s, 0 < d s)
    (hstat : d ᵥ* P = d) (hγ : |γ| < 1) {W : S → ℝ}
    (hW : meanSquaredTDError P 0 γ d W = 0) : W = 0 := by
  have h := sq_le_loss hP (fun s => (hd s).le) hstat (γ := γ) W
  rw [hW] at h
  have hpos : 0 < (1 - |γ|) ^ 2 := by
    have : 0 < 1 - |γ| := by linarith
    positivity
  have hsum : ∑ s, d s * W s ^ 2 = 0 := by
    have h0 : 0 ≤ ∑ s, d s * W s ^ 2 :=
      Finset.sum_nonneg fun s _ => mul_nonneg (hd s).le (sq_nonneg _)
    nlinarith
  funext s
  have hs := (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
    mul_nonneg (hd s).le (sq_nonneg (W s))).1 hsum s (Finset.mem_univ s)
  rcases mul_eq_zero.1 hs with h1 | h1
  · exact absurd h1 (hd s).ne'
  · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1

end Unique

/-- **For a stochastic matrix with stationary positive weights and $|\gamma| < 1$, the mean squared
temporal-difference error has exactly one minimizer.** Let $P$ be a row-stochastic matrix on a
finite set $S$, $d$ weights with $d(s) > 0$ for every $s$ and $\sum_s d(s) P(s, s') = d(s')$ for
every $s'$, $\gamma$ a real number with $|\gamma| < 1$, $r : S \to \mathbb R$ a reward and
$L(V) = \sum_s d(s) \sum_{s'} P(s, s') (r(s) + \gamma V(s') - V(s))^2$. Then exactly one function on
$S$ minimizes $L$ over all functions on $S$.

Source: derived here. -/
theorem exists_unique_minimizer [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) {d : S → ℝ} (hd : ∀ s, 0 < d s) (hstat : d ᵥ* P = d)
    {γ : ℝ} (hγ : |γ| < 1) (r : S → ℝ) :
    ∃! V, IsMinOn (meanSquaredTDError P r γ d) Set.univ V := by
  have hP0 : ∀ s s', 0 ≤ P s s' := fun s s' => nonneg_of_mem_rowStochastic hP
  have hd0 : ∀ s, 0 ≤ d s := fun s => (hd s).le
  -- Half the gradient without reward, as a linear map.
  let A : (S → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun V => grad P 0 γ d V
      map_add' := fun V W => by
        funext u
        have h := grad_add_smul P 0 γ d V W 1 u
        rw [one_smul, one_mul] at h
        exact h
      map_smul' := fun c W => by
        funext u
        have h := grad_add_smul P 0 γ d 0 W c u
        rw [zero_add] at h
        rw [h]
        simp [grad] }
  have hinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro W hW
    have hg : ∀ u, grad P 0 γ d W u = 0 := fun u => congrFun hW u
    have h := expand P 0 γ d W ((-1 : ℝ) • W)
    rw [loss_smul] at h
    have h0 : W + (-1 : ℝ) • W = 0 := by funext u; simp
    rw [h0] at h
    have hz : meanSquaredTDError P 0 γ d 0 = 0 := by simp [meanSquaredTDError]
    simp only [hz, hg, mul_zero, Finset.sum_const_zero, add_zero] at h
    refine eq_zero_of_loss_eq_zero hP hd hstat hγ ?_
    nlinarith [loss_nonneg hP0 hd0 (γ := γ) 0 W]
  obtain ⟨V, hV⟩ := (LinearMap.injective_iff_surjective.1 hinj) (-grad P r γ d 0)
  have hgrad : ∀ u, grad P r γ d V u = 0 := by
    intro u
    have h := grad_add_smul P r γ d 0 V 1 u
    rw [zero_add, one_smul, one_mul] at h
    have hVu : grad P 0 γ d V u = -grad P r γ d 0 u := congrFun hV u
    rw [h, hVu]
    ring
  refine ⟨V, (isMinOn_iff_grad hP0 hd0 r V).2 hgrad, fun V' hV' => ?_⟩
  have hg' := (isMinOn_iff_grad hP0 hd0 r V').1 hV'
  have h1 := expand P r γ d V (V' - V)
  rw [add_sub_cancel] at h1
  simp only [hgrad, mul_zero, Finset.sum_const_zero, add_zero] at h1
  have h2 := expand P r γ d V' (V - V')
  rw [add_sub_cancel] at h2
  simp only [hg', mul_zero, Finset.sum_const_zero, add_zero] at h2
  have hz : meanSquaredTDError P 0 γ d (V' - V) = 0 := by
    nlinarith [loss_nonneg hP0 hd0 (γ := γ) 0 (V' - V), loss_nonneg hP0 hd0 (γ := γ) 0 (V - V')]
  have := eq_zero_of_loss_eq_zero hP hd hstat hγ hz
  exact (sub_eq_zero.1 this)

/-- **For a finite stochastic matrix with stationary nonnegative weights and $0 \le \gamma < 1$, a
minimizer of the mean squared temporal-difference error has the same weighted sum as the value.**
Let $P$ be a row-stochastic matrix on a finite set $S$, $d \ge 0$ weights with
$\sum_s d(s) P(s, s') = d(s')$ for every $s'$, $0 \le \gamma < 1$, $r : S \to \mathbb R$ a reward,
$V^\pi$ the value, the solution of $V^\pi(s) = r(s) + \gamma \sum_{s'} P(s, s') V^\pi(s')$, and
$L(V) = \sum_s d(s) \sum_{s'} P(s, s') (r(s) + \gamma V(s') - V(s))^2$. If $V$ minimizes $L$ over
all functions on $S$, then $\sum_s d(s) V(s) = \sum_s d(s) V^\pi(s)$.

Source: derived here. -/
theorem minimizer_sum_eq [DecidableEq S] {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {d : S → ℝ} (hd : ∀ s, 0 ≤ d s) (hstat : d ᵥ* P = d) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1)
    (r V : S → ℝ) (hV : IsMinOn (meanSquaredTDError P r γ d) Set.univ V) :
    ∑ s, d s * V s = ∑ s, d s * mrpValue P hP h0 h1 r s := by
  have hne := (isMinOn_iff hP hd hstat γ r V).1 hV
  have hrow := sum_row_of_mem_rowStochastic hP
  -- Stationarity and unit row sums.
  have hPf : ∀ f : S → ℝ, ∑ s, d s * (P *ᵥ f) s = ∑ s, d s * f s := by
    intro f
    simp only [mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← sum_mul_col hstat u, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hfP : ∀ f : S → ℝ, ∑ s, ((fun u => d u * f u) ᵥ* P) s = ∑ s, d s * f s := by
    intro f
    simp only [vecMul, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_sum, hrow, mul_one]
  have hsum := Finset.sum_congr rfl fun s (_ : s ∈ Finset.univ) => hne s
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have e1 : ∑ s, (1 + γ ^ 2) * d s * V s = (1 + γ ^ 2) * ∑ s, d s * V s := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  have e2 : ∑ s, γ * d s * (P *ᵥ V) s = γ * ∑ s, d s * V s := by
    rw [← hPf V, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  rw [e1, e2, hfP, hfP] at hsum
  -- The weighted sum of the value.
  set W := mrpValue P hP h0 h1 r
  have hW : ∑ s, d s * W s = ∑ s, d s * r s + γ * ∑ s, d s * W s := by
    have h : ∀ s, W s = r s + γ * (P *ᵥ W) s := fun s => mrpValue_eq hP h0 h1 r s
    calc ∑ s, d s * W s = ∑ s, d s * (r s + γ * (P *ᵥ W) s) :=
          Finset.sum_congr rfl fun s _ => by rw [← h s]
      _ = ∑ s, d s * r s + γ * ∑ s, d s * (P *ᵥ W) s := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ = _ := by rw [hPf W]
  have hγ : (1 - γ) ^ 2 ≠ 0 := by
    have : 1 - γ ≠ 0 := by linarith
    positivity
  apply mul_left_cancel₀ hγ
  linear_combination hsum - (1 - γ) * hW

/-- **For a finite stochastic matrix, nonnegative weights and $0 < \gamma < 1$, the value minimizes
the mean squared temporal-difference error exactly when it is the same at all successors of each
state of nonzero weight.** Let $P$ be a row-stochastic matrix on a finite set $S$, $d \ge 0$ weights
on $S$, $0 < \gamma < 1$, $r : S \to \mathbb R$ a reward, $V^\pi$ the value, the solution of
$V^\pi(s) = r(s) + \gamma \sum_{s'} P(s, s') V^\pi(s')$, and
$L(V) = \sum_s d(s) \sum_{s'} P(s, s') (r(s) + \gamma V(s') - V(s))^2$. Then $V^\pi$ minimizes $L$
over all functions on $S$ if and only if $V^\pi(s') = \sum_{u} P(s, u) V^\pi(u)$ for all states
$s, s'$ with $d(s) \ne 0$ and $P(s, s') \ne 0$. The weights need not be stationary.

Source: in substance, R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, 2nd
edition, MIT Press, 2018, Section 11.5, give an example in which the minimizer of the mean squared
temporal-difference error differs from the value. Derived here: the condition, with its proof. -/
theorem value_isMinOn_iff [DecidableEq S] {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {d : S → ℝ} (hd : ∀ s, 0 ≤ d s) {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (r : S → ℝ) :
    IsMinOn (meanSquaredTDError P r γ d) Set.univ (mrpValue P hP h0.le h1 r) ↔
      ∀ s s', d s ≠ 0 → P s s' ≠ 0 →
        mrpValue P hP h0.le h1 r s' = (P *ᵥ mrpValue P hP h0.le h1 r) s := by
  have hP0 : ∀ s s', 0 ≤ P s s' := fun s s' => nonneg_of_mem_rowStochastic hP
  have hrow := sum_row_of_mem_rowStochastic hP
  set W := mrpValue P hP h0.le h1 r
  have hW : ∀ s, W s = r s + γ * (P *ᵥ W) s := fun s => mrpValue_eq hP h0.le h1 r s
  -- At the value, half the gradient is `γ²` times a weighted sum of deviations.
  have hgrad : ∀ u, grad P r γ d W u = γ ^ 2 * ∑ s, d s * P s u * (W u - (P *ᵥ W) s) := by
    intro u
    have hzero : ∑ s', P u s' * (r u + γ * W s' - W u) = 0 := by
      calc ∑ s', P u s' * (r u + γ * W s' - W u)
          = (r u - W u) * ∑ s', P u s' + γ * ∑ s', P u s' * W s' := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun s' _ => by ring
        _ = 0 := by
            rw [hrow, hW u]
            simp only [mulVec, dotProduct]
            ring
    unfold grad
    rw [hzero, mul_zero, sub_zero, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hW s]
    ring
  rw [isMinOn_iff_grad hP0 hd r W]
  constructor
  · intro hg s s' hds hP'
    -- Pair the value with the half-gradient divided by `γ²` to obtain the weighted variance sum.
    have hid : ∑ u, W u * ∑ s, d s * P s u * (W u - (P *ᵥ W) s) =
        ∑ s, d s * ∑ u, P s u * (W u - (P *ᵥ W) s) ^ 2 := by
      have hc : ∀ s, ∑ u, P s u * (W u - (P *ᵥ W) s) = 0 := by
        intro s
        rw [show ∑ u, P s u * (W u - (P *ᵥ W) s) =
            ∑ u, P s u * W u - (P *ᵥ W) s * ∑ u, P s u by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun u _ => by ring, hrow]
        simp only [mulVec, dotProduct]
        ring
      calc ∑ u, W u * ∑ s, d s * P s u * (W u - (P *ᵥ W) s)
          = ∑ s, d s * ∑ u, P s u * (W u - (P *ᵥ W) s) * W u := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => by ring
        _ = ∑ s, d s * ∑ u, P s u * (W u - (P *ᵥ W) s) ^ 2 := by
            refine Finset.sum_congr rfl fun s _ => ?_
            congr 1
            have := hc s
            calc ∑ u, P s u * (W u - (P *ᵥ W) s) * W u
                = ∑ u, P s u * (W u - (P *ᵥ W) s) ^ 2 +
                    (P *ᵥ W) s * ∑ u, P s u * (W u - (P *ᵥ W) s) := by
                  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun u _ => by ring
              _ = _ := by rw [this, mul_zero, add_zero]
    have hγ2 : γ ^ 2 ≠ 0 := by positivity
    have hzero : ∀ u, ∑ s, d s * P s u * (W u - (P *ᵥ W) s) = 0 := by
      intro u
      have := hg u
      rw [hgrad u] at this
      exact (mul_eq_zero.1 this).resolve_left hγ2
    have hsum : ∑ s, d s * ∑ u, P s u * (W u - (P *ᵥ W) s) ^ 2 = 0 := by
      rw [← hid]
      simp [hzero]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => mul_nonneg (hd s)
      (Finset.sum_nonneg fun u _ => mul_nonneg (hP0 s u) (sq_nonneg _))).1 hsum s
      (Finset.mem_univ s)
    have hin := (mul_eq_zero.1 hterm).resolve_left hds
    have hu := (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
      mul_nonneg (hP0 s u) (sq_nonneg (W u - (P *ᵥ W) s))).1 hin s' (Finset.mem_univ s')
    have := (mul_eq_zero.1 hu).resolve_left hP'
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith
  · intro h u
    rw [hgrad u]
    have : ∑ s, d s * P s u * (W u - (P *ᵥ W) s) = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hds : d s = 0
      · rw [hds, zero_mul, zero_mul]
      by_cases hPs : P s u = 0
      · rw [hPs, mul_zero, zero_mul]
      rw [h s u hds hPs, sub_self, mul_zero]
    rw [this, mul_zero]

/-- **For a reversible stochastic matrix with positive weights, the minimizers of the mean squared
temporal-difference error solve $(1 + \gamma^2) V - 2 \gamma P V = r - \gamma P r$.** Let $P$ be a
row-stochastic matrix on a finite set $S$, $d$ weights with $d(s) > 0$ and
$d(s) P(s, s') = d(s') P(s', s)$ for all states $s, s'$, $\gamma$ a real number,
$r : S \to \mathbb R$ a reward and
$L(V) = \sum_s d(s) \sum_{s'} P(s, s') (r(s) + \gamma V(s') - V(s))^2$. Then a function $V$ on $S$
minimizes $L$ over all functions on $S$ if and only if
$(1 + \gamma^2) V(s) - 2 \gamma (PV)(s) = r(s) - \gamma (Pr)(s)$ for every state $s$, where
$(PV)(s) = \sum_{s'} P(s, s') V(s')$.

Source: derived here. -/
theorem isMinOn_iff_of_detailedBalance [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) {d : S → ℝ} (hd : ∀ s, 0 < d s)
    (hrev : ProbabilityTheory.IsDetailedBalance d P) (γ : ℝ) (r V : S → ℝ) :
    IsMinOn (meanSquaredTDError P r γ d) Set.univ V ↔
      ∀ s, (1 + γ ^ 2) * V s - 2 * γ * (P *ᵥ V) s = r s - γ * (P *ᵥ r) s := by
  have hrow := sum_row_of_mem_rowStochastic hP
  have hstat : d ᵥ* P = d := by
    funext u
    simp only [vecMul, dotProduct]
    calc ∑ s, d s * P s u = ∑ s, d u * P u s := Finset.sum_congr rfl fun s _ => hrev s u
      _ = d u := by rw [← Finset.mul_sum, hrow, mul_one]
  have hrevf : ∀ f : S → ℝ, ∀ u, ((fun s => d s * f s) ᵥ* P) u = d u * (P *ᵥ f) u := by
    intro f u
    simp only [vecMul, mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h := hrev s u
    linear_combination f s * h
  rw [isMinOn_iff hP (fun s => (hd s).le) hstat]
  refine forall_congr' fun s => ?_
  rw [hrevf V, hrevf r]
  constructor
  · intro h
    have hds := (hd s).ne'
    apply mul_left_cancel₀ hds
    linear_combination h
  · intro h
    linear_combination d s * h

end Cslib.Algorithms.Lean.MarkovDecision.MeanSquaredTDError
