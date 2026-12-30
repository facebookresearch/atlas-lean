/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall

/-!
# Temporal differences with learned features and weights

In deep reinforcement learning the features and the last layer of a value function are trained
together with temporal differences. This file takes a linear value function $V = \Phi w$ on a finite
set $S$ of states, with a feature matrix $\Phi \in \mathbb{R}^{S \times K}$ for a finite set $K$ of
features and weights $w \in \mathbb{R}^K$, and lets both factors move by the expected
temporal-difference update in continuous time. It asks what stays constant, whether the value error
decreases, and how fast.

* `tdError`: the weighted temporal-difference error $\delta = D(r + \gamma P V - V)$ of a value
  function $V$, where $D$ is the diagonal matrix of weights $d(s)$.
* `energy`: the energy $\mathcal{E}(f) = \frac12 \langle f, D(I - \gamma P) f \rangle$ of a value
  error $f$.
* `IsJointFlow`: curves $\Phi(t)$ and $w(t)$ with $w' = \Phi^{\mathsf T} \delta$ and
  $\Phi' = \delta w^{\mathsf T}$ at every $t \ge 0$, for a given error signal $\delta(t)$; with the
  temporal-difference error of $\Phi w$ it is the temporal-difference flow of features and weights.
* `gram_sub_outer_eq`: for every error signal, $\Phi^{\mathsf T} \Phi - w w^{\mathsf T}$ is constant
  on $[0, \infty)$, so $(u \cdot w(t))^2 \ge (u \cdot w(0))^2 - \|\Phi(0) u\|^2$ for every vector
  $u$ and every $t \ge 0$.
* `hasDerivWithinAt_value`: for every error signal, the value moves by
  $V' = \|w\|^2 \delta + \Phi \Phi^{\mathsf T} \delta$.
* `energy_antitone_of_reversible`: for weights in detailed balance with $P$,
  $d(x) P(x, y) = d(y) P(y, x)$, a solution $V^*$ of $V^* = r + \gamma P V^*$ and every real
  $\gamma$, the energy of $V - V^*$ has the derivative
  $-(\|w\|^2 \|\delta\|^2 + \|\Phi^{\mathsf T} \delta\|^2) \le 0$ along the temporal-difference
  flow, so it is nonincreasing.
* `energy_le_exp_of_gap`: for a stochastic $P$, weights in detailed balance with $P$ and at least
  $m \ge 0$, $0 \le \gamma < 1$, and a unit vector $u$ with
  $(u \cdot w(0))^2 - \|\Phi(0) u\|^2 \ge c \ge 0$, along the temporal-difference flow
  $\|w(t)\|^2 \ge c$ and the energy of $V(t) - V^*$ is at most $e^{-2c(1 - \gamma) m t}$ times its
  value at $0$; for $c > 0$ and $m > 0$, $V(t) \to V^*$.
* `flow_stays_zero`: a temporal-difference flow from zero features and zero weights stays at zero.
* `one_state_value_stays_nonpos`: with one state and one feature, a temporal-difference flow from
  opposite feature and weight keeps them opposite, so the value stays at most $0$.

**Reading.** The prediction depends only on the product $V = \Phi w$, but the split between features
and weights decides the speed. For a stochastic $P$ and weights $d$ in detailed balance with $P$, $d
P = d$; if moreover $d \ge m > 0$ and $0 \le \gamma < 1$, then $\mathcal{E}(f) \ge \frac{1 -
\gamma}{2} m \sum_s f(s)^2$, so the energy of $V - V^*$ is $0$ only at $V = V^*$ (a step of the
proofs, not a theorem of the file). Under the same conditions the rate $2c(1 - \gamma)m$ comes from
the weights: $\|w(t)\|^2$ never falls below the initial excess $c$ of the weights over the features
in a unit direction $u$, and for $w(0) \ne 0$ and $u = w(0) / \|w(0)\|$ this excess is $\|w(0)\|^2 -
\|\Phi(0) w(0)\|^2 / \|w(0)\|^2$. The number of features may be smaller or larger than the number of
states; under the same conditions one feature is enough when $c > 0$. Without an excess the flow can
stop short of $V^*$: for every chain, zero features and zero weights never move. With one state, one
feature and $\varphi(0) = -w(0)$, the value stays at most $0$, so its distance to every $V^* \ge 0$
stays at least $V^*$. The first two theorems hold for every error signal, so also for weights that
are not in detailed balance with $P$.

**Not claimed:** a decrease of the energy for weights that are not in detailed balance with $P$, a
rate without an initial excess, sampled updates or discrete steps, nonlinear or deep features, and
targets from a separate network.

## References

* S. S. Du, W. Hu and J. D. Lee, *Algorithmic Regularization in Learning Deep Homogeneous Models:
  Layers are Automatically Balanced*, NeurIPS 2018 (not read; unverified).
* Y. Ollivier, *Approximate Temporal Difference Learning is a Gradient Descent for Reversible
  Policies*, arXiv:1805.00869, 2018 (not read; unverified).
-/

@[expose] public section

open Finset Filter Topology Set

namespace Cslib.Algorithms.Lean.MarkovDecision.EndToEndTD

variable {S K : Type*} [Fintype S] [Fintype K]

/-- **Weighted temporal-difference error.** Let $S$ be a finite set of states,
$d : S \to \mathbb{R}$ weights, $P$ a real $S \times S$ matrix, $r : S \to \mathbb{R}$ rewards and
$\gamma$ a real number. For a value function $V : S \to \mathbb{R}$ the weighted temporal-difference
error is $$\delta(s) = d(s) \Bigl(r(s) + \gamma \sum_{s' \in S} P(s, s')\, V(s') - V(s)\Bigr),$$
that is $\delta = D(r + \gamma P V - V)$, where $D$ is the diagonal matrix of the weights.

Source: introduced here. -/
noncomputable def tdError (d : S → ℝ) (P : Matrix S S ℝ) (r : S → ℝ) (γ : ℝ) (V : S → ℝ) :
    S → ℝ :=
  fun s => d s * (r s + γ * ∑ s', P s s' * V s' - V s)

/-- **Energy of a value error.** Let $S$ be a finite set, $d : S \to \mathbb{R}$ weights, $P$ a real
$S \times S$ matrix and $\gamma$ a real number. The energy of $f : S \to \mathbb{R}$ is
$$\mathcal{E}(f) = \frac12 \sum_{s \in S} d(s)\, f(s) \Bigl(f(s) - \gamma \sum_{s' \in S} P(s, s')\,
f(s')\Bigr) = \frac12 \langle f, D(I - \gamma P) f \rangle,$$ where $D$ is the diagonal matrix of
the weights.

Source: the energy of Theorem 1 of Y. Ollivier, *Approximate Temporal Difference Learning is a
Gradient Descent for Reversible Policies*, arXiv:1805.00869, 2018 (not read; unverified), there for
a stochastic $P$, its stationary law and $0 \le \gamma < 1$; here for any real weights, matrix and
discount. -/
noncomputable def energy (d : S → ℝ) (P : Matrix S S ℝ) (γ : ℝ) (f : S → ℝ) : ℝ :=
  (1 / 2) * ∑ s, d s * f s * (f s - γ * ∑ s', P s s' * f s')

/-- **Joint flow of features and weights.** Let $S$ and $K$ be finite sets of states and features,
and $\delta(t) : S \to \mathbb{R}$, for real $t$, an error signal. Curves $\Phi(t)$ of real
$S \times K$ matrices of features and $w(t) \in \mathbb{R}^K$ of weights form a joint flow for
$\delta$ if, at every $t \ge 0$, every entry has a derivative within $[0, \infty)$, one-sided at
$0$, given by $$w'(t) = \Phi(t)^{\mathsf T} \delta(t), \qquad \Phi'(t) = \delta(t)\, w(t)^{\mathsf
T},$$ that is $w_j' = \sum_{s} \Phi_{sj} \delta_s$ and $\Phi_{sj}' = \delta_s w_j$. When $\delta(t)$
is the weighted temporal-difference error of the value $V(t) = \Phi(t) w(t)$, this is the expected
temporal-difference update in continuous time for the linear value function $\Phi w$, with both
factors learned; it is then called a temporal-difference flow of features and weights.

Source: introduced here. -/
def IsJointFlow (δ : ℝ → S → ℝ) (Φ : ℝ → Matrix S K ℝ) (w : ℝ → K → ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    (∀ j, HasDerivWithinAt (fun u => w u j) (∑ s, Φ t s j * δ t s) (Ici 0) t) ∧
    ∀ s j, HasDerivWithinAt (fun u => Φ u s j) (δ t s * w t j) (Ici 0) t

-- a function with derivatives within `[0, ∞)` at every point of `[0, ∞)` is continuous there
private theorem continuousOn_of_deriv {f f' : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) : ContinuousOn f (Ici 0) :=
  fun t ht => (hf t ht).continuousWithinAt

-- a function with derivative `0` within `[0, ∞)` is constant there
private theorem eq_of_deriv_zero {f : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f 0 (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) : f t = f 0 :=
  constant_of_has_deriv_right_zero
    ((continuousOn_of_deriv (f' := fun _ => 0) hf).mono Icc_subset_Ici_self)
    (fun x hx => (hf x hx.1).mono (Ici_subset_Ici.2 hx.1)) t ⟨ht, le_rfl⟩

-- a function with a nonpositive derivative on `(0, ∞)` is antitone on `[0, ∞)`
private theorem antitoneOn_of_deriv {f f' : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) (h : ∀ t, 0 < t → f' t ≤ 0) :
    AntitoneOn f (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Ici 0) (continuousOn_of_deriv hf)
    ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx ⊢
    exact (hf x (le_of_lt (mem_Ioi.1 hx))).mono Ioi_subset_Ici_self
  · intro x hx
    rw [interior_Ici] at hx
    exact h x (mem_Ioi.1 hx)

-- Mathlib's `eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right` for derivatives within
-- `[0, ∞)` and a constant for every bounded interval
private theorem eq_zero_of_abs_deriv_le {f f' : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) (h0 : f 0 = 0)
    (hb : ∀ T, 0 ≤ T → ∃ B, ∀ t ∈ Set.Icc 0 T, |f' t| ≤ B * |f t|) {T : ℝ} (hT : 0 ≤ T) :
    f T = 0 := by
  obtain ⟨B, hB⟩ := hb T hT
  exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    ((continuousOn_of_deriv hf).mono Icc_subset_Ici_self)
    (fun x hx => (hf x hx.1).mono (Ici_subset_Ici.2 hx.1)) h0
    (fun x hx => by simpa only [Real.norm_eq_abs] using hB x (Ico_subset_Icc_self hx)) T
    ⟨hT, le_rfl⟩

-- the quadratic form of `ΦᵀΦ - wwᵀ` in the direction `u`
private theorem quad_expand (Φ : Matrix S K ℝ) (w u : K → ℝ) :
    ∑ s, (∑ j, Φ s j * u j) ^ 2 - (∑ j, u j * w j) ^ 2 =
      ∑ i, ∑ j, u i * u j * (∑ s, Φ s i * Φ s j - w i * w j) := by
  have h1 : ∑ s, (∑ j, Φ s j * u j) ^ 2 = ∑ i, ∑ j, u i * u j * ∑ s, Φ s i * Φ s j := by
    calc ∑ s, (∑ j, Φ s j * u j) ^ 2
        = ∑ s, ∑ i, ∑ j, u i * u j * (Φ s i * Φ s j) := by
          refine sum_congr rfl fun s _ => ?_
          rw [sq, Finset.sum_mul_sum]
          exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      _ = ∑ i, ∑ s, ∑ j, u i * u j * (Φ s i * Φ s j) := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ s, u i * u j * (Φ s i * Φ s j) :=
          sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ j, u i * u j * ∑ s, Φ s i * Φ s j := by simp only [Finset.mul_sum]
  have h2 : (∑ j, u j * w j) ^ 2 = ∑ i, ∑ j, u i * u j * (w i * w j) := by
    rw [sq, Finset.sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- **Along every joint flow of features and weights, for every error signal, the Gram matrix of the
features minus the outer product of the weights is constant on $[0, \infty)$.** Let $S$ and $K$ be
finite sets, $\delta(t) : S \to \mathbb{R}$, for real $t$, an arbitrary error signal, and $\Phi(t)
\in \mathbb{R}^{S \times K}$ and $w(t) \in \mathbb{R}^K$ curves such that, at every $t \ge 0$ and
within $[0, \infty)$, $w' = \Phi^{\mathsf T} \delta$ and $\Phi' = \delta w^{\mathsf T}$. Write
$\|\cdot\|$ for the Euclidean norm. Then for every $t \ge 0$:

1. $\Phi(t)^{\mathsf T} \Phi(t) - w(t) w(t)^{\mathsf T}$ equals
   $\Phi(0)^{\mathsf T} \Phi(0) - w(0) w(0)^{\mathsf T}$, entry by entry;
2. $\|\Phi(t) u\|^2 - (u \cdot w(t))^2 = \|\Phi(0) u\|^2 - (u \cdot w(0))^2$ for every
   $u \in \mathbb{R}^K$;
3. $(u \cdot w(t))^2 \ge (u \cdot w(0))^2 - \|\Phi(0) u\|^2$ for every $u \in \mathbb{R}^K$.

Source: when the error signal is minus the gradient of a loss of the value, item 1 is the invariant
of the layers of a two-layer linear network under gradient flow, here with the layers $\Phi^{\mathsf
T}$ and $w^{\mathsf T}$: S. S. Du, W. Hu and J. D. Lee, *Algorithmic Regularization in Learning Deep
Homogeneous Models: Layers are Automatically Balanced*, NeurIPS 2018 (not read; unverified). Derived
here: the proof, which holds for every error signal, and items 2 and 3. -/
theorem gram_sub_outer_eq {δ : ℝ → S → ℝ} {Φ : ℝ → Matrix S K ℝ} {w : ℝ → K → ℝ}
    (h : IsJointFlow δ Φ w) {t : ℝ} (ht : 0 ≤ t) :
    (∀ i j, ∑ s, Φ t s i * Φ t s j - w t i * w t j = ∑ s, Φ 0 s i * Φ 0 s j - w 0 i * w 0 j) ∧
    (∀ u : K → ℝ, ∑ s, (∑ j, Φ t s j * u j) ^ 2 - (∑ j, u j * w t j) ^ 2 =
      ∑ s, (∑ j, Φ 0 s j * u j) ^ 2 - (∑ j, u j * w 0 j) ^ 2) ∧
    (∀ u : K → ℝ, (∑ j, u j * w 0 j) ^ 2 - ∑ s, (∑ j, Φ 0 s j * u j) ^ 2 ≤
      (∑ j, u j * w t j) ^ 2) := by
  have hconst : ∀ {t}, 0 ≤ t → ∀ i j, ∑ s, Φ t s i * Φ t s j - w t i * w t j =
      ∑ s, Φ 0 s i * Φ 0 s j - w 0 i * w 0 j := by
    intro t ht i j
    refine eq_of_deriv_zero (f := fun u => ∑ s, Φ u s i * Φ u s j - w u i * w u j)
      (fun x hx => ?_) ht
    obtain ⟨hw, hΦ⟩ := h x hx
    refine ((HasDerivWithinAt.fun_sum fun s _ => (hΦ s i).mul (hΦ s j)).sub
      ((hw i).mul (hw j))).congr_deriv ?_
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    have e1 : ∑ s, δ x s * w x i * Φ x s j = ∑ s, w x i * (Φ x s j * δ x s) :=
      sum_congr rfl fun s _ => by ring
    have e2 : ∑ s, Φ x s i * (δ x s * w x j) = ∑ s, Φ x s i * δ x s * w x j :=
      sum_congr rfl fun s _ => by ring
    rw [e1, e2]
    ring
  have hquad : ∀ u : K → ℝ, ∑ s, (∑ j, Φ t s j * u j) ^ 2 - (∑ j, u j * w t j) ^ 2 =
      ∑ s, (∑ j, Φ 0 s j * u j) ^ 2 - (∑ j, u j * w 0 j) ^ 2 := by
    intro u
    rw [quad_expand, quad_expand]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hconst ht i j]
  refine ⟨hconst ht, hquad, fun u => ?_⟩
  have := hquad u
  have hnn : 0 ≤ ∑ s, (∑ j, Φ t s j * u j) ^ 2 := Finset.sum_nonneg fun s _ => sq_nonneg _
  linarith

/-- **Along every joint flow of features and weights, for every error signal, the derivative of the
value is the error signal times the squared norm of the weights plus the product of the features,
their transpose and the error signal.** Let $S$ and $K$ be finite sets, $\delta(t) : S \to
\mathbb{R}$, for real $t$, an arbitrary error signal, and $\Phi(t) \in \mathbb{R}^{S \times K}$ and
$w(t) \in \mathbb{R}^K$ curves such that, at every $t \ge 0$ and within $[0, \infty)$, $w' =
\Phi^{\mathsf T} \delta$ and $\Phi' = \delta w^{\mathsf T}$. Then for every $t \ge 0$ and every
state $s$, the value $V(t)(s) = \sum_j \Phi_{sj}(t)\, w_j(t)$ has, within $[0, \infty)$, the
derivative $$V'(t)(s) = \|w(t)\|^2 \delta_s(t) + \sum_{j \in K} \Phi_{sj}(t) \sum_{s' \in S}
\Phi_{s'j}(t)\, \delta_{s'}(t),$$ where $\|\cdot\|$ is the Euclidean norm.

Source: derived here. -/
theorem hasDerivWithinAt_value {δ : ℝ → S → ℝ} {Φ : ℝ → Matrix S K ℝ} {w : ℝ → K → ℝ}
    (h : IsJointFlow δ Φ w) {t : ℝ} (ht : 0 ≤ t) (s : S) :
    HasDerivWithinAt (fun u => (Φ u).mulVec (w u) s)
      ((∑ j, w t j ^ 2) * δ t s + ∑ j, Φ t s j * ∑ s', Φ t s' j * δ t s') (Ici 0) t := by
  obtain ⟨hw, hΦ⟩ := h t ht
  simp only [Matrix.mulVec, dotProduct]
  refine (HasDerivWithinAt.fun_sum fun j _ => (hΦ s j).mul (hw j)).congr_deriv ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

-- swapping the two states of a sum with a reversible chain
private theorem sum_reversible {d : S → ℝ} {P : Matrix S S ℝ}
    (hrev : ∀ x y, d x * P x y = d y * P y x) (f a : S → ℝ) :
    ∑ s, d s * f s * ∑ s', P s s' * a s' = ∑ s, a s * (d s * ∑ s', P s s' * f s') := by
  simp only [Finset.mul_sum]
  refine Finset.sum_comm.trans (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_)
  linear_combination (-(f y * a x)) * hrev x y

-- the energy is at least `(1 - γ) / 2` times the weighted squared norm
private theorem energy_ge_aux [DecidableEq S] {d : S → ℝ} {P : Matrix S S ℝ} {γ : ℝ}
    (hrev : ∀ x y, d x * P x y = d y * P y x) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hd : ∀ s, 0 ≤ d s) (hγ : 0 ≤ γ) (f : S → ℝ) :
    (1 - γ) / 2 * ∑ s, d s * f s ^ 2 ≤ energy d P γ f := by
  have hrow : ∀ s, ∑ s', d s * P s s' * f s ^ 2 = d s * f s ^ 2 := fun s => by
    rw [← Finset.sum_mul, ← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic hP s, mul_one]
  have hB : ∑ s, ∑ s', d s * P s s' * f s' ^ 2 = ∑ s, d s * f s ^ 2 := by
    refine Finset.sum_comm.trans (sum_congr rfl fun y _ => ?_)
    rw [← hrow y]
    exact sum_congr rfl fun x _ => by rw [hrev x y]
  have hq : 2 * ∑ s, d s * f s * ∑ s', P s s' * f s' ≤ 2 * ∑ s, d s * f s ^ 2 := by
    calc 2 * ∑ s, d s * f s * ∑ s', P s s' * f s'
        = ∑ s, ∑ s', 2 * (d s * f s * (P s s' * f s')) := by simp only [Finset.mul_sum]
      _ ≤ ∑ s, ∑ s', (d s * P s s' * f s ^ 2 + d s * P s s' * f s' ^ 2) := by
          refine sum_le_sum fun s _ => sum_le_sum fun s' _ => ?_
          have := mul_nonneg (mul_nonneg (hd s) (Matrix.nonneg_of_mem_rowStochastic hP
            (i := s) (j := s'))) (sq_nonneg (f s - f s'))
          nlinarith
      _ = ∑ s, ∑ s', d s * P s s' * f s ^ 2 + ∑ s, ∑ s', d s * P s s' * f s' ^ 2 := by
          rw [← Finset.sum_add_distrib]
          exact sum_congr rfl fun s _ => Finset.sum_add_distrib
      _ = 2 * ∑ s, d s * f s ^ 2 := by rw [sum_congr rfl fun s _ => hrow s, hB]; ring
  have hE : energy d P γ f = (1 / 2) * (∑ s, d s * f s ^ 2 -
      γ * ∑ s, d s * f s * ∑ s', P s s' * f s') := by
    unfold energy
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun s _ => by ring
  rw [hE]
  nlinarith [mul_le_mul_of_nonneg_left hq hγ]

-- the derivative of the energy along the flow, as an identity between finite sums
private theorem energy_deriv_eq {d : S → ℝ} {P : Matrix S S ℝ} {r Vstar : S → ℝ} {γ : ℝ}
    (hrev : ∀ x y, d x * P x y = d y * P y x)
    (hV : ∀ s, Vstar s = r s + γ * ∑ s', P s s' * Vstar s')
    (Φ : Matrix S K ℝ) (w : K → ℝ) (f a δ : S → ℝ) (hf : ∀ s, f s = Φ.mulVec w s - Vstar s)
    (hδ : ∀ s, δ s = tdError d P r γ (Φ.mulVec w) s)
    (ha : ∀ s, a s = (∑ j, w j ^ 2) * δ s + ∑ j, Φ s j * ∑ s', Φ s' j * δ s') :
    1 / 2 * ∑ s, (d s * a s * (f s - γ * ∑ s', P s s' * f s') +
        d s * f s * (a s - γ * ∑ s', P s s' * a s')) =
      -((∑ j, w j ^ 2) * ∑ s, δ s ^ 2 + ∑ j, (∑ s, Φ s j * δ s) ^ 2) := by
  have key : ∀ s, δ s = -(d s * (f s - γ * ∑ s', P s s' * f s')) := by
    intro s
    have hsum : ∑ s', P s s' * f s' = ∑ s', P s s' * Φ.mulVec w s' -
        ∑ s', P s s' * Vstar s' := by
      rw [← Finset.sum_sub_distrib]
      exact sum_congr rfl fun s' _ => by rw [hf s']; ring
    rw [hδ s, hsum, hf s]
    simp only [tdError]
    linear_combination (-(d s)) * hV s
  have hswap := sum_reversible hrev f a
  have hsplit : ∑ s, (d s * a s * (f s - γ * ∑ s', P s s' * f s') +
      d s * f s * (a s - γ * ∑ s', P s s' * a s')) =
      ∑ s, 2 * (a s * (d s * (f s - γ * ∑ s', P s s' * f s'))) +
      γ * (∑ s, a s * (d s * ∑ s', P s s' * f s') - ∑ s, d s * f s * ∑ s', P s s' * a s') := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact sum_congr rfl fun s _ => by ring
  have hkey : ∑ s, 2 * (a s * (d s * (f s - γ * ∑ s', P s s' * f s'))) =
      -2 * ∑ s, a s * δ s := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun s _ => by rw [key s]; ring
  have hinner : ∑ s, (∑ j, Φ s j * ∑ s', Φ s' j * δ s') * δ s =
      ∑ j, (∑ s, Φ s j * δ s) ^ 2 := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sq, Finset.sum_mul]
    exact sum_congr rfl fun s _ => by ring
  have hlast : ∑ s, a s * δ s = (∑ j, w j ^ 2) * ∑ s, δ s ^ 2 +
      ∑ j, (∑ s, Φ s j * δ s) ^ 2 := by
    rw [← hinner, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun s _ => by rw [ha s]; ring
  linear_combination (1 / 2) * hsplit + (1 / 2) * hkey - (γ / 2) * hswap - hlast

/-- **For weights in detailed balance with the transition matrix and any solution of the Bellman
equation, the energy of the value error is nonincreasing along every temporal-difference flow of
features and weights.** Let $S$ and $K$ be finite sets, $d : S \to \mathbb{R}$ weights, $P$ a real
$S \times S$ matrix with $d(x) P(x, y) = d(y) P(y, x)$ for all $x, y \in S$, $r : S \to \mathbb{R}$,
$\gamma$ a real number and $V^* : S \to \mathbb{R}$ with $V^* = r + \gamma P V^*$. Let $\Phi(t) \in
\mathbb{R}^{S \times K}$ and $w(t) \in \mathbb{R}^K$ be curves such that, at every $t \ge 0$ and
within $[0, \infty)$, $w' = \Phi^{\mathsf T} \delta$ and $\Phi' = \delta w^{\mathsf T}$, where
$\delta = D(r + \gamma P V - V)$ is the weighted temporal-difference error of $V = \Phi w$ and $D$
the diagonal matrix of the weights. Let $\mathcal{E}(f) = \frac12 \langle f, D(I - \gamma P) f
\rangle$ and let $\|\cdot\|$ be the Euclidean norm. Then:

1. at every $t \ge 0$, the function $t \mapsto \mathcal{E}(V(t) - V^*)$ has, within $[0, \infty)$,
   the derivative $-\bigl(\|w(t)\|^2 \|\delta(t)\|^2 + \|\Phi(t)^{\mathsf T} \delta(t)\|^2\bigr)$;
2. the function $t \mapsto \mathcal{E}(V(t) - V^*)$ is nonincreasing on $[0, \infty)$.

Source: for a stochastic $P$, its stationary law and $0 \le \gamma < 1$, items 1 and 2 follow from
Theorem 1 of Y. Ollivier, *Approximate Temporal Difference Learning is a Gradient Descent for
Reversible Policies*, arXiv:1805.00869, 2018 (not read; unverified): the expected
temporal-difference update is minus the gradient of this energy with respect to the parameters, here
$\Phi$ and $w$, and along a gradient flow the derivative of the energy is minus the squared norm of
that gradient (not formalized). Derived here: the proof, for any real weights in detailed balance
with any real matrix and any real discount. -/
theorem energy_antitone_of_reversible {d : S → ℝ} {P : Matrix S S ℝ}
    {r Vstar : S → ℝ} {γ : ℝ} (hrev : ∀ x y, d x * P x y = d y * P y x)
    (hV : ∀ s, Vstar s = r s + γ * ∑ s', P s s' * Vstar s')
    {Φ : ℝ → Matrix S K ℝ} {w : ℝ → K → ℝ}
    (h : IsJointFlow (fun t => tdError d P r γ ((Φ t).mulVec (w t))) Φ w) :
    (∀ t, 0 ≤ t → HasDerivWithinAt (fun u => energy d P γ ((Φ u).mulVec (w u) - Vstar))
      (-((∑ j, w t j ^ 2) * ∑ s, tdError d P r γ ((Φ t).mulVec (w t)) s ^ 2 +
        ∑ j, (∑ s, Φ t s j * tdError d P r γ ((Φ t).mulVec (w t)) s) ^ 2)) (Ici 0) t) ∧
    AntitoneOn (fun t => energy d P γ ((Φ t).mulVec (w t) - Vstar)) (Ici 0) := by
  have hderiv : ∀ t, 0 ≤ t → HasDerivWithinAt
      (fun u => energy d P γ ((Φ u).mulVec (w u) - Vstar))
      (-((∑ j, w t j ^ 2) * ∑ s, tdError d P r γ ((Φ t).mulVec (w t)) s ^ 2 +
        ∑ j, (∑ s, Φ t s j * tdError d P r γ ((Φ t).mulVec (w t)) s) ^ 2)) (Ici 0) t := by
    intro t ht
    have hfs : ∀ s, HasDerivWithinAt (fun u => ((Φ u).mulVec (w u) - Vstar) s)
        ((∑ j, w t j ^ 2) * tdError d P r γ ((Φ t).mulVec (w t)) s + ∑ j, Φ t s j *
          ∑ s', Φ t s' j * tdError d P r γ ((Φ t).mulVec (w t)) s') (Ici 0) t :=
      fun s => (hasDerivWithinAt_value h ht s).sub_const (Vstar s)
    unfold energy
    refine (HasDerivWithinAt.const_mul (1 / 2) (HasDerivWithinAt.fun_sum (u := univ)
      fun s _ => ((hfs s).const_mul (d s)).mul ((hfs s).sub
        ((HasDerivWithinAt.fun_sum (u := univ) fun s' _ =>
          (hfs s').const_mul (P s s')).const_mul γ)))).congr_deriv ?_
    exact energy_deriv_eq hrev hV (Φ t) (w t) _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  refine ⟨hderiv, ?_⟩
  refine antitoneOn_of_deriv hderiv fun t _ => ?_
  have h1 : 0 ≤ ∑ j, w t j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h2 : 0 ≤ ∑ s, tdError d P r γ ((Φ t).mulVec (w t)) s ^ 2 :=
    Finset.sum_nonneg fun s _ => sq_nonneg _
  have h3 : 0 ≤ ∑ j, (∑ s, Φ t s j * tdError d P r γ ((Φ t).mulVec (w t)) s) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  nlinarith [mul_nonneg h1 h2]

-- along a solution of the Bellman equation the temporal-difference error is `-d (f - γ P f)`,
-- with `f` the value error
private theorem tdError_eq_neg {d : S → ℝ} {P : Matrix S S ℝ} {r Vstar : S → ℝ} {γ : ℝ}
    (hV : ∀ s, Vstar s = r s + γ * ∑ s', P s s' * Vstar s') (V : S → ℝ) (s : S) :
    tdError d P r γ V s = -(d s * ((V - Vstar) s - γ * ∑ s', P s s' * (V - Vstar) s')) := by
  have hsum : ∑ s', P s s' * (V - Vstar) s' = ∑ s', P s s' * V s' - ∑ s', P s s' * Vstar s' := by
    rw [← Finset.sum_sub_distrib]
    exact sum_congr rfl fun s' _ => by rw [Pi.sub_apply]; ring
  rw [hsum, Pi.sub_apply]
  simp only [tdError]
  linear_combination (-(d s)) * hV s

-- the squared norm of `d (f - γ P f)` is at least `2 (1 - γ) m` times the energy of `f`
private theorem energy_le_sum_sq [DecidableEq S] {d : S → ℝ} {P : Matrix S S ℝ} {γ m : ℝ}
    (hrev : ∀ x y, d x * P x y = d y * P y x) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hm : 0 ≤ m) (hmd : ∀ s, m ≤ d s) (f : S → ℝ) :
    2 * ((1 - γ) * m) * energy d P γ f ≤
      ∑ s, (d s * (f s - γ * ∑ s', P s s' * f s')) ^ 2 := by
  have hd : ∀ s, 0 ≤ d s := fun s => hm.trans (hmd s)
  have hq : 2 * energy d P γ f = ∑ s, f s * (d s * (f s - γ * ∑ s', P s s' * f s')) := by
    unfold energy
    rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
    exact sum_congr rfl fun s _ => by ring
  have hlow := energy_ge_aux hrev hP hd hγ0 f
  have hF : m * ∑ s, f s ^ 2 ≤ ∑ s, d s * f s ^ 2 := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hmd s) (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ f
    (fun s => d s * (f s - γ * ∑ s', P s s' * f s'))
  have hFnn : 0 ≤ ∑ s, f s ^ 2 := Finset.sum_nonneg fun s _ => sq_nonneg _
  have hGnn : 0 ≤ ∑ s, (d s * (f s - γ * ∑ s', P s s' * f s')) ^ 2 :=
    Finset.sum_nonneg fun s _ => sq_nonneg _
  have hκ0 : 0 ≤ (1 - γ) * m := mul_nonneg (by linarith) hm
  have hκ : (1 - γ) * m * ∑ s, f s ^ 2 ≤ 2 * energy d P γ f := by
    nlinarith [mul_le_mul_of_nonneg_left hF (show 0 ≤ 1 - γ by linarith)]
  rw [hq] at hκ
  have hq0 : 0 ≤ ∑ s, f s * (d s * (f s - γ * ∑ s', P s s' * f s')) :=
    le_trans (mul_nonneg hκ0 hFnn) hκ
  have hmain : (1 - γ) * m * ∑ s, f s * (d s * (f s - γ * ∑ s', P s s' * f s')) ≤
      ∑ s, (d s * (f s - γ * ∑ s', P s s' * f s')) ^ 2 := by
    rcases hFnn.eq_or_lt with hF0 | hF0
    · rw [← hF0, zero_mul] at hcs
      have : ∑ s, f s * (d s * (f s - γ * ∑ s', P s s' * f s')) = 0 := by nlinarith
      rw [this, mul_zero]
      exact hGnn
    · refine le_of_mul_le_mul_left ?_ hF0
      nlinarith [mul_le_mul_of_nonneg_right hκ hq0]
  calc 2 * ((1 - γ) * m) * energy d P γ f = (1 - γ) * m * (2 * energy d P γ f) := by ring
    _ ≤ _ := by rw [hq]; exact hmain

/-- **For a stochastic transition matrix, weights in detailed balance with it and at least $m \ge
0$, a discount $0 \le \gamma < 1$ and an excess $c \ge 0$ of the initial weights over the initial
features in a unit direction, along every temporal-difference flow of features and weights the
squared norm of the weights stays at least $c$ and the energy of the value error at the time $t$ is
at most $e^{-2c(1 - \gamma) m t}$ times its initial value; if moreover $c > 0$ and $m > 0$, the
value tends to the solution of the Bellman equation.** Let $S$ and $K$ be finite sets, $P$ an $S
\times S$ matrix with $P(x, y) \ge 0$ and $\sum_y P(x, y) = 1$ for all $x, y$, $m \ge 0$, $d : S \to
\mathbb{R}$ weights with $d(x) P(x, y) = d(y) P(y, x)$ for all $x, y$ and $d(s) \ge m$ for every
$s$, $0 \le \gamma < 1$, $r : S \to \mathbb{R}$ and $V^* : S \to \mathbb{R}$ with $V^* = r + \gamma
P V^*$. Let $\Phi(t) \in \mathbb{R}^{S \times K}$ and $w(t) \in \mathbb{R}^K$ be curves such that,
at every $t \ge 0$ and within $[0, \infty)$, $w' = \Phi^{\mathsf T} \delta$ and $\Phi' = \delta
w^{\mathsf T}$, where $\delta = D(r + \gamma P V - V)$ for $V = \Phi w$ and $D$ is the diagonal
matrix of the weights. Let $\mathcal{E}(f) = \frac12 \langle f, D(I - \gamma P) f \rangle$, let
$\|\cdot\|$ be the Euclidean norm, and let $u \in \mathbb{R}^K$ with $\|u\| = 1$ and $c$ a real
number with $0 \le c \le (u \cdot w(0))^2 - \|\Phi(0) u\|^2$. Then:

1. $\|w(t)\|^2 \ge c$ for every $t \ge 0$;
2. $\mathcal{E}(V(t) - V^*) \le e^{-2c(1 - \gamma) m t}\, \mathcal{E}(V(0) - V^*)$ for every
   $t \ge 0$;
3. if $c > 0$ and $m > 0$, then $V(t)(s) \to V^*(s)$ as $t \to \infty$, for every state $s$.

Source: derived here. -/
theorem energy_le_exp_of_gap [DecidableEq S] {d : S → ℝ} {P : Matrix S S ℝ} {r Vstar : S → ℝ}
    {γ m c : ℝ} (hrev : ∀ x y, d x * P x y = d y * P y x) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hm : 0 ≤ m) (hmd : ∀ s, m ≤ d s)
    (hV : ∀ s, Vstar s = r s + γ * ∑ s', P s s' * Vstar s')
    {Φ : ℝ → Matrix S K ℝ} {w : ℝ → K → ℝ}
    (h : IsJointFlow (fun t => tdError d P r γ ((Φ t).mulVec (w t))) Φ w)
    (u : K → ℝ) (hu : ∑ j, u j ^ 2 = 1) (hc0 : 0 ≤ c)
    (hc : c ≤ (∑ j, u j * w 0 j) ^ 2 - ∑ s, (∑ j, Φ 0 s j * u j) ^ 2) :
    (∀ t, 0 ≤ t → c ≤ ∑ j, w t j ^ 2) ∧
    (∀ t, 0 ≤ t → energy d P γ ((Φ t).mulVec (w t) - Vstar) ≤
      Real.exp (-(2 * c * (1 - γ) * m * t)) * energy d P γ ((Φ 0).mulVec (w 0) - Vstar)) ∧
    (0 < c → 0 < m → ∀ s, Tendsto (fun t => (Φ t).mulVec (w t) s) atTop (𝓝 (Vstar s))) := by
  have hwt : ∀ t, 0 ≤ t → c ≤ ∑ j, w t j ^ 2 := by
    intro t ht
    have h1 := (gram_sub_outer_eq h ht).2.2 u
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq univ u (w t)
    rw [hu, one_mul] at h2
    linarith
  obtain ⟨hEd, -⟩ := energy_antitone_of_reversible hrev hV h
  have hd : ∀ s, 0 ≤ d s := fun s => hm.trans (hmd s)
  have hdecay : ∀ t, 0 ≤ t → energy d P γ ((Φ t).mulVec (w t) - Vstar) ≤
      Real.exp (-(2 * c * (1 - γ) * m * t)) * energy d P γ ((Φ 0).mulVec (w 0) - Vstar) := by
    have hg : ∀ t, 0 ≤ t → HasDerivWithinAt
        (fun t => Real.exp (2 * c * (1 - γ) * m * t) * energy d P γ ((Φ t).mulVec (w t) - Vstar))
        (Real.exp (2 * c * (1 - γ) * m * t) * (2 * c * (1 - γ) * m * 1) *
            energy d P γ ((Φ t).mulVec (w t) - Vstar) +
          Real.exp (2 * c * (1 - γ) * m * t) *
            -((∑ j, w t j ^ 2) * ∑ s, tdError d P r γ ((Φ t).mulVec (w t)) s ^ 2 +
              ∑ j, (∑ s, Φ t s j * tdError d P r γ ((Φ t).mulVec (w t)) s) ^ 2)) (Ici 0) t :=
      fun t ht => (((hasDerivWithinAt_id t (Ici 0)).const_mul _).exp).mul (hEd t ht)
    have hanti := antitoneOn_of_deriv hg fun t ht => by
      have hsq := energy_le_sum_sq hrev hP hγ0 hγ1 hm hmd ((Φ t).mulVec (w t) - Vstar)
      have hδ : ∑ s, tdError d P r γ ((Φ t).mulVec (w t)) s ^ 2 =
          ∑ s, (d s * (((Φ t).mulVec (w t) - Vstar) s -
            γ * ∑ s', P s s' * ((Φ t).mulVec (w t) - Vstar) s')) ^ 2 :=
        sum_congr rfl fun s _ => by rw [tdError_eq_neg hV]; ring
      rw [← hδ] at hsq
      have h2 : 0 ≤ ∑ s, tdError d P r γ ((Φ t).mulVec (w t)) s ^ 2 :=
        Finset.sum_nonneg fun s _ => sq_nonneg _
      have h3 : 0 ≤ ∑ j, (∑ s, Φ t s j * tdError d P r γ ((Φ t).mulVec (w t)) s) ^ 2 :=
        Finset.sum_nonneg fun j _ => sq_nonneg _
      have hkey : 2 * c * (1 - γ) * m * energy d P γ ((Φ t).mulVec (w t) - Vstar) ≤
          (∑ j, w t j ^ 2) * ∑ s, tdError d P r γ ((Φ t).mulVec (w t)) s ^ 2 +
            ∑ j, (∑ s, Φ t s j * tdError d P r γ ((Φ t).mulVec (w t)) s) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hsq hc0, mul_le_mul_of_nonneg_right (hwt t ht.le) h2]
      nlinarith [Real.exp_pos (2 * c * (1 - γ) * m * t)]
    intro t ht
    have hle := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
    simp only [mul_zero, Real.exp_zero, one_mul] at hle
    have h1 := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-(2 * c * (1 - γ) * m * t))).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h1
  refine ⟨hwt, hdecay, fun hc1 hm1 s => ?_⟩
  have hκ : 0 < (1 - γ) * m := mul_pos (by linarith) hm1
  have hlam : 0 < 2 * c * (1 - γ) * m := by positivity
  have hexp : Tendsto (fun t => Real.exp (-(2 * c * (1 - γ) * m * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hlam)
  have hbound : Tendsto (fun t => Real.sqrt (2 * (Real.exp (-(2 * c * (1 - γ) * m * t)) *
      energy d P γ ((Φ 0).mulVec (w 0) - Vstar)) / ((1 - γ) * m))) atTop (𝓝 0) := by
    have := (((hexp.mul_const (energy d P γ ((Φ 0).mulVec (w 0) - Vstar))).const_mul 2).div_const
      ((1 - γ) * m)).sqrt
    simpa using this
  have herr : Tendsto (fun t => (Φ t).mulVec (w t) s - Vstar s) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    have hE := energy_ge_aux hrev hP hd hγ0 ((Φ t).mulVec (w t) - Vstar)
    have hF : m * ∑ s, ((Φ t).mulVec (w t) - Vstar) s ^ 2 ≤
        ∑ s, d s * ((Φ t).mulVec (w t) - Vstar) s ^ 2 := by
      rw [Finset.mul_sum]
      exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hmd s) (sq_nonneg _)
    have hone : ((Φ t).mulVec (w t) - Vstar) s ^ 2 ≤
        ∑ s, ((Φ t).mulVec (w t) - Vstar) s ^ 2 :=
      Finset.single_le_sum (f := fun s => ((Φ t).mulVec (w t) - Vstar) s ^ 2)
        (fun s _ => sq_nonneg _) (mem_univ s)
    rw [le_div_iff₀ hκ]
    have := hdecay t ht
    rw [Pi.sub_apply] at hone
    nlinarith [mul_le_mul_of_nonneg_left hF (show 0 ≤ 1 - γ by linarith),
      mul_le_mul_of_nonneg_left hone hκ.le]
  simpa using herr.add_const (Vstar s)

-- along the flow the temporal-difference error is bounded on every bounded time interval
private theorem exists_bound_tdError {d : S → ℝ} {P : Matrix S S ℝ} {r : S → ℝ} {γ : ℝ}
    {Φ : ℝ → Matrix S K ℝ} {w : ℝ → K → ℝ}
    (h : IsJointFlow (fun t => tdError d P r γ ((Φ t).mulVec (w t))) Φ w) (T : ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ x ∈ Set.Icc 0 T, ∀ s, |tdError d P r γ ((Φ x).mulVec (w x)) s| ≤ B := by
  have hV : ∀ s, ContinuousOn (fun x => (Φ x).mulVec (w x) s) (Ici 0) := fun s =>
    continuousOn_of_deriv (fun t ht => hasDerivWithinAt_value h ht s)
  have hcont : ContinuousOn (fun x => ∑ s, |tdError d P r γ ((Φ x).mulVec (w x)) s|)
      (Set.Icc 0 T) := by
    refine (continuousOn_finsetSum _ fun s _ => ?_).mono Icc_subset_Ici_self
    simp only [tdError]
    exact (continuousOn_const.mul ((continuousOn_const.add (continuousOn_const.mul
      (continuousOn_finsetSum _ fun s' _ => continuousOn_const.mul (hV s')))).sub
        (hV s))).abs
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, fun x hx s => ?_⟩
  have h1 := hC x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun s _ => abs_nonneg _)] at h1
  exact ((Finset.single_le_sum (f := fun s => |tdError d P r γ ((Φ x).mulVec (w x)) s|)
    (fun s _ => abs_nonneg _) (mem_univ s)).trans h1).trans (le_max_left _ _)

/-- **A temporal-difference flow of features and weights that starts at zero features and zero
weights stays at zero on $[0, \infty)$.** Let $S$ and $K$ be finite sets, $d : S \to \mathbb{R}$,
$P$ a real $S \times S$ matrix, $r : S \to \mathbb{R}$ and $\gamma$ a real number. Let
$\Phi(t) \in \mathbb{R}^{S \times K}$ and $w(t) \in \mathbb{R}^K$ be curves such that, at every
$t \ge 0$ and within $[0, \infty)$, $w' = \Phi^{\mathsf T} \delta$ and
$\Phi' = \delta w^{\mathsf T}$, where $\delta = D(r + \gamma P V - V)$ for $V = \Phi w$ and $D$ is
the diagonal matrix of the weights $d$. If $\Phi(0) = 0$ and $w(0) = 0$, then $\Phi(t) = 0$ and
$w(t) = 0$ for every $t \ge 0$. Source: derived here. -/
theorem flow_stays_zero {d : S → ℝ} {P : Matrix S S ℝ} {r : S → ℝ} {γ : ℝ}
    {Φ : ℝ → Matrix S K ℝ} {w : ℝ → K → ℝ}
    (h : IsJointFlow (fun t => tdError d P r γ ((Φ t).mulVec (w t))) Φ w)
    (hΦ : Φ 0 = 0) (hw : w 0 = 0) (t : ℝ) (ht : 0 ≤ t) : Φ t = 0 ∧ w t = 0 := by
  have hderiv : ∀ x, 0 ≤ x → HasDerivWithinAt
      (fun x => ∑ s, ∑ j, Φ x s j * Φ x s j + ∑ j, w x j * w x j)
      (∑ s, ∑ j, 2 * (Φ x s j * tdError d P r γ ((Φ x).mulVec (w x)) s * w x j) +
        ∑ j, ∑ s, 2 * (Φ x s j * tdError d P r γ ((Φ x).mulVec (w x)) s * w x j)) (Ici 0) x := by
    intro x hx
    obtain ⟨hw', hΦ'⟩ := h x hx
    refine ((HasDerivWithinAt.fun_sum (u := univ) fun s _ => HasDerivWithinAt.fun_sum
      (u := univ) fun j _ => (hΦ' s j).mul (hΦ' s j)).add (HasDerivWithinAt.fun_sum
        (u := univ) fun j _ => (hw' j).mul (hw' j))).congr_deriv ?_
    congr 1
    · exact sum_congr rfl fun s _ => sum_congr rfl fun j _ => by ring
    · refine sum_congr rfl fun j _ => ?_
      rw [show ∀ a b : ℝ, a * b + b * a = 2 * b * a from fun a b => by ring, Finset.mul_sum]
      exact sum_congr rfl fun s _ => by ring
  have hzero := eq_zero_of_abs_deriv_le hderiv (by simp [hΦ, hw]) (fun T _ => by
    obtain ⟨B, hB0, hB⟩ := exists_bound_tdError h T
    refine ⟨2 * B * (1 + Fintype.card S), fun x hx => ?_⟩
    have hterm : ∀ s j, |2 * (Φ x s j * tdError d P r γ ((Φ x).mulVec (w x)) s * w x j)| ≤
        B * (Φ x s j * Φ x s j) + B * (w x j * w x j) := by
      intro s j
      have hδ := abs_le.1 (hB x hx s)
      refine abs_le.2 ⟨?_, ?_⟩
      · nlinarith [mul_nonneg (show 0 ≤ B + tdError d P r γ ((Φ x).mulVec (w x)) s by linarith)
          (sq_nonneg (Φ x s j + w x j)), mul_nonneg (show 0 ≤ B - tdError d P r γ
            ((Φ x).mulVec (w x)) s by linarith) (sq_nonneg (Φ x s j - w x j))]
      · nlinarith [mul_nonneg (show 0 ≤ B + tdError d P r γ ((Φ x).mulVec (w x)) s by linarith)
          (sq_nonneg (Φ x s j - w x j)), mul_nonneg (show 0 ≤ B - tdError d P r γ
            ((Φ x).mulVec (w x)) s by linarith) (sq_nonneg (Φ x s j + w x j))]
    have h1 : |∑ s, ∑ j, 2 * (Φ x s j * tdError d P r γ ((Φ x).mulVec (w x)) s * w x j)| ≤
        ∑ s, ∑ j, (B * (Φ x s j * Φ x s j) + B * (w x j * w x j)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hterm s j))
    have h3 : ∑ s, ∑ j, (B * (Φ x s j * Φ x s j) + B * (w x j * w x j)) =
        B * ∑ s, ∑ j, Φ x s j * Φ x s j + B * (Fintype.card S * ∑ j, w x j * w x j) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [h3] at h1
    have hA : 0 ≤ ∑ s, ∑ j, Φ x s j * Φ x s j :=
      Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have hC : 0 ≤ ∑ j, w x j * w x j := Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have hS : (0 : ℝ) ≤ Fintype.card S := Nat.cast_nonneg _
    rw [Finset.sum_comm (f := fun j s =>
        2 * (Φ x s j * tdError d P r γ ((Φ x).mulVec (w x)) s * w x j)),
      abs_of_nonneg (add_nonneg hA hC)]
    refine (abs_add_le _ _).trans ?_
    nlinarith [mul_nonneg hB0 hA, mul_nonneg hB0 hC, mul_nonneg (mul_nonneg hB0 hS) hA,
      mul_nonneg (mul_nonneg hB0 hS) hC]) ht
  have hA : 0 ≤ ∑ s, ∑ j, Φ t s j * Φ t s j :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hC : 0 ≤ ∑ j, w t j * w t j := Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hA0 : ∑ s, ∑ j, Φ t s j * Φ t s j = 0 := by linarith
  have hC0 : ∑ j, w t j * w t j = 0 := by linarith
  refine ⟨Matrix.ext fun s j => ?_, funext fun j => ?_⟩
  · have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => Finset.sum_nonneg fun j _ =>
      mul_self_nonneg (Φ t s j)).1 hA0 s (mem_univ s)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (Φ t s j)).1 h1 j
      (mem_univ j)
    simpa using h2
  · have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (w t j)).1 hC0 j
      (mem_univ j)
    simpa using h1

/-- **With one state and one feature, a temporal-difference flow that starts with opposite feature
and weight keeps them opposite, so its value stays at most $0$ on $[0, \infty)$.** Let $d$, $p$, $r$
and $\gamma$ be real numbers, and $\varphi(t)$ and $w(t)$ real curves such that, at every $t \ge 0$
and within $[0, \infty)$, $w' = \varphi \delta$ and $\varphi' = \delta w$, where
$\delta = d(r + \gamma p V - V)$ and $V = \varphi w$. If $\varphi(0) + w(0) = 0$, then for every
$t \ge 0$:

1. $\varphi(t) + w(t) = 0$;
2. $V(t) \le 0$;
3. $|V(t) - v| \ge v$ for every real $v \ge 0$.

Source: derived here. -/
theorem one_state_value_stays_nonpos {d : Unit → ℝ} {P : Matrix Unit Unit ℝ} {r : Unit → ℝ}
    {γ : ℝ} {Φ : ℝ → Matrix Unit Unit ℝ} {w : ℝ → Unit → ℝ}
    (h : IsJointFlow (fun t => tdError d P r γ ((Φ t).mulVec (w t))) Φ w)
    (h0 : Φ 0 () () + w 0 () = 0) (t : ℝ) (ht : 0 ≤ t) :
    Φ t () () + w t () = 0 ∧ (Φ t).mulVec (w t) () ≤ 0 ∧
    ∀ v, 0 ≤ v → v ≤ |(Φ t).mulVec (w t) () - v| := by
  have hderiv : ∀ x, 0 ≤ x → HasDerivWithinAt (fun x => Φ x () () + w x ())
      (tdError d P r γ ((Φ x).mulVec (w x)) () * (Φ x () () + w x ())) (Ici 0) x := by
    intro x hx
    obtain ⟨hw', hΦ'⟩ := h x hx
    refine ((hΦ' () ()).add (hw' ())).congr_deriv ?_
    simp only [Fintype.sum_unique, PUnit.default_eq_unit]
    ring
  have hy := eq_zero_of_abs_deriv_le hderiv h0 (fun T _ => by
    obtain ⟨B, -, hB⟩ := exists_bound_tdError h T
    refine ⟨B, fun x hx => ?_⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hB x hx ()) (abs_nonneg _)) ht
  have hV : (Φ t).mulVec (w t) () = -(w t () ^ 2) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique, PUnit.default_eq_unit]
    rw [show Φ t () () = -w t () by linarith]
    ring
  have hV0 : (Φ t).mulVec (w t) () ≤ 0 := by rw [hV]; exact neg_nonpos.2 (sq_nonneg _)
  refine ⟨hy, hV0, fun v hv => ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

end Cslib.Algorithms.Lean.MarkovDecision.EndToEndTD
