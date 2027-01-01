/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.Exp3Regret
public import CSLibExt.MachineLearning.Bandit.ObliviousAdversarialLossForm
public import MathlibExt.LinearAlgebra.Matrix.KieferWolfowitz
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
import CSLibExt.MachineLearning.Bandit.Exp3
import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Adversarial bandits with linear losses

There are $k$ arms, perhaps very many, and arm $i$ has a known feature vector $a_i \in \mathbb R^d$.
In round $t$ the loss of arm $i$ is $\langle a_i, y_t \rangle$, for vectors $y_1, \dots, y_n$ fixed
in advance by an adversary, and only the loss of the arm played is seen. Can the regret depend on
the dimension $d$ instead of the number $k$ of arms?

**Setting.** A design is a probability vector $\pi$ on the arms; its information matrix is $V(\pi) =
\sum_l \pi_l a_l a_l^\top$ and, when $V(\pi)$ is invertible, its sensitivities are $s_j = a_j^\top
V(\pi)^{-1} a_j$. Exp2 with exploration by $\pi$, a parameter $0 \le \gamma \le 1$ and a learning
rate $\eta$ plays arm $i$ in round $t$ with probability $P_t(i) = (1 - \gamma) q_t(i) + \gamma
\pi_i$, where $q_t(i) \propto e^{-\eta \hat S_t(i)}$ and $\hat S_t$ sums the least-squares estimates
$\hat\ell_s(i) = a_i^\top V(P_s)^{-1} a_{A_s} \langle a_{A_s}, y_s \rangle$ of the earlier rounds,
$A_s$ being the arm played in round $s$. The inverse of a matrix that is not invertible is read as
$0$.

* `playProb`: the mixture $(1 - \gamma) q + \gamma \pi$ of the exponential weights $q$ of
  cumulative estimated losses (`exp3HedgeProb`) with an exploration distribution $\pi$.
* `lossEstimate`, `cumEstimate`: the least-squares estimate $a_i^\top V(P)^{-1} a_b \, r$ of the
  losses from the loss $r$ of the arm $b$, and its sums along a history.
* `designExp2`, `designExp2_apply_toReal`: Exp2 with exploration by a design, a policy for the
  oblivious adversarial bandit, and its probabilities.
* `estimate_spec`: for nonnegative weights $\pi$ with invertible information matrix and
  $0 < \gamma \le 1$, the matrix $V(P)$ is invertible, the $P$-weighted sum of the estimates is the
  loss (so that the estimates are unbiased when $\sum_l \pi_l = 1$), $|\eta \hat\ell(i)| \le 1$ when
  $\eta \ge 0$, $\eta s_j \le \gamma$ for every $j$ and the observed loss lies in $[-1, 1]$, and for
  losses in $[-1, 1]$ the weighted second moments sum to at most $d$.
* `lossRegret_designExp2_le`: for $k \ge 1$, a design with invertible information matrix, $0 \le
  \gamma \le 1$, $\eta > 0$ with $\eta s_j \le \gamma$ for every $j$ and losses in $[-1, 1]$, the
  expected regret is at most $(1 - \gamma) \log k / \eta + \eta d n + 2 \gamma n$.
* `lossRegret_designExp2_tuned`: for $k \ge 1$, a design with invertible information matrix, every
  sensitivity at most $g$ and losses in $[-1, 1]$, with $\eta = \sqrt{\log k / ((d + 2g) n)}$ and
  $\gamma = \min(1, \eta g)$, the expected regret is at most $2 \sqrt{(d + 2g) n \log k}$ for every
  $n$.
* `exists_design_lossRegret_le`: for $k \ge 1$ arms whose features span $\mathbb R^d$, a design with
  invertible information matrix and every sensitivity at most $d$ exists, and with it the expected
  regret is at most $2 \sqrt{3 d n \log k}$ for every $n$ and losses in $[-1, 1]$.

**Reading.** With a design whose sensitivities are at most $d$, the bound is $2 \sqrt{3 d n \log
k}$: the number of arms enters only through $\log k$, while for $k \ge 2$, $n \ge 1$ and losses in
$[0, 1]$ the bound of Exp3, which does not use the features, is $\sqrt{2 n k \log k}$. For the $k$
unit vectors of $\mathbb R^k$, an ordinary bandit with $d = k$, the estimates are, for nonzero
probabilities, the importance-weighted estimates of Exp3; for $k = 3$ the uniform design has every
sensitivity equal to $3$. For a hundred arms with the features $0, 1/99, \dots, 1$ on a line, $d =
1$, the design on the arm with feature $1$ has every sensitivity at most $1$, and the bound is $2
\sqrt{3 n \log 100}$.

Not claimed: lower bounds, adversaries that react to the play, losses outside $[-1, 1]$, or a way to
compute a design.

## References

* S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit
  Problems*, Foundations and Trends in Machine Learning 5(1) (2012), Section 5.1, Theorem 5.2,
  p. 67.
* S. Bubeck, N. Cesa-Bianchi and S. M. Kakade, *Towards Minimax Policies for Online Linear
  Optimization with Bandit Feedback*, COLT 2012, Section 3, Theorem 4.
* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020.
-/

@[expose] public section

open Finset Matrix OptimalDesign

namespace Cslib.MachineLearning.Bandit.Adversarial.LinearLosses

variable {k d : ℕ}

/-- **Exponential weights mixed with an exploration distribution.** For $k$ arms, reals $\gamma$ and
$\eta$, weights $\pi_1, \dots, \pi_k$ and real numbers $S_1, \dots, S_k$, the weight of arm $i$ is
$P_i = (1 - \gamma) q_i + \gamma \pi_i$, where $q_i = e^{-\eta S_i} / \sum_j e^{-\eta S_j}$.

Source: the probabilities of Exp2 with the exploration distribution $\pi$: S. Bubeck and N.
Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*,
Foundations and Trends in Machine Learning 5(1) (2012), Section 5.1. -/
noncomputable def playProb (π : Fin k → ℝ) (γ η : ℝ) (S : Fin k → ℝ) (i : Fin k) : ℝ :=
  (1 - γ) * exp3HedgeProb η S i + γ * π i

/-- **Least-squares estimate of the losses from the loss of one arm.** For $k$ arms with features
$a_1, \dots, a_k \in \mathbb R^d$, weights $P_1, \dots, P_k$, an arm $b$ and a real $r$, the
estimate of the loss of arm $i$ is $a_i^\top V^{-1} a_b \, r$, where $V = \sum_{l=1}^k P_l a_l
a_l^\top$ and $V^{-1}$ is the inverse of $V$, read as $0$ when $V$ is not invertible.

Source: the least-squares estimates of Exp2: S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of
Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine
Learning 5(1) (2012), Section 5.1. -/
noncomputable def lossEstimate (a : Fin k → Fin d → ℝ) (P : Fin k → ℝ) (b : Fin k) (r : ℝ)
    (i : Fin k) : ℝ :=
  a i ⬝ᵥ ((informationMatrix a P)⁻¹ *ᵥ a b) * r

/-- **Cumulative estimated losses along a history.** For $k$ arms with features $a_1, \dots, a_k \in
\mathbb R^d$, weights $\pi_1, \dots, \pi_k$, reals $\gamma$ and $\eta$, and a history of $t$ rounds
with the arm $b_s$ played and the loss $r_s$ observed in round $s$, set $\hat S_0 = 0$ and $\hat
S_{s+1}(i) = \hat S_s(i) + a_i^\top V_s^{-1} a_{b_s} r_s$, where $V_s = \sum_l P_s(l) a_l a_l^\top$,
$P_s(l) = (1 - \gamma) q_s(l) + \gamma \pi_l$ and $q_s(l) = e^{-\eta \hat S_s(l)} / \sum_j e^{-\eta
\hat S_s(j)}$; the inverse of a matrix that is not invertible is read as $0$. The value is $\hat
S_t$.

Source: the cumulative estimated losses of Exp2: S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of
Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine
Learning 5(1) (2012), Section 5.1. -/
noncomputable def cumEstimate (a : Fin k → Fin d → ℝ) (π : Fin k → ℝ) (γ η : ℝ) :
    (t : ℕ) → (Fin t → Fin k × ℝ) → Fin k → ℝ
  | 0, _ => 0
  | t + 1, h => fun i ↦ cumEstimate a π γ η t (Fin.init h) i +
      lossEstimate a (playProb π γ η (cumEstimate a π γ η t (Fin.init h)))
        (h (Fin.last t)).1 (h (Fin.last t)).2 i

-- Every exponential weight is nonnegative, also without arms.
private theorem exp3HedgeProb_nonneg' (η : ℝ) (S : Fin k → ℝ) (i : Fin k) :
    0 ≤ exp3HedgeProb η S i :=
  div_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

-- For nonnegative design weights and `0 ≤ γ ≤ 1`, the play weights are nonnegative.
private theorem playProb_nonneg {π : Fin k → ℝ} (hπ : ∀ i, 0 ≤ π i) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (η : ℝ) (S : Fin k → ℝ) (i : Fin k) : 0 ≤ playProb π γ η S i :=
  add_nonneg (mul_nonneg (by linarith) (exp3HedgeProb_nonneg' η S i)) (mul_nonneg hγ0 (hπ i))

-- For design weights of sum `1`, the play weights sum to `1`.
private theorem sum_playProb [NeZero k] {π : Fin k → ℝ} (hπ : ∑ i, π i = 1) (γ η : ℝ)
    (S : Fin k → ℝ) : ∑ i, playProb π γ η S i = 1 := by
  simp only [playProb, sum_add_distrib, ← mul_sum, sum_exp3HedgeProb, hπ]
  ring

/-- **Exp2 with exploration by a design.** For $k \ge 1$ arms with features $a_1, \dots, a_k \in
\mathbb R^d$, a probability vector $\pi$ on the arms (the design), $0 \le \gamma \le 1$ and a real
$\eta$, the policy plays, at a history of $t$ rounds with the arms played and the losses observed,
arm $i$ with probability $P_t(i) = (1 - \gamma) q_t(i) + \gamma \pi_i$. Here $q_t(i) = e^{-\eta \hat
S_t(i)} / \sum_j e^{-\eta \hat S_t(j)}$, and $\hat S_t$ is the sum of the least-squares estimates of
the earlier rounds: the estimate of round $s$ gives arm $i$ the value $a_i^\top V_s^{-1} a_{b_s}
r_s$, where $b_s$ is the arm played, $r_s$ the loss observed and $V_s = \sum_l P_s(l) a_l a_l^\top$,
the inverse being read as $0$ when $V_s$ is not invertible.

Source: Exp2 with an exploration distribution: S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of
Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine
Learning 5(1) (2012), Section 5.1, Theorem 5.2; S. Bubeck, N. Cesa-Bianchi and S. M. Kakade,
*Towards Minimax Policies for Online Linear Optimization with Bandit Feedback*, COLT 2012, Section
3, Theorem 4. -/
noncomputable def designExp2 [NeZero k] (a : Fin k → Fin d → ℝ)
    (π : {w : Fin k → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}) (γ : Set.Icc (0 : ℝ) 1) (η : ℝ) :
    Policy k := fun t h ↦
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (playProb π.1 γ η (cumEstimate a π.1 γ η t h) i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ playProb_nonneg π.2.1 γ.2.1 γ.2.2 _ _ i,
      sum_playProb π.2.2, ENNReal.ofReal_one])

/-- **The probabilities of Exp2 with exploration by a design.** For $k \ge 1$ arms with features in
$\mathbb R^d$, a probability vector $\pi$ on the arms, $0 \le \gamma \le 1$, a real $\eta$ and a
history of $t$ rounds, the probability that the policy gives arm $i$ is $(1 - \gamma) q_t(i) +
\gamma \pi_i$, where $q_t(i) = e^{-\eta \hat S_t(i)} / \sum_j e^{-\eta \hat S_t(j)}$ and $\hat S_t$
are the cumulative estimated losses of the history.

Source: derived here. -/
theorem designExp2_apply_toReal [NeZero k] (a : Fin k → Fin d → ℝ)
    (π : {w : Fin k → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}) (γ : Set.Icc (0 : ℝ) 1) (η : ℝ)
    (t : ℕ) (h : Fin t → Fin k × ℝ) (i : Fin k) :
    (designExp2 a π γ η t h i).toReal = playProb π.1 γ η (cumEstimate a π.1 γ η t h) i := by
  rw [designExp2, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (playProb_nonneg π.2.1 γ.2.1 γ.2.2 _ _ i)]

/-! ### Linear algebra of the information matrix -/

-- The information matrix applied to a vector.
private theorem info_mulVec (a : Fin k → Fin d → ℝ) (w : Fin k → ℝ) (q : Fin d → ℝ) :
    informationMatrix a w *ᵥ q = ∑ l, (w l * (a l ⬝ᵥ q)) • a l := by
  ext j
  simp only [informationMatrix, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ by ring

-- The bilinear form of the information matrix.
private theorem dotProduct_info_mulVec (a : Fin k → Fin d → ℝ) (w : Fin k → ℝ)
    (p q : Fin d → ℝ) :
    p ⬝ᵥ (informationMatrix a w *ᵥ q) = ∑ l, w l * (a l ⬝ᵥ p) * (a l ⬝ᵥ q) := by
  rw [info_mulVec, dotProduct_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm p (a l)]
  ring

-- The inverse of an invertible information matrix undoes it, on both sides.
private theorem info_inv_mulVec {a : Fin k → Fin d → ℝ} {w : Fin k → ℝ}
    (hV : IsUnit (informationMatrix a w)) (q : Fin d → ℝ) :
    (informationMatrix a w)⁻¹ *ᵥ (informationMatrix a w *ᵥ q) = q ∧
      informationMatrix a w *ᵥ ((informationMatrix a w)⁻¹ *ᵥ q) = q := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hV
  refine ⟨?_, ?_⟩
  · rw [mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec]
  · rw [mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]

-- A sensitivity is the quadratic form of the information matrix at the solved vector.
private theorem sensitivity_eq_sum {a : Fin k → Fin d → ℝ} {w : Fin k → ℝ}
    (hV : IsUnit (informationMatrix a w)) (i : Fin k) :
    sensitivity a w i = ∑ l, w l * (a l ⬝ᵥ ((informationMatrix a w)⁻¹ *ᵥ a i)) *
      (a l ⬝ᵥ ((informationMatrix a w)⁻¹ *ᵥ a i)) := by
  rw [← dotProduct_info_mulVec, (info_inv_mulVec hV (a i)).2, sensitivity, dotProduct_comm]

-- Sensitivities of nonnegative weights are nonnegative.
private theorem sensitivity_nonneg {a : Fin k → Fin d → ℝ} {w : Fin k → ℝ} (hw : ∀ l, 0 ≤ w l)
    (hV : IsUnit (informationMatrix a w)) (i : Fin k) : 0 ≤ sensitivity a w i := by
  rw [sensitivity_eq_sum hV]
  exact sum_nonneg fun l _ ↦ by rw [mul_assoc]; exact mul_nonneg (hw l) (mul_self_nonneg _)

-- A cross term is at most the mean of the two sensitivities.
private theorem abs_cross_le {a : Fin k → Fin d → ℝ} {w : Fin k → ℝ} (hw : ∀ l, 0 ≤ w l)
    (hV : IsUnit (informationMatrix a w)) (i b : Fin k) :
    |a i ⬝ᵥ ((informationMatrix a w)⁻¹ *ᵥ a b)| ≤
      (sensitivity a w i + sensitivity a w b) / 2 := by
  set p := (informationMatrix a w)⁻¹ *ᵥ a i
  set q := (informationMatrix a w)⁻¹ *ᵥ a b
  have hx : a i ⬝ᵥ q = ∑ l, w l * (a l ⬝ᵥ q) * (a l ⬝ᵥ p) := by
    rw [← dotProduct_info_mulVec, ← (info_inv_mulVec hV (a i)).2, dotProduct_comm]
  rw [hx, sensitivity_eq_sum hV, sensitivity_eq_sum hV, ← sum_add_distrib, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ ↦ ?_)
  have h1 := mul_nonneg (hw l) (sq_nonneg (a l ⬝ᵥ q - a l ⬝ᵥ p))
  have h2 := mul_nonneg (hw l) (sq_nonneg (a l ⬝ᵥ q + a l ⬝ᵥ p))
  rw [abs_le]
  constructor <;> nlinarith

-- More weight gives smaller sensitivities.
private theorem sensitivity_le_of_le {a : Fin k → Fin d → ℝ} {w w' : Fin k → ℝ} {c : ℝ}
    (hc : 0 < c) (hw' : ∀ l, 0 ≤ w' l) (hle : ∀ l, c * w' l ≤ w l)
    (hV : IsUnit (informationMatrix a w)) (hV' : IsUnit (informationMatrix a w')) (i : Fin k) :
    sensitivity a w i ≤ sensitivity a w' i / c := by
  set u := (informationMatrix a w)⁻¹ *ᵥ a i
  set z := (informationMatrix a w')⁻¹ *ᵥ a i
  have hu : sensitivity a w i = ∑ l, w l * (a l ⬝ᵥ u) * (a l ⬝ᵥ u) := sensitivity_eq_sum hV i
  have hz : sensitivity a w' i = ∑ l, w' l * (a l ⬝ᵥ z) * (a l ⬝ᵥ z) := sensitivity_eq_sum hV' i
  have huz : sensitivity a w i = ∑ l, w' l * (a l ⬝ᵥ u) * (a l ⬝ᵥ z) := by
    rw [← dotProduct_info_mulVec, (info_inv_mulVec hV' (a i)).2, sensitivity, dotProduct_comm]
  have hpos : 0 ≤ ∑ l, w' l * (c * (a l ⬝ᵥ u) - a l ⬝ᵥ z) ^ 2 :=
    sum_nonneg fun l _ ↦ mul_nonneg (hw' l) (sq_nonneg _)
  have hcmp : c * ∑ l, w' l * (a l ⬝ᵥ u) * (a l ⬝ᵥ u) ≤ sensitivity a w i := by
    rw [hu, mul_sum]
    exact sum_le_sum fun l _ ↦ by
      have := mul_le_mul_of_nonneg_right (hle l) (mul_self_nonneg (a l ⬝ᵥ u))
      nlinarith
  have hexp : ∑ l, w' l * (c * (a l ⬝ᵥ u) - a l ⬝ᵥ z) ^ 2 =
      c ^ 2 * ∑ l, w' l * (a l ⬝ᵥ u) * (a l ⬝ᵥ u) -
        2 * c * ∑ l, w' l * (a l ⬝ᵥ u) * (a l ⬝ᵥ z) + ∑ l, w' l * (a l ⬝ᵥ z) * (a l ⬝ᵥ z) := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  rw [le_div_iff₀ hc]
  rw [hexp, ← huz, ← hz] at hpos
  nlinarith

-- Weights at least `c > 0` times invertible nonnegative weights have an invertible information
-- matrix.
private theorem isUnit_info_of_le {a : Fin k → Fin d → ℝ} {w w' : Fin k → ℝ} {c : ℝ}
    (hc : 0 < c) (hw' : ∀ l, 0 ≤ w' l) (hle : ∀ l, c * w' l ≤ w l)
    (hV' : IsUnit (informationMatrix a w')) : IsUnit (informationMatrix a w) := by
  rw [← mulVec_injective_iff_isUnit] at hV' ⊢
  intro u v huv
  have h0 : informationMatrix a w *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
  have hq : ∑ l, w l * (a l ⬝ᵥ (u - v)) * (a l ⬝ᵥ (u - v)) = 0 := by
    rw [← dotProduct_info_mulVec, h0, dotProduct_zero]
  have hnn : ∀ l ∈ univ, 0 ≤ w l * (a l ⬝ᵥ (u - v)) * (a l ⬝ᵥ (u - v)) := fun l _ ↦ by
    have := mul_le_mul_of_nonneg_right (hle l) (mul_self_nonneg (a l ⬝ᵥ (u - v)))
    nlinarith [mul_nonneg (hw' l) (mul_self_nonneg (a l ⬝ᵥ (u - v)))]
  have hterm : ∀ l, w' l * (a l ⬝ᵥ (u - v)) = 0 := by
    intro l
    have h := (sum_eq_zero_iff_of_nonneg hnn).1 hq l (mem_univ l)
    have := mul_le_mul_of_nonneg_right (hle l) (mul_self_nonneg (a l ⬝ᵥ (u - v)))
    have h3 : w' l * (a l ⬝ᵥ (u - v)) * (a l ⬝ᵥ (u - v)) = 0 := by
      nlinarith [mul_nonneg (hw' l) (mul_self_nonneg (a l ⬝ᵥ (u - v)))]
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact h4
    · rw [h4, mul_zero]
  have h1 : informationMatrix a w' *ᵥ (u - v) = informationMatrix a w' *ᵥ 0 := by
    rw [info_mulVec, mulVec_zero]
    exact sum_eq_zero fun l _ ↦ by rw [hterm l, zero_smul]
  exact sub_eq_zero.1 (hV' h1)

/-! ### The estimates -/

-- The play weights are at least `γ` times the design weights.
private theorem mul_le_playProb {π : Fin k → ℝ} {γ : ℝ} (hγ1 : γ ≤ 1) (η : ℝ)
    (S : Fin k → ℝ) (l : Fin k) : γ * π l ≤ playProb π γ η S l := by
  have := mul_nonneg (sub_nonneg.2 hγ1) (exp3HedgeProb_nonneg' η S l)
  simp only [playProb]
  linarith

-- The play weights are at least `1 - γ` times the exponential weights.
private theorem mul_le_playProb' {π : Fin k → ℝ} (hπ : ∀ i, 0 ≤ π i) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (η : ℝ) (S : Fin k → ℝ) (l : Fin k) :
    (1 - γ) * exp3HedgeProb η S l ≤ playProb π γ η S l := by
  have := mul_nonneg hγ0 (hπ l)
  simp only [playProb]
  linarith

/-- **For features $a_1, \dots, a_k \in \mathbb R^d$, nonnegative weights $\pi$ with invertible
information matrix and $0 < \gamma \le 1$, the play weights have an invertible information matrix,
the weighted sum of their least-squares estimates is the loss, $\eta$ times an estimate lies in
$[-1, 1]$ when $\eta \ge 0$, $\eta$ times every sensitivity of $\pi$ is at most $\gamma$ and the
observed loss lies in $[-1, 1]$, and for losses in $[-1, 1]$ the weighted second moments of the
estimates sum to at most $d$.**

Let $a_1, \dots, a_k \in \mathbb R^d$ be features and $\pi_1, \dots, \pi_k \ge 0$ weights whose
information matrix $V(\pi) = \sum_l \pi_l a_l a_l^\top$ is invertible, with sensitivities $s_j =
a_j^\top V(\pi)^{-1} a_j$. Let $0 < \gamma \le 1$, let $\eta$ be real, $S \in \mathbb R^k$, $q_i =
e^{-\eta S_i} / \sum_j e^{-\eta S_j}$ and $P_i = (1 - \gamma) q_i + \gamma \pi_i$. For an arm $b$
and a real $r$ let $\hat\ell_{b,r}(i) = a_i^\top V(P)^{-1} a_b \, r$, where $V(P) = \sum_l P_l a_l
a_l^\top$ and the inverse of a matrix that is not invertible is read as $0$. Let $y \in \mathbb
R^d$.

1. The matrix $V(P)$ is invertible.
2. For every arm $i$, $\sum_b P_b \, \hat\ell_{b, \langle a_b, y \rangle}(i) = \langle a_i, y
   \rangle$. When $\sum_l \pi_l = 1$, the $P_b$ are probabilities, and this says that the
   estimates are unbiased.
3. If $\eta \ge 0$ and $\eta s_j \le \gamma$ for every $j$, then $|\eta \, \hat\ell_{b,r}(i)| \le 1$
   for all arms $b$ and $i$ and every $r$ with $|r| \le 1$.
4. If $|\langle a_b, y \rangle| \le 1$ for every arm $b$, then $\sum_i P_i \sum_b P_b \,
   \hat\ell_{b, \langle a_b, y \rangle}(i)^2 \le d$.

For $d = 0$ the features are empty vectors, $V(P)$ is the empty matrix, which is invertible, and
every estimate and every loss $\langle a_i, y \rangle$ is $0$.

Source: for the exploration distribution of John's theorem, items 2 and 4, and item 3 in the form
$\eta d \le \gamma$, are steps of the proof of Theorem 5.2 of S. Bubeck and N. Cesa-Bianchi, *Regret
Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in
Machine Learning 5(1) (2012), Section 5.1; for a design of largest determinant, whose sensitivities
are at most $d$, item 1 and items 2 to 4 for $\eta d \le \gamma$ are steps of the proof of the bound
$2 \sqrt{3 d n \log k}$ of T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge
University Press, 2020, for exponential weights with exploration by such a design. Derived here:
items 1 to 4 for all nonnegative weights with invertible information matrix, in terms of their
sensitivities, with their proofs. -/
theorem estimate_spec (a : Fin k → Fin d → ℝ) {π : Fin k → ℝ}
    (hπ : ∀ i, 0 ≤ π i) (hV : IsUnit (informationMatrix a π))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (η : ℝ) (S : Fin k → ℝ) (y : Fin d → ℝ) :
    IsUnit (informationMatrix a (playProb π γ η S)) ∧
    (∀ i, ∑ b, playProb π γ η S b * lossEstimate a (playProb π γ η S) b (a b ⬝ᵥ y) i =
      a i ⬝ᵥ y) ∧
    (0 ≤ η → (∀ j, η * sensitivity a π j ≤ γ) → ∀ b r i, |r| ≤ 1 →
      |η * lossEstimate a (playProb π γ η S) b r i| ≤ 1) ∧
    ((∀ b, |a b ⬝ᵥ y| ≤ 1) → ∑ i, playProb π γ η S i * ∑ b, playProb π γ η S b *
      lossEstimate a (playProb π γ η S) b (a b ⬝ᵥ y) i ^ 2 ≤ d) := by
  set P := playProb π γ η S with hPdef
  have hP0 : ∀ l, 0 ≤ P l := playProb_nonneg hπ hγ0.le hγ1 η S
  have hle : ∀ l, γ * π l ≤ P l := mul_le_playProb hγ1 η S
  have hVP : IsUnit (informationMatrix a P) := isUnit_info_of_le hγ0 hπ hle hV
  refine ⟨hVP, fun i ↦ ?_, fun hη hηγ b r i hr ↦ ?_, fun hy ↦ ?_⟩
  · calc ∑ b, P b * lossEstimate a P b (a b ⬝ᵥ y) i
        = a i ⬝ᵥ ((informationMatrix a P)⁻¹ *ᵥ (informationMatrix a P *ᵥ y)) := by
          rw [info_mulVec, mulVec_sum, dotProduct_sum]
          refine sum_congr rfl fun b _ ↦ ?_
          rw [mulVec_smul, dotProduct_smul, smul_eq_mul, lossEstimate]
          ring
      _ = a i ⬝ᵥ y := by rw [(info_inv_mulVec hVP y).1]
  · have hx := abs_cross_le hP0 hVP i b
    have hsi := sensitivity_le_of_le hγ0 hπ hle hVP hV i
    have hsb := sensitivity_le_of_le hγ0 hπ hle hVP hV b
    have h1 : ∀ j, η * (sensitivity a π j / γ) ≤ 1 := fun j ↦ by
      rw [← mul_div_assoc, div_le_one hγ0]
      exact hηγ j
    set x := a i ⬝ᵥ ((informationMatrix a P)⁻¹ *ᵥ a b)
    rw [lossEstimate, abs_mul, abs_mul, abs_of_nonneg hη]
    calc η * (|x| * |r|) ≤ η * |x| := by
          have := mul_le_mul_of_nonneg_left hr (abs_nonneg x)
          nlinarith
      _ ≤ η * ((sensitivity a π i / γ + sensitivity a π b / γ) / 2) :=
          mul_le_mul_of_nonneg_left (hx.trans (by linarith)) hη
      _ = (η * (sensitivity a π i / γ) + η * (sensitivity a π b / γ)) / 2 := by ring
      _ ≤ 1 := by linarith [h1 i, h1 b]
  · calc ∑ i, P i * ∑ b, P b * lossEstimate a P b (a b ⬝ᵥ y) i ^ 2
        = ∑ b, P b * (a b ⬝ᵥ y) ^ 2 * sensitivity a P b := by
          simp only [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun b _ ↦ ?_
          rw [sensitivity_eq_sum hVP, mul_sum]
          refine sum_congr rfl fun l _ ↦ ?_
          rw [lossEstimate]
          ring
      _ ≤ ∑ b, P b * sensitivity a P b := sum_le_sum fun b _ ↦ by
          have h2 : (a b ⬝ᵥ y) ^ 2 ≤ 1 := by
            rw [sq_le_one_iff_abs_le_one]
            exact hy b
          have := mul_nonneg (hP0 b) (sensitivity_nonneg hP0 hVP b)
          nlinarith
      _ = d := sum_lev a P hVP

/-! ### Sums over the rounds of a history -/

-- The sum over the rounds of a history of a term that depends on the earlier rounds and on the
-- arm and the loss of the current round.
private noncomputable def roundSum (G : (t : ℕ) → (Fin t → Fin k × ℝ) → Fin k × ℝ → ℝ) :
    (n : ℕ) → (Fin n → Fin k × ℝ) → ℝ
  | 0, _ => 0
  | n + 1, h => roundSum G n (Fin.init h) + G n (Fin.init h) (h (Fin.last n))

-- The expectation of a sum of two functions.
private theorem expect_add' {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (f g : α → ℝ) :
    p.expect (fun x ↦ f x + g x) = p.expect f + p.expect g := by
  have := Fintype.ofFinite α
  exact PMF.expect_add

-- Comparison of the expected sums of two terms over the rounds, when in every round the means of
-- the two terms under the policy differ by at most a function of the loss vector of the round.
private theorem expect_roundSum_le (π : Policy k) (Q : (Fin k → ℝ) → Prop)
    (G G' : (t : ℕ) → (Fin t → Fin k × ℝ) → Fin k × ℝ → ℝ) (φ : (Fin k → ℝ) → ℝ)
    (hG : ∀ t h row, Q row → ∑ b, (π t h b).toReal * G t h (b, row b) ≤
      ∑ b, (π t h b).toReal * G' t h (b, row b) + φ row) :
    ∀ (n : ℕ) (Y : Fin n → Fin k → ℝ), (∀ t, Q (Y t)) →
      (actionLaw π Y).expect (fun c ↦ roundSum G n (history Y c)) ≤
        (actionLaw π Y).expect (fun c ↦ roundSum G' n (history Y c)) + ∑ t, φ (Y t)
  | 0, Y, _ => by simp [roundSum, PMF.expect_const]
  | n + 1, Y, hY => by
    have ih := expect_roundSum_le π Q G G' φ hG n (Fin.init Y) fun t ↦ hY _
    have step : ∀ (H : (t : ℕ) → (Fin t → Fin k × ℝ) → Fin k × ℝ → ℝ) (c : Fin n → Fin k),
        (π n (history (Fin.init Y) c)).expect
            (fun b ↦ roundSum H (n + 1) (history Y (Fin.snoc c b))) =
          roundSum H n (history (Fin.init Y) c) +
            ∑ b, (π n (history (Fin.init Y) c) b).toReal *
              H n (history (Fin.init Y) c) (b, Y (Fin.last n) b) := by
      intro H c
      simp only [roundSum, history_snoc, Fin.init_snoc, Fin.snoc_last]
      rw [expect_add', PMF.expect_const, PMF.expect_eq_sum]
    rw [expect_actionLaw_succ, expect_actionLaw_succ]
    simp only [step]
    rw [expect_add', expect_add', Fin.sum_univ_castSucc]
    have h2 := PMF.expect_le_expect (p := actionLaw π (Fin.init Y))
      (fun c ↦ hG n (history (Fin.init Y) c) (Y (Fin.last n)) (hY _))
    rw [expect_add', PMF.expect_const] at h2
    have h3 : ∑ i : Fin n, φ (Y i.castSucc) = ∑ t, φ (Fin.init Y t) := rfl
    linarith

-- The sum of the zero term.
private theorem roundSum_zero : ∀ (n : ℕ) (h : Fin n → Fin k × ℝ),
    roundSum (fun _ _ _ ↦ 0) n h = 0
  | 0, _ => rfl
  | n + 1, h => by simp only [roundSum, roundSum_zero n, add_zero]

-- The sum of a linear combination of two terms.
private theorem roundSum_linear (α β : ℝ) (G₁ G₂ : (t : ℕ) → (Fin t → Fin k × ℝ) → Fin k × ℝ → ℝ) :
    ∀ (n : ℕ) (h : Fin n → Fin k × ℝ),
      roundSum (fun t h p ↦ α * G₁ t h p + β * G₂ t h p) n h =
        α * roundSum G₁ n h + β * roundSum G₂ n h
  | 0, _ => by simp [roundSum]
  | n + 1, h => by
    simp only [roundSum, roundSum_linear α β G₁ G₂ n]
    ring

-- The sum of a smaller term is smaller.
private theorem roundSum_mono {G G' : (t : ℕ) → (Fin t → Fin k × ℝ) → Fin k × ℝ → ℝ}
    (hG : ∀ t h p, G t h p ≤ G' t h p) :
    ∀ (n : ℕ) (h : Fin n → Fin k × ℝ), roundSum G n h ≤ roundSum G' n h
  | 0, _ => le_rfl
  | n + 1, h => by
    simp only [roundSum]
    exact add_le_add (roundSum_mono hG n _) (hG _ _ _)

-- The sum of a multiple of a term.
private theorem roundSum_const_mul (α : ℝ) (G : (t : ℕ) → (Fin t → Fin k × ℝ) → Fin k × ℝ → ℝ) :
    ∀ (n : ℕ) (h : Fin n → Fin k × ℝ),
      roundSum (fun t h p ↦ α * G t h p) n h = α * roundSum G n h
  | 0, _ => by simp [roundSum]
  | n + 1, h => by
    simp only [roundSum, roundSum_const_mul α G n]
    ring

-- Equal means in every round give equal expected sums; means given by the loss vector give the
-- sum over the rounds of those means.
private theorem expect_roundSum_eq (π : Policy k) (Q : (Fin k → ℝ) → Prop)
    (G G' : (t : ℕ) → (Fin t → Fin k × ℝ) → Fin k × ℝ → ℝ) (φ : (Fin k → ℝ) → ℝ)
    (hG : ∀ t h row, Q row → ∑ b, (π t h b).toReal * G t h (b, row b) =
      ∑ b, (π t h b).toReal * G' t h (b, row b) + φ row)
    (n : ℕ) (Y : Fin n → Fin k → ℝ) (hY : ∀ t, Q (Y t)) :
    (actionLaw π Y).expect (fun c ↦ roundSum G n (history Y c)) =
      (actionLaw π Y).expect (fun c ↦ roundSum G' n (history Y c)) + ∑ t, φ (Y t) := by
  refine le_antisymm (expect_roundSum_le π Q G G' φ (fun t h row hr ↦ (hG t h row hr).le) n Y hY) ?_
  have := expect_roundSum_le π Q G' G (fun row ↦ -φ row)
    (fun t h row hr ↦ by rw [hG t h row hr]; linarith) n Y hY
  simp only [sum_neg_distrib] at this
  linarith

-- The expected sum of a term whose mean in every round is given by the loss vector.
private theorem expect_roundSum_eq_sum (π : Policy k) (Q : (Fin k → ℝ) → Prop)
    (G : (t : ℕ) → (Fin t → Fin k × ℝ) → Fin k × ℝ → ℝ) (φ : (Fin k → ℝ) → ℝ)
    (hG : ∀ t h row, Q row → ∑ b, (π t h b).toReal * G t h (b, row b) = φ row)
    (n : ℕ) (Y : Fin n → Fin k → ℝ) (hY : ∀ t, Q (Y t)) :
    (actionLaw π Y).expect (fun c ↦ roundSum G n (history Y c)) = ∑ t, φ (Y t) := by
  rw [expect_roundSum_eq π Q G (fun _ _ _ ↦ 0) φ (fun t h row hr ↦ by simp [hG t h row hr]) n Y hY]
  simp only [roundSum_zero, PMF.expect_const, zero_add]

-- The sum of the observed losses along the history of an arm sequence.
private theorem roundSum_snd : ∀ (n : ℕ) (Y : Fin n → Fin k → ℝ) (c : Fin n → Fin k),
    roundSum (fun _ _ p ↦ p.2) n (history Y c) = ∑ t, Y t (c t)
  | 0, _, _ => by simp [roundSum]
  | n + 1, Y, c => by
    simp only [roundSum]
    rw [Fin.sum_univ_castSucc]
    exact congrArg₂ (· + ·) (roundSum_snd n (Fin.init Y) (Fin.init c)) rfl

/-! ### The terms of the policy -/

-- The sum, with weights `w`, of the `e`-th powers of the estimates of a round.
private noncomputable def wSum (a : Fin k → Fin d → ℝ) (π : Fin k → ℝ) (γ η : ℝ)
    (w : (t : ℕ) → (Fin t → Fin k × ℝ) → Fin k → ℝ) (e : ℕ) :
    (t : ℕ) → (Fin t → Fin k × ℝ) → Fin k × ℝ → ℝ := fun t h p ↦
  ∑ j, w t h j * lossEstimate a (playProb π γ η (cumEstimate a π γ η t h)) p.1 p.2 j ^ e

-- The sum of the estimates of one arm is the cumulative estimate.
private theorem roundSum_estimate (a : Fin k → Fin d → ℝ) (π : Fin k → ℝ) (γ η : ℝ) (j : Fin k) :
    ∀ (n : ℕ) (h : Fin n → Fin k × ℝ),
      roundSum (fun t h p ↦ lossEstimate a (playProb π γ η (cumEstimate a π γ η t h))
        p.1 p.2 j) n h = cumEstimate a π γ η n h j
  | 0, _ => rfl
  | n + 1, h => by
    simp only [roundSum, roundSum_estimate a π γ η j n, cumEstimate]

-- With fixed weights, the sum of the weighted estimates is the weighted cumulative estimate.
private theorem roundSum_const_weights (a : Fin k → Fin d → ℝ) (π : Fin k → ℝ) (γ η : ℝ)
    (u : Fin k → ℝ) : ∀ (n : ℕ) (h : Fin n → Fin k × ℝ),
      roundSum (wSum a π γ η (fun _ _ ↦ u) 1) n h = ∑ j, u j * cumEstimate a π γ η n h j
  | 0, _ => by simp [roundSum, cumEstimate]
  | n + 1, h => by
    simp only [roundSum, roundSum_const_weights a π γ η u n, wSum, pow_one, cumEstimate,
      mul_add, sum_add_distrib]

-- The row condition: the losses of a round are linear in the features and in `[-1, 1]`.
private def LinearRow (a : Fin k → Fin d → ℝ) (row : Fin k → ℝ) : Prop :=
  ∃ v : Fin d → ℝ, (∀ b, row b = a b ⬝ᵥ v) ∧ ∀ b, |a b ⬝ᵥ v| ≤ 1

-- In a round, the mean of the weighted estimates is the weighted loss vector.
private theorem sum_wSum [NeZero k] (a : Fin k → Fin d → ℝ)
    (π : {w : Fin k → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1})
    (hV : IsUnit (informationMatrix a π.1)) (γ : Set.Icc (0 : ℝ) 1) (hγ0 : 0 < (γ : ℝ))
    (η : ℝ) (w : (t : ℕ) → (Fin t → Fin k × ℝ) → Fin k → ℝ) (t : ℕ) (h : Fin t → Fin k × ℝ)
    (row : Fin k → ℝ) (hrow : LinearRow a row) :
    ∑ b, (designExp2 a π γ η t h b).toReal * wSum a π.1 γ η w 1 t h (b, row b) =
      ∑ j, w t h j * row j := by
  obtain ⟨v, hv, -⟩ := hrow
  have hb := (estimate_spec a π.2.1 hV hγ0 γ.2.2 η (cumEstimate a π.1 γ η t h) v).2.1
  simp only [designExp2_apply_toReal, wSum, pow_one, hv, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← hb j]
  rw [mul_sum]
  exact sum_congr rfl fun b _ ↦ by ring

-- In a round, the mean of the second moments of the estimates under the play probabilities is at
-- most the dimension.
private theorem sum_wSum_sq_le [NeZero k] (a : Fin k → Fin d → ℝ)
    (π : {w : Fin k → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1})
    (hV : IsUnit (informationMatrix a π.1)) (γ : Set.Icc (0 : ℝ) 1) (hγ0 : 0 < (γ : ℝ))
    (η : ℝ) (t : ℕ) (h : Fin t → Fin k × ℝ) (row : Fin k → ℝ) (hrow : LinearRow a row) :
    ∑ b, (designExp2 a π γ η t h b).toReal * wSum a π.1 γ η
      (fun t h ↦ playProb π.1 γ η (cumEstimate a π.1 γ η t h)) 2 t h (b, row b) ≤ d := by
  obtain ⟨v, hv, hv1⟩ := hrow
  have hb := (estimate_spec a π.2.1 hV hγ0 γ.2.2 η (cumEstimate a π.1 γ η t h) v).2.2.2 hv1
  simp only [designExp2_apply_toReal, wSum, hv]
  refine le_of_eq_of_le ?_ hb
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun b _ ↦ by ring

/-! ### The potential -/

-- The quadratic bound `e^{-x} ≤ 1 - x + x²` for `|x| ≤ 1`.
private theorem exp_neg_le_quadratic {x : ℝ} (hx : |x| ≤ 1) : Real.exp (-x) ≤ 1 - x + x ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := -x) (by rwa [abs_neg])
  rw [abs_le] at h
  nlinarith [h.2]

-- The potential of the exponential weights along a history whose observed losses lie in
-- `[-1, 1]`.
private theorem sum_exp_le [NeZero k] (a : Fin k → Fin d → ℝ)
    (π : {w : Fin k → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1})
    (hV : IsUnit (informationMatrix a π.1)) (γ : Set.Icc (0 : ℝ) 1) (hγ0 : 0 < (γ : ℝ))
    {η : ℝ} (hη : 0 ≤ η) (hηγ : ∀ j, η * sensitivity a π.1 j ≤ γ) :
    ∀ (n : ℕ) (h : Fin n → Fin k × ℝ), (∀ s, |(h s).2| ≤ 1) →
      ∑ j, Real.exp (-η * cumEstimate a π.1 γ η n h j) ≤
        k * Real.exp (-η * roundSum (wSum a π.1 γ η
            (fun t h ↦ exp3HedgeProb η (cumEstimate a π.1 γ η t h)) 1) n h +
          η ^ 2 * roundSum (wSum a π.1 γ η
            (fun t h ↦ exp3HedgeProb η (cumEstimate a π.1 γ η t h)) 2) n h)
  | 0, h, _ => by simp [roundSum, cumEstimate]
  | n + 1, h, hh => by
    have ih := sum_exp_le a π hV γ hγ0 hη hηγ n (Fin.init h) fun s ↦ hh _
    set S := cumEstimate a π.1 γ η n (Fin.init h)
    set P := playProb π.1 γ η S
    set ℓ : Fin k → ℝ := fun j ↦ lossEstimate a P (h (Fin.last n)).1 (h (Fin.last n)).2 j
    have hℓ : ∀ j, |η * ℓ j| ≤ 1 := fun j ↦
      (estimate_spec a π.2.1 hV hγ0 γ.2.2 η S 0).2.2.1 hη hηγ _ _ j (hh _)
    set W := ∑ j, Real.exp (-η * S j)
    have hW : 0 < W := sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty
    have hq : ∀ j, exp3HedgeProb η S j = Real.exp (-η * S j) / W := fun j ↦ rfl
    set A := ∑ j, exp3HedgeProb η S j * ℓ j ^ 1
    set B := ∑ j, exp3HedgeProb η S j * ℓ j ^ 2
    have hcum : ∀ j, cumEstimate a π.1 γ η (n + 1) h j = S j + ℓ j := fun j ↦ rfl
    have hstep : ∑ j, Real.exp (-η * cumEstimate a π.1 γ η (n + 1) h j) ≤
        W * Real.exp (-η * A + η ^ 2 * B) := by
      calc ∑ j, Real.exp (-η * cumEstimate a π.1 γ η (n + 1) h j)
          = ∑ j, Real.exp (-η * S j) * Real.exp (-(η * ℓ j)) := by
            refine sum_congr rfl fun j _ ↦ ?_
            rw [hcum, ← Real.exp_add]
            ring_nf
        _ ≤ ∑ j, Real.exp (-η * S j) * (1 - η * ℓ j + (η * ℓ j) ^ 2) :=
            sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (exp_neg_le_quadratic (hℓ j))
              (Real.exp_pos _).le
        _ = W * ∑ j, exp3HedgeProb η S j * (1 - η * ℓ j + (η * ℓ j) ^ 2) := by
            rw [mul_sum]
            refine sum_congr rfl fun j _ ↦ ?_
            rw [hq]
            field_simp
        _ = W * (1 + (-η * A + η ^ 2 * B)) := by
            congr 1
            have e : ∑ j, exp3HedgeProb η S j * (1 - η * ℓ j + (η * ℓ j) ^ 2) =
                ∑ j, exp3HedgeProb η S j + (-η * ∑ j, exp3HedgeProb η S j * ℓ j +
                  η ^ 2 * ∑ j, exp3HedgeProb η S j * ℓ j ^ 2) := by
              rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
              exact sum_congr rfl fun j _ ↦ by ring
            simp only [A, B, pow_one]
            rw [e, sum_exp3HedgeProb]
        _ ≤ W * Real.exp (-η * A + η ^ 2 * B) := by
            rw [add_comm 1]
            exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hW.le
    calc ∑ j, Real.exp (-η * cumEstimate a π.1 γ η (n + 1) h j)
        ≤ W * Real.exp (-η * A + η ^ 2 * B) := hstep
      _ ≤ k * Real.exp (-η * roundSum (wSum a π.1 γ η
            (fun t h ↦ exp3HedgeProb η (cumEstimate a π.1 γ η t h)) 1) n (Fin.init h) +
          η ^ 2 * roundSum (wSum a π.1 γ η
            (fun t h ↦ exp3HedgeProb η (cumEstimate a π.1 γ η t h)) 2) n (Fin.init h)) *
            Real.exp (-η * A + η ^ 2 * B) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = _ := by
          rw [mul_assoc, ← Real.exp_add]
          simp only [roundSum]
          congr 2
          simp only [A, B, wSum]
          ring

/-! ### The regret -/

-- The regret is `0` when in every round all arms have the same loss.
private theorem lossRegret_eq_zero_of_forall_eq [NeZero k] (π : Policy k) {n : ℕ}
    (Y : Fin n → Fin k → ℝ) (hY : ∀ t i j, Y t i = Y t j) : lossRegret π Y = 0 := by
  have h1 : (fun c : Fin n → Fin k ↦ ∑ t, Y t (c t)) = fun _ ↦ ∑ t, Y t 0 :=
    funext fun c ↦ sum_congr rfl fun t _ ↦ hY t _ _
  have h2 : (fun i : Fin k ↦ ∑ t, Y t i) = fun _ ↦ ∑ t, Y t 0 :=
    funext fun i ↦ sum_congr rfl fun t _ ↦ hY t _ _
  rw [lossRegret, h1, h2, PMF.expect_const, inf'_const, sub_self]

-- The regret is at most `2 n` when every loss lies in `[-1, 1]`.
private theorem lossRegret_le_two_mul [NeZero k] (π : Policy k) {n : ℕ}
    (Y : Fin n → Fin k → ℝ) (hY : ∀ t i, |Y t i| ≤ 1) : lossRegret π Y ≤ 2 * n := by
  have h1 : (actionLaw π Y).expect (fun c ↦ ∑ t, Y t (c t)) ≤ n := by
    have := PMF.expect_le_expect (p := actionLaw π Y)
      (f := fun c : Fin n → Fin k ↦ ∑ t, Y t (c t)) (g := fun _ ↦ (n : ℝ))
      (fun c ↦ by
        calc ∑ t, Y t (c t) ≤ ∑ _t : Fin n, (1 : ℝ) :=
              sum_le_sum fun t _ ↦ (abs_le.1 (hY t (c t))).2
          _ = n := by simp)
    rwa [PMF.expect_const] at this
  have h2 : -(n : ℝ) ≤ univ.inf' univ_nonempty (fun i ↦ ∑ t, Y t i) := by
    rw [le_inf'_iff]
    intro i _
    calc -(n : ℝ) = ∑ _t : Fin n, (-1 : ℝ) := by simp
      _ ≤ ∑ t, Y t i := sum_le_sum fun t _ ↦ (abs_le.1 (hY t i)).1
  rw [lossRegret]
  linarith

/-- **For $k \ge 1$ arms with features in $\mathbb R^d$, a probability design with invertible
information matrix, $0 \le \gamma \le 1$ and $\eta > 0$ with $\eta$ times every sensitivity of the
design at most $\gamma$, the expected regret of Exp2 with exploration by the design against losses
in $[-1, 1]$ that are linear in the features and chosen in advance is at most $(1 - \gamma) \log k /
\eta + \eta d n + 2 \gamma n$.**

Let $k \ge 1$, let $a_1, \dots, a_k \in \mathbb R^d$ be the features of the arms and $\pi$ a
probability vector on the arms whose information matrix $V(\pi) = \sum_l \pi_l a_l a_l^\top$ is
invertible, with sensitivities $s_j = a_j^\top V(\pi)^{-1} a_j$. Let $0 \le \gamma \le 1$ and
$\eta > 0$ with $\eta s_j \le \gamma$ for every $j$. Let $n$ be a horizon and $y_1, \dots, y_n \in
\mathbb R^d$ vectors fixed before play, with $|\langle a_i, y_t \rangle| \le 1$ for all $i$ and $t$;
the loss of arm $i$ in round $t$ is $\langle a_i, y_t \rangle$, and only the loss of the arm played
is observed. Let $A_t$ be the arm that Exp2 with exploration by $\pi$, parameter $\gamma$ and
learning rate $\eta$ plays in round $t$. Then

$$\mathbb E \sum_{t=1}^n \langle a_{A_t}, y_t \rangle - \min_i \sum_{t=1}^n \langle a_i, y_t \rangle
  \le (1 - \gamma) \frac{\log k}{\eta} + \eta d n + 2 \gamma n.$$

Source: for the exploration distribution of John's theorem, whose sensitivities are at most $d$, and
for $\eta d \le \gamma$, the bound $2 \gamma n + \log k / \eta + \eta n d$ is in Theorem 5.2 of S.
Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit
Problems*, Foundations and Trends in Machine Learning 5(1) (2012), Section 5.1, p. 67, with its
proof, and in S. Bubeck, N. Cesa-Bianchi and S. M. Kakade, *Towards Minimax Policies for Online
Linear Optimization with Bandit Feedback*, COLT 2012, Section 3, Theorem 4; for a design of largest
determinant, whose sensitivities are at most $d$, it is a step of the proof of the bound $2 \sqrt{3
d n \log k}$ of T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University
Press, 2020. Derived here: the form for every probability design with invertible information matrix,
in terms of its sensitivities and with the factor $1 - \gamma$, with its proof. -/
theorem lossRegret_designExp2_le [NeZero k] (a : Fin k → Fin d → ℝ)
    (π : {w : Fin k → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1})
    (hV : IsUnit (informationMatrix a π.1)) (γ : Set.Icc (0 : ℝ) 1) {η : ℝ} (hη : 0 < η)
    (hηγ : ∀ j, η * sensitivity a π.1 j ≤ γ) {n : ℕ} (y : Fin n → Fin d → ℝ)
    (hy : ∀ t i, |a i ⬝ᵥ y t| ≤ 1) :
    lossRegret (designExp2 a π γ η) (fun t i ↦ a i ⬝ᵥ y t) ≤
      (1 - γ) * Real.log k / η + η * d * n + 2 * γ * n := by
  have hγ0' := γ.2.1
  have hγ1 := γ.2.2
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne k))
  have hL : 0 ≤ Real.log k := Real.log_nonneg hk
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    rw [lossRegret_eq_zero_of_forall_eq _ _ fun t i j ↦ by simp [dotProduct]]
    have := div_nonneg (mul_nonneg (sub_nonneg.2 hγ1) hL) hη.le
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hγ0') (Nat.cast_nonneg n)
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    linarith
  have hγ0 : 0 < (γ : ℝ) := by
    by_contra hneg
    have hs : ∀ j, π.1 j * sensitivity a π.1 j ≤ 0 := fun j ↦
      mul_nonpos_of_nonneg_of_nonpos (π.2.1 j)
        (nonpos_of_mul_nonpos_right (by linarith [hηγ j]) hη)
    have := sum_lev a π.1 hV
    have : (d : ℝ) ≤ 0 := by rw [← this]; exact sum_nonpos fun j _ ↦ hs j
    have : (0 : ℝ) < d := Nat.cast_pos.2 hd
    linarith
  set Y : Fin n → Fin k → ℝ := fun t i ↦ a i ⬝ᵥ y t with hYdef
  set pol := designExp2 a π γ η
  set q : (t : ℕ) → (Fin t → Fin k × ℝ) → Fin k → ℝ :=
    fun t h ↦ exp3HedgeProb η (cumEstimate a π.1 γ η t h)
  set P : (t : ℕ) → (Fin t → Fin k × ℝ) → Fin k → ℝ :=
    fun t h ↦ playProb π.1 γ η (cumEstimate a π.1 γ η t h)
  have hrow : ∀ t, LinearRow a (Y t) := fun t ↦ ⟨y t, fun _ ↦ rfl, fun b ↦ hy t b⟩
  obtain ⟨i0, -, hi0⟩ := exists_mem_eq_inf' univ_nonempty (fun i ↦ ∑ t, Y t i)
  -- The observed losses are the means of the estimated losses under the play probabilities.
  have hA : (actionLaw pol Y).expect (fun c ↦ ∑ t, Y t (c t)) =
      (actionLaw pol Y).expect (fun c ↦ roundSum (wSum a π.1 γ η P 1) n (history Y c)) := by
    have h := expect_roundSum_eq pol (LinearRow a) (fun _ _ p ↦ p.2) (wSum a π.1 γ η P 1)
      (fun _ ↦ 0) (fun t h row hr ↦ by
        rw [sum_wSum a π hV γ hγ0 η P t h row hr, add_zero]
        simp only [pol, designExp2_apply_toReal, P]) n Y hrow
    simp only [roundSum_snd, sum_const_zero, add_zero] at h
    exact h
  have hsplit : ∀ h : Fin n → Fin k × ℝ, roundSum (wSum a π.1 γ η P 1) n h =
      (1 - γ) * roundSum (wSum a π.1 γ η q 1) n h +
        γ * roundSum (wSum a π.1 γ η (fun _ _ ↦ π.1) 1) n h := by
    intro h
    rw [← roundSum_linear]
    congr 1
    funext t h p
    simp only [wSum, P, q, playProb, pow_one, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  have hpi : (actionLaw pol Y).expect
      (fun c ↦ roundSum (wSum a π.1 γ η (fun _ _ ↦ π.1) 1) n (history Y c)) =
      ∑ t, ∑ j, π.1 j * Y t j :=
    expect_roundSum_eq_sum pol (LinearRow a) _ (fun row ↦ ∑ j, π.1 j * row j)
      (fun t h row hr ↦ sum_wSum a π hV γ hγ0 η _ t h row hr) n Y hrow
  have hest : (actionLaw pol Y).expect (fun c ↦ cumEstimate a π.1 γ η n (history Y c) i0) =
      ∑ t, Y t i0 := by
    have h := expect_roundSum_eq_sum pol (LinearRow a)
      (fun t h p ↦ lossEstimate a (playProb π.1 γ η (cumEstimate a π.1 γ η t h)) p.1 p.2 i0)
      (fun row ↦ row i0) (fun t h row hr ↦ by
        obtain ⟨v, hv, -⟩ := hr
        have hb := (estimate_spec a π.2.1 hV hγ0 γ.2.2 η (cumEstimate a π.1 γ η t h) v).2.1 i0
        simp only [pol, designExp2_apply_toReal, hv]
        exact hb) n Y hrow
    simp only [roundSum_estimate] at h
    exact h
  have hsq : (actionLaw pol Y).expect (fun c ↦ roundSum (wSum a π.1 γ η P 2) n (history Y c)) ≤
      n * d := by
    have h := expect_roundSum_le pol (LinearRow a) (wSum a π.1 γ η P 2) (fun _ _ _ ↦ 0)
      (fun _ ↦ (d : ℝ)) (fun t h row hr ↦ by
        simp only [mul_zero, sum_const_zero, zero_add]
        exact sum_wSum_sq_le a π hV γ hγ0 η t h row hr) n Y hrow
    simp only [roundSum_zero, PMF.expect_const, zero_add, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h
    exact h
  have hcmp : ∀ h : Fin n → Fin k × ℝ,
      (1 - γ) * roundSum (wSum a π.1 γ η q 2) n h ≤ roundSum (wSum a π.1 γ η P 2) n h := by
    intro h
    rw [← roundSum_const_mul]
    refine roundSum_mono (fun t h p ↦ ?_) n h
    simp only [wSum, mul_sum]
    exact sum_le_sum fun j _ ↦ by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_playProb' π.2.1 hγ0' η _ j) (sq_nonneg _)
  have hpath : ∀ c : Fin n → Fin k, roundSum (wSum a π.1 γ η q 1) n (history Y c) ≤
      cumEstimate a π.1 γ η n (history Y c) i0 + Real.log k / η +
        η * roundSum (wSum a π.1 γ η q 2) n (history Y c) := by
    intro c
    have hb := sum_exp_le a π hV γ hγ0 hη.le hηγ n (history Y c) fun s ↦ hy s (c s)
    have h1 : Real.exp (-η * cumEstimate a π.1 γ η n (history Y c) i0) ≤ _ :=
      (single_le_sum (f := fun j ↦ Real.exp (-η * cumEstimate a π.1 γ η n (history Y c) j))
        (fun j _ ↦ (Real.exp_pos _).le) (mem_univ i0)).trans hb
    have hk0 : (0 : ℝ) < k := by linarith
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp, Real.log_mul hk0.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    have h3 : η * roundSum (wSum a π.1 γ η q 1) n (history Y c) ≤
        η * (cumEstimate a π.1 γ η n (history Y c) i0 + Real.log k / η +
          η * roundSum (wSum a π.1 γ η q 2) n (history Y c)) := by
      rw [mul_add, mul_add, mul_div_cancel₀ _ hη.ne']
      nlinarith
    exact le_of_mul_le_mul_left h3 hη
  -- Assembly.
  have hE1 : (actionLaw pol Y).expect (fun c ↦ roundSum (wSum a π.1 γ η q 1) n (history Y c)) ≤
      ∑ t, Y t i0 + Real.log k / η +
        η * (actionLaw pol Y).expect (fun c ↦ roundSum (wSum a π.1 γ η q 2) n (history Y c)) := by
    have := PMF.expect_le_expect (p := actionLaw pol Y) hpath
    rw [expect_add', expect_add', PMF.expect_const, PMF.expect_const_mul, hest] at this
    exact this
  have hE2 : (1 - γ) * (actionLaw pol Y).expect
      (fun c ↦ roundSum (wSum a π.1 γ η q 2) n (history Y c)) ≤ n * d := by
    rw [← PMF.expect_const_mul]
    exact (PMF.expect_le_expect fun c ↦ hcmp (history Y c)).trans hsq
  have hmix : (actionLaw pol Y).expect (fun c ↦ ∑ t, Y t (c t)) =
      (1 - γ) * (actionLaw pol Y).expect (fun c ↦ roundSum (wSum a π.1 γ η q 1) n (history Y c)) +
        γ * ∑ t, ∑ j, π.1 j * Y t j := by
    rw [hA]
    simp only [hsplit]
    rw [expect_add', PMF.expect_const_mul, PMF.expect_const_mul, hpi]
  have hgap : ∑ t, ∑ j, π.1 j * Y t j - ∑ t, Y t i0 ≤ 2 * n := by
    rw [← sum_sub_distrib]
    calc ∑ t, (∑ j, π.1 j * Y t j - Y t i0) ≤ ∑ _t : Fin n, (2 : ℝ) :=
          sum_le_sum fun t _ ↦ by
            have h1 : ∑ j, π.1 j * Y t j ≤ 1 := by
              calc ∑ j, π.1 j * Y t j ≤ ∑ j, π.1 j * 1 :=
                    sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
                      (abs_le.1 (hy t j)).2 (π.2.1 j)
                _ = 1 := by simp [π.2.2]
            have h2 := (abs_le.1 (hy t i0)).1
            linarith
      _ = 2 * n := by simp [mul_comm]
  have hreg : lossRegret pol Y =
      (actionLaw pol Y).expect (fun c ↦ ∑ t, Y t (c t)) - ∑ t, Y t i0 := by
    rw [lossRegret, hi0]
  rw [hreg, hmix]
  have h1g : 0 ≤ 1 - (γ : ℝ) := sub_nonneg.2 hγ1
  have := mul_le_mul_of_nonneg_left hE1 h1g
  have := mul_le_mul_of_nonneg_left hE2 hη.le
  have := mul_le_mul_of_nonneg_left hgap hγ0'
  have e : (1 - (γ : ℝ)) * Real.log k / η = (1 - γ) * (Real.log k / η) := by ring
  rw [e]
  nlinarith

/-- **For $k \ge 1$ arms with features in $\mathbb R^d$, a probability design with invertible
information matrix and every sensitivity at most $g$, and losses in $[-1, 1]$ that are linear in the
features and chosen in advance for $n$ rounds, Exp2 with exploration by the design, learning rate
$\eta = \sqrt{\log k / ((d + 2g) n)}$ and parameter $\gamma = \min(1, \eta g)$ has expected regret
at most $2 \sqrt{(d + 2g) n \log k}$.**

Let $k \ge 1$, let $a_1, \dots, a_k \in \mathbb R^d$ be the features of the arms and $\pi$ a
probability vector on the arms whose information matrix $V(\pi) = \sum_l \pi_l a_l a_l^\top$ is
invertible, and let $g$ be a real with $a_j^\top V(\pi)^{-1} a_j \le g$ for every $j$. Let $n$ be a
horizon and $y_1, \dots, y_n \in \mathbb R^d$ vectors fixed before play, with $|\langle a_i, y_t
\rangle| \le 1$ for all $i$ and $t$; the loss of arm $i$ in round $t$ is $\langle a_i, y_t \rangle$,
and only the loss of the arm played is observed. Let $\eta = \sqrt{\log k / ((d + 2g) n)}$, the
quotient being read as $0$ when its denominator is $0$, and $\gamma = \min(1, \eta g)$. Then the
arms $A_t$ played by Exp2 with exploration by $\pi$, parameter $\gamma$ and learning rate $\eta$
satisfy

$$\mathbb E \sum_{t=1}^n \langle a_{A_t}, y_t \rangle - \min_i \sum_{t=1}^n \langle a_i, y_t \rangle
  \le 2 \sqrt{(d + 2g) n \log k}.$$

Source: for $g = d$, with $\gamma = \eta d$, the bound $2 \sqrt{3 d n \log k}$ is that of S. Bubeck
and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*,
Foundations and Trends in Machine Learning 5(1) (2012), Section 5.1, for Exp2 with the exploration
distribution of John's theorem, and that of T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*,
Cambridge University Press, 2020, for exponential weights with exploration by a design of largest
determinant. Derived here: the form for every bound $g$ on the sensitivities, and the case of small
$n$, where $\eta g > 1$, through the choice $\gamma = \min(1, \eta g)$, with their proofs. -/
theorem lossRegret_designExp2_tuned [NeZero k] (a : Fin k → Fin d → ℝ)
    (π : {w : Fin k → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1})
    (hV : IsUnit (informationMatrix a π.1)) {g : ℝ} (hg : ∀ j, sensitivity a π.1 j ≤ g)
    {n : ℕ} (y : Fin n → Fin d → ℝ) (hy : ∀ t i, |a i ⬝ᵥ y t| ≤ 1) :
    lossRegret (designExp2 a π (Set.projIcc 0 1 zero_le_one
        (√(Real.log k / ((d + 2 * g) * n)) * g)) (√(Real.log k / ((d + 2 * g) * n))))
      (fun t i ↦ a i ⬝ᵥ y t) ≤ 2 * √((d + 2 * g) * n * Real.log k) := by
  set L := Real.log k with hLdef
  set M := ((d : ℝ) + 2 * g) * n with hMdef
  set η := √(L / M) with hηdef
  have hg0 : 0 ≤ g := (sensitivity_nonneg π.2.1 hV 0).trans (hg 0)
  have hrhs : 0 ≤ 2 * √(M * L) := by positivity
  by_cases hdeg : k = 1 ∨ n = 0 ∨ d = 0
  · rw [lossRegret_eq_zero_of_forall_eq]
    · exact hrhs
    intro t i j
    rcases hdeg with hk | hn | hd
    · subst hk
      rw [Subsingleton.elim i j]
    · subst hn
      exact t.elim0
    · subst hd
      simp [dotProduct]
  push Not at hdeg
  obtain ⟨hk1, hn0, hd0⟩ := hdeg
  have hk2 : (2 : ℝ) ≤ k := by
    have : 2 ≤ k := by have := NeZero.ne k; omega
    exact_mod_cast this
  have hL : 0 < L := Real.log_pos (by linarith)
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn0)
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hd0)
  have hdg : 0 < (d : ℝ) + 2 * g := by linarith
  have hM : 0 < M := mul_pos hdg (by linarith)
  have hη : 0 < η := Real.sqrt_pos.2 (div_pos hL hM)
  set s := √(M * L) with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.2 (mul_pos hM hL)
  have hs : s ^ 2 = M * L := Real.sq_sqrt (mul_pos hM hL).le
  have hηs : η = s / M := by
    rw [hηdef, show L / M = (s / M) ^ 2 by rw [div_pow, hs]; field_simp]
    exact Real.sqrt_sq (div_nonneg hs0.le hM.le)
  by_cases hηg : η * g ≤ 1
  · have hγ : ((Set.projIcc 0 1 zero_le_one (η * g) : Set.Icc (0 : ℝ) 1) : ℝ) = η * g := by
      rw [Set.projIcc_of_mem _ ⟨mul_nonneg hη.le hg0, hηg⟩]
    have h2 := lossRegret_designExp2_le a π hV (Set.projIcc 0 1 zero_le_one (η * g)) hη
      (fun j ↦ by rw [hγ]; exact mul_le_mul_of_nonneg_left (hg j) hη.le) y hy
    rw [hγ] at h2
    refine h2.trans ?_
    have e1 : L / η = s := by
      rw [hηs, div_div_eq_mul_div, div_eq_iff hs0.ne']
      nlinarith [hs]
    have e2 : η * d * n + 2 * (η * g) * n = s := by
      rw [hηs]
      field_simp
      rw [hMdef]
      ring
    have e3 : (1 - η * g) * L / η = L / η - g * L := by
      field_simp
    nlinarith [mul_nonneg hg0 hL.le]
  · push Not at hηg
    refine (lossRegret_le_two_mul _ _ fun t i ↦ hy t i).trans ?_
    have hη2 : η ^ 2 = L / M := Real.sq_sqrt (div_nonneg hL.le hM.le)
    have h0 : 1 < η ^ 2 * g ^ 2 := by nlinarith
    have h1 : M < L * g ^ 2 := by
      rw [hη2, div_mul_eq_mul_div, lt_div_iff₀ hM, one_mul] at h0
      exact h0
    have h2 : (n : ℝ) < ((d : ℝ) + 2 * g) * L := by
      have h3 : L * g ^ 2 ≤ L * ((d : ℝ) + 2 * g) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg0 (by linarith) 2) hL.le
      have h4 : ((d : ℝ) + 2 * g) * n < ((d : ℝ) + 2 * g) * (((d : ℝ) + 2 * g) * L) := by
        rw [hMdef] at h1
        nlinarith
      exact lt_of_mul_lt_mul_left h4 hdg.le
    have h5 : (n : ℝ) ^ 2 ≤ M * L := by
      rw [hMdef]
      nlinarith
    have h6 : (n : ℝ) ≤ s := Real.le_sqrt_of_sq_le h5
    linarith

/-- **For $k \ge 1$ arms whose features span $\mathbb R^d$, some probability design has an
invertible information matrix and every sensitivity at most $d$, and with it, for every horizon $n$
and losses in $[-1, 1]$ that are linear in the features and chosen in advance, Exp2 with learning
rate $\eta = \sqrt{\log k / (3 d n)}$ and parameter $\gamma = \min(1, \eta d)$ has expected regret
at most $2 \sqrt{3 d n \log k}$.**

Let $k \ge 1$ and let $a_1, \dots, a_k \in \mathbb R^d$ be features that span $\mathbb R^d$. There
is a probability vector $\pi$ on the arms whose information matrix $V(\pi) = \sum_l \pi_l a_l
a_l^\top$ is invertible and with $a_j^\top V(\pi)^{-1} a_j \le d$ for every $j$, such that for every
horizon $n$ and all vectors $y_1, \dots, y_n \in \mathbb R^d$ fixed before play with $|\langle a_i,
y_t \rangle| \le 1$ for all $i$ and $t$, the arms $A_t$ played by Exp2 with exploration by $\pi$,
learning rate $\eta = \sqrt{\log k / (3 d n)}$ (the quotient read as $0$ when $d n = 0$) and
parameter $\gamma = \min(1, \eta d)$ satisfy

$$\mathbb E \sum_{t=1}^n \langle a_{A_t}, y_t \rangle - \min_i \sum_{t=1}^n \langle a_i, y_t \rangle
  \le 2 \sqrt{3 d n \log k}.$$

Source: the design: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University
Press, 2020, Chapter 21, §21.1, Theorem 21.1, attributed in §21.3 to Kiefer and Wolfowitz (1960);
the bound with such a design is in the same book. Derived here: the case of small $n$, with its
proof. -/
theorem exists_design_lossRegret_le [NeZero k] (a : Fin k → Fin d → ℝ)
    (ha : Submodule.span ℝ (Set.range a) = ⊤) :
    ∃ π : {w : Fin k → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1},
      IsUnit (informationMatrix a π.1) ∧ (∀ j, sensitivity a π.1 j ≤ d) ∧
      ∀ (n : ℕ) (y : Fin n → Fin d → ℝ), (∀ t i, |a i ⬝ᵥ y t| ≤ 1) →
        lossRegret (designExp2 a π (Set.projIcc 0 1 zero_le_one
            (√(Real.log k / (3 * d * n)) * d)) (√(Real.log k / (3 * d * n))))
          (fun t i ↦ a i ⬝ᵥ y t) ≤ 2 * √(3 * d * n * Real.log k) := by
  have : Nonempty (Fin k) := ⟨0⟩
  obtain ⟨⟨u, hu, hU, -, hsup⟩, -⟩ := kieferWolfowitz a ha
  have hle : ∀ j, sensitivity a u j ≤ d := fun j ↦
    hsup ▸ le_ciSup (Set.finite_range _).bddAbove j
  refine ⟨⟨u, hu⟩, hU, hle, fun n y hy ↦ ?_⟩
  have h := lossRegret_designExp2_tuned a ⟨u, hu⟩ hU (g := d) hle y hy
  have e : ((d : ℝ) + 2 * d) = 3 * d := by ring
  rw [e] at h
  exact h

end Cslib.MachineLearning.Bandit.Adversarial.LinearLosses
