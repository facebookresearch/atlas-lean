/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import MathlibExt.LinearAlgebra.Matrix.Factorizations.Polar
import MathlibExt.LinearAlgebra.Matrix.CanonicalPolarFactor
import MathlibExt.LinearAlgebra.Matrix.SpectralSteepestDescent

/-!
# Muon optimizer

Muon updates a real `m × n` weight matrix by a step along minus the canonical polar factor
`Matrix.polarFactor` of a momentum average of the gradients. This file defines the momentum
`Cslib.MachineLearning.Muon.momentum` and the iterates `Cslib.MachineLearning.Muon.weight` of the
update with the exact polar factor, and proves:

* `Cslib.MachineLearning.Muon.pethick_momentum_convention`: the momentum written as in Pethick et
  al. differs from Muon's by the factor `1 - β` and gives the same update;
* `Cslib.MachineLearning.Muon.spectral_lmo_direction`: minus `ρ` times the polar factor of the
  momentum minimizes the trace pairing with the momentum over the spectral-norm ball of radius `ρ`,
  uniquely when the momentum has full rank, and the Muon update has the form of the method uSCG of
  Pethick et al. for that ball.

The spectral norm is Mathlib's `ℓ²` operator norm (`Matrix.Norms.L2Operator`), and the pairing of
two matrices is `trace (Aᵀ * B)`. The linear minimization over the spectral-norm ball for an
arbitrary matrix is `Matrix.spectral_ball_linear_minimization`, and steepest descent under the
spectral norm, whose step Muon takes without its factor `‖G‖_*`, is
`Matrix.steepest_descent_spectral_norm`. That the exact odd polynomial iteration with Jordan's
coefficients does not converge to the polar factor of a nonzero matrix is
`Matrix.polarPrintedJordanQuintic_iterate_not_tendsto_polarFactor`.

## References

* [N. Amsel, D. Persson, C. Musco and R. M. Gower, *The Polar Express: Optimal Matrix Sign Methods
  and Their Application to the Muon Algorithm*][amsel2025polarexpressv5]
* [T. Pethick, W. Xie, K. Antonakopoulos, Z. Zhu, A. Silveti-Falls and V. Cevher, *Training Deep
  Learning Models with Norm-Constrained LMOs*][pethick2025training]
-/

@[expose] public section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace Cslib.MachineLearning.Muon

variable {m n : ℕ}

/-- **Muon momentum.** For a real number $\beta$ (the momentum coefficient) and a sequence $G_t$ of
real $m \times n$ matrices (the gradients; $G_0$ is not used), the momentum is $M_0 = 0$ and
$M_t = \beta M_{t-1} + (1 - \beta) G_t$ for $t \ge 1$.

Source: [N. Amsel, D. Persson, C. Musco and R. M. Gower, *The Polar Express: Optimal Matrix Sign
Methods and Their Application to the Muon Algorithm* (§1.1)][amsel2025polarexpressv5]. -/
def momentum (β : ℝ) (G : ℕ → Matrix (Fin m) (Fin n) ℝ) : ℕ → Matrix (Fin m) (Fin n) ℝ
  | 0 => 0
  | t + 1 => β • momentum β G t + (1 - β) • G (t + 1)

/-- **Muon iterates.** For real numbers $\lambda$ (the learning rate, written `η`) and $\beta$, a
sequence $G_t$ of real $m \times n$ matrices and a real $m \times n$ matrix $W_0$, the iterates are
$W_0$ and $W_{t+1} = W_t - \lambda P(M_t)$ for every $t \ge 0$, where $M_t$ is the momentum
`momentum β G t` and $P$ is the canonical polar factor `Matrix.polarFactor`:
$P(M) = U_r V_r^{\mathsf T}$ for a compact singular value decomposition
$M = U_r \Sigma_r V_r^{\mathsf T}$, and $P(0) = 0$.

Source: [N. Amsel, D. Persson, C. Musco and R. M. Gower, *The Polar Express: Optimal Matrix Sign
Methods and Their Application to the Muon Algorithm* (§1.1)][amsel2025polarexpressv5]. -/
noncomputable def weight (η β : ℝ) (G : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (W₀ : Matrix (Fin m) (Fin n) ℝ) : ℕ → Matrix (Fin m) (Fin n) ℝ
  | 0 => W₀
  | t + 1 => weight η β G W₀ t - η • (momentum β G t).polarFactor

/-- The canonical polar factor is unchanged by a positive factor, a clause of
`Matrix.canonical_polar_factor_properties`. -/
private theorem polarFactor_smul_of_pos (G : Matrix (Fin m) (Fin n) ℝ) {c : ℝ} (hc : 0 < c) :
    (c • G).polarFactor = G.polarFactor := by
  obtain ⟨r, U, V, s, hr, hU, hV, hs, hG⟩ := exists_compact_svd G
  exact (canonical_polar_factor_properties G U V s hr hU hV hs hG).2.2.2.2.2.2.2.1 c hc

/-! ### Main results -/

/-- **Momentum convention of Pethick et al.** Let $\lambda$ (written `η`) and $\beta < 1$ be real
numbers, $G_t$ a sequence of real $m \times n$ matrices and $W_0$ a real $m \times n$ matrix, and
let $M_t$ and $W_t$ be the Muon momentum and iterates (`momentum β G t`, `weight η β G W₀ t`). Let
$D$ be the momentum written as Pethick et al. write it, fed with the same matrices $G_k$ and
started, like $M$, at zero: $D_0 = 0$ and $D_k = G_k + \beta D_{k-1}$ for $k \ge 1$. Then
$1 - \beta > 0$, $M_k = (1 - \beta) D_k$ for every $k$, the canonical polar factors
(`Matrix.polarFactor`) agree, $P(M_k) = P(D_k)$ for every $k$, and so the update is the same:
$W_{k+1} = W_k - \lambda P(D_k)$ for every $k$.

Source: [T. Pethick, W. Xie, K. Antonakopoulos, Z. Zhu, A. Silveti-Falls and V. Cevher, *Training
Deep Learning Models with Norm-Constrained LMOs* (§4, the "Muon" paragraph)][pethick2025training]. -/
theorem pethick_momentum_convention (η β : ℝ) (hβ : β < 1) (G : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (W₀ : Matrix (Fin m) (Fin n) ℝ) (D : ℕ → Matrix (Fin m) (Fin n) ℝ) (hD₀ : D 0 = 0)
    (hD : ∀ k, D (k + 1) = G (k + 1) + β • D k) :
    0 < 1 - β ∧ (∀ k, momentum β G k = (1 - β) • D k) ∧
      (∀ k, (momentum β G k).polarFactor = (D k).polarFactor) ∧
      ∀ k, weight η β G W₀ (k + 1) = weight η β G W₀ k - η • (D k).polarFactor := by
  have h1 : 0 < 1 - β := sub_pos.mpr hβ
  have hM : ∀ k, momentum β G k = (1 - β) • D k := by
    intro k
    induction k with
    | zero => simp [momentum, hD₀]
    | succ k ih =>
      rw [momentum, ih, hD, smul_add, smul_comm β (1 - β)]
      abel
  have hP : ∀ k, (momentum β G k).polarFactor = (D k).polarFactor := fun k => by
    rw [hM k, polarFactor_smul_of_pos _ h1]
  exact ⟨h1, hM, hP, fun k => by rw [weight, hP]⟩

/-- **Direction of the Muon step.** Let $\lambda > 0$ (written `η`), $\beta \in [0, 1)$ and
$\rho > 0$ be real numbers, $G_t$ a sequence of real $m \times n$ matrices and $W_0$ a real
$m \times n$ matrix, and let $M_t$ and $W_t$ be the Muon momentum and iterates (`momentum β G t`,
`weight η β G W₀ t`). Write $\|T\|_2$ for the spectral norm (the `ℓ²` operator norm),
$\langle A, B \rangle = \operatorname{tr}(A^{\mathsf T} B)$, and $P$ for the canonical polar factor
`Matrix.polarFactor`. Then for every $t$:

* $-\rho P(M_t)$ lies in the ball $\|T\|_2 \le \rho$ and minimizes $\langle M_t, T \rangle$ over
  it;
* if $M_t$ has rank $\min(m, n)$, every minimizer of $\langle M_t, T \rangle$ over that ball is
  $-\rho P(M_t)$;
* $W_{t+1} = W_t + \gamma \, (-\rho P(M_t))$ with $\gamma = \lambda / \rho > 0$.

Moreover $\gamma < 1$ if $\rho > \lambda$, $\alpha = 1 - \beta$ lies in $(0, 1]$, and $M_0 = 0$ and
$M_{t+1} = (1 - \alpha) M_t + \alpha G_{t+1}$ for every $t$. These are the recursions of the method
uSCG of Pethick et al., $x_{t+1} = x_t + \gamma \operatorname{lmo}(d_t)$ with the averaged gradient
$d_t = M_t$, for the spectral-norm ball of radius $\rho$ and the output
$\operatorname{lmo}(d_t) = -\rho P(d_t)$ of its linear minimization oracle; for $\rho > \lambda$ the
step size $\gamma$ lies in $(0, 1)$, as uSCG requires.

Source: [T. Pethick, W. Xie, K. Antonakopoulos, Z. Zhu, A. Silveti-Falls and V. Cevher, *Training
Deep Learning Models with Norm-Constrained LMOs* (eq. (2); §3, the (uSCG) update, and Algorithm 1;
§4, the "Muon" paragraph; Table 1 and its footnote)][pethick2025training]. The uniqueness at full rank
and the bounds on $\gamma = \lambda / \rho$ are derived here. -/
theorem spectral_lmo_direction (η β ρ : ℝ) (hη : 0 < η) (hβ : β ∈ Set.Ico 0 1) (hρ : 0 < ρ)
    (G : ℕ → Matrix (Fin m) (Fin n) ℝ) (W₀ : Matrix (Fin m) (Fin n) ℝ) :
    let M := momentum β G
    let W := weight η β G W₀
    let α := 1 - β
    let γ := η / ρ
    (∀ t, ‖-ρ • (M t).polarFactor‖ ≤ ρ ∧ ∀ T : Matrix (Fin m) (Fin n) ℝ, ‖T‖ ≤ ρ →
      ((M t)ᵀ * (-ρ • (M t).polarFactor)).trace ≤ ((M t)ᵀ * T).trace) ∧
    (∀ t, (M t).rank = min m n → ∀ T : Matrix (Fin m) (Fin n) ℝ, ‖T‖ ≤ ρ →
      (∀ T' : Matrix (Fin m) (Fin n) ℝ, ‖T'‖ ≤ ρ → ((M t)ᵀ * T).trace ≤ ((M t)ᵀ * T').trace) →
      T = -ρ • (M t).polarFactor) ∧
    (∀ t, W (t + 1) = W t + γ • (-ρ • (M t).polarFactor)) ∧ 0 < γ ∧ (η < ρ → γ < 1) ∧
    (α ∈ Set.Ioc 0 1 ∧ M 0 = 0 ∧ ∀ t, M (t + 1) = (1 - α) • M t + α • G (t + 1)) := by
  intro M W α γ
  have hlmo (t : ℕ) := spectral_ball_linear_minimization (M t) ρ hρ.le
  refine ⟨fun t => ⟨(hlmo t).1, (hlmo t).2.1⟩, fun t => (hlmo t).2.2, fun t => ?_,
    div_pos hη hρ, fun h => (div_lt_one hρ).mpr h, ⟨sub_pos.mpr hβ.2, by linarith [hβ.1]⟩, rfl,
    fun t => ?_⟩
  · change weight η β G W₀ t - η • (momentum β G t).polarFactor = _
    rw [smul_smul, show η / ρ * -ρ = -η by field_simp, neg_smul, sub_eq_add_neg]
  · change β • momentum β G t + (1 - β) • G (t + 1) =
      (1 - (1 - β)) • momentum β G t + (1 - β) • G (t + 1)
    rw [sub_sub_cancel]

end Cslib.MachineLearning.Muon
