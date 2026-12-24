/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.TuringPatterns
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Domains.Biology.Dynamics.PlanarStability
import MathlibExt.Analysis.ODE.ComparisonBounds
import MathlibExt.Analysis.ODE.PlanarLinearization
import MathlibExt.Analysis.ODE.ScalarLinearNonnegativity
import MathlibExt.Analysis.ODE.ScalarLinearPositivity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Female harvesting and male stocking: mating models with and without a weak Allee effect

The female-harvesting, male-stocking (FHMS) strategy removes females and adds males of an
invasive species. In the dimensionless form of Takyi, Bhattacharyya, Parshad and Beauregard, the
female and male densities `f` and `m` evolve by

  `f' = r α f m (1 - f - m) - (1 + h) f`,   `m' = (1 - r) α f m (1 - f - m) + (s - 1) m`

(`field`), with female birth fraction `r`, mating rate `α`, female harvesting rate `h` and male
stocking rate `s`. A weak Allee effect in females replaces the mating term `f m` by `f² m`
(`alleeField`). The matrices `jacobian` and `alleeJacobian` are the Jacobian matrices of the two
vector fields. Both vector fields are defined for all real parameters; each theorem states the
parameter range it needs.

## Main results

* `extinction_stability`: for all real parameters, the extinction state `(0, 0)` is an
  equilibrium of both models with Jacobian matrix `diag(-(1 + h), s - 1)`; it is locally
  exponentially stable when `h > -1` and `s < 1`, and not Lyapunov stable when `s > 1`.
* `nonneg_and_bounded`: for `α ≥ 0`, `h > -1` and `s < 1` (and any `r`), in both models,
  solutions with nonnegative (positive) initial densities stay nonnegative (positive), and the
  total density stays at most `max (f(0) + m(0)) 1`.
* `alleeField_saddleNode`: for `0 < r < 1`, `α > 0`, `h > -1` and `s < 1`, the equilibria of the
  weak-Allee model in the closed positive quadrant are the extinction state and, for `h` below the
  critical harvesting rate `criticalHarvest`, two interior equilibria (a saddle and an equilibrium
  with positive Jacobian determinant), which merge into one equilibrium with zero Jacobian
  determinant at the critical rate and disappear above it.
* `turing_weakAllee`: diffusion-driven (Turing) instability of the spatial models. At a positive
  homogeneous steady state of either model (for all real parameters) and for positive
  diffusivities, the four Turing inequalities are equivalent to stability without diffusion
  together with an unstable Fourier mode, and on `[0, L]` with Neumann conditions the state is
  stable without diffusion and has an unstable Neumann mode exactly when, in addition, some
  `(n π / L)²` lies in the unstable band. For `0 < r < 1` and `α > 0` the model without an Allee
  effect never shows a Turing instability; the weak-Allee model does for some parameters with
  `0 < r < 1`, `α > 0`, `h ≥ 0` and `0 ≤ s < 1` (on `[0, π]`, as in the source's simulations),
  and not for all such parameters.

## Implementation notes

Solutions are forward solutions in the sense of `MathlibExt.Analysis.ODE.IsForwardSolution`
(two-sided derivatives at every `t ≥ 0`), on `ℝ × ℝ` with the sup norm. Local exponential
stability and Lyapunov stability are `MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable` and
`MathlibExt.Analysis.ODE.IsLyapunovStable`. Existence of solutions is not proved here.

Turing instability is the linear notion of `MathlibExt.Biology.Dynamics.TuringPatterns`: a
homogeneous steady state with reaction Jacobian `J` is stable without diffusion when
`tr J < 0 < det J`, and the Fourier mode of wavenumber `k` of the linearization
`w_t = D w_xx + J w`, `D = diag(d₁, d₂)`, is unstable when `J - k² D` has an eigenvalue with
positive real part (`IsUnstableMode`); the Neumann modes on `[0, L]` have wavenumbers
`n π / L`. The criterion parts of `turing_weakAllee` hold for every matrix `J`. Stability
without diffusion cannot be dropped from them: `exists_unstableBand_of_trace_eq_zero` gives
parameters of the weak-Allee model, a positive homogeneous steady state and diffusivities for
which every mode with `1 < k² < 2` is unstable while `tr J = 0`.

The witness of a Turing instability, `(r, α, h, s) = (1/2, 1200/7, 1, 4/9)` with steady state
`(1/6, 3/5)` and `(d₁, d₂) = (1/4, 25/4)`, is chosen here so that the steady state is rational;
the source reports its Turing instability numerically for `(r, α, h, s) = (0.5, 90, 0.24, 0.5931)`.

## References

* [E. Takyi, J. Bhattacharyya, R. D. Parshad and M. A. Beauregard, *Mimicking the TYC strategy:
  Weak Allee effects, and a nonhyperbolic extinction boundary*][takyi2020mimicking]: the FHMS
  model (3) and Lemmas 1–2 (§2.3), the weak-Allee model (6), Lemmas 6–9 and the equilibria and
  Jacobian of §3.1, the Jacobian of (3) and Lemma 13 (App. A), the proof of Lemma 9 (App. B.2),
  the spatial models (9)–(10), Theorems 2–4 and Lemma 11 (§4).
* The ATLAS roadmap page *Weak Allee effect is necessary for Turing patterns in female
  harvesting–male stocking*: the instability of the extinction state for `s > 1`, the necessity of
  the four Turing inequalities, the Neumann criterion, and that the weak Allee effect does not
  produce Turing patterns for all parameters.
-/

public section

open Set Filter Topology

namespace Domains.Biology.PopulationDynamics.FemaleHarvestingMaleStocking

open MathlibExt.Analysis.ODE
open MathlibExt.Biology.Dynamics.TuringPatterns

/-! ### The two models -/

/-- **The female-harvesting, male-stocking (FHMS) mating model.** The vector field on states
$z = (f, m) \in \mathbb{R}^2$ (female and male densities) of the system

$$f' = r \alpha f m (1 - f - m) - (1 + h) f, \qquad
m' = (1 - r) \alpha f m (1 - f - m) + (s - 1) m,$$

with female birth fraction $r$, mating rate $\alpha$, female harvesting rate $h$ and male
stocking rate $s$, for all real values of $r, \alpha, h, s$.

Source: [E. Takyi, J. Bhattacharyya, R. D. Parshad and M. A. Beauregard, *Mimicking the TYC
strategy: Weak Allee effects, and a nonhyperbolic extinction boundary* (§2.3, system
(3))][takyi2020mimicking], which takes $0 < r < 1$ and $0 \le s < 1$. -/
def field (r α h s : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (r * α * z.1 * z.2 * (1 - z.1 - z.2) - (1 + h) * z.1,
    (1 - r) * α * z.1 * z.2 * (1 - z.1 - z.2) + (s - 1) * z.2)

/-- **The FHMS mating model with a weak Allee effect.** The vector field on states
$z = (f, m) \in \mathbb{R}^2$ (female and male densities) of the system

$$f' = r \alpha f^2 m (1 - f - m) - (1 + h) f, \qquad
m' = (1 - r) \alpha f^2 m (1 - f - m) + (s - 1) m,$$

with female birth fraction $r$, mating rate $\alpha$, female harvesting rate $h$ and male
stocking rate $s$, for all real values of $r, \alpha, h, s$.

Source: [E. Takyi, J. Bhattacharyya, R. D. Parshad and M. A. Beauregard, *Mimicking the TYC
strategy: Weak Allee effects, and a nonhyperbolic extinction boundary* (§3, system
(6))][takyi2020mimicking], which takes $0 < r < 1$ and $0 \le s < 1$. -/
def alleeField (r α h s : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (r * α * z.1 ^ 2 * z.2 * (1 - z.1 - z.2) - (1 + h) * z.1,
    (1 - r) * α * z.1 ^ 2 * z.2 * (1 - z.1 - z.2) + (s - 1) * z.2)

/-- **Jacobian matrix of the FHMS mating model.** At a state $z = (f, m)$, the matrix

$$\begin{pmatrix} r \alpha m (1 - 2 f - m) - (1 + h) & r \alpha f (1 - f - 2 m) \\
(1 - r) \alpha m (1 - 2 f - m) & (1 - r) \alpha f (1 - f - 2 m) + s - 1 \end{pmatrix}$$

of the partial derivatives of the FHMS vector field
$(r \alpha f m (1 - f - m) - (1 + h) f,\ (1 - r) \alpha f m (1 - f - m) + (s - 1) m)$, with
female birth fraction $r$, mating rate $\alpha$, harvesting rate $h$ and stocking rate $s$.

Source: introduced here, for the Jacobian matrix of system (3) of [E. Takyi, J. Bhattacharyya,
R. D. Parshad and M. A. Beauregard, *Mimicking the TYC strategy: Weak Allee effects, and a
nonhyperbolic extinction boundary* (App. A)][takyi2020mimicking], which is evaluated there at
the interior equilibria. -/
def jacobian (r α h s : ℝ) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![r * α * z.2 * (1 - 2 * z.1 - z.2) - (1 + h), r * α * z.1 * (1 - z.1 - 2 * z.2);
    (1 - r) * α * z.2 * (1 - 2 * z.1 - z.2), (1 - r) * α * z.1 * (1 - z.1 - 2 * z.2) + (s - 1)]

/-- **Jacobian matrix of the FHMS mating model with a weak Allee effect.** At a state
$z = (f, m)$, the matrix

$$\begin{pmatrix} r \alpha f m (2 - 3 f - 2 m) - (1 + h) & r \alpha f^2 (1 - f - 2 m) \\
(1 - r) \alpha f m (2 - 3 f - 2 m) & (1 - r) \alpha f^2 (1 - f - 2 m) + s - 1 \end{pmatrix}$$

of the partial derivatives of the vector field
$(r \alpha f^2 m (1 - f - m) - (1 + h) f,\ (1 - r) \alpha f^2 m (1 - f - m) + (s - 1) m)$, with
female birth fraction $r$, mating rate $\alpha$, harvesting rate $h$ and stocking rate $s$.

Source: introduced here, for the Jacobian matrix of system (6) of [E. Takyi, J. Bhattacharyya,
R. D. Parshad and M. A. Beauregard, *Mimicking the TYC strategy: Weak Allee effects, and a
nonhyperbolic extinction boundary* (§3.1)][takyi2020mimicking], which is evaluated there at the
interior equilibria. -/
def alleeJacobian (r α h s : ℝ) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![r * α * z.1 * z.2 * (2 - 3 * z.1 - 2 * z.2) - (1 + h),
      r * α * z.1 ^ 2 * (1 - z.1 - 2 * z.2);
    (1 - r) * α * z.1 * z.2 * (2 - 3 * z.1 - 2 * z.2),
      (1 - r) * α * z.1 ^ 2 * (1 - z.1 - 2 * z.2) + (s - 1)]

-- Unfolding lemmas for the two vector fields and their Jacobian matrices.
theorem field_apply (r α h s : ℝ) (z : ℝ × ℝ) :
    field r α h s z = (r * α * z.1 * z.2 * (1 - z.1 - z.2) - (1 + h) * z.1,
      (1 - r) * α * z.1 * z.2 * (1 - z.1 - z.2) + (s - 1) * z.2) := by
  rw [field]

theorem alleeField_apply (r α h s : ℝ) (z : ℝ × ℝ) :
    alleeField r α h s z = (r * α * z.1 ^ 2 * z.2 * (1 - z.1 - z.2) - (1 + h) * z.1,
      (1 - r) * α * z.1 ^ 2 * z.2 * (1 - z.1 - z.2) + (s - 1) * z.2) := by
  rw [alleeField]

theorem jacobian_def (r α h s : ℝ) (z : ℝ × ℝ) :
    jacobian r α h s z =
      !![r * α * z.2 * (1 - 2 * z.1 - z.2) - (1 + h), r * α * z.1 * (1 - z.1 - 2 * z.2);
        (1 - r) * α * z.2 * (1 - 2 * z.1 - z.2),
          (1 - r) * α * z.1 * (1 - z.1 - 2 * z.2) + (s - 1)] := by
  rw [jacobian]

theorem alleeJacobian_def (r α h s : ℝ) (z : ℝ × ℝ) :
    alleeJacobian r α h s z =
      !![r * α * z.1 * z.2 * (2 - 3 * z.1 - 2 * z.2) - (1 + h),
          r * α * z.1 ^ 2 * (1 - z.1 - 2 * z.2);
        (1 - r) * α * z.1 * z.2 * (2 - 3 * z.1 - 2 * z.2),
          (1 - r) * α * z.1 ^ 2 * (1 - z.1 - 2 * z.2) + (s - 1)] := by
  rw [alleeJacobian]

/-! ### Derivatives -/

-- The derivative of `z ↦ z.1 ^ k * z.2 * (1 - z.1 - z.2)` for `k = 1`.
private theorem hasFDerivAt_mating (z : ℝ × ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ => z.1 * z.2 * (1 - z.1 - z.2))
      ((z.2 * (1 - 2 * z.1 - z.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (z.1 * (1 - z.1 - 2 * z.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have h1 := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have h2 := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
  refine ((h1.mul h2).mul (((hasFDerivAt_const (1 : ℝ) z).sub h1).sub h2)).congr_fderiv ?_
  ext <;> simp <;> ring

-- The derivative of `z ↦ z.1 ^ k * z.2 * (1 - z.1 - z.2)` for `k = 2`.
private theorem hasFDerivAt_alleeMating (z : ℝ × ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ => z.1 ^ 2 * z.2 * (1 - z.1 - z.2))
      ((z.1 * z.2 * (2 - 3 * z.1 - 2 * z.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (z.1 ^ 2 * (1 - z.1 - 2 * z.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have h1 := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have h2 := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
  refine (((h1.pow 2).mul h2).mul (((hasFDerivAt_const (1 : ℝ) z).sub h1).sub h2)).congr_fderiv ?_
  ext <;> simp <;> ring

-- `jacobian` is the derivative of `field`.
theorem hasFDerivAt_field (r α h s : ℝ) (z : ℝ × ℝ) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (field r α h s) L z ∧ ∀ u v,
      L (u, v) = (jacobian r α h s z 0 0 * u + jacobian r α h s z 0 1 * v,
        jacobian r α h s z 1 0 * u + jacobian r α h s z 1 1 * v) := by
  have hm := hasFDerivAt_mating z
  have h1 := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have h2 := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
  refine ⟨_, (((hm.const_mul (r * α)).sub (h1.const_mul (1 + h))).prodMk
    ((hm.const_mul ((1 - r) * α)).add (h2.const_mul (s - 1)))).congr_of_eventuallyEq
    (Eventually.of_forall fun w => ?_), fun u v => ?_⟩
  · simp only [field, Prod.mk.injEq, Pi.sub_apply, Pi.add_apply]
    constructor <;> ring
  · simp [jacobian]
    constructor <;> ring

-- `alleeJacobian` is the derivative of `alleeField`.
theorem hasFDerivAt_alleeField (r α h s : ℝ) (z : ℝ × ℝ) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (alleeField r α h s) L z ∧ ∀ u v,
      L (u, v) = (alleeJacobian r α h s z 0 0 * u + alleeJacobian r α h s z 0 1 * v,
        alleeJacobian r α h s z 1 0 * u + alleeJacobian r α h s z 1 1 * v) := by
  have hm := hasFDerivAt_alleeMating z
  have h1 := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have h2 := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
  refine ⟨_, (((hm.const_mul (r * α)).sub (h1.const_mul (1 + h))).prodMk
    ((hm.const_mul ((1 - r) * α)).add (h2.const_mul (s - 1)))).congr_of_eventuallyEq
    (Eventually.of_forall fun w => ?_), fun u v => ?_⟩
  · simp only [alleeField, Prod.mk.injEq, Pi.sub_apply, Pi.add_apply]
    constructor <;> ring
  · simp [alleeJacobian]
    constructor <;> ring

/-! ### The extinction state -/

-- An explicit solution on the male axis: `(0, c e^{(s - 1) t})`.
private theorem isForwardSolution_maleAxis_field (r α h s c : ℝ) :
    IsForwardSolution (field r α h s) fun t => ((0 : ℝ), c * Real.exp ((s - 1) * t)) := by
  intro t _
  have he : HasDerivAt (fun t => c * Real.exp ((s - 1) * t))
      (c * (Real.exp ((s - 1) * t) * (s - 1))) t :=
    (((hasDerivAt_id t).const_mul (s - 1)).exp.congr_deriv (by simp)).const_mul c
  refine ((hasDerivAt_const t (0 : ℝ)).prodMk he).congr_deriv ?_
  simp only [field, Prod.mk.injEq]
  constructor <;> ring

private theorem isForwardSolution_maleAxis_alleeField (r α h s c : ℝ) :
    IsForwardSolution (alleeField r α h s) fun t => ((0 : ℝ), c * Real.exp ((s - 1) * t)) := by
  intro t _
  have he : HasDerivAt (fun t => c * Real.exp ((s - 1) * t))
      (c * (Real.exp ((s - 1) * t) * (s - 1))) t :=
    (((hasDerivAt_id t).const_mul (s - 1)).exp.congr_deriv (by simp)).const_mul c
  refine ((hasDerivAt_const t (0 : ℝ)).prodMk he).congr_deriv ?_
  simp only [alleeField, Prod.mk.injEq]
  constructor <;> ring

-- Solutions on the male axis escape from the origin when `s > 1`.
private theorem not_isLyapunovStable_of_maleAxis {F : ℝ × ℝ → ℝ × ℝ} {s : ℝ} (hs : 1 < s)
    (hF : ∀ c, IsForwardSolution F fun t => ((0 : ℝ), c * Real.exp ((s - 1) * t))) :
    ¬ IsLyapunovStable F 0 := by
  refine not_isLyapunovStable_of_escape one_pos fun ρ hρ => ?_
  set c := min (ρ / 2) (1 / 2) with hc
  have hc0 : 0 < c := lt_min (half_pos hρ) one_half_pos
  have hcρ : c < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  refine ⟨_, hF c, ?_, Real.log (1 / c) / (s - 1), ?_, ?_⟩
  · simpa [Prod.norm_def, abs_of_pos hc0] using ⟨hρ, hcρ⟩
  · have : 0 ≤ Real.log (1 / c) :=
      Real.log_nonneg (by rw [le_div_iff₀ hc0]; linarith [min_le_right (ρ / 2) (1 / 2)])
    positivity
  · have hexp : Real.exp ((s - 1) * (Real.log (1 / c) / (s - 1))) = 1 / c := by
      rw [mul_div_cancel₀ _ (by linarith : s - 1 ≠ 0), Real.exp_log (by positivity)]
    simp only [sub_zero, Prod.norm_def, norm_zero, hexp]
    rw [mul_one_div_cancel hc0.ne']
    simp

-- At the origin both Jacobian matrices are `diag(-(1 + h), s - 1)`.
private theorem jacobian_zero (r α h s : ℝ) :
    jacobian r α h s 0 = !![-(1 + h), 0; 0, s - 1] := by
  rw [jacobian_def, Prod.fst_zero, Prod.snd_zero]
  norm_num

private theorem alleeJacobian_zero (r α h s : ℝ) :
    alleeJacobian r α h s 0 = !![-(1 + h), 0; 0, s - 1] := by
  rw [alleeJacobian_def, Prod.fst_zero, Prod.snd_zero]
  norm_num

private theorem isHurwitz_diag {h s : ℝ} (hh : -1 < h) (hs : s < 1) :
    (!![-(1 + h), 0; 0, s - 1] : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitz := by
  rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos,
    Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  constructor <;> nlinarith

/-- **Stability of the extinction state in the FHMS models.** For all real female birth
fraction $r$, mating rate $\alpha$, harvesting rate $h$ and stocking rate $s$, the extinction
state $E_0 = (0, 0)$ is an equilibrium of the FHMS mating model and of the FHMS model with a weak
Allee effect, and the Jacobian matrix of each vector field at $E_0$ is the diagonal matrix with
entries $-(1 + h)$ and $s - 1$, its eigenvalues. If $h > -1$ and $s < 1$, then $E_0$ is locally
exponentially stable for both models: there are $\rho, C, \lambda > 0$ such that every solution
$z$ defined on $[0, \infty)$ with $\|z(0)\| < \rho$ satisfies
$\|z(t)\| \le C e^{-\lambda t} \|z(0)\|$ for all $t \ge 0$ (maximum norm). If $s > 1$, then $E_0$
is not Lyapunov stable for either model: there is $\varepsilon > 0$ such that, for every
$\delta > 0$, some solution $z$ defined on $[0, \infty)$ with $\|z(0)\| < \delta$ reaches
distance at least $\varepsilon$ from $E_0$.

Source: [E. Takyi, J. Bhattacharyya, R. D. Parshad and M. A. Beauregard, *Mimicking the TYC
strategy: Weak Allee effects, and a nonhyperbolic extinction boundary* (§3.1, item (i) and
Lemma 8; App. A, item (i) and Lemma 13)][takyi2020mimicking], which state local asymptotic
stability of $E_0$ for $0 \le s < 1$ from the eigenvalues $s - 1$ and $-(1 + h)$. The case
$s > 1$ is stated on the ATLAS roadmap page *Weak Allee effect is necessary for Turing patterns in
female harvesting–male stocking*; its proof is derived here. -/
theorem extinction_stability (r α h s : ℝ) :
    field r α h s 0 = 0 ∧ alleeField r α h s 0 = 0 ∧
      jacobian r α h s 0 = !![-(1 + h), 0; 0, s - 1] ∧
      alleeJacobian r α h s 0 = !![-(1 + h), 0; 0, s - 1] ∧
      (-1 < h → s < 1 → IsLocallyExponentiallyStable (field r α h s) 0 ∧
        IsLocallyExponentiallyStable (alleeField r α h s) 0) ∧
      (1 < s → ¬ IsLyapunovStable (field r α h s) 0 ∧
        ¬ IsLyapunovStable (alleeField r α h s) 0) := by
  -- Stability by Lyapunov's indirect method (main's planar linearization theorem, with the
  -- Hurwitz Jacobian matrix at `E₀`); instability from the explicit solutions
  -- `(0, c e^{(s - 1) t})` on the male axis.
  refine ⟨by simp [field], by simp [alleeField], jacobian_zero r α h s,
    alleeJacobian_zero r α h s, fun hh hs => ⟨?_, ?_⟩, fun hs =>
    ⟨not_isLyapunovStable_of_maleAxis hs (isForwardSolution_maleAxis_field r α h s),
      not_isLyapunovStable_of_maleAxis hs (isForwardSolution_maleAxis_alleeField r α h s)⟩⟩
  · obtain ⟨L, hL, hLapp⟩ := hasFDerivAt_field r α h s 0
    rw [jacobian_zero] at hLapp
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at hLapp
    exact PlanarLinearization.isLocallyExponentiallyStable_of_hasFDerivAt (by simp [field]) hL
      hLapp (isHurwitz_diag hh hs)
  · obtain ⟨L, hL, hLapp⟩ := hasFDerivAt_alleeField r α h s 0
    rw [alleeJacobian_zero] at hLapp
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at hLapp
    exact PlanarLinearization.isLocallyExponentiallyStable_of_hasFDerivAt (by simp [alleeField])
      hL hLapp (isHurwitz_diag hh hs)

/-! ### Nonnegativity and boundedness -/

-- The coordinates of a curve in `ℝ × ℝ` have the coordinates of its derivative as derivatives.
private theorem hasDerivAt_fst_comp {z : ℝ → ℝ × ℝ} {z' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt z z' t) :
    HasDerivAt (fun t => (z t).1) z'.1 t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t h

private theorem hasDerivAt_snd_comp {z : ℝ → ℝ × ℝ} {z' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt z z' t) :
    HasDerivAt (fun t => (z t).2) z'.2 t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t h

-- Both models have the form `f' = r f m G - (1 + h) f`, `m' = (1 - r) f m G + (s - 1) m`, with
-- `G (f, m) = α (1 - f - m)` and `G (f, m) = α f (1 - f - m)` respectively.
private theorem nonneg_aux {r h s : ℝ} {G : ℝ × ℝ → ℝ} (hG : Continuous G) {z : ℝ → ℝ × ℝ}
    (hz : ∀ t, 0 ≤ t → HasDerivAt z
      (r * (z t).1 * (z t).2 * G (z t) - (1 + h) * (z t).1,
        (1 - r) * (z t).1 * (z t).2 * G (z t) + (s - 1) * (z t).2) t)
    (h0 : 0 ≤ (z 0).1) (h0' : 0 ≤ (z 0).2) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (z t).1 ∧ 0 ≤ (z t).2 ∧ (0 < (z 0).1 → 0 < (z t).1) ∧ (0 < (z 0).2 → 0 < (z t).2) := by
  have hzc : ContinuousOn z (Ici 0) := fun t ht => (hz t ht).continuousAt.continuousWithinAt
  have hGc : ContinuousOn (fun t => G (z t)) (Ici 0) := hG.comp_continuousOn hzc
  have hc1 : ContinuousOn (fun t => r * (z t).2 * G (z t) - (1 + h)) (Ici 0) :=
    ((continuousOn_const.mul hzc.snd).mul hGc).sub continuousOn_const
  have hc2 : ContinuousOn (fun t => (1 - r) * (z t).1 * G (z t) + (s - 1)) (Ici 0) :=
    ((continuousOn_const.mul hzc.fst).mul hGc).add continuousOn_const
  have hd1 : ∀ t, 0 ≤ t → HasDerivAt (fun t => (z t).1)
      ((r * (z t).2 * G (z t) - (1 + h)) * (z t).1) t := fun t ht =>
    (hasDerivAt_fst_comp (hz t ht)).congr_deriv (by ring)
  have hd2 : ∀ t, 0 ≤ t → HasDerivAt (fun t => (z t).2)
      (((1 - r) * (z t).1 * G (z t) + (s - 1)) * (z t).2) t := fun t ht =>
    (hasDerivAt_snd_comp (hz t ht)).congr_deriv (by ring)
  refine ⟨?_, ?_, fun hp => ?_, fun hp => ?_⟩
  · exact ScalarLinearNonnegativity.nonneg_of_hasDerivAt_eq_mul_add (h := fun _ => 0)
      (fun t ht => (hd1 t ht).congr_deriv (add_zero _).symm) hc1 (fun _ _ _ => rfl) h0 ht
  · exact ScalarLinearNonnegativity.nonneg_of_hasDerivAt_eq_mul_add (h := fun _ => 0)
      (fun t ht => (hd2 t ht).congr_deriv (add_zero _).symm) hc2 (fun _ _ _ => rfl) h0' ht
  · exact ScalarLinearPositivity.pos_of_hasDerivAt_eq_mul hd1
      (fun t ht _ => hc1 t ht) hp ht
  · exact ScalarLinearPositivity.pos_of_hasDerivAt_eq_mul hd2
      (fun t ht _ => hc2 t ht) hp ht

-- The total density `f + m` cannot exceed `max (f(0) + m(0)) 1`.
private theorem bounded_aux {r h s : ℝ} {G : ℝ × ℝ → ℝ} (hG : Continuous G)
    (hGneg : ∀ w : ℝ × ℝ, 0 ≤ w.1 → 0 ≤ w.2 → 1 ≤ w.1 + w.2 → G w ≤ 0) (hh : -1 < h)
    (hs : s < 1) {z : ℝ → ℝ × ℝ}
    (hz : ∀ t, 0 ≤ t → HasDerivAt z
      (r * (z t).1 * (z t).2 * G (z t) - (1 + h) * (z t).1,
        (1 - r) * (z t).1 * (z t).2 * G (z t) + (s - 1) * (z t).2) t)
    (h0 : 0 ≤ (z 0).1) (h0' : 0 ≤ (z 0).2) {t : ℝ} (ht : 0 ≤ t) :
    (z t).1 + (z t).2 ≤ max ((z 0).1 + (z 0).2) 1 := by
  have hN : ∀ τ ∈ Icc 0 t, HasDerivAt (fun τ => (z τ).1 + (z τ).2)
      ((z τ).1 * (z τ).2 * G (z τ) - (1 + h) * (z τ).1 + (s - 1) * (z τ).2) τ := fun τ hτ =>
    ((hasDerivAt_fst_comp (hz τ hτ.1)).add (hasDerivAt_snd_comp (hz τ hτ.1))).congr_deriv
      (by ring)
  refine MathlibExt.Analysis.ODE.ComparisonBounds.le_of_lt_on_eq (B' := fun _ => 0) hN
    (fun τ _ => hasDerivAt_const τ _) (le_max_left _ _) (fun τ hτ heq => ?_) t ⟨ht, le_rfl⟩
  obtain ⟨h1, h2, -, -⟩ := nonneg_aux hG hz h0 h0' hτ.1
  have hsum : 1 ≤ (z τ).1 + (z τ).2 := heq ▸ le_max_right _ _
  have hGτ := hGneg (z τ) h1 h2 hsum
  have hprod : (z τ).1 * (z τ).2 * G (z τ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1 h2) hGτ
  have hm0 : 0 < min (1 + h) (1 - s) := lt_min (by linarith) (by linarith)
  have hm1 : min (1 + h) (1 - s) * (z τ).1 ≤ (1 + h) * (z τ).1 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) h1
  have hm2 : min (1 + h) (1 - s) * (z τ).2 ≤ (1 - s) * (z τ).2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) h2
  have hm3 : min (1 + h) (1 - s) * 1 ≤ min (1 + h) (1 - s) * ((z τ).1 + (z τ).2) :=
    mul_le_mul_of_nonneg_left hsum hm0.le
  rw [mul_add] at hm3
  linarith

/-- **Nonnegativity and boundedness of solutions of the FHMS models.** Let $z(t) = (f(t), m(t))$
be a solution, defined for all $t \ge 0$, of the FHMS mating model
$f' = r \alpha f m (1 - f - m) - (1 + h) f$, $m' = (1 - r) \alpha f m (1 - f - m) + (s - 1) m$ or of
the FHMS model with a weak Allee effect (mating term $f^2 m$ in place of $f m$), with female birth
fraction $r$ (any real number), mating rate $\alpha \ge 0$, harvesting rate $h > -1$ and stocking
rate $s < 1$, and with $f(0) \ge 0$ and $m(0) \ge 0$. Then for every $t \ge 0$:
$f(t) \ge 0$ and $m(t) \ge 0$; $f(t) > 0$ if $f(0) > 0$, and $m(t) > 0$ if $m(0) > 0$; and
$f(t) + m(t) \le \max(f(0) + m(0), 1)$.

Source: [E. Takyi, J. Bhattacharyya, R. D. Parshad and M. A. Beauregard, *Mimicking the TYC
strategy: Weak Allee effects, and a nonhyperbolic extinction boundary* (§2.3, Lemmas 1–2; §3,
Lemmas 6–7)][takyi2020mimicking], which state that solutions with positive initial densities
stay nonnegative and that all solutions stay in a bounded subset of the closed positive quadrant.
The bound $\max(f(0) + m(0), 1)$ is derived here. -/
theorem nonneg_and_bounded {r α h s : ℝ} (hα : 0 ≤ α) (hh : -1 < h) (hs : s < 1)
    {z : ℝ → ℝ × ℝ}
    (hz : IsForwardSolution (field r α h s) z ∨ IsForwardSolution (alleeField r α h s) z)
    (h0 : 0 ≤ (z 0).1) (h0' : 0 ≤ (z 0).2) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (z t).1 ∧ 0 ≤ (z t).2 ∧ (0 < (z 0).1 → 0 < (z t).1) ∧ (0 < (z 0).2 → 0 < (z t).2) ∧
      (z t).1 + (z t).2 ≤ max ((z 0).1 + (z 0).2) 1 := by
  rcases hz with hz | hz
  · have hz' : ∀ t, 0 ≤ t → HasDerivAt z
        (r * (z t).1 * (z t).2 * (α * (1 - (z t).1 - (z t).2)) - (1 + h) * (z t).1,
          (1 - r) * (z t).1 * (z t).2 * (α * (1 - (z t).1 - (z t).2)) + (s - 1) * (z t).2) t :=
      fun t ht => (hz t ht).congr_deriv (by simp only [field, Prod.mk.injEq]; constructor <;> ring)
    have hG : Continuous fun w : ℝ × ℝ => α * (1 - w.1 - w.2) := by fun_prop
    exact ⟨(nonneg_aux hG hz' h0 h0' ht).1, (nonneg_aux hG hz' h0 h0' ht).2.1,
      (nonneg_aux hG hz' h0 h0' ht).2.2.1, (nonneg_aux hG hz' h0 h0' ht).2.2.2,
      bounded_aux hG (fun w _ _ hw => mul_nonpos_of_nonneg_of_nonpos hα (by linarith)) hh hs hz'
        h0 h0' ht⟩
  · have hz' : ∀ t, 0 ≤ t → HasDerivAt z
        (r * (z t).1 * (z t).2 * (α * (z t).1 * (1 - (z t).1 - (z t).2)) - (1 + h) * (z t).1,
          (1 - r) * (z t).1 * (z t).2 * (α * (z t).1 * (1 - (z t).1 - (z t).2)) +
            (s - 1) * (z t).2) t :=
      fun t ht => (hz t ht).congr_deriv
        (by simp only [alleeField, Prod.mk.injEq]; constructor <;> ring)
    have hG : Continuous fun w : ℝ × ℝ => α * w.1 * (1 - w.1 - w.2) := by fun_prop
    exact ⟨(nonneg_aux hG hz' h0 h0' ht).1, (nonneg_aux hG hz' h0 h0' ht).2.1,
      (nonneg_aux hG hz' h0 h0' ht).2.2.1, (nonneg_aux hG hz' h0 h0' ht).2.2.2,
      bounded_aux hG (fun w hw1 _ hw => mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα hw1)
        (by linarith)) hh hs hz' h0 h0' ht⟩

/-! ### Positive steady states -/

-- The equilibrium equations of the FHMS model at a positive state.
private theorem field_steady {r α h s f m : ℝ} (hf : 0 < f) (hm : 0 < m)
    (heq : field r α h s (f, m) = 0) :
    r * α * m * (1 - f - m) = 1 + h ∧ (1 - r) * α * f * (1 - f - m) = 1 - s := by
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  simp only [field, Prod.fst_zero, Prod.snd_zero] at h1 h2
  constructor
  · have : f * (r * α * m * (1 - f - m) - (1 + h)) = 0 := by linear_combination h1
    linarith [(mul_eq_zero.1 this).resolve_left hf.ne']
  · have : m * ((1 - r) * α * f * (1 - f - m) - (1 - s)) = 0 := by linear_combination h2
    linarith [(mul_eq_zero.1 this).resolve_left hm.ne']

-- The equilibrium equations of the weak-Allee model at a positive state.
private theorem alleeField_steady {r α h s f m : ℝ} (hf : 0 < f) (hm : 0 < m)
    (heq : alleeField r α h s (f, m) = 0) :
    r * α * f * m * (1 - f - m) = 1 + h ∧ (1 - r) * α * f ^ 2 * (1 - f - m) = 1 - s := by
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  simp only [alleeField, Prod.fst_zero, Prod.snd_zero] at h1 h2
  constructor
  · have : f * (r * α * f * m * (1 - f - m) - (1 + h)) = 0 := by linear_combination h1
    linarith [(mul_eq_zero.1 this).resolve_left hf.ne']
  · have : m * ((1 - r) * α * f ^ 2 * (1 - f - m) - (1 - s)) = 0 := by linear_combination h2
    linarith [(mul_eq_zero.1 this).resolve_left hm.ne']

/-! ### Turing instability -/

-- The weak-Allee data of the Turing witness: `(r, α, h, s) = (1/2, 1200/7, 1, 4/9)` at the
-- steady state `(1/6, 3/5)`.
private theorem alleeJacobian_witness :
    alleeJacobian (1 / 2) (1200 / 7) 1 (4 / 9) (1 / 6, 3 / 5) =
      !![4 / 7, -55 / 63; 18 / 7, -10 / 7] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [alleeJacobian]

/-- **The weak Allee effect is necessary for Turing instability in the FHMS models.** Consider
the spatial FHMS models $f_t = d_1 f_{xx} + F_1(f, m)$, $m_t = d_2 m_{xx} + F_2(f, m)$, where
$(F_1, F_2)$ is the vector field of the FHMS mating model
$F = (r \alpha f m (1 - f - m) - (1 + h) f,\ (1 - r) \alpha f m (1 - f - m) + (s - 1) m)$ or of the
FHMS model with a weak Allee effect (mating term $f^2 m$ in place of $f m$), with female birth
fraction $r$, mating rate $\alpha$, harvesting rate $h$, stocking rate $s$ and diffusivities
$d_1, d_2$. At a homogeneous steady state $(f, m)$ with reaction Jacobian matrix $J = (J_{ij})$
(rows and columns in the order $f, m$), the Fourier mode of wavenumber $k$ of the linearized system
is unstable when $J - k^2 \operatorname{diag}(d_1, d_2)$ has a complex eigenvalue with positive
real part. A Turing instability is a steady state that is stable without diffusion,
$J_{11} + J_{22} < 0 < \det J$, and has an unstable mode. On an interval $[0, L]$ with Neumann
boundary conditions the modes have the wavenumbers $n \pi / L$, $n = 0, 1, 2, \dots$

1. At every homogeneous steady state with $f, m > 0$ of either model (for all real
   $r, \alpha, h, s$) and for all $d_1, d_2 > 0$, with $S = d_2 J_{11} + d_1 J_{22}$: there is a
   Turing instability iff $J_{11} + J_{22} < 0$, $\det J > 0$, $S > 0$ and
   $S^2 > 4 d_1 d_2 \det J$. If $J_{11} + J_{22} < 0$, the mode of wavenumber $k$ is unstable iff
   $S^2 > 4 d_1 d_2 \det J$ and $q_- < k^2 < q_+$, where
   $q_\pm = (S \pm \sqrt{S^2 - 4 d_1 d_2 \det J}) / (2 d_1 d_2)$. For $L > 0$, the state is stable
   without diffusion and has an unstable Neumann mode on $[0, L]$ iff the four inequalities above
   hold and $q_- < (n \pi / L)^2 < q_+$ for some $n$. A Turing instability implies
   $J_{11} J_{22} < 0$.
2. If $0 < r < 1$ and $\alpha > 0$, then at every homogeneous steady state with $f, m > 0$ of the
   model without an Allee effect (for all real $h, s$), $J_{11} < 0$ and $J_{22} < 0$, and there
   is no Turing instability for any $d_1, d_2 \ge 0$.
3. For some $0 < r < 1$, $\alpha > 0$, $h \ge 0$, $0 \le s < 1$, a homogeneous steady state with
   $f, m > 0$ of the weak-Allee model and some $d_1, d_2 > 0$, the state is stable without
   diffusion and has an unstable Neumann mode on $[0, \pi]$.
4. For some $0 < r < 1$, $\alpha > 0$, $h \ge 0$, $0 \le s < 1$ and $d_1, d_2 > 0$, no homogeneous
   steady state with $f, m > 0$ of the weak-Allee model has a Turing instability.

Source: [E. Takyi, J. Bhattacharyya, R. D. Parshad and M. A. Beauregard, *Mimicking the TYC
strategy: Weak Allee effects, and a nonhyperbolic extinction boundary* (§4.1–4.2, systems (9) and
(10), Theorems 2–4 and Lemma 11)][takyi2020mimicking], which state the four inequalities as
sufficient for a Turing instability (Theorem 2), opposite signs of $J_{11}$ and $J_{22}$ as
necessary (Theorem 3), the absence of Turing instability without an Allee effect (Lemma 11) and
its presence in the weak-Allee model at $(r, \alpha, h, s) = (0.5, 90, 0.24, 0.5931)$ from a
numerically computed steady state (Theorem 4). The ATLAS roadmap page *Weak Allee effect is
necessary for Turing patterns in female harvesting–male stocking* states the necessity of the four
inequalities, the Neumann criterion of item 1 and that the weak Allee effect does not produce a
Turing instability for all parameters. The proofs, the unstable band of item 1 and the witnesses
of items 3 and 4 are derived here. -/
theorem turing_weakAllee :
    (∀ (r α h s f m d₁ d₂ : ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ), 0 < f → 0 < m →
      (field r α h s (f, m) = 0 ∧ J = jacobian r α h s (f, m) ∨
        alleeField r α h s (f, m) = 0 ∧ J = alleeJacobian r α h s (f, m)) → 0 < d₁ → 0 < d₂ →
      ((J.trace < 0 ∧ 0 < J.det ∧ ∃ k, IsUnstableMode J d₁ d₂ k) ↔
          J.trace < 0 ∧ 0 < J.det ∧ 0 < d₂ * J 0 0 + d₁ * J 1 1 ∧
            4 * d₁ * d₂ * J.det < (d₂ * J 0 0 + d₁ * J 1 1) ^ 2) ∧
        (J.trace < 0 → ∀ k, IsUnstableMode J d₁ d₂ k ↔
          0 < bandDiscriminant J d₁ d₂ ∧ bandLower J d₁ d₂ < k ^ 2 ∧ k ^ 2 < bandUpper J d₁ d₂) ∧
        (∀ L, 0 < L → ((J.trace < 0 ∧ 0 < J.det ∧
            ∃ n : ℕ, IsUnstableMode J d₁ d₂ (neumannWavenumber L n)) ↔
          J.trace < 0 ∧ 0 < J.det ∧ 0 < d₂ * J 0 0 + d₁ * J 1 1 ∧
            4 * d₁ * d₂ * J.det < (d₂ * J 0 0 + d₁ * J 1 1) ^ 2 ∧
            ∃ n : ℕ, bandLower J d₁ d₂ < (n * Real.pi / L) ^ 2 ∧
              (n * Real.pi / L) ^ 2 < bandUpper J d₁ d₂)) ∧
        ((J.trace < 0 ∧ 0 < J.det ∧ ∃ k, IsUnstableMode J d₁ d₂ k) → J 0 0 * J 1 1 < 0)) ∧
    (∀ r α h s f m d₁ d₂ : ℝ, 0 < r → r < 1 → 0 < α → 0 < f → 0 < m →
      field r α h s (f, m) = 0 → 0 ≤ d₁ → 0 ≤ d₂ →
      jacobian r α h s (f, m) 0 0 < 0 ∧ jacobian r α h s (f, m) 1 1 < 0 ∧
        ¬ ((jacobian r α h s (f, m)).trace < 0 ∧ 0 < (jacobian r α h s (f, m)).det ∧
          ∃ k, IsUnstableMode (jacobian r α h s (f, m)) d₁ d₂ k)) ∧
    (∃ r α h s f m d₁ d₂ : ℝ, 0 < r ∧ r < 1 ∧ 0 < α ∧ 0 ≤ h ∧ 0 ≤ s ∧ s < 1 ∧ 0 < f ∧ 0 < m ∧
      alleeField r α h s (f, m) = 0 ∧ 0 < d₁ ∧ 0 < d₂ ∧
      (alleeJacobian r α h s (f, m)).trace < 0 ∧ 0 < (alleeJacobian r α h s (f, m)).det ∧
      ∃ n : ℕ, IsUnstableMode (alleeJacobian r α h s (f, m)) d₁ d₂
        (neumannWavenumber Real.pi n)) ∧
    (∃ r α h s d₁ d₂ : ℝ, 0 < r ∧ r < 1 ∧ 0 < α ∧ 0 ≤ h ∧ 0 ≤ s ∧ s < 1 ∧ 0 < d₁ ∧ 0 < d₂ ∧
      ∀ f m, 0 < f → 0 < m → alleeField r α h s (f, m) = 0 →
        ¬ ((alleeJacobian r α h s (f, m)).trace < 0 ∧ 0 < (alleeJacobian r α h s (f, m)).det ∧
          ∃ k, IsUnstableMode (alleeJacobian r α h s (f, m)) d₁ d₂ k)) := by
  refine ⟨fun r α h s f m d₁ d₂ J _ _ _ hd₁ hd₂ => ?_, fun r α h s f m d₁ d₂ hr0 hr1 hα hf hm
    heq hd₁ hd₂ => ?_, ?_, ?_⟩
  -- Item 1 holds for every matrix `J`: it follows from main's Turing criterion
  -- (`exists_isUnstableMode_iff`, `two_mul_sqrt_lt_iff`), its unstable band
  -- (`isUnstableMode_iff_dispersionDet_neg`, `dispersionDet_neg_iff`), its Neumann modes
  -- (`isUnstableMode_neumannWavenumber_iff`) and its sign condition
  -- (`mul_neg_of_exists_isUnstableMode`).
  · have hcrit : ∀ (_ : J.trace < 0) (_ : 0 < J.det), (∃ k, IsUnstableMode J d₁ d₂ k) ↔
        0 < d₂ * J 0 0 + d₁ * J 1 1 ∧ 4 * d₁ * d₂ * J.det < (d₂ * J 0 0 + d₁ * J 1 1) ^ 2 :=
      fun htr hdet => (exists_isUnstableMode_iff hd₁ hd₂ htr hdet).trans two_mul_sqrt_lt_iff
    refine ⟨⟨fun ⟨htr, hdet, hk⟩ => ⟨htr, hdet, (hcrit htr hdet).1 hk⟩,
      fun ⟨htr, hdet, hS, hsq⟩ => ⟨htr, hdet, (hcrit htr hdet).2 ⟨hS, hsq⟩⟩⟩,
      fun htr k => (isUnstableMode_iff_dispersionDet_neg htr hd₁.le hd₂.le k).trans
        (dispersionDet_neg_iff hd₁ hd₂ _), fun L hL => ⟨?_, ?_⟩,
      fun ⟨htr, hdet, hk⟩ => mul_neg_of_exists_isUnstableMode htr hdet hd₁.le hd₂.le hk⟩
    · rintro ⟨htr, hdet, n, hn⟩
      obtain ⟨hS, hsq⟩ := (hcrit htr hdet).1 ⟨_, hn⟩
      obtain ⟨-, hlo, hhi⟩ := (isUnstableMode_neumannWavenumber_iff hd₁ hd₂ htr hL n).1 hn
      exact ⟨htr, hdet, hS, hsq, n, hlo, hhi⟩
    · rintro ⟨htr, hdet, hS, hsq, n, hlo, hhi⟩
      refine ⟨htr, hdet, n, (isUnstableMode_neumannWavenumber_iff hd₁ hd₂ htr hL n).2
        ⟨?_, hlo, hhi⟩⟩
      unfold bandDiscriminant
      linarith
  · obtain ⟨e1, e2⟩ := field_steady hf hm heq
    have h00 : jacobian r α h s (f, m) 0 0 = -(r * α * f * m) := by
      simp only [jacobian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      linear_combination e1
    have h11 : jacobian r α h s (f, m) 1 1 = -((1 - r) * α * f * m) := by
      simp only [jacobian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      linear_combination e2
    have hneg0 : jacobian r α h s (f, m) 0 0 < 0 := by
      rw [h00]
      have : 0 < r * α * f * m := by positivity
      linarith
    have hneg1 : jacobian r α h s (f, m) 1 1 < 0 := by
      rw [h11]
      have : 0 < (1 - r) * α * f * m := by
        have : 0 < 1 - r := by linarith
        positivity
      linarith
    refine ⟨hneg0, hneg1, fun ⟨htr, hdet, hk⟩ => ?_⟩
    have := mul_neg_of_exists_isUnstableMode htr hdet hd₁ hd₂ hk
    nlinarith [mul_pos_of_neg_of_neg hneg0 hneg1]
  · refine ⟨1 / 2, 1200 / 7, 1, 4 / 9, 1 / 6, 3 / 5, 1 / 4, 25 / 4, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_,
      by norm_num, by norm_num, ?_, ?_, 1, ?_⟩
    · simp only [alleeField, Prod.mk_eq_zero]
      norm_num
    · rw [alleeJacobian_witness, Matrix.trace_fin_two]
      norm_num
    · rw [alleeJacobian_witness, Matrix.det_fin_two]
      norm_num
    · rw [alleeJacobian_witness, isUnstableMode_iff, det_modeMatrix]
      right
      have hk : neumannWavenumber Real.pi 1 = 1 := by
        simp [neumannWavenumber, Real.pi_ne_zero]
      rw [hk]
      simp only [dispersionDet, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      norm_num
  · refine ⟨1 / 2, 1200 / 7, 1, 4 / 9, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, one_pos, one_pos, fun f m _ _ _ ⟨htr, hdet, hk⟩ => ?_⟩
    have hS := (two_mul_sqrt_lt_iff.1 ((exists_isUnstableMode_iff one_pos one_pos htr hdet).1
      hk)).1
    rw [Matrix.trace_fin_two] at htr
    linarith

-- At the weak-Allee parameters `(r, α, h, s) = (1/2, 343/2, 1, 1/2)`, the steady state
-- `(1/7, 4/7)` has `tr J = 0` and `det J = 1/2`, and with `(d₁, d₂) = (1/4, 1)` every mode with
-- `1 < k² < 2` is unstable, since `det (J - k² D) = (k² - 1) (k² - 2) / 4`.
theorem exists_unstableBand_of_trace_eq_zero :
    ∃ r α h s f m d₁ d₂ : ℝ, 0 < r ∧ r < 1 ∧ 0 < α ∧ 0 ≤ h ∧ 0 ≤ s ∧ s < 1 ∧ 0 < f ∧ 0 < m ∧
      alleeField r α h s (f, m) = 0 ∧ 0 < d₁ ∧ 0 < d₂ ∧
      (alleeJacobian r α h s (f, m)).trace = 0 ∧ 0 < (alleeJacobian r α h s (f, m)).det ∧
      ∀ k : ℝ, 1 < k ^ 2 → k ^ 2 < 2 → IsUnstableMode (alleeJacobian r α h s (f, m)) d₁ d₂ k := by
  have hJ : alleeJacobian (1 / 2) (343 / 2) 1 (1 / 2) (1 / 7, 4 / 7) =
      !![1, -1 / 2; 3, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [alleeJacobian]
  refine ⟨1 / 2, 343 / 2, 1, 1 / 2, 1 / 7, 4 / 7, 1 / 4, 1, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num, one_pos, ?_,
    ?_, fun k hk1 hk2 => ?_⟩
  · simp only [alleeField, Prod.mk_eq_zero]
    norm_num
  · rw [hJ, Matrix.trace_fin_two]
    norm_num
  · rw [hJ, Matrix.det_fin_two]
    norm_num
  · rw [hJ, isUnstableMode_iff, det_modeMatrix]
    right
    simp only [dispersionDet, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    nlinarith

/-! ### The saddle-node of the weak-Allee model -/

/-- **Critical harvesting rate of the FHMS model with a weak Allee effect.** For female birth
fraction $r$, mating rate $\alpha$ and stocking rate $s$, the number

$$h^* = \frac{r \sqrt{4 \alpha (1 - r) (1 - s) / 27} - r (1 - s)}{1 - r} - 1,$$

where the square root of a negative number is read as $0$ and a quotient by $0$ as $0$.

Source: introduced here, for the critical harvesting rate $h^*$ of [E. Takyi, J. Bhattacharyya,
R. D. Parshad and M. A. Beauregard, *Mimicking the TYC strategy: Weak Allee effects, and a
nonhyperbolic extinction boundary* (§3.1, Lemma 9; App. B.2)][takyi2020mimicking], which is
defined there as the value of $h$ at which the Jacobian determinant at the double interior
equilibrium vanishes. -/
noncomputable def criticalHarvest (r α s : ℝ) : ℝ :=
  (r * Real.sqrt (4 * α * (1 - r) * (1 - s) / 27) - r * (1 - s)) / (1 - r) - 1

-- Unfolding lemma for the critical harvesting rate.
theorem criticalHarvest_def (r α s : ℝ) :
    criticalHarvest r α s =
      (r * Real.sqrt (4 * α * (1 - r) * (1 - s) / 27) - r * (1 - s)) / (1 - r) - 1 := by
  rw [criticalHarvest]

-- The interior equilibria of the weak-Allee model, in a form free of the mating rate in the
-- first equation.
private theorem alleeField_eq_zero_iff_of_pos {r α h s f m : ℝ} (hr1 : r < 1) (hf : 0 < f)
    (hm : 0 < m) :
    alleeField r α h s (f, m) = 0 ↔
      r * (1 - s) * m = (1 - r) * (1 + h) * f ∧ (1 - r) * α * f ^ 2 * (1 - f - m) = 1 - s := by
  constructor
  · intro heq
    obtain ⟨e1, e2⟩ := alleeField_steady hf hm heq
    exact ⟨by linear_combination (1 - r) * f * e1 - r * m * e2, e2⟩
  · rintro ⟨e1, e2⟩
    refine Prod.ext ?_ ?_
    · simp only [alleeField, Prod.fst_zero]
      have : (1 - r) * (r * α * f ^ 2 * m * (1 - f - m) - (1 + h) * f) = 0 := by
        linear_combination (r * m) * e2 + e1
      exact (mul_eq_zero.1 this).resolve_left (by linarith)
    · simp only [alleeField, Prod.snd_zero]
      linear_combination m * e2

-- The Jacobian determinant of the weak-Allee model at a positive steady state.
private theorem alleeJacobian_det_of_steady {r α h s f m : ℝ} (hf : 0 < f) (hm : 0 < m)
    (heq : alleeField r α h s (f, m) = 0) :
    (alleeJacobian r α h s (f, m)).det =
      -(r * (1 - r) * α ^ 2 * f ^ 3 * m * (1 - f - m) * (2 - 3 * (f + m))) := by
  obtain ⟨e1, e2⟩ := alleeField_steady hf hm heq
  have hh : h = r * α * f * m * (1 - f - m) - 1 := by linarith
  have hs : s = 1 - (1 - r) * α * f ^ 2 * (1 - f - m) := by linarith
  subst hh hs
  rw [Matrix.det_fin_two]
  simp only [alleeJacobian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

-- `x ↦ x² (1 - K x)` increases strictly on `[0, 2 / (3 K)]`.
private theorem cubic_lt_of_lt_of_le {K a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : 3 * K * b ≤ 2) : a ^ 2 * (1 - K * a) < b ^ 2 * (1 - K * b) := by
  have hb0 : 0 < b := ha.trans_lt hab
  have hQ : 0 < 3 * b * ((a + b) - K * (a ^ 2 + a * b + b ^ 2)) := by
    have e : 3 * b * ((a + b) - K * (a ^ 2 + a * b + b ^ 2)) =
        (b - a) * (b + 2 * a) + (2 - 3 * K * b) * (a ^ 2 + a * b + b ^ 2) := by ring
    rw [e]
    have h1 : 0 < (b - a) * (b + 2 * a) := mul_pos (by linarith) (by linarith)
    have h2 : 0 ≤ (2 - 3 * K * b) * (a ^ 2 + a * b + b ^ 2) :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  have hQ' : 0 < (a + b) - K * (a ^ 2 + a * b + b ^ 2) := by
    by_contra hc
    push Not at hc
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 3 * b) hc
    linarith
  have e : b ^ 2 * (1 - K * b) - a ^ 2 * (1 - K * a) =
      (b - a) * ((a + b) - K * (a ^ 2 + a * b + b ^ 2)) := by ring
  have := mul_pos (sub_pos.2 hab) hQ'
  linarith

-- `x ↦ x² (1 - K x)` decreases strictly on `[2 / (3 K), ∞)`.
private theorem cubic_lt_of_le_of_lt {K a b : ℝ} (hK : 0 < K) (ha : 2 ≤ 3 * K * a)
    (hab : a < b) : b ^ 2 * (1 - K * b) < a ^ 2 * (1 - K * a) := by
  have ha0 : 0 < a := by
    by_contra hc
    push Not at hc
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 3 * K) hc
    linarith
  have hb0 : 0 < b := ha0.trans hab
  have hQ : 3 * a * ((a + b) - K * (a ^ 2 + a * b + b ^ 2)) < 0 := by
    have e : 3 * a * ((a + b) - K * (a ^ 2 + a * b + b ^ 2)) =
        (a - b) * (a + 2 * b) + (2 - 3 * K * a) * (a ^ 2 + a * b + b ^ 2) := by ring
    rw [e]
    have h1 : (a - b) * (a + 2 * b) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have h2 : (2 - 3 * K * a) * (a ^ 2 + a * b + b ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  have hQ' : (a + b) - K * (a ^ 2 + a * b + b ^ 2) < 0 := by
    by_contra hc
    push Not at hc
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * a) hc
    linarith
  have e : b ^ 2 * (1 - K * b) - a ^ 2 * (1 - K * a) =
      (b - a) * ((a + b) - K * (a ^ 2 + a * b + b ^ 2)) := by ring
  have := mul_neg_of_pos_of_neg (sub_pos.2 hab) hQ'
  linarith

-- The positive roots of `x² (1 - K x) = c` for `K, c > 0`: two below and above `2 / (3 K)`, one
-- double root at `2 / (3 K)`, or none, as `c` is below, at or above the maximum `4 / (27 K²)`.
private theorem cubic_roots {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    (c < 4 / (27 * K ^ 2) → ∃ a b : ℝ, 0 < a ∧ 3 * K * a < 2 ∧ 2 < 3 * K * b ∧
      a ^ 2 * (1 - K * a) = c ∧ b ^ 2 * (1 - K * b) = c ∧
      ∀ x, 0 < x → x ^ 2 * (1 - K * x) = c → x = a ∨ x = b) ∧
    (c = 4 / (27 * K ^ 2) → ∀ x, 0 < x → (x ^ 2 * (1 - K * x) = c ↔ x = 2 / (3 * K))) ∧
    (4 / (27 * K ^ 2) < c → ∀ x, 0 < x → x ^ 2 * (1 - K * x) ≠ c) := by
  set xs := 2 / (3 * K) with hxs
  have hxs0 : 0 < xs := by positivity
  have h3K : 3 * K * xs = 2 := by rw [hxs]; field_simp
  have hφxs : xs ^ 2 * (1 - K * xs) = 4 / (27 * K ^ 2) := by
    rw [hxs]
    field_simp
    ring
  have hle : ∀ x, 0 ≤ x → x ≠ xs → x ^ 2 * (1 - K * x) < 4 / (27 * K ^ 2) := by
    intro x hx hne
    rw [← hφxs]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact cubic_lt_of_lt_of_le hx hlt h3K.le
    · exact cubic_lt_of_le_of_lt hK h3K.ge hgt
  refine ⟨fun hlt => ?_, fun heq x hx => ⟨fun hx' => ?_, fun hx' => ?_⟩,
    fun hgt x hx hx' => ?_⟩
  · have hcont : Continuous fun x : ℝ => x ^ 2 * (1 - K * x) := by fun_prop
    have hm1 : c ∈ Ioo ((fun x : ℝ => x ^ 2 * (1 - K * x)) 0)
        ((fun x : ℝ => x ^ 2 * (1 - K * x)) xs) := by
      simp only [Set.mem_Ioo]
      rw [hφxs]
      exact ⟨by simpa using hc, hlt⟩
    obtain ⟨a, ⟨ha0, haxs⟩, hfa⟩ := intermediate_value_Ioo hxs0.le hcont.continuousOn hm1
    have hxsK : xs ≤ 1 / K := by
      rw [hxs, div_le_div_iff₀ (by positivity) hK]
      linarith
    have hm2 : c ∈ Ioo ((fun x : ℝ => x ^ 2 * (1 - K * x)) (1 / K))
        ((fun x : ℝ => x ^ 2 * (1 - K * x)) xs) := by
      simp only [Set.mem_Ioo]
      rw [hφxs]
      refine ⟨?_, hlt⟩
      have : (1 / K) ^ 2 * (1 - K * (1 / K)) = 0 := by
        field_simp
        ring
      rw [this]
      exact hc
    obtain ⟨b, ⟨hxsb, -⟩, hfb⟩ := intermediate_value_Ioo' hxsK hcont.continuousOn hm2
    simp only at hfa hfb
    have h3a : 3 * K * a < 2 := by
      have := mul_lt_mul_of_pos_left haxs (by positivity : (0 : ℝ) < 3 * K)
      linarith
    have h3b : 2 < 3 * K * b := by
      have := mul_lt_mul_of_pos_left hxsb (by positivity : (0 : ℝ) < 3 * K)
      linarith
    refine ⟨a, b, ha0, h3a, h3b, hfa, hfb, fun x hx hfx => ?_⟩
    rcases le_or_gt x xs with hxle | hxgt
    · left
      have h3x : 3 * K * x ≤ 2 := by
        have := mul_le_mul_of_nonneg_left hxle (by positivity : (0 : ℝ) ≤ 3 * K)
        linarith
      rcases lt_trichotomy x a with h' | h' | h'
      · exact absurd (hfx.trans hfa.symm) (cubic_lt_of_lt_of_le hx.le h' h3a.le).ne
      · exact h'
      · exact absurd (hfa.trans hfx.symm) (cubic_lt_of_lt_of_le ha0.le h' h3x).ne
    · right
      have h3x : 2 ≤ 3 * K * x := by
        have := mul_lt_mul_of_pos_left hxgt (by positivity : (0 : ℝ) < 3 * K)
        linarith
      rcases lt_trichotomy x b with h' | h' | h'
      · exact absurd (hfb.trans hfx.symm) (cubic_lt_of_le_of_lt hK h3x h').ne
      · exact h'
      · exact absurd (hfx.trans hfb.symm) (cubic_lt_of_le_of_lt hK h3b.le h').ne
  · by_contra hne
    exact absurd (hx'.trans heq) (hle x hx.le hne).ne
  · rw [hx', hφxs, heq]
  · rcases eq_or_ne x xs with h' | h'
    · rw [h', hφxs] at hx'
      linarith
    · linarith [hle x hx.le h']

-- The equilibria of the weak-Allee model in the closed positive quadrant: the origin, and the
-- states `(f, μ f)` with `f > 0` and `f² (1 - (1 + μ) f) = (1 - s) / ((1 - r) α)`.
private theorem alleeField_mem_iff {r α h s : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hα : 0 < α)
    (hh : -1 < h) (hs : s < 1) (f m : ℝ) :
    (0 ≤ f ∧ 0 ≤ m ∧ alleeField r α h s (f, m) = 0) ↔ (f = 0 ∧ m = 0) ∨
      (0 < f ∧ m = (1 - r) * (1 + h) / (r * (1 - s)) * f ∧
        f ^ 2 * (1 - (1 + (1 - r) * (1 + h) / (r * (1 - s))) * f) = (1 - s) / ((1 - r) * α)) := by
  have h1s : 0 < 1 - s := by linarith
  have h1r : 0 < 1 - r := by linarith
  have h1h : 0 < 1 + h := by linarith
  constructor
  · rintro ⟨hf, hm, heq⟩
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only [alleeField, Prod.fst_zero, Prod.snd_zero] at h1 h2
    rcases hf.eq_or_lt with hf0 | hf0
    · subst hf0
      refine Or.inl ⟨rfl, ?_⟩
      have : (s - 1) * m = 0 := by linear_combination h2
      exact (mul_eq_zero.1 this).resolve_left (by linarith)
    rcases hm.eq_or_lt with hm0 | hm0
    · subst hm0
      have : (1 + h) * f = 0 := by linear_combination -h1
      exact absurd ((mul_eq_zero.1 this).resolve_left h1h.ne') hf0.ne'
    right
    obtain ⟨e1, e2⟩ := (alleeField_eq_zero_iff_of_pos hr1 hf0 hm0).1 heq
    have hmμ : m = (1 - r) * (1 + h) / (r * (1 - s)) * f := by
      field_simp
      linarith
    refine ⟨hf0, hmμ, ?_⟩
    rw [eq_div_iff (by positivity)]
    rw [hmμ] at e2
    field_simp at e2 ⊢
    linear_combination e2
  · rintro (⟨rfl, rfl⟩ | ⟨hf0, hmμ, hφc⟩)
    · simp [alleeField]
    have hm0 : 0 < m := by rw [hmμ]; positivity
    refine ⟨hf0.le, hm0.le, (alleeField_eq_zero_iff_of_pos hr1 hf0 hm0).2 ⟨?_, ?_⟩⟩
    · rw [hmμ]
      field_simp
    · rw [eq_div_iff (by positivity)] at hφc
      rw [hmμ]
      field_simp at hφc ⊢
      linear_combination hφc

-- The sign of `h* - h` is that of `4 / (27 K²) - c`, with `K = 1 + μ` and
-- `c = (1 - s) / ((1 - r) α)`.
private theorem criticalHarvest_sign {r α h s : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hα : 0 < α)
    (hh : -1 < h) (hs : s < 1) :
    (h < criticalHarvest r α s ↔ (1 - s) / ((1 - r) * α) <
        4 / (27 * (1 + (1 - r) * (1 + h) / (r * (1 - s))) ^ 2)) ∧
      (h = criticalHarvest r α s ↔ (1 - s) / ((1 - r) * α) =
        4 / (27 * (1 + (1 - r) * (1 + h) / (r * (1 - s))) ^ 2)) := by
  have h1s : 0 < 1 - s := by linarith
  have h1r : 0 < 1 - r := by linarith
  have h1h : 0 < 1 + h := by linarith
  set K := 1 + (1 - r) * (1 + h) / (r * (1 - s)) with hKdef
  have hK : 0 < K := by positivity
  set X := 4 * α * (1 - r) * (1 - s) / 27 with hXdef
  have hX : 0 < X := by positivity
  set P := r * (1 - s) + (1 - r) * (1 + h) with hPdef
  have hP : 0 < P := by positivity
  have hPK : P = r * (1 - s) * K := by
    rw [hPdef, hKdef]
    field_simp
  set D := 4 * α * (1 - r) / 27 - (1 - s) * K ^ 2 with hDdef
  have hq : 0 < K ^ 2 * (1 - r) * α := by positivity
  have hφD : 4 / (27 * K ^ 2) - (1 - s) / ((1 - r) * α) = D / (K ^ 2 * (1 - r) * α) := by
    rw [hDdef]
    field_simp
  have hS := Real.sq_sqrt hX.le
  have hpos : 0 < r * Real.sqrt X + P := by positivity
  have hp : 0 < (1 - r) * (r * Real.sqrt X + P) := by positivity
  have hRP : criticalHarvest r α s - h =
      r ^ 2 * (1 - s) * D / ((1 - r) * (r * Real.sqrt X + P)) := by
    rw [criticalHarvest, ← hXdef, eq_div_iff hp.ne']
    have e : r ^ 2 * (1 - s) * D = r ^ 2 * Real.sqrt X ^ 2 - P ^ 2 := by
      rw [hS, hPK, hDdef, hXdef]
      ring
    rw [e]
    field_simp
    rw [hPdef]
    ring
  have hr2 : 0 < r ^ 2 * (1 - s) := by positivity
  have hA : h < criticalHarvest r α s ↔ 0 < D := by
    rw [← sub_pos, hRP, div_pos_iff_of_pos_right hp]
    exact ⟨fun hD => pos_of_mul_pos_right hD hr2.le, fun hD => mul_pos hr2 hD⟩
  have hB : (1 - s) / ((1 - r) * α) < 4 / (27 * K ^ 2) ↔ 0 < D := by
    rw [← sub_pos, hφD, div_pos_iff_of_pos_right hq]
  have hA' : h = criticalHarvest r α s ↔ D = 0 := by
    constructor
    · intro he
      have h0 : criticalHarvest r α s - h = 0 := sub_eq_zero.2 he.symm
      rw [hRP, div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · exact (mul_eq_zero.1 h0).resolve_left hr2.ne'
      · exact absurd h0 hp.ne'
    · intro hD
      have h0 := hRP
      rw [hD, mul_zero, zero_div, sub_eq_zero] at h0
      exact h0.symm
  have hB' : (1 - s) / ((1 - r) * α) = 4 / (27 * K ^ 2) ↔ D = 0 := by
    constructor
    · intro he
      have h0 := hφD
      rw [he, sub_self, eq_comm, div_eq_zero_iff] at h0
      exact h0.resolve_right hq.ne'
    · intro hD
      have h0 := hφD
      rw [hD, zero_div, sub_eq_zero] at h0
      exact h0.symm
  exact ⟨hA.trans hB.symm, hA'.trans hB'.symm⟩

/-- **Saddle-node of the interior equilibria of the FHMS model with a weak Allee effect.** Let
$0 < r < 1$ (female birth fraction), $\alpha > 0$ (mating rate), $h > -1$ (harvesting rate) and
$s < 1$ (stocking rate), let $\mu = (1 - r)(1 + h) / (r (1 - s))$, let
$h^* = (r \sqrt{4 \alpha (1 - r)(1 - s) / 27} - r (1 - s)) / (1 - r) - 1$, and let $E$ be the
set of equilibria $(f, m)$ with $f, m \ge 0$ of
$f' = r \alpha f^2 m (1 - f - m) - (1 + h) f$, $m' = (1 - r) \alpha f^2 m (1 - f - m) + (s - 1) m$,
with Jacobian matrix $J(f, m)$.

1. If $h < h^*$, then $E = \{(0, 0), E_2, E_1\}$ for two equilibria $E_i = (f_i, \mu f_i)$ with
   $0 < f_2 < f_1$, where $\det J(E_2) < 0$ ($E_2$ is a saddle) and $\det J(E_1) > 0$.
2. If $h = h^*$, then $E = \{(0, 0), E^*\}$ with
   $E^* = (2 / (3 (1 + \mu)),\ 2 \mu / (3 (1 + \mu)))$, and $\det J(E^*) = 0$.
3. If $h > h^*$, then $E = \{(0, 0)\}$: the extinction state is the only equilibrium with
   $f, m \ge 0$.

Source: [E. Takyi, J. Bhattacharyya, R. D. Parshad and M. A. Beauregard, *Mimicking the TYC
strategy: Weak Allee effects, and a nonhyperbolic extinction boundary* (§3.1, item (ii) and
Lemma 9; App. B.2)][takyi2020mimicking], which describes the interior equilibria as $(f, \mu f)$
with $f$ a positive root of a cubic, states that the invader is eliminated through a saddle-node
bifurcation as $h$ increases through $h^*$, and locates the double root at $f = 2 / (3 (1 + \mu))$.
The closed form of $h^*$, the equilibrium counts and the signs of the determinants are derived
here. -/
theorem alleeField_saddleNode {r α h s : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hα : 0 < α)
    (hh : -1 < h) (hs : s < 1) :
    let μ := (1 - r) * (1 + h) / (r * (1 - s))
    let E := {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ alleeField r α h s z = 0}
    (h < criticalHarvest r α s → ∃ z₂ z₁ : ℝ × ℝ, E = {0, z₂, z₁} ∧ 0 < z₂.1 ∧ z₂.1 < z₁.1 ∧
        z₂.2 = μ * z₂.1 ∧ z₁.2 = μ * z₁.1 ∧
        (alleeJacobian r α h s z₂).det < 0 ∧ 0 < (alleeJacobian r α h s z₁).det) ∧
      (h = criticalHarvest r α s → E = {0, (2 / (3 * (1 + μ)), 2 * μ / (3 * (1 + μ)))} ∧
        (alleeJacobian r α h s (2 / (3 * (1 + μ)), 2 * μ / (3 * (1 + μ)))).det = 0) ∧
      (criticalHarvest r α s < h → E = {0}) := by
  intro μ E
  have h1s : 0 < 1 - s := by linarith
  have h1r : 0 < 1 - r := by linarith
  have h1h : 0 < 1 + h := by linarith
  have hμ : 0 < μ := by positivity
  have hK : 0 < 1 + μ := by linarith
  have hc : 0 < (1 - s) / ((1 - r) * α) := by positivity
  obtain ⟨hs1, hs2⟩ := criticalHarvest_sign hr0 hr1 hα hh hs
  obtain ⟨hr1', hr2', hr3'⟩ := cubic_roots hK hc
  have hmem : ∀ f m : ℝ, (f, m) ∈ E ↔ (f = 0 ∧ m = 0) ∨
      (0 < f ∧ m = μ * f ∧ f ^ 2 * (1 - (1 + μ) * f) = (1 - s) / ((1 - r) * α)) :=
    fun f m => alleeField_mem_iff hr0 hr1 hα hh hs f m
  -- The determinant at an interior equilibrium `(x, μ x)`.
  have hdet : ∀ x, 0 < x → x ^ 2 * (1 - (1 + μ) * x) = (1 - s) / ((1 - r) * α) →
      0 < 1 - (1 + μ) * x ∧ (alleeJacobian r α h s (x, μ * x)).det =
        -(r * (1 - r) * α ^ 2 * x ^ 3 * (μ * x) * (1 - (1 + μ) * x) *
          (2 - 3 * (1 + μ) * x)) := by
    intro x hx hφx
    have hm' := (hmem x (μ * x)).2 (Or.inr ⟨hx, rfl, hφx⟩)
    refine ⟨?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      have : x ^ 2 * (1 - (1 + μ) * x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hcon
      linarith
    · rw [alleeJacobian_det_of_steady hx (by positivity) hm'.2.2]
      ring
  refine ⟨fun hlt => ?_, fun heq => ?_, fun hgt => ?_⟩
  · obtain ⟨a, b, ha0, h3a, h3b, hfa, hfb, huniq⟩ := hr1' (hs1.1 hlt)
    have hb0 : 0 < b := by
      by_contra hcon
      push Not at hcon
      have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 3 * (1 + μ)) hcon
      linarith
    have hab : a < b := by
      by_contra hcon
      push Not at hcon
      have := mul_le_mul_of_nonneg_left hcon (by positivity : (0 : ℝ) ≤ 3 * (1 + μ))
      linarith
    refine ⟨(a, μ * a), (b, μ * b), ?_, ha0, hab, rfl, rfl, ?_, ?_⟩
    · ext ⟨f, m⟩
      rw [hmem]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_eq_zero, Prod.mk.injEq]
      constructor
      · rintro (h0 | ⟨hf0, hmμ, hφf⟩)
        · exact Or.inl h0
        rcases huniq f hf0 hφf with rfl | rfl
        · exact Or.inr (Or.inl ⟨rfl, hmμ⟩)
        · exact Or.inr (Or.inr ⟨rfl, hmμ⟩)
      · rintro (h0 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨ha0, rfl, hfa⟩
        · exact Or.inr ⟨hb0, rfl, hfb⟩
    · obtain ⟨h1, hd⟩ := hdet a ha0 hfa
      rw [hd]
      have h2 : 0 < 2 - 3 * (1 + μ) * a := by linarith
      have : 0 < r * (1 - r) * α ^ 2 * a ^ 3 * (μ * a) * (1 - (1 + μ) * a) *
          (2 - 3 * (1 + μ) * a) := by positivity
      linarith
    · obtain ⟨h1, hd⟩ := hdet b hb0 hfb
      rw [hd]
      have h2 : 0 < -(2 - 3 * (1 + μ) * b) := by linarith
      have : 0 < r * (1 - r) * α ^ 2 * b ^ 3 * (μ * b) * (1 - (1 + μ) * b) *
          -(2 - 3 * (1 + μ) * b) := by positivity
      linarith
  · have hroot := hr2' (hs2.1 heq)
    have hx0 : 0 < 2 / (3 * (1 + μ)) := by positivity
    have hφx : (2 / (3 * (1 + μ))) ^ 2 * (1 - (1 + μ) * (2 / (3 * (1 + μ)))) =
        (1 - s) / ((1 - r) * α) := (hroot _ hx0).2 rfl
    have hpt : ((2 / (3 * (1 + μ)), 2 * μ / (3 * (1 + μ))) : ℝ × ℝ) =
        (2 / (3 * (1 + μ)), μ * (2 / (3 * (1 + μ)))) := by
      ext
      · rfl
      · simp only
        ring
    rw [hpt]
    refine ⟨?_, ?_⟩
    · ext ⟨f, m⟩
      rw [hmem]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_eq_zero, Prod.mk.injEq]
      constructor
      · rintro (h0 | ⟨hf0, hmμ, hφf⟩)
        · exact Or.inl h0
        have hfx := (hroot f hf0).1 hφf
        subst hfx
        exact Or.inr ⟨rfl, hmμ⟩
      · rintro (h0 | ⟨rfl, rfl⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨hx0, rfl, hφx⟩
    · rw [(hdet _ hx0 hφx).2]
      have : 2 - 3 * (1 + μ) * (2 / (3 * (1 + μ))) = 0 := by
        field_simp
        ring
      rw [this]
      ring
  · have hnone := hr3' (by
      rcases lt_trichotomy ((1 - s) / ((1 - r) * α))
          (4 / (27 * (1 + μ) ^ 2)) with h' | h' | h'
      · exact absurd (hs1.2 h') (not_lt.2 hgt.le)
      · exact absurd (hs2.2 h') hgt.ne'
      · exact h')
    ext ⟨f, m⟩
    rw [hmem]
    simp only [Set.mem_singleton_iff, Prod.mk_eq_zero]
    constructor
    · rintro (h0 | ⟨hf0, -, hφf⟩)
      · exact h0
      · exact absurd hφf (hnone f hf0)
    · exact Or.inl

end Domains.Biology.PopulationDynamics.FemaleHarvestingMaleStocking
