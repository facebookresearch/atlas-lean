/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.Normed.Algebra.MatrixExponentialIntertwining
import MathlibExt.Analysis.ODE.CompactIntervalDuhamel

/-!
# First variation and sufficiency for the finite-horizon linear-quadratic problem

For a horizon `T > 0`, the linear control system `ẋ = A x + B u` on `[0, T]` with real matrices,
controls that are continuous on `[0, T]` and one fixed initial state `x_u(0) = x₀` shared by every
control, and the cost
`J(u) = ½ ∫₀ᵀ (x_uᵀ Q x_u + uᵀ R u) dt + ½ x_u(T)ᵀ Q_T x_u(T)` with symmetric `Q`, `Q_T` and `R`,
`linear_quadratic_first_variation_and_sufficiency` proves the exact increment of `J` in terms of
the adjoint `λ_u` (`λ̇ = -Aᵀ λ - Q x_u`, `λ_u(T) = Q_T x_u(T)`), the first variation of `J`, the
condition `R u + Bᵀ λ_u = 0` on `[0, T]` satisfied by a minimizer over continuous controls, and,
when `Q` and `Q_T` are positive semidefinite and `R` is positive definite, that this condition makes
`u` a minimizer that is unique up to agreement on `[0, T]`: every control that differs from `u`
somewhere on `[0, T]` costs strictly more, while changing `u` only outside `[0, T]` leaves the
cost unchanged. The state and the adjoint are any maps that solve their equations on `[0, T]`, every
state starting from the same `x₀`.
The formula for the state increment comes from variation of constants on a compact interval,
`MathlibExt.Analysis.ODE.variation_of_constants_on_Icc`, through `Matrix.exp_to_clm`, which
identifies the operator exponential of a matrix with its matrix exponential.

## References

* [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed.,
  Texts in Applied Mathematics 6, Springer, 1998
  (Section 9.2: Theorem 43, p. 403, and Exercise 9.2.12, p. 408)][sontag1998mathematical]
-/

public section

open Matrix MeasureTheory Set

namespace MathlibExt.Analysis.Control

/-- The product rule for the dot product of two curves in `Fin k → ℝ`. -/
private theorem hasDerivWithinAt_dotProduct {k : ℕ} {f g : ℝ → Fin k → ℝ} {f' g' : Fin k → ℝ}
    {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' s t) (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun r ↦ f r ⬝ᵥ g r) (f' ⬝ᵥ g t + f t ⬝ᵥ g') s t := by
  have h := HasDerivWithinAt.sum (u := Finset.univ) fun i _ ↦
    (hasDerivWithinAt_pi.1 hf i).mul (hasDerivWithinAt_pi.1 hg i)
  convert h using 1
  · ext r
    simp [dotProduct]
  · simp [dotProduct, Finset.sum_add_distrib]

/-- Integration by parts for the dot product of two curves differentiable within `[0, T]`, where
`0 ≤ T`, when the derivative of their dot product is interval integrable over `[0, T]`;
differentiability alone does not give that integrability. -/
private theorem integral_deriv_dotProduct {k : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f g f' g' : ℝ → Fin k → ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t)
    (hg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (g' t) (Icc 0 T) t)
    (hint : IntervalIntegrable (fun t ↦ f' t ⬝ᵥ g t + f t ⬝ᵥ g' t) volume 0 T) :
    ∫ t in (0 : ℝ)..T, (f' t ⬝ᵥ g t + f t ⬝ᵥ g' t) = f T ⬝ᵥ g T - f 0 ⬝ᵥ g 0 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
  · intro t ht
    exact (hasDerivWithinAt_dotProduct (hf t ht) (hg t ht)).continuousWithinAt
  · intro t ht
    exact (hasDerivWithinAt_dotProduct (hf t (Ioo_subset_Icc_self ht))
      (hg t (Ioo_subset_Icc_self ht))).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  · exact hint

/-- A function that is continuous and nonnegative on `[0, T]`, `T > 0`, with zero integral over
`[0, T]` vanishes on `[0, T]`. -/
private theorem eqOn_zero_of_integral_Icc_eq_zero {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : ContinuousOn f (Icc 0 T)) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (h : ∫ t in (0 : ℝ)..T, f t = 0) : ∀ t ∈ Icc 0 T, f t = 0 := by
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hnn t (Ioc_subset_Icc_self ht))
    (hf.intervalIntegrable_of_Icc hT.le)).1 h
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae
  exact Measure.eqOn_Icc_of_ae_eq volume hT.ne hae hf continuousOn_const

private theorem transpose_mulVec_dotProduct {j k : ℕ} (M : Matrix (Fin j) (Fin k) ℝ)
    (a : Fin j → ℝ) (b : Fin k → ℝ) : (Mᵀ *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (M *ᵥ b) := by
  rw [dotProduct_comm, dotProduct_transpose_mulVec]

private theorem mulVec_dotProduct_of_isSymm {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsSymm) (a b : Fin k → ℝ) : (M *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (M *ᵥ b) := by
  rw [dotProduct_comm, hM.dotProduct_mulVec_comm]

private theorem dotProduct_mulVec_add_add {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsSymm) (a b : Fin k → ℝ) :
    (a + b) ⬝ᵥ (M *ᵥ (a + b)) = a ⬝ᵥ (M *ᵥ a) + 2 * (a ⬝ᵥ (M *ᵥ b)) + b ⬝ᵥ (M *ᵥ b) := by
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    hM.dotProduct_mulVec_comm (x := b)]
  ring

private theorem dotProduct_mulVec_smul_smul {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (c : ℝ)
    (a : Fin k → ℝ) : (c • a) ⬝ᵥ (M *ᵥ (c • a)) = c ^ 2 * (a ⬝ᵥ (M *ᵥ a)) := by
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- For `0 ≤ T` and a forcing `v` that is continuous on `[0, T]`, a curve that solves
`ḋ = A d + B v` within `[0, T]` with `d(0) = 0` is `d(t) = ∫₀ᵗ e^{(t - s)A} B v(s) ds` on
`[0, T]`. -/
private theorem eq_integral_exp_of_hasDerivWithinAt {k j : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin k) (Fin j) ℝ) {v : ℝ → Fin j → ℝ}
    (hv : ContinuousOn v (Icc 0 T)) {d : ℝ → Fin k → ℝ} (h0 : d 0 = 0)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt d (A *ᵥ d t + B *ᵥ v t) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, d t = ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ v s) := by
  intro t ht
  obtain ⟨-, -, huniq, -⟩ := MathlibExt.Analysis.ODE.variation_of_constants_on_Icc
    (LinearMap.toContinuousLinearMap (Matrix.toLin' A))
    (LinearMap.toContinuousLinearMap (Matrix.toLin' B)) hT v hv 0
  rw [huniq d h0 (fun _ s hs ↦ hd s hs) ht]
  simp only [sub_zero, map_zero, zero_add, Matrix.exp_to_clm,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]

/-- The exact increment of the cost, for curves `x`, `y` and `λ` solving the state equations
for the controls `u` and `u + v` from a common initial state, and the adjoint equation along
`x`, within `[0, T]`. -/
private theorem cost_increment {k j : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {A : Matrix (Fin k) (Fin k) ℝ} {B : Matrix (Fin k) (Fin j) ℝ}
    {Q QT : Matrix (Fin k) (Fin k) ℝ} {R : Matrix (Fin j) (Fin j) ℝ}
    (hQ : Q.IsSymm) (hQT : QT.IsSymm) (hR : R.IsSymm)
    {u v : ℝ → Fin j → ℝ} (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    {x y lam : ℝ → Fin k → ℝ} (h0 : y 0 = x 0)
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (A *ᵥ x t + B *ᵥ u t) (Icc 0 T) t)
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (A *ᵥ y t + B *ᵥ (u + v) t) (Icc 0 T) t)
    (hlamT : lam T = QT *ᵥ x T)
    (hlam : ∀ t ∈ Icc 0 T, HasDerivWithinAt lam (-(Aᵀ *ᵥ lam t) - Q *ᵥ x t) (Icc 0 T) t) :
    (1 / 2) * (∫ t in (0 : ℝ)..T, (y t ⬝ᵥ (Q *ᵥ y t) + (u + v) t ⬝ᵥ (R *ᵥ (u + v) t))) +
        (1 / 2) * (y T ⬝ᵥ (QT *ᵥ y T)) -
      ((1 / 2) * (∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) +
        (1 / 2) * (x T ⬝ᵥ (QT *ᵥ x T))) =
    (∫ t in (0 : ℝ)..T, (R *ᵥ u t + Bᵀ *ᵥ lam t) ⬝ᵥ v t) +
      (1 / 2) * ((∫ t in (0 : ℝ)..T, ((y - x) t ⬝ᵥ (Q *ᵥ (y - x) t) + v t ⬝ᵥ (R *ᵥ v t))) +
        (y - x) T ⬝ᵥ (QT *ᵥ (y - x) T)) := by
  set d := y - x
  have hxc : ContinuousOn x (Icc 0 T) := fun t ht ↦ (hx t ht).continuousWithinAt
  have hyc : ContinuousOn y (Icc 0 T) := fun t ht ↦ (hy t ht).continuousWithinAt
  have hlc : ContinuousOn lam (Icc 0 T) := fun t ht ↦ (hlam t ht).continuousWithinAt
  have hdc : ContinuousOn d (Icc 0 T) := hyc.sub hxc
  have huv : ContinuousOn (u + v) (Icc 0 T) := hu.add hv
  have hyd (t : ℝ) : y t = x t + d t := by simp [d]
  have hd0 : d 0 = 0 := by simp [d, h0]
  have hdd : ∀ t ∈ Icc 0 T, HasDerivWithinAt d (A *ᵥ d t + B *ᵥ v t) (Icc 0 T) t := by
    intro t ht
    convert (hy t ht).sub (hx t ht) using 1
    simp only [d, Pi.sub_apply, Pi.add_apply, Matrix.mulVec_sub, Matrix.mulVec_add]
    abel
  have ii (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 T)) : IntervalIntegrable f volume 0 T :=
    hf.intervalIntegrable_of_Icc hT
  -- The running cost of `u + v` minus that of `u`: a linear part and a quadratic part.
  have E1 : (∫ t in (0 : ℝ)..T, (y t ⬝ᵥ (Q *ᵥ y t) + (u + v) t ⬝ᵥ (R *ᵥ (u + v) t))) -
      (∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) =
      2 * (∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ d t) + u t ⬝ᵥ (R *ᵥ v t))) +
        ∫ t in (0 : ℝ)..T, (d t ⬝ᵥ (Q *ᵥ d t) + v t ⬝ᵥ (R *ᵥ v t)) := by
    rw [← intervalIntegral.integral_sub (ii _ (by fun_prop)) (ii _ (by fun_prop)),
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop))]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [hyd t, Pi.add_apply, dotProduct_mulVec_add_add hQ, dotProduct_mulVec_add_add hR]
    ring
  -- The terminal cost of `u + v` minus that of `u`, with `Q_T x(T) = λ(T)`.
  have E2 : y T ⬝ᵥ (QT *ᵥ y T) - x T ⬝ᵥ (QT *ᵥ x T) =
      2 * (lam T ⬝ᵥ d T) + d T ⬝ᵥ (QT *ᵥ d T) := by
    rw [hyd T, dotProduct_mulVec_add_add hQT, hlamT, mulVec_dotProduct_of_isSymm hQT]
    ring
  -- Integration by parts of `λ ⬝ d`, using `d(0) = 0`.
  have E3 : ∫ t in (0 : ℝ)..T,
      ((-(Aᵀ *ᵥ lam t) - Q *ᵥ x t) ⬝ᵥ d t + lam t ⬝ᵥ (A *ᵥ d t + B *ᵥ v t)) =
      lam T ⬝ᵥ d T := by
    rw [integral_deriv_dotProduct hT hlam hdd, hd0, dotProduct_zero, sub_zero]
    exact ii _ (by fun_prop)
  have E4 : ∫ t in (0 : ℝ)..T, (R *ᵥ u t + Bᵀ *ᵥ lam t) ⬝ᵥ v t =
      (∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ d t) + u t ⬝ᵥ (R *ᵥ v t))) + lam T ⬝ᵥ d T := by
    rw [← E3, ← intervalIntegral.integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop))]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [add_dotProduct, dotProduct_add, neg_dotProduct, sub_dotProduct,
      transpose_mulVec_dotProduct, mulVec_dotProduct_of_isSymm hQ, mulVec_dotProduct_of_isSymm hR]
    ring
  rw [E4]
  linear_combination (1 / 2 : ℝ) * E1 + (1 / 2 : ℝ) * E2

/-- **First variation and sufficiency for the finite-horizon linear-quadratic problem.** Let
$T > 0$, let $A \in \mathbb{R}^{n \times n}$ and $B \in \mathbb{R}^{n \times m}$, let
$Q, Q_T \in \mathbb{R}^{n \times n}$ and $R \in \mathbb{R}^{m \times m}$ be symmetric, and let
$x_0 \in \mathbb{R}^n$. A control is a function $u : \mathbb{R} \to \mathbb{R}^m$ that is
continuous on $[0, T]$, and $\mathcal{U}$ is the set of controls. Let $u \mapsto x_u$ and
$u \mapsto \lambda_u$ be any maps such that, for every control $u$, $x_u$ solves
$\dot x = A x + B u$ on $[0, T]$ with $x_u(0) = x_0$, and $\lambda_u$ solves
$\dot\lambda = -A^\top \lambda - Q x_u$ on $[0, T]$ with $\lambda_u(T) = Q_T x_u(T)$; a curve
solves an equation on $[0, T]$ when it has the stated derivative within $[0, T]$ (one-sided at
the endpoints) at every point of $[0, T]$. Let

$$J(u) = \frac12 \int_0^T \big(x_u(t)^\top Q\, x_u(t) + u(t)^\top R\, u(t)\big)\, dt +
\frac12 x_u(T)^\top Q_T\, x_u(T),$$

and for controls $u$ and $v$ let $\delta x = x_{u+v} - x_u$. Then, for all controls $u$ and
$v$, $\delta x(0) = 0$, $\delta x$ has derivative $A\,\delta x(t) + B v(t)$ within $[0, T]$ at
every $t \in [0, T]$, and $\delta x(t) = \int_0^t e^{(t - s)A} B v(s)\, ds$ for every
$t \in [0, T]$. Moreover:

* **Exact increment.** For all controls $u$ and $v$,

    $$J(u + v) - J(u) = \int_0^T \big(R u + B^\top \lambda_u\big)^\top v\, dt +
    \frac12 \Big[\int_0^T \big(\delta x^\top Q\, \delta x + v^\top R\, v\big)\, dt +
    \delta x(T)^\top Q_T\, \delta x(T)\Big].$$

* **First variation.** For all controls $u$ and $v$, the function
  $\varepsilon \mapsto J(u + \varepsilon v)$ on $\mathbb{R}$ is differentiable at $0$ with
  derivative $\int_0^T (R u + B^\top \lambda_u)^\top v\, dt$.
* **Necessity.** If a control $u$ minimizes $J$ on $\mathcal{U}$, that is $J(u) \le J(w)$ for
  every $w \in \mathcal{U}$, then $R u(t) + B^\top \lambda_u(t) = 0$ for every $t \in [0, T]$.
* **Sufficiency and uniqueness.** If $u$ is a control, $Q$ and $Q_T$ are positive
  semidefinite, $R$ is positive definite and $R u(t) + B^\top \lambda_u(t) = 0$ for every
  $t \in [0, T]$, then $J(u) < J(w)$ for every $w \in \mathcal{U}$ that differs from $u$ at
  some point of $[0, T]$; so $u$ minimizes $J$ on $\mathcal{U}$, and every
  $w \in \mathcal{U}$ that minimizes $J$ on $\mathcal{U}$ agrees with $u$ on $[0, T]$.

Source: [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
2nd ed., Texts in Applied Mathematics 6, Springer, 1998
(Section 9.2: Theorem 43, p. 403, and Exercise 9.2.12, p. 408)][sontag1998mathematical].
Theorem 43 is the necessary condition for optimal controls, in which the adjoint solves
$\dot\lambda = -\nu_0 q_x^\top - A^\top\lambda$ with a final value given by the terminal cost and
$\partial H/\partial u = 0$ almost everywhere; Exercise 9.2.12 is its specialization to
$\dot x = Ax + Bu$ with costs $u^\top R u + x^\top Q x$ and $x^\top S x$, $Q, S \succeq 0$,
$R \succ 0$. Sontag's costs carry no factor $\frac12$, so his adjoint is twice the one used here.
The exact increment identity, the first variation, the sufficiency and uniqueness argument and
the restriction to continuous controls are derived here. -/
theorem linear_quadratic_first_variation_and_sufficiency {n m : ℕ} {T : ℝ} (hT : 0 < T)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q QT : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.IsSymm) (hQT : QT.IsSymm) (hR : R.IsSymm) (x₀ : Fin n → ℝ)
    (x : (ℝ → Fin m → ℝ) → ℝ → Fin n → ℝ)
    (hx : ∀ u : ℝ → Fin m → ℝ, ContinuousOn u (Icc 0 T) → x u 0 = x₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (x u) (A *ᵥ x u t + B *ᵥ u t) (Icc 0 T) t)
    (lam : (ℝ → Fin m → ℝ) → ℝ → Fin n → ℝ)
    (hlam : ∀ u : ℝ → Fin m → ℝ, ContinuousOn u (Icc 0 T) → lam u T = QT *ᵥ x u T ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (lam u) (-(Aᵀ *ᵥ lam u t) - Q *ᵥ x u t) (Icc 0 T) t) :
    let 𝒰 : Set (ℝ → Fin m → ℝ) := {u | ContinuousOn u (Icc 0 T)}
    let J : (ℝ → Fin m → ℝ) → ℝ := fun u ↦
      (1 / 2) * (∫ t in (0 : ℝ)..T, (x u t ⬝ᵥ (Q *ᵥ x u t) + u t ⬝ᵥ (R *ᵥ u t))) +
        (1 / 2) * (x u T ⬝ᵥ (QT *ᵥ x u T))
    (∀ u ∈ 𝒰, ∀ v ∈ 𝒰,
      let δx := x (u + v) - x u
      δx 0 = 0 ∧ (∀ t ∈ Icc 0 T, HasDerivWithinAt δx (A *ᵥ δx t + B *ᵥ v t) (Icc 0 T) t) ∧
        ∀ t ∈ Icc 0 T, δx t = ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ v s)) ∧
    (∀ u ∈ 𝒰, ∀ v ∈ 𝒰,
      let δx := x (u + v) - x u
      J (u + v) - J u = (∫ t in (0 : ℝ)..T, (R *ᵥ u t + Bᵀ *ᵥ lam u t) ⬝ᵥ v t) +
        (1 / 2) * ((∫ t in (0 : ℝ)..T, (δx t ⬝ᵥ (Q *ᵥ δx t) + v t ⬝ᵥ (R *ᵥ v t))) +
          δx T ⬝ᵥ (QT *ᵥ δx T))) ∧
    (∀ u ∈ 𝒰, ∀ v ∈ 𝒰, HasDerivAt (fun ε : ℝ ↦ J (u + ε • v))
      (∫ t in (0 : ℝ)..T, (R *ᵥ u t + Bᵀ *ᵥ lam u t) ⬝ᵥ v t) 0) ∧
    (∀ u ∈ 𝒰, IsMinOn J 𝒰 u → ∀ t ∈ Icc 0 T, R *ᵥ u t + Bᵀ *ᵥ lam u t = 0) ∧
    (∀ u ∈ 𝒰, Q.PosSemidef → QT.PosSemidef → R.PosDef →
      (∀ t ∈ Icc 0 T, R *ᵥ u t + Bᵀ *ᵥ lam u t = 0) →
      (∀ w ∈ 𝒰, ¬EqOn w u (Icc 0 T) → J u < J w) ∧
        IsMinOn J 𝒰 u ∧ ∀ w ∈ 𝒰, IsMinOn J 𝒰 w → EqOn w u (Icc 0 T)) := by
  intro 𝒰 J
  -- The state increment `x (u + v) - x u` solves `ḋ = A d + B v` with `d(0) = 0`.
  have hδ : ∀ u ∈ 𝒰, ∀ v ∈ 𝒰, (x (u + v) - x u) 0 = 0 ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (x (u + v) - x u)
        (A *ᵥ (x (u + v) - x u) t + B *ᵥ v t) (Icc 0 T) t := by
    intro u hu v hv
    have huv : u + v ∈ 𝒰 := ContinuousOn.add hu hv
    refine ⟨by simp [(hx _ huv).1, (hx u hu).1], fun t ht ↦ ?_⟩
    convert ((hx _ huv).2 t ht).sub ((hx u hu).2 t ht) using 1
    simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec_sub, Matrix.mulVec_add]
    abel
  have hform : ∀ u ∈ 𝒰, ∀ v ∈ 𝒰, ∀ t ∈ Icc 0 T, (x (u + v) - x u) t =
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ v s) :=
    fun u hu v hv ↦ eq_integral_exp_of_hasDerivWithinAt hT.le A B hv (hδ u hu v hv).1
      (hδ u hu v hv).2
  have hinc : ∀ u ∈ 𝒰, ∀ v ∈ 𝒰,
      J (u + v) - J u = (∫ t in (0 : ℝ)..T, (R *ᵥ u t + Bᵀ *ᵥ lam u t) ⬝ᵥ v t) +
        (1 / 2) * ((∫ t in (0 : ℝ)..T, ((x (u + v) - x u) t ⬝ᵥ (Q *ᵥ (x (u + v) - x u) t) +
          v t ⬝ᵥ (R *ᵥ v t))) + (x (u + v) - x u) T ⬝ᵥ (QT *ᵥ (x (u + v) - x u) T)) := by
    intro u hu v hv
    have huv : u + v ∈ 𝒰 := ContinuousOn.add hu hv
    exact cost_increment hT.le hQ hQT hR hu hv ((hx _ huv).1.trans (hx u hu).1.symm)
      (hx u hu).2 (hx _ huv).2 (hlam u hu).1 (hlam u hu).2
  -- `J (u + ε • v)` is a quadratic polynomial in `ε`, since the state increment is linear in `v`.
  have hderiv : ∀ u ∈ 𝒰, ∀ v ∈ 𝒰, HasDerivAt (fun ε : ℝ ↦ J (u + ε • v))
      (∫ t in (0 : ℝ)..T, (R *ᵥ u t + Bᵀ *ᵥ lam u t) ⬝ᵥ v t) 0 := by
    intro u hu v hv
    set c := ∫ t in (0 : ℝ)..T, (R *ᵥ u t + Bᵀ *ᵥ lam u t) ⬝ᵥ v t
    set d := x (u + v) - x u
    set K := (∫ t in (0 : ℝ)..T, (d t ⬝ᵥ (Q *ᵥ d t) + v t ⬝ᵥ (R *ᵥ v t))) +
      d T ⬝ᵥ (QT *ᵥ d T)
    have hJ (ε : ℝ) : J (u + ε • v) = J u + ε * c + ε ^ 2 * (K / 2) := by
      have hεv : ε • v ∈ 𝒰 := ContinuousOn.const_smul hv ε
      have hdε : ∀ t ∈ Icc 0 T, (x (u + ε • v) - x u) t = ε • d t := by
        intro t ht
        have hd1 : d t = ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ v s) :=
          hform u hu v hv t ht
        rw [hform u hu _ hεv t ht, hd1, ← intervalIntegral.integral_smul]
        congr 1
        ext s : 1
        simp only [Pi.smul_apply, Matrix.mulVec_smul]
      have h1 := hinc u hu (ε • v) hεv
      have h2 : ∫ t in (0 : ℝ)..T, (R *ᵥ u t + Bᵀ *ᵥ lam u t) ⬝ᵥ (ε • v) t = ε * c := by
        simp only [Pi.smul_apply, dotProduct_smul, smul_eq_mul]
        exact intervalIntegral.integral_const_mul ε _
      have h3 : ∫ t in (0 : ℝ)..T, ((x (u + ε • v) - x u) t ⬝ᵥ (Q *ᵥ (x (u + ε • v) - x u) t) +
          (ε • v) t ⬝ᵥ (R *ᵥ (ε • v) t)) =
          ε ^ 2 * ∫ t in (0 : ℝ)..T, (d t ⬝ᵥ (Q *ᵥ d t) + v t ⬝ᵥ (R *ᵥ v t)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hT.le] at ht
        simp only [hdε t ht, Pi.smul_apply, dotProduct_mulVec_smul_smul]
        ring
      have h4 : (x (u + ε • v) - x u) T ⬝ᵥ (QT *ᵥ (x (u + ε • v) - x u) T) =
          ε ^ 2 * (d T ⬝ᵥ (QT *ᵥ d T)) := by
        rw [hdε T (right_mem_Icc.2 hT.le), dotProduct_mulVec_smul_smul]
      rw [h2, h3, h4] at h1
      linear_combination h1
    have hpoly : HasDerivAt (fun ε : ℝ ↦ J u + ε * c + ε ^ 2 * (K / 2)) c 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).mul_const c).const_add (J u)).add
        ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (K / 2))
      convert h using 1
      · ext ε
        simp
      · simp
    rw [show (fun ε : ℝ ↦ J (u + ε • v)) = fun ε ↦ J u + ε * c + ε ^ 2 * (K / 2) from funext hJ]
    exact hpoly
  -- Necessity: vary `u` along `g = R u + Bᵀ λ_u`; the derivative `∫ g ⬝ g` must vanish.
  have hnec : ∀ u ∈ 𝒰, IsMinOn J 𝒰 u → ∀ t ∈ Icc 0 T, R *ᵥ u t + Bᵀ *ᵥ lam u t = 0 := by
    intro u hu hmin
    have hu' : ContinuousOn u (Icc 0 T) := hu
    have hlc : ContinuousOn (lam u) (Icc 0 T) :=
      fun t ht ↦ ((hlam u hu).2 t ht).continuousWithinAt
    set g : ℝ → Fin m → ℝ := fun t ↦ R *ᵥ u t + Bᵀ *ᵥ lam u t
    have hgc : ContinuousOn g (Icc 0 T) := by fun_prop
    have hloc : IsLocalMin (fun ε : ℝ ↦ J (u + ε • g)) 0 := by
      refine Filter.Eventually.of_forall fun ε ↦ ?_
      simpa using (isMinOn_iff.1 hmin) (u + ε • g) (hu'.add (hgc.const_smul ε))
    have h0 := hloc.hasDerivAt_eq_zero (hderiv u hu g hgc)
    have hgg := eqOn_zero_of_integral_Icc_eq_zero hT (f := fun t ↦ g t ⬝ᵥ g t) (by fun_prop)
      (fun t _ ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (g t i)) h0
    intro t ht
    exact dotProduct_self_eq_zero.1 (hgg t ht)
  -- Sufficiency: with the condition, the increment is its nonnegative quadratic part.
  have hsuff : ∀ u ∈ 𝒰, Q.PosSemidef → QT.PosSemidef → R.PosDef →
      (∀ t ∈ Icc 0 T, R *ᵥ u t + Bᵀ *ᵥ lam u t = 0) →
      (∀ w ∈ 𝒰, ¬EqOn w u (Icc 0 T) → J u < J w) ∧
        IsMinOn J 𝒰 u ∧ ∀ w ∈ 𝒰, IsMinOn J 𝒰 w → EqOn w u (Icc 0 T) := by
    intro u hu hQpsd hQTpsd hRpd hstat
    have hu' : ContinuousOn u (Icc 0 T) := hu
    have hxu : ContinuousOn (x u) (Icc 0 T) :=
      fun t ht ↦ ((hx u hu).2 t ht).continuousWithinAt
    have hQnn (a : Fin n → ℝ) : 0 ≤ a ⬝ᵥ (Q *ᵥ a) := by
      simpa using hQpsd.dotProduct_mulVec_nonneg a
    have hQTnn (a : Fin n → ℝ) : 0 ≤ a ⬝ᵥ (QT *ᵥ a) := by
      simpa using hQTpsd.dotProduct_mulVec_nonneg a
    have hRnn (a : Fin m → ℝ) : 0 ≤ a ⬝ᵥ (R *ᵥ a) := by
      simpa using hRpd.posSemidef.dotProduct_mulVec_nonneg a
    have hRpos (a : Fin m → ℝ) (ha : a ≠ 0) : 0 < a ⬝ᵥ (R *ᵥ a) := by
      simpa using hRpd.dotProduct_mulVec_pos ha
    have key : ∀ w ∈ 𝒰, J w - J u = (1 / 2) * ((∫ t in (0 : ℝ)..T,
        ((x w - x u) t ⬝ᵥ (Q *ᵥ (x w - x u) t) + (w - u) t ⬝ᵥ (R *ᵥ (w - u) t))) +
        (x w - x u) T ⬝ᵥ (QT *ᵥ (x w - x u) T)) := by
      intro w hw
      have h := hinc u hu (w - u) (ContinuousOn.sub hw hu)
      rw [add_sub_cancel u w] at h
      have hlin : ∫ t in (0 : ℝ)..T, (R *ᵥ u t + Bᵀ *ᵥ lam u t) ⬝ᵥ (w - u) t = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
          intervalIntegral.integral_zero]
        rw [uIcc_of_le hT.le] at ht
        simp [hstat t ht]
      rwa [hlin, zero_add] at h
    have hle : ∀ w ∈ 𝒰, J u ≤ J w := by
      intro w hw
      have h1 : 0 ≤ ∫ t in (0 : ℝ)..T,
          ((x w - x u) t ⬝ᵥ (Q *ᵥ (x w - x u) t) + (w - u) t ⬝ᵥ (R *ᵥ (w - u) t)) :=
        intervalIntegral.integral_nonneg hT.le fun t _ ↦ add_nonneg (hQnn _) (hRnn _)
      linarith [key w hw, hQTnn ((x w - x u) T)]
    have hlt : ∀ w ∈ 𝒰, ¬EqOn w u (Icc 0 T) → J u < J w := by
      intro w hw hne
      have hw' : ContinuousOn w (Icc 0 T) := hw
      have hxw : ContinuousOn (x w) (Icc 0 T) :=
        fun t ht ↦ ((hx w hw).2 t ht).continuousWithinAt
      have hsplit : ∫ t in (0 : ℝ)..T,
          ((x w - x u) t ⬝ᵥ (Q *ᵥ (x w - x u) t) + (w - u) t ⬝ᵥ (R *ᵥ (w - u) t)) =
          (∫ t in (0 : ℝ)..T, (x w - x u) t ⬝ᵥ (Q *ᵥ (x w - x u) t)) +
            ∫ t in (0 : ℝ)..T, (w - u) t ⬝ᵥ (R *ᵥ (w - u) t) :=
        intervalIntegral.integral_add ((by fun_prop : ContinuousOn
          (fun t ↦ (x w - x u) t ⬝ᵥ (Q *ᵥ (x w - x u) t)) (Icc 0 T)).intervalIntegrable_of_Icc
            hT.le)
          ((by fun_prop : ContinuousOn (fun t ↦ (w - u) t ⬝ᵥ (R *ᵥ (w - u) t))
            (Icc 0 T)).intervalIntegrable_of_Icc hT.le)
      have hQint : 0 ≤ ∫ t in (0 : ℝ)..T, (x w - x u) t ⬝ᵥ (Q *ᵥ (x w - x u) t) :=
        intervalIntegral.integral_nonneg hT.le fun t _ ↦ hQnn _
      have hRint : 0 < ∫ t in (0 : ℝ)..T, (w - u) t ⬝ᵥ (R *ᵥ (w - u) t) := by
        refine lt_of_le_of_ne (intervalIntegral.integral_nonneg hT.le fun t _ ↦ hRnn _)
          fun h ↦ hne fun t ht ↦ ?_
        have hz := eqOn_zero_of_integral_Icc_eq_zero hT
          (f := fun t ↦ (w - u) t ⬝ᵥ (R *ᵥ (w - u) t)) (by fun_prop) (fun t _ ↦ hRnn _) h.symm
        by_contra hwt
        exact (hRpos ((w - u) t) (sub_ne_zero.2 hwt)).ne' (hz t ht)
      linarith [key w hw, hQTnn ((x w - x u) T)]
    refine ⟨hlt, isMinOn_iff.2 hle, fun w hw hmin ↦ ?_⟩
    by_contra hne
    exact (hlt w hw hne).not_ge (isMinOn_iff.1 hmin u hu)
  exact ⟨fun u hu v hv ↦ ⟨(hδ u hu v hv).1, (hδ u hu v hv).2, hform u hu v hv⟩, hinc, hderiv,
    hnec, hsuff⟩

end MathlibExt.Analysis.Control
