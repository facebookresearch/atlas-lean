/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Causal notions for a metric given in coordinates

For a metric `g` given by its components in coordinates on `ℝⁿ` (a matrix `g x` at each point
`x`, as for `WantedExt.Physics.kerrMetric`), the causal character of the differential of a
coordinate and of the level sets of a coordinate, causal curves, time orientations and time
functions. They are the coordinate forms of the notions used on main for spacetimes
(`Lorentzian.Spacetime.IsCausal`, `Lorentzian.Spacetime.IsFutureCausal` and the time orientation
of `Lorentzian.Spacetime`), with the signature convention `(-, +, …, +)`.

## Main definitions

* `IsTimelikeCoordDifferential g k x`: the differential `dxₖ` is timelike at `x`.
* `IsTimelikeLevelSet`, `IsSpacelikeLevelSet`, `IsNullLevelSet`: the causal character of a
  hypersurface `{xₖ = c}` in a set of points, read off from its normal `dxₖ`.
* `IsCausalCurveIn`, `IsFutureCausalCurveIn`: causal and future-directed causal curves.
* `IsTimeOrientation`, `IsTimeFunction`: time orientations and time functions.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Physics

open Matrix

open scoped ContDiff

variable {n : ℕ}

/-- **Timelike coordinate differentials.** Let $g$ be a metric given in coordinates on
$\mathbb{R}^n$, with components the matrix $g(x)$ at each point $x$ and inverse matrix
$g(x)^{-1}$. The differential $dx_k$ of the coordinate $x_k$ is timelike at $x$ when
$g^{-1}(dx_k, dx_k) = (g(x)^{-1})_{kk} < 0$, with the signature convention $(-, +, \dots, +)$.
This coordinate notion is introduced here. -/
def IsTimelikeCoordDifferential (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (k : Fin n)
    (x : Fin n → ℝ) : Prop :=
  (g x)⁻¹ k k < 0

/-- **Timelike level sets of a coordinate.** Let $g$ be a metric given in coordinates on
$\mathbb{R}^n$ and let $U \subseteq \mathbb{R}^n$. For a constant $c$, the hypersurface
$\{x_k = c\}$ of $U$ is timelike when it meets $U$ and at each of its points $x \in U$ its normal
$dx_k$ is spacelike, $(g(x)^{-1})_{kk} > 0$; when $g(x)$ is Lorentzian, this is equivalent to $g$
being Lorentzian on its tangent spaces. This coordinate notion is introduced here. -/
def IsTimelikeLevelSet (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (U : Set (Fin n → ℝ))
    (k : Fin n) (c : ℝ) : Prop :=
  (∃ x ∈ U, x k = c) ∧ ∀ x ∈ U, x k = c → 0 < (g x)⁻¹ k k

/-- **Spacelike level sets of a coordinate.** Let $g$ be a metric given in coordinates on
$\mathbb{R}^n$ and let $U \subseteq \mathbb{R}^n$. For a constant $c$, the hypersurface
$\{x_k = c\}$ of $U$ is spacelike when it meets $U$ and at each of its points $x \in U$ its normal
$dx_k$ is timelike, $(g(x)^{-1})_{kk} < 0$; when $g(x)$ is Lorentzian, this is equivalent to $g$
being positive definite on its tangent spaces. This coordinate notion is introduced here. -/
def IsSpacelikeLevelSet (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (U : Set (Fin n → ℝ))
    (k : Fin n) (c : ℝ) : Prop :=
  (∃ x ∈ U, x k = c) ∧ ∀ x ∈ U, x k = c → (g x)⁻¹ k k < 0

/-- **Null level sets of a coordinate.** Let $g$ be a metric given in coordinates on
$\mathbb{R}^n$ and let $U \subseteq \mathbb{R}^n$. For a constant $c$, the hypersurface
$\{x_k = c\}$ of $U$ is null when it meets $U$ and at each of its points $x \in U$ its normal
$dx_k$ is null, $(g(x)^{-1})_{kk} = 0$; when $g(x)$ is Lorentzian, this is equivalent to $g$ being
degenerate on its tangent spaces. This coordinate notion is introduced here. -/
def IsNullLevelSet (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (U : Set (Fin n → ℝ))
    (k : Fin n) (c : ℝ) : Prop :=
  (∃ x ∈ U, x k = c) ∧ ∀ x ∈ U, x k = c → (g x)⁻¹ k k = 0

/-- **Causal curves.** Let $g$ be a metric given in coordinates on $\mathbb{R}^n$ and let
$U \subseteq \mathbb{R}^n$. A curve $\gamma : \mathbb{R} \to \mathbb{R}^n$ on an open interval
$J$ is causal in $U$ when it is continuously differentiable on $J$, takes its values in $U$, and
at every $s \in J$ its velocity $v = \gamma'(s)$ is a causal vector: $v \neq 0$ and
$g_{\gamma(s)}(v, v) = v^{\mathsf T} g(\gamma(s))\, v \le 0$. This coordinate notion is
introduced here. -/
def IsCausalCurveIn (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (U : Set (Fin n → ℝ))
    (J : Set ℝ) (γ : ℝ → Fin n → ℝ) : Prop :=
  IsOpen J ∧ J.OrdConnected ∧ ContDiffOn ℝ 1 γ J ∧ (∀ s ∈ J, γ s ∈ U) ∧
    ∀ s ∈ J, deriv γ s ≠ 0 ∧ deriv γ s ⬝ᵥ (g (γ s) *ᵥ deriv γ s) ≤ 0

/-- **Time orientations.** Let $g$ be a metric given in coordinates on $\mathbb{R}^n$ and let
$U \subseteq \mathbb{R}^n$. A time orientation of $U$ is a smooth vector field $T$ on $U$ that is
timelike at every point: $T(x)^{\mathsf T} g(x)\, T(x) < 0$ for every $x \in U$. Its time cone
at $x$ is the future cone. This coordinate notion is introduced here. -/
def IsTimeOrientation (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (U : Set (Fin n → ℝ))
    (T : (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  ContDiffOn ℝ ∞ T U ∧ ∀ x ∈ U, T x ⬝ᵥ (g x *ᵥ T x) < 0

/-- **Future-directed causal curves.** Let $g$ be a metric given in coordinates on
$\mathbb{R}^n$, let $U \subseteq \mathbb{R}^n$ and let $T$ be a vector field on $U$. A curve
$\gamma$ on an open interval $J$ is a future-directed causal curve in $U$ when it is causal in
$U$ and at every $s \in J$ its velocity $v = \gamma'(s)$ lies in the time cone of $T$:
$v^{\mathsf T} g(\gamma(s))\, T(\gamma(s)) < 0$. This coordinate notion is introduced here. -/
def IsFutureCausalCurveIn (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (U : Set (Fin n → ℝ))
    (T : (Fin n → ℝ) → Fin n → ℝ) (J : Set ℝ) (γ : ℝ → Fin n → ℝ) : Prop :=
  IsCausalCurveIn g U J γ ∧ ∀ s ∈ J, deriv γ s ⬝ᵥ (g (γ s) *ᵥ T (γ s)) < 0

/-- **Time functions.** Let $g$ be a metric given in coordinates on $\mathbb{R}^n$, let
$U \subseteq \mathbb{R}^n$ and let $T$ be a time orientation of $U$. A function
$f : \mathbb{R}^n \to \mathbb{R}$ is a time function on $U$ when it is continuous on $U$ and
strictly increasing along every future-directed causal curve in $U$: $f \circ \gamma$ is strictly
increasing on $J$. This coordinate notion is introduced here. -/
def IsTimeFunction (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (U : Set (Fin n → ℝ))
    (T : (Fin n → ℝ) → Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ContinuousOn f U ∧
    ∀ (J : Set ℝ) (γ : ℝ → Fin n → ℝ), IsFutureCausalCurveIn g U T J γ → StrictMonoOn (f ∘ γ) J

end WantedExt.Physics
