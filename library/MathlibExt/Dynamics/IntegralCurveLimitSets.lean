/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.Manifold.IntegralCurve.Maximal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Dynamics.OmegaLimit

import Mathlib.Topology.Bases

/-!
# Forward and backward limit sets of an integral curve

Let `U` be an open subset of `ℝⁿ = EuclideanSpace ℝ (Fin n)` and let `f : ℝⁿ → ℝⁿ`. On `U`, viewed
as a manifold modelled on `ℝⁿ`, the map `x ↦ f x` is a vector field. For `x ∈ U` let `I_x` be its
maximal integral curve domain at `x` (`maximalMIntegralCurveDomain`) and `u_x t` the value of its
maximal flow at `(t, x)` (`maximalMFlow`).

* `forwardLimitSet U f x`, the forward limit set `ω₊(x)`: the points `y ∈ U` with `u_x (t j) → y`
  for some sequence of times `t j ∈ I_x` tending to `+∞`;
* `backwardLimitSet U f x`, the backward limit set `ω₋(x)`: the same with `t j → -∞`.

`forwardLimitSet_eq_omegaLimit` and `backwardLimitSet_eq_omegaLimit` identify them with Mathlib's
`omegaLimit` of `{x}` along the times tending to `±∞` inside `I_x`, so Mathlib's results on
ω-limits apply to them; for example they are closed in `U`.

## Implementation notes

The setting is meant for a `C¹` field, for which `u_x` is the maximal integral curve through `x`,
but neither definition uses this, so neither requires it. The field is a map on all of `ℝⁿ`, of
which only the values on `U` enter, and the limit points are taken in `U`. The times are required
to lie in `I_x`, so `ω₊(x)` is empty when `I_x` is bounded above, and `ω₋(x)` is empty when `I_x`
is bounded below.

## Main definitions

* `MathlibExt.Dynamics.forwardLimitSet`, `MathlibExt.Dynamics.backwardLimitSet`.

## Main results

* `MathlibExt.Dynamics.forwardLimitSet_eq_omegaLimit`,
  `MathlibExt.Dynamics.backwardLimitSet_eq_omegaLimit`.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§6.2, (6.7)–(6.9),
  pp. 188–189; §6.3, definition preceding Lemma 6.5, p. 193) (not read; unverified)][teschl2012ode]
-/

@[expose] public section

open Set Filter TopologicalSpace
open scoped Manifold Topology omegaLimit

noncomputable section

namespace MathlibExt.Dynamics

variable {n : ℕ}

/-- **Forward limit set of an integral curve.** Let $n \in \mathbb{N}$, let
$U \subseteq \mathbb{R}^n$ be open and let $f : \mathbb{R}^n \to \mathbb{R}^n$. On $U$, viewed as a
manifold modelled on $\mathbb{R}^n$, the map $x \mapsto f(x)$ is a vector field. For $x \in U$ let
$I_x \subseteq \mathbb{R}$ be its maximal integral curve domain at $x$ and, for $t \in \mathbb{R}$,
let $u_x(t) \in U$ be the value of its maximal flow at $(t, x)$. The forward limit set
$\omega_+(x)$ is the set of those $y \in U$ for which some sequence $t_j \in I_x$ satisfies
$t_j \to +\infty$ and $u_x(t_j) \to y$. Only the values of $f$ on $U$ enter, and the definition
does not require $f$ to be $C^1$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§6.2, (6.7)–(6.9),
pp. 188–189; §6.3, definition preceding Lemma 6.5, p. 193) (not read;
unverified)][teschl2012ode]. -/
def forwardLimitSet (U : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : U) : Set U :=
  {y | ∃ t : ℕ → ℝ,
    (∀ j, t j ∈ maximalMIntegralCurveDomain (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (fun p : U ↦ (f p : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p)) x) ∧
    Tendsto t atTop atTop ∧
    Tendsto (fun j ↦ maximalMFlow (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (fun p : U ↦ (f p : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p)) (t j, x)) atTop (𝓝 y)}

/-- **Backward limit set of an integral curve.** Let $n \in \mathbb{N}$, let
$U \subseteq \mathbb{R}^n$ be open and let $f : \mathbb{R}^n \to \mathbb{R}^n$. On $U$, viewed as a
manifold modelled on $\mathbb{R}^n$, the map $x \mapsto f(x)$ is a vector field. For $x \in U$ let
$I_x \subseteq \mathbb{R}$ be its maximal integral curve domain at $x$ and, for $t \in \mathbb{R}$,
let $u_x(t) \in U$ be the value of its maximal flow at $(t, x)$. The backward limit set
$\omega_-(x)$ is the set of those $y \in U$ for which some sequence $t_j \in I_x$ satisfies
$t_j \to -\infty$ and $u_x(t_j) \to y$. Only the values of $f$ on $U$ enter, and the definition
does not require $f$ to be $C^1$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§6.2, (6.7)–(6.9),
pp. 188–189; §6.3, definition preceding Lemma 6.5, p. 193) (not read;
unverified)][teschl2012ode]. -/
def backwardLimitSet (U : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : U) : Set U :=
  {y | ∃ t : ℕ → ℝ,
    (∀ j, t j ∈ maximalMIntegralCurveDomain (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (fun p : U ↦ (f p : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p)) x) ∧
    Tendsto t atTop atBot ∧
    Tendsto (fun j ↦ maximalMFlow (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (fun p : U ↦ (f p : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p)) (t j, x)) atTop (𝓝 y)}

/-- **The forward limit set is an ω-limit set.** Let $n \in \mathbb{N}$, let
$U \subseteq \mathbb{R}^n$ be open and let $f : \mathbb{R}^n \to \mathbb{R}^n$. On $U$, viewed as a
manifold modelled on $\mathbb{R}^n$, the map $x \mapsto f(x)$ is a vector field. For $x \in U$ let
$I_x \subseteq \mathbb{R}$ be its maximal integral curve domain at $x$ and let $\Phi(t, p) \in U$ be
the value of its maximal flow at $(t, p) \in \mathbb{R} \times U$. The forward limit set
$\omega_+(x)$, the set of those $y \in U$ for which some sequence $t_j \in I_x$ satisfies
$t_j \to +\infty$ and $\Phi(t_j, x) \to y$, is the ω-limit of $\{x\}$ under $\Phi$ along the times
tending to $+\infty$ inside $I_x$: it equals
$\bigcap_S \overline{\{\Phi(t, x) : t \in S\}}$, the closures taken in $U$, where $S$ runs over
the sets of real numbers that contain $\{t \in I_x : t \ge T\}$ for some $T \in \mathbb{R}$.

Source: derived here. -/
public theorem forwardLimitSet_eq_omegaLimit (U : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : U) :
    forwardLimitSet U f x =
      ω (atTop ⊓ 𝓟 (maximalMIntegralCurveDomain (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        (fun p : U ↦ (f p : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p)) x))
        (fun t (p : U) ↦ maximalMFlow (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
          (fun p : U ↦ (f p : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p)) (t, p)) {x} := by
  ext y
  rw [mem_omegaLimit_singleton_iff_mapClusterPt]
  constructor
  · rintro ⟨t, ht, htop, hlim⟩
    exact MapClusterPt.of_comp
      (tendsto_inf.mpr ⟨htop, tendsto_principal.mpr (Eventually.of_forall ht)⟩) hlim.mapClusterPt
  · intro h
    obtain ⟨ψ, hψy, hψ⟩ := h.exists_seq_tendsto
    obtain ⟨htop, hmem⟩ := tendsto_inf.mp hψ
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_principal.mp hmem)
    exact ⟨fun j ↦ ψ (j + N), fun j ↦ hN _ (Nat.le_add_left N j),
      htop.comp (tendsto_add_atTop_nat N), hψy.comp (tendsto_add_atTop_nat N)⟩

/-- **The backward limit set is an ω-limit set.** Let $n \in \mathbb{N}$, let
$U \subseteq \mathbb{R}^n$ be open and let $f : \mathbb{R}^n \to \mathbb{R}^n$. On $U$, viewed as a
manifold modelled on $\mathbb{R}^n$, the map $x \mapsto f(x)$ is a vector field. For $x \in U$ let
$I_x \subseteq \mathbb{R}$ be its maximal integral curve domain at $x$ and let $\Phi(t, p) \in U$ be
the value of its maximal flow at $(t, p) \in \mathbb{R} \times U$. The backward limit set
$\omega_-(x)$, the set of those $y \in U$ for which some sequence $t_j \in I_x$ satisfies
$t_j \to -\infty$ and $\Phi(t_j, x) \to y$, is the ω-limit of $\{x\}$ under $\Phi$ along the times
tending to $-\infty$ inside $I_x$: it equals
$\bigcap_S \overline{\{\Phi(t, x) : t \in S\}}$, the closures taken in $U$, where $S$ runs over
the sets of real numbers that contain $\{t \in I_x : t \le T\}$ for some $T \in \mathbb{R}$.

Source: derived here. -/
public theorem backwardLimitSet_eq_omegaLimit (U : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : U) :
    backwardLimitSet U f x =
      ω (atBot ⊓ 𝓟 (maximalMIntegralCurveDomain (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        (fun p : U ↦ (f p : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p)) x))
        (fun t (p : U) ↦ maximalMFlow (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
          (fun p : U ↦ (f p : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p)) (t, p)) {x} := by
  ext y
  rw [mem_omegaLimit_singleton_iff_mapClusterPt]
  constructor
  · rintro ⟨t, ht, hbot, hlim⟩
    exact MapClusterPt.of_comp
      (tendsto_inf.mpr ⟨hbot, tendsto_principal.mpr (Eventually.of_forall ht)⟩) hlim.mapClusterPt
  · intro h
    obtain ⟨ψ, hψy, hψ⟩ := h.exists_seq_tendsto
    obtain ⟨hbot, hmem⟩ := tendsto_inf.mp hψ
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_principal.mp hmem)
    exact ⟨fun j ↦ ψ (j + N), fun j ↦ hN _ (Nat.le_add_left N j),
      hbot.comp (tendsto_add_atTop_nat N), hψy.comp (tendsto_add_atTop_nat N)⟩

end MathlibExt.Dynamics
