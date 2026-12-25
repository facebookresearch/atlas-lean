/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.FiniteKuramotoModelShared
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Smoothness of the finite-$N$ Kuramoto vector field

This module proves that the all-to-all finite-$N$ Kuramoto vector field
$$\dot{\theta}_i = \omega_i + \frac{K}{N} \sum_{j=1}^N \sin(\theta_j - \theta_i)$$
is $C^\infty$ on $\mathbb{R}^N$ and descends to a smooth vector field on the $N$-torus
$(\mathbb{R} / 2\pi\mathbb{Z})^N$ via `Real.Angle.sin`.

Sources: Y. Kuramoto (1975); S. H. Strogatz, *Physica D* 143 (2000), Section 2, Eq. (2.1).
-/

@[expose] public section

open scoped ContDiff

namespace WantedExt.Dynamics.FiniteKuramotoModel

/-- **Smoothness of the Kuramoto vector field for arbitrary parameters.** For every natural number
$N$, natural frequency vector $\omega \in \mathbb{R}^N$, and real coupling strength $K$, the
all-to-all Kuramoto vector field $\theta \mapsto (\omega_i + \frac{K}{N}\sum_{j=1}^N
\sin(\theta_j - \theta_i))_i$ is $C^\infty$ on $\mathbb{R}^N$.

Source: derived here. -/
public theorem contDiff_kuramotoField (N : ℕ) (omega : Fin N → ℝ) (K : ℝ) :
    ContDiff ℝ ∞ (kuramotoField N omega K) := by
  rw [contDiff_pi]
  intro i
  refine contDiff_const.add (contDiff_const.mul (ContDiff.sum fun j _ => ?_))
  exact Real.contDiff_sin.comp
    ((contDiff_apply ℝ (fun _ : Fin N => ℝ) j).sub (contDiff_apply ℝ (fun _ : Fin N => ℝ) i))

/-- **Smoothness and torus descent of the Kuramoto vector field for arbitrary parameters.** For
every natural number $N$, natural frequency vector $\omega \in \mathbb{R}^N$, and real coupling
strength $K$, the all-to-all Kuramoto vector field is $C^\infty$ on $\mathbb{R}^N$ and descends to
a vector field $F : (\mathbb{R}/2\pi\mathbb{Z})^N \to \mathbb{R}^N$ whose lift
$\theta \mapsto F([\theta])$ equals the Kuramoto vector field and is $C^\infty$.

Source: derived here. -/
public theorem kuramotoField_contDiff_and_descends (N : ℕ) (omega : Fin N → ℝ) (K : ℝ) :
    ContDiff ℝ ∞ (kuramotoField N omega K) ∧
      ∃ F : (Fin N → Real.Angle) → (Fin N → ℝ),
        (∀ θ : Fin N → ℝ, F (fun i => ↑(θ i)) = kuramotoField N omega K θ) ∧
          ContDiff ℝ ∞ (fun θ : Fin N → ℝ => F (fun i => ↑(θ i))) := by
  have hsmooth : ContDiff ℝ ∞ (kuramotoField N omega K) := contDiff_kuramotoField N omega K
  refine ⟨hsmooth,
    fun φ i => omega i + K / (N : ℝ) * ∑ j, Real.Angle.sin (φ j - φ i), ?_, ?_⟩
  · intro θ
    funext i
    simp only [kuramotoField, ← Real.Angle.coe_sub, Real.Angle.sin_coe]
  · have hEq : (fun θ : Fin N → ℝ => fun i =>
        omega i + K / (N : ℝ) * ∑ j, Real.Angle.sin ((↑(θ j) : Real.Angle) - ↑(θ i))) =
        kuramotoField N omega K := by
      funext θ i
      simp only [kuramotoField, ← Real.Angle.coe_sub, Real.Angle.sin_coe]
    rw [hEq]
    exact hsmooth

/-- **Smoothness of the finite-`N` Kuramoto model.** For `N ≥ 2`, natural frequencies
`ω ∈ ℝ^N` and coupling strength `K ≥ 0`, the all-to-all Kuramoto vector field `kuramotoField`
is a `C^∞` (smooth autonomous) vector field on `ℝ^N`, and it descends to a smooth vector field
on the `N`-torus `(ℝ / 2πℤ)^N`: there is `F : (Fin N → Real.Angle) → (Fin N → ℝ)` with
`F (fun i => ↑(θ i)) = kuramotoField N ω K θ` for all `θ`, whose lift
`fun θ => F (fun i => ↑(θ i))` is `C^∞`.

Source: Y. Kuramoto, "Self-entrainment of a population of coupled non-linear oscillators",
Lecture Notes in Physics 39, Springer, 1975, pp. 420–422,
https://doi.org/10.1007/BFb0013365.

Source: S. H. Strogatz, "From Kuramoto to Crawford: exploring the
onset of synchronization in populations of coupled oscillators", Physica D 143 (2000), no. 1–4,
1–20, Section 2, Equation (2.1), https://doi.org/10.1016/S0167-2789%2800%2900094-4. -/
public theorem kuramotoField_contDiff (N : ℕ) (_hN : 2 ≤ N) (omega : Fin N → ℝ)
    (K : ℝ) (_hK : 0 ≤ K) :
    ContDiff ℝ ∞ (kuramotoField N omega K) ∧
      ∃ F : (Fin N → Real.Angle) → (Fin N → ℝ),
        (∀ θ : Fin N → ℝ, F (fun i => ↑(θ i)) = kuramotoField N omega K θ) ∧
          ContDiff ℝ ∞ (fun θ : Fin N → ℝ => F (fun i => ↑(θ i))) :=
  kuramotoField_contDiff_and_descends N omega K

end WantedExt.Dynamics.FiniteKuramotoModel
