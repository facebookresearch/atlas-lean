/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Branches of an implicit equation at a quadratic point

Flajolet and Sedgewick's singular implicit function lemma: locally at `(z₀, w₀)` with `z₀ ≠ 0` where
an analytic equation
`F(z, w) = 0` has `F_w = 0` but `F_z ≠ 0` and `F_ww ≠ 0`, the equation has two analytic solutions
off any ray from `z₀`, with square-root expansions `w₀ ∓ γ √(1 - z/z₀) + O(1 - z/z₀)`.

The partial derivatives at `(z₀, w₀)` are the derivatives of the slices `z ↦ F(z, w₀)` and
`w ↦ F(z₀, w)`, which are the true partial derivatives because `F` is analytic there.
-/

@[expose] public section

open Filter Topology Asymptotics

namespace WantedExt.Combinatorics.QuadraticImplicitBranches

/-- **Branches of an implicit equation at a quadratic point.** Let `F(z, w)` be analytic at
`(z₀, w₀) ∈ ℂ²` with `z₀ ≠ 0`, `F(z₀, w₀) = 0`, `F_z(z₀, w₀) ≠ 0`, `F_w(z₀, w₀) = 0` and
`F_ww(z₀, w₀) ≠ 0`, and fix the ray `{z₀ + t e^{iθ} : t ≥ 0}` of angle `θ` from `z₀`. There is an
open neighbourhood `Ω` of `z₀` such that, for either square root `γ` of `2 z₀ F_z / F_ww` at
`(z₀, w₀)`, there are a branch `√(1 - z/z₀)` analytic on `Ω` off the ray and two distinct analytic
solutions `y₁`, `y₂` of `F(z, y) = 0` on `Ω` off the ray with
`y₁(z) = w₀ - γ √(1 - z/z₀) + O(1 - z/z₀)` and `y₂(z) = w₀ + γ √(1 - z/z₀) + O(1 - z/z₀)` as
`z → z₀`.

The ray contains `z₀`, so the points of `Ω` off the ray are the points `z ≠ z₀` of `Ω` not on the
ray. The source's `y₀` in the expansion is `w₀`, as the authors' errata correct. The source
defines `γ` as a square root; changing its sign exchanges `y₁` and `y₂`, so the statement holds
for either choice, which is the reading here. The source does not exclude `z₀ = 0`, but its
expansion in `1 - z/z₀` requires `z₀ ≠ 0`, the only case stated. We require the branches
to take different values at each point of the slit neighbourhood.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§VII.4.1, Lemma VII.3,
pp. 469–470)][flajolet2009analytic]; the authors' errata for the first edition, the entry for
p. 469 replacing `y₀` by `w₀` in the display of Lemma VII.3 (line −14),
<https://ac.cs.princeton.edu/errata/>. -/
public theorem_wanted quadratic_implicit_branches (F : ℂ × ℂ → ℂ) (z₀ w₀ : ℂ) (θ : ℝ)
    (hF : AnalyticAt ℂ F (z₀, w₀)) (hz₀ : z₀ ≠ 0) (hF₀ : F (z₀, w₀) = 0)
    (hFz : deriv (fun z => F (z, w₀)) z₀ ≠ 0) (hFw : deriv (fun w => F (z₀, w)) w₀ = 0)
    (hFww : deriv (deriv fun w => F (z₀, w)) w₀ ≠ 0) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧ z₀ ∈ Ω ∧ ∀ γ : ℂ,
      γ ^ 2 = 2 * z₀ * deriv (fun z => F (z, w₀)) z₀ / deriv (deriv fun w => F (z₀, w)) w₀ →
      ∃ sq y₁ y₂ : ℂ → ℂ,
        AnalyticOnNhd ℂ sq
          (Ω \ (fun t : ℝ => z₀ + t * Complex.exp (θ * Complex.I)) '' Set.Ici 0) ∧
        (∀ z ∈ Ω \ (fun t : ℝ => z₀ + t * Complex.exp (θ * Complex.I)) '' Set.Ici 0,
          sq z ^ 2 = 1 - z / z₀) ∧
        AnalyticOnNhd ℂ y₁
          (Ω \ (fun t : ℝ => z₀ + t * Complex.exp (θ * Complex.I)) '' Set.Ici 0) ∧
        AnalyticOnNhd ℂ y₂
          (Ω \ (fun t : ℝ => z₀ + t * Complex.exp (θ * Complex.I)) '' Set.Ici 0) ∧
        (∀ z ∈ Ω \ (fun t : ℝ => z₀ + t * Complex.exp (θ * Complex.I)) '' Set.Ici 0,
          F (z, y₁ z) = 0 ∧ F (z, y₂ z) = 0 ∧ y₁ z ≠ y₂ z) ∧
        (fun z => y₁ z - (w₀ - γ * sq z)) =O[𝓝[Ω \
          (fun t : ℝ => z₀ + t * Complex.exp (θ * Complex.I)) '' Set.Ici 0] z₀]
          (fun z => 1 - z / z₀) ∧
        (fun z => y₂ z - (w₀ + γ * sq z)) =O[𝓝[Ω \
          (fun t : ℝ => z₀ + t * Complex.exp (θ * Complex.I)) '' Set.Ici 0] z₀]
          (fun z => 1 - z / z₀)

/-- The hypotheses are satisfiable: `F(z, w) = w² - (1 - z)` at `(z₀, w₀) = (1, 0)` has
`F = 0`, `F_z = 1`, `F_w = 0` and `F_ww = 2`. -/
example :
    AnalyticAt ℂ (fun p : ℂ × ℂ => p.2 ^ 2 - (1 - p.1)) (1, 0) ∧
      (fun p : ℂ × ℂ => p.2 ^ 2 - (1 - p.1)) (1, 0) = 0 ∧
      deriv (fun z => (fun p : ℂ × ℂ => p.2 ^ 2 - (1 - p.1)) (z, 0)) 1 = 1 ∧
      deriv (fun w => (fun p : ℂ × ℂ => p.2 ^ 2 - (1 - p.1)) (1, w)) 0 = 0 ∧
      deriv (deriv fun w => (fun p : ℂ × ℂ => p.2 ^ 2 - (1 - p.1)) (1, w)) 0 = 2 := by
  have hd : deriv (fun w : ℂ => w ^ 2 - (1 - 1)) = fun w => 2 * w := by
    funext w
    simp
  refine ⟨(analyticAt_snd.pow 2).sub (analyticAt_const.sub analyticAt_fst), by norm_num, ?_, ?_,
    ?_⟩
  · simp
  · simp
  · change deriv (deriv fun w : ℂ => w ^ 2 - (1 - 1)) 0 = 2
    rw [hd]
    simp

end WantedExt.Combinatorics.QuadraticImplicitBranches
