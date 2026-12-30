/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Local min-max equilibria over a polytope

`IsLocalMinMaxEquilibrium` defines the `(ε, δ)`-local min-max equilibria of an objective of two
blocks of variables over a polytope in a product of unit cubes.
-/

public section

namespace MathlibExt.GameTheory.LocalMinMax

variable {d₁ d₂ m : ℕ}

-- A point `(x, y)` is feasible for the linear constraints `g` when the coordinates of `x` and `y`
-- lie in `[0, 1]` and `g j (x, y) ≤ 0` for every constraint `j`, each `g j` an affine map.
def IsFeasible (g : Fin m → (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) →ᵃ[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) (y : EuclideanSpace ℝ (Fin d₂)) : Prop :=
  (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ j, g j (x, y) ≤ 0

attribute [nolint docBlame] IsFeasible

theorem isFeasible_iff {g : Fin m → (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) →ᵃ[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin d₁)} {y : EuclideanSpace ℝ (Fin d₂)} :
    IsFeasible g x y ↔
      (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ j, g j (x, y) ≤ 0 :=
  Iff.rfl

/-- **$(\varepsilon, \delta)$-local min-max equilibrium.** Let $f$ be an objective of
$x \in [0, 1]^{d_1}$ and $y \in [0, 1]^{d_2}$, let linear constraints $g(x, y) \le 0$ give a
polytope, and let $\varepsilon$ and $\delta$ be real numbers. A feasible point $(x^*, y^*)$ is
an $(\varepsilon, \delta)$-local min-max equilibrium if

$$f(x^*, y^*) < f(x, y^*) + \varepsilon \quad \text{for all feasible } (x, y^*) \text{ with }
\|x - x^*\| \le \delta,$$

$$f(x^*, y^*) > f(x^*, y) - \varepsilon \quad \text{for all feasible } (x^*, y) \text{ with }
\|y - y^*\| \le \delta,$$

where $\|\cdot\|$ is the Euclidean norm.

Source: as defined on the repository page
[Approximate local min-max equilibria of constrained smooth objectives and the trivial, local and global regimes](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/TheoryOfComputation/complexity-classes/tfnp-hierarchies-and-avoidance/continuous-local-search-and-gradient-descent/approximate-local-min-max-equilibrium.md),
which defines it for $G$-Lipschitz and $L$-smooth $f$ and $\varepsilon, \delta > 0$ and credits
C. Daskalakis, S. Skoulakis and M. Zampetakis, *The Complexity of Constrained Min-Max
Optimization*, STOC (2021), arXiv:2009.09623 (not read; unverified). -/
def IsLocalMinMaxEquilibrium (f : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → ℝ)
    (g : Fin m → (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) →ᵃ[ℝ] ℝ) (ε δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) (y : EuclideanSpace ℝ (Fin d₂)) : Prop :=
  IsFeasible g x y ∧
    (∀ x', IsFeasible g x' y → ‖x' - x‖ ≤ δ → f x y < f x' y + ε) ∧
    ∀ y', IsFeasible g x y' → ‖y' - y‖ ≤ δ → f x y' - ε < f x y

theorem isLocalMinMaxEquilibrium_iff
    {f : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → ℝ}
    {g : Fin m → (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) →ᵃ[ℝ] ℝ} {ε δ : ℝ}
    {x : EuclideanSpace ℝ (Fin d₁)} {y : EuclideanSpace ℝ (Fin d₂)} :
    IsLocalMinMaxEquilibrium f g ε δ x y ↔
      IsFeasible g x y ∧
        (∀ x', IsFeasible g x' y → ‖x' - x‖ ≤ δ → f x y < f x' y + ε) ∧
        ∀ y', IsFeasible g x y' → ‖y' - y‖ ≤ δ → f x y' - ε < f x y :=
  Iff.rfl

-- Trivial regime: if `f` is `G`-Lipschitz on the feasible points with `0 < G`, for the Euclidean
-- norm `√(‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2)` on pairs, and `δ < ε / G`, then every feasible point is an
-- `(ε, δ)`-local min-max equilibrium. The repository page cited at `IsLocalMinMaxEquilibrium`
-- states this regime and credits C. Daskalakis, S. Skoulakis and M. Zampetakis, *The Complexity
-- of Constrained Min-Max Optimization*, STOC (2021), arXiv:2009.09623 (not read; unverified).
theorem isLocalMinMaxEquilibrium_of_isFeasible
    {f : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → ℝ}
    {g : Fin m → (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) →ᵃ[ℝ] ℝ} {G ε δ : ℝ}
    (hf : ∀ x y x' y', IsFeasible g x y → IsFeasible g x' y' →
      |f x y - f x' y'| ≤ G * √(‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2))
    (hG : 0 < G) (hδ : δ < ε / G) {x : EuclideanSpace ℝ (Fin d₁)}
    {y : EuclideanSpace ℝ (Fin d₂)} (h : IsFeasible g x y) :
    IsLocalMinMaxEquilibrium f g ε δ x y := by
  have hGδ : G * δ < ε := by rwa [lt_div_iff₀ hG, mul_comm] at hδ
  refine ⟨h, fun x' hx' hd => ?_, fun y' hy' hd => ?_⟩
  · have hl := hf x y x' y h hx'
    rw [sub_self, norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _),
      norm_sub_rev] at hl
    have := (abs_le.mp hl).2
    nlinarith [mul_le_mul_of_nonneg_left hd hG.le]
  · have hl := hf x y' x y hy' h
    rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _)] at hl
    have := (abs_le.mp hl).2
    nlinarith [mul_le_mul_of_nonneg_left hd hG.le]

end MathlibExt.GameTheory.LocalMinMax
