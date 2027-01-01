/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import MathlibExt.Analysis.Calculus.HigherPartials

/-!
# Inertia of the principal part of a second-order plane equation

Points of the plane are vectors `Fin 2 → ℝ`, with the first and second coordinates indexed by `0`
and `1`; `partialDeriv u i` is the partial derivative of `u` along coordinate `i`.
-/

public section

open scoped Matrix

namespace MetaMathlibExt

/-- **Inertia of the principal part of a second-order plane equation.** Let $a, b, c$ be real
numbers, not all zero, and put $D = ac - b^2$. For $u \colon \mathbb{R}^2 \to \mathbb{R}$ write
$u_{xx}$, $u_{xy}$ and $u_{yy}$ for its second partial derivatives ($u_{xy}$ differentiates in
$x$, then in $y$); the second-order part is $a u_{xx} + 2b u_{xy} + c u_{yy}$. For real $p$ and
$q$, say that this second-order part can be put in the form $p v_{ss} + q v_{tt}$ if there are an
invertible real $2 \times 2$ matrix $S$ and $\varepsilon \in \{1, -1\}$ such that, for every twice
continuously differentiable $v \colon \mathbb{R}^2 \to \mathbb{R}$ (in the new coordinates
$(s, t) = Sx$) and $u(x) = v(Sx)$, at every $x \in \mathbb{R}^2$

$$\varepsilon \, (a u_{xx} + 2b u_{xy} + c u_{yy})(x) = (p v_{ss} + q v_{tt})(Sx).$$

Then the second-order part can be put in the form $v_{ss} + v_{tt}$ (that is, $p = q = 1$) if and
only if $D > 0$, in the form $v_{ss} - v_{tt}$ ($p = 1$, $q = -1$) if and only if $D < 0$, and in
the form $v_{ss}$ ($p = 1$, $q = 0$) if and only if $D = 0$. In particular it can be put in
exactly one of these three forms.

Source: [Victor Ivrii, *Partial Differential Equations* (§1.3.2, printed pp. 10–11)][ivrii2021pde]
(not read; unverified). -/
theorem_wanted inertia_of_plane_principal_part (a b c : ℝ) (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    let reaches (p q : ℝ) : Prop :=
      ∃ S : Matrix (Fin 2) (Fin 2) ℝ, IsUnit S.det ∧ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∀ v : (Fin 2 → ℝ) → ℝ, ContDiff ℝ 2 v → ∀ x : Fin 2 → ℝ,
          ε * (a * partialDeriv (partialDeriv (fun y => v (S *ᵥ y)) 0) 0 x +
              2 * b * partialDeriv (partialDeriv (fun y => v (S *ᵥ y)) 0) 1 x +
              c * partialDeriv (partialDeriv (fun y => v (S *ᵥ y)) 1) 1 x) =
            p * partialDeriv (partialDeriv v 0) 0 (S *ᵥ x) +
              q * partialDeriv (partialDeriv v 1) 1 (S *ᵥ x)
    (reaches 1 1 ↔ 0 < a * c - b ^ 2) ∧ (reaches 1 (-1) ↔ a * c - b ^ 2 < 0) ∧
      (reaches 1 0 ↔ a * c - b ^ 2 = 0)

end MetaMathlibExt
