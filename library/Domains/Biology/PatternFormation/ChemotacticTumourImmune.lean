/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Order.IntermediateValue

/-! # Tumour-free threshold and coexistence in a chemotactic tumour–immune model

The nondimensional chemotactic tumour–immune model couples a tumour density $u$, an immune effector
density $v$ and a chemokine concentration $w$ on a bounded domain with no-flux boundary conditions,
with diffusivities $d_1, d_2, d_3$, a chemotactic sensitivity $\xi$, rates
$\sigma_0, \sigma_1, \delta, \beta, \alpha, \gamma, \ell$ and the Laplacian $\Delta$:

$$u_t = d_1\Delta u + u(1 - u - v), \qquad
  v_t = d_2\Delta v - \xi\nabla\cdot(v\nabla w) + \sigma_0 + \sigma_1\frac{w}{1 + w} - \delta v -
    \beta u v, \qquad
  w_t = d_3\Delta w + \alpha u + \gamma u v - \ell w.$$

Its tumour-free equilibrium is $E_0 = (0, \sigma_0/\delta, 0)$. On a mode with eigenvalue $\mu$ of
$-\Delta$, the linearization at $E_0$ has a matrix that is lower triangular in the order
$(u, w, v)$. For $d_1, d_2, d_3 \ge 0$ and $\delta, \ell > 0$, the tumour-free state is stable mode
by mode exactly when $\sigma_0 > \delta$, whatever the chemotactic sensitivity $\xi$. For
$\ell \ne 0$, the spatially homogeneous coexistence equilibria are the states $(u, 1 - u, w(u))$
with $0 < u < 1$, $w(u) = u(\alpha + \gamma(1 - u))/\ell > 0$ and $F(u) = 0$, where
$F(u) = \sigma_0 + \sigma_1 w(u)/(1 + w(u)) - (\delta + \beta u)(1 - u)$. For $\alpha, \gamma \ge 0$
and $\ell > 0$, the intermediate value theorem gives a zero of $F$ in $(0, 1)$ when
$\sigma_0 < \delta$ and $F(1) > 0$.

## Main results

- `hasFDerivAt_reaction_tumourFree`: for $\delta, \ell \ne 0$, the tumour-free equilibrium and the
  Jacobian matrix of the reaction terms there.
- `tumourFree_threshold`: for $d_1, d_2, d_3 \ge 0$ and $\delta, \ell > 0$, the eigenvalues of the
  mode matrices at $E_0$; mode by mode, $E_0$ is stable exactly when $\sigma_0 > \delta$, unstable
  exactly when $\sigma_0 < \delta$, and non-hyperbolic without being unstable exactly when
  $\sigma_0 = \delta$.
- `coexistence_iff`: for $\ell \ne 0$, the coexistence equilibria are the states
  $(u, 1 - u, w(u))$ with $0 < u < 1$, $w(u) > 0$ and $F(u) = 0$.
- `exists_coexistence`: for $\alpha, \gamma \ge 0$, $\ell > 0$, $\sigma_0 < \delta$ and
  $F(1) > 0$, there is $u \in (0, 1)$ with $F(u) = 0$ at which $(u, 1 - u, w(u))$ is an equilibrium
  of the reaction terms, and a coexistence equilibrium when $\alpha > 0$ or $\gamma > 0$;
  $F(1) = \sigma_0 + \sigma_1\alpha/(\alpha + \ell)$.

## Notes

The undocumented helpers `reaction`, `tumourFree`, `tumourFreeJacobian`, `modeMatrix`,
`chemokineLevel` and `coexistenceFunction` are the reaction terms, the tumour-free state, the
Jacobian matrix of the reaction terms there, the mode matrices of the linearization, $w(u)$ and
$F(u)$. Stability is mode-wise: the linearization on each mode is a $3 \times 3$ matrix, and a mode
is stable when every eigenvalue of its matrix has negative real part. The projection of the
linearized partial differential equations onto the Neumann modes, and the solvability of the
model (local classical solutions, nonnegativity and the a priori bounds), are not stated here.

## References

- Z. Liu, J. Yu, L. S. Wang, L. Su, Y. Liang, Y. Du and J. Liu, "Computational oncology of
  chemotaxis-driven tumour–immune spatial patterning and stability", Bioengineering 13(8) (2026),
  952, doi:10.3390/bioengineering13080952, read in Europe PMC (PMC13509848): Section 2.3
  (Eq. (4)), Section 5 (Eq. (30)), Section 5.1 (Eqs. (31)–(32) and Theorem 2), Section 5.2
  (Eqs. (33)–(37) and Proposition 4), Section 6.1 (Eq. (38)) and Section 6.2.
- Z. Liu, J. Yu, L. Su, L. S. Wang, Y. Du and J. Liu, the same title, arXiv:2607.03813v2 (2026),
  the preprint, where these results are Theorem 5.1 and Proposition 5.3.
-/

@[expose] public section

namespace Domains.Biology.PatternFormation.ChemotacticTumourImmune

open Matrix Polynomial Set Filter

-- The reaction terms `(u (1 - u - v), σ₀ + σ₁ w / (1 + w) - δ v - β u v, α u + γ u v - ℓ w)` at
-- a state `x = (u, v, w)`.
@[nolint docBlame]
noncomputable def reaction (σ₀ σ₁ δ β α γ ℓ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * (1 - x 0 - x 1), σ₀ + σ₁ * (x 2 / (1 + x 2)) - δ * x 1 - β * x 0 * x 1,
    α * x 0 + γ * x 0 * x 1 - ℓ * x 2]

-- The tumour-free state `E₀ = (0, σ₀ / δ, 0)`.
@[nolint docBlame]
noncomputable def tumourFree (σ₀ δ : ℝ) : Fin 3 → ℝ := ![0, σ₀ / δ, 0]

-- The Jacobian matrix of the reaction terms at `E₀`, in the order `(u, v, w)`.
@[nolint docBlame]
noncomputable def tumourFreeJacobian (σ₀ σ₁ δ β α γ ℓ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 - σ₀ / δ, 0, 0; -(β * (σ₀ / δ)), -δ, σ₁; α + γ * (σ₀ / δ), 0, -ℓ]

-- The matrix of the linearization at `E₀` on a mode with eigenvalue `μ` of `-Δ`: the Jacobian,
-- minus `μ` times the diffusivities, plus the chemotactic coupling `ξ (σ₀ / δ) μ` of `w` into `v`.
@[nolint docBlame]
noncomputable def modeMatrix (d₁ d₂ d₃ ξ σ₀ σ₁ δ β α γ ℓ μ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  tumourFreeJacobian σ₀ σ₁ δ β α γ ℓ - μ • diagonal ![d₁, d₂, d₃] +
    (ξ * (σ₀ / δ) * μ) • Matrix.single 1 2 1

-- The chemokine level `w(u) = u (α + γ (1 - u)) / ℓ` of a coexistence state.
@[nolint docBlame]
noncomputable def chemokineLevel (α γ ℓ u : ℝ) : ℝ := u * (α + γ * (1 - u)) / ℓ

-- `F(u) = σ₀ + σ₁ w(u) / (1 + w(u)) - (δ + β u) (1 - u)`.
@[nolint docBlame]
noncomputable def coexistenceFunction (σ₀ σ₁ δ β α γ ℓ u : ℝ) : ℝ :=
  σ₀ + σ₁ * (chemokineLevel α γ ℓ u / (1 + chemokineLevel α γ ℓ u)) - (δ + β * u) * (1 - u)

/-- **Tumour-free equilibrium and linearization of the chemotactic tumour–immune model.** Let
$\sigma_0, \sigma_1, \beta, \alpha, \gamma$ be real and $\delta, \ell$ nonzero reals, and let

$$R(u, v, w) = \Big(u(1 - u - v),\ \sigma_0 + \sigma_1\frac{w}{1 + w} - \delta v - \beta u v,\
  \alpha u + \gamma u v - \ell w\Big),$$

with $w/(1 + w)$ read as $0$ at $w = -1$, be the reaction terms $R = (R_1, R_2, R_3)$ of the
chemotactic tumour–immune model $u_t = d_1\Delta u + R_1$,
$v_t = d_2\Delta v - \xi\nabla\cdot(v\nabla w) + R_2$, $w_t = d_3\Delta w + R_3$ for a tumour
density $u$, an immune effector density $v$ and a chemokine concentration $w$, with diffusivities
$d_1, d_2, d_3$, a chemotactic sensitivity $\xi$ and the Laplacian $\Delta$. Let
$E_0 = (0, \sigma_0/\delta, 0)$, the tumour-free equilibrium. Then:

- for all real $v$ and $w$, $R(0, v, w) = 0$ if and only if $v = \sigma_0/\delta$ and $w = 0$;
- $R : \mathbb R^3 \to \mathbb R^3$ is differentiable at $E_0$, and its Jacobian matrix there, in
  the order $(u, v, w)$, is

    $$J = \begin{pmatrix} 1 - \sigma_0/\delta & 0 & 0 \\
    -\beta\sigma_0/\delta & -\delta & \sigma_1 \\
    \alpha + \gamma\sigma_0/\delta & 0 & -\ell \end{pmatrix}.$$

Source: Z. Liu, J. Yu, L. S. Wang, L. Su, Y. Liang, Y. Du and J. Liu, "Computational oncology of
chemotaxis-driven tumour–immune spatial patterning and stability", *Bioengineering* 13(8) (2026),
952, Section 5 (the equilibrium equations (30)) and Section 5.1 (the equilibrium (31) and the
linearization (32) at it, in the proof of Theorem 2), which are stated there for nonnegative states
under the standing assumptions of Section 4 (positive diffusivities;
$\xi, \sigma_0, \sigma_1, \beta, \alpha, \gamma \ge 0$; $\delta, \ell > 0$); the statement for any
real $\sigma_0, \sigma_1, \beta, \alpha, \gamma$ and nonzero $\delta, \ell$, and the
differentiability, are derived here. -/
theorem hasFDerivAt_reaction_tumourFree {σ₀ σ₁ δ β α γ ℓ : ℝ} (hδ : δ ≠ 0) (hℓ : ℓ ≠ 0) :
    (∀ v w : ℝ, reaction σ₀ σ₁ δ β α γ ℓ ![0, v, w] = 0 ↔ v = σ₀ / δ ∧ w = 0) ∧
      HasFDerivAt (reaction σ₀ σ₁ δ β α γ ℓ)
        (LinearMap.toContinuousLinearMap (Matrix.toLin' (tumourFreeJacobian σ₀ σ₁ δ β α γ ℓ)))
        (tumourFree σ₀ δ) := by
  refine ⟨fun v w => ⟨fun h => ?_, ?_⟩, ?_⟩
  · have h1 : σ₀ + σ₁ * (w / (1 + w)) - δ * v - β * 0 * v = 0 := congrFun h 1
    have h2 : α * 0 + γ * 0 * v - ℓ * w = 0 := congrFun h 2
    have hw : w = 0 := by
      have : ℓ * w = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' hℓ
      · exact h'
    subst hw
    have h1' : σ₀ - δ * v = 0 := by simpa using h1
    exact ⟨eq_div_of_mul_eq hδ (by linarith), rfl⟩
  · rintro ⟨rfl, rfl⟩
    ext i
    fin_cases i
    · change (0 : ℝ) * (1 - 0 - σ₀ / δ) = 0
      ring
    · change σ₀ + σ₁ * (0 / (1 + 0)) - δ * (σ₀ / δ) - β * 0 * (σ₀ / δ) = 0
      field_simp
      ring
    · change α * 0 + γ * 0 * (σ₀ / δ) - ℓ * 0 = 0
      ring
  · set x₀ := tumourFree σ₀ δ with hx₀
    have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x₀
    have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x₀
    have h2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) x₀
    have hx0 : x₀ 0 = 0 := rfl
    have hx1 : x₀ 1 = σ₀ / δ := rfl
    have hx2 : x₀ 2 = 0 := rfl
    have hg : HasDerivAt (fun t : ℝ => t / (1 + t)) 1 (x₀ 2) := by
      rw [hx2]
      have hd : HasDerivAt (fun t : ℝ => 1 + t) 1 0 :=
        (hasDerivAt_const_add_iff (1 : ℝ)).2 (hasDerivAt_id' 0)
      exact HasDerivAt.congr_deriv (HasDerivAt.div (hasDerivAt_id' (0 : ℝ)) hd (by norm_num))
        (by norm_num)
    refine hasFDerivAt_pi'.2 fun i => ?_
    fin_cases i
    · have hA := HasFDerivAt.mul h0 (HasFDerivAt.sub (HasFDerivAt.const_sub h0 1) h1)
      refine HasFDerivAt.congr_of_eventuallyEq (HasFDerivAt.congr_fderiv hA ?_)
        (Eventually.of_forall fun x => ?_)
      · refine ContinuousLinearMap.ext fun h => ?_
        simp [hx0, hx1, tumourFreeJacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      · simp [reaction]
    · have hq := HasDerivAt.comp_hasFDerivAt x₀ hg h2
      have hA := HasFDerivAt.sub (HasFDerivAt.sub
        ((hasFDerivAt_const_add_iff σ₀).2 (HasFDerivAt.const_mul hq σ₁))
        (HasFDerivAt.const_mul h1 δ)) (HasFDerivAt.const_mul (HasFDerivAt.mul h0 h1) β)
      refine HasFDerivAt.congr_of_eventuallyEq (HasFDerivAt.congr_fderiv hA ?_)
        (Eventually.of_forall fun x => ?_)
      · refine ContinuousLinearMap.ext fun h => ?_
        simp [hx0, hx1, tumourFreeJacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
        ring
      · simp [reaction, Function.comp]
        ring
    · have hA := HasFDerivAt.sub (HasFDerivAt.add (HasFDerivAt.const_mul h0 α)
        (HasFDerivAt.const_mul (HasFDerivAt.mul h0 h1) γ)) (HasFDerivAt.const_mul h2 ℓ)
      refine HasFDerivAt.congr_of_eventuallyEq (HasFDerivAt.congr_fderiv hA ?_)
        (Eventually.of_forall fun x => ?_)
      · refine ContinuousLinearMap.ext fun h => ?_
        simp [hx0, hx1, tumourFreeJacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
        ring
      · simp [reaction]
        ring

private theorem modeMatrix_eq (d₁ d₂ d₃ ξ σ₀ σ₁ δ β α γ ℓ μ : ℝ) :
    modeMatrix d₁ d₂ d₃ ξ σ₀ σ₁ δ β α γ ℓ μ =
      !![1 - σ₀ / δ - d₁ * μ, 0, 0; -(β * (σ₀ / δ)), -δ - d₂ * μ, σ₁ + ξ * (σ₀ / δ) * μ;
        α + γ * (σ₀ / δ), 0, -ℓ - d₃ * μ] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [modeMatrix, tumourFreeJacobian, Matrix.single] <;> ring

private theorem charpoly_modeMatrix (d₁ d₂ d₃ ξ σ₀ σ₁ δ β α γ ℓ μ : ℝ) :
    (modeMatrix d₁ d₂ d₃ ξ σ₀ σ₁ δ β α γ ℓ μ).charpoly =
      (X - C (1 - σ₀ / δ - d₁ * μ)) * (X - C (-δ - d₂ * μ)) * (X - C (-ℓ - d₃ * μ)) := by
  rw [modeMatrix_eq, Matrix.charpoly, Matrix.det_fin_three]
  simp

private theorem isRoot_modeMatrix_iff (d₁ d₂ d₃ ξ σ₀ σ₁ δ β α γ ℓ μ : ℝ) (z : ℂ) :
    ((modeMatrix d₁ d₂ d₃ ξ σ₀ σ₁ δ β α γ ℓ μ).charpoly.map (algebraMap ℝ ℂ)).IsRoot z ↔
      z = ((1 - σ₀ / δ - d₁ * μ : ℝ) : ℂ) ∨ z = ((-δ - d₂ * μ : ℝ) : ℂ) ∨
        z = ((-ℓ - d₃ * μ : ℝ) : ℂ) := by
  rw [charpoly_modeMatrix]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    root_mul, root_X_sub_C, Complex.coe_algebraMap]
  constructor
  · rintro ((h | h) | h) <;> simp [← h]
  · rintro (h | h | h) <;> simp [h]

/-- **Mode-wise tumour-free threshold of the chemotactic tumour–immune model.** Let
$d_1, d_2, d_3 \ge 0$ be diffusivities, $\xi$ a chemotactic sensitivity,
$\sigma_0, \sigma_1, \beta, \alpha, \gamma$ real parameters, and $\delta > 0$ and $\ell > 0$. For
$\mu \in \mathbb R$ let

$$M(\mu) = \begin{pmatrix} 1 - \sigma_0/\delta - d_1\mu & 0 & 0 \\
  -\beta\sigma_0/\delta & -\delta - d_2\mu & \sigma_1 + \xi\sigma_0\mu/\delta \\
  \alpha + \gamma\sigma_0/\delta & 0 & -\ell - d_3\mu \end{pmatrix},$$

the matrix, in the order $(u, v, w)$, of the linearization at the tumour-free equilibrium
$E_0 = (0, \sigma_0/\delta, 0)$ of the chemotactic tumour–immune model

$$u_t = d_1\Delta u + u(1 - u - v), \qquad
  v_t = d_2\Delta v - \xi\nabla\cdot(v\nabla w) + \sigma_0 + \sigma_1\frac{w}{1 + w} - \delta v -
    \beta u v, \qquad
  w_t = d_3\Delta w + \alpha u + \gamma u v - \ell w$$

for a tumour density $u$, an immune effector density $v$ and a chemokine concentration $w$, on a
mode with eigenvalue $\mu$ of $-\Delta$, where $\Delta$ is the Laplacian: the Jacobian matrix of the
reaction terms at $E_0$, minus $\mu\,\mathrm{diag}(d_1, d_2, d_3)$ from the diffusion, plus
$\xi\sigma_0\mu/\delta$ in the $(v, w)$ entry from the chemotactic term, which linearizes at $E_0$
to $-\xi(\sigma_0/\delta)\Delta w$. The eigenvalues of $M(\mu)$ are the complex roots of its
characteristic polynomial. Let $S \subseteq [0, \infty)$ be a set of mode eigenvalues with
$0 \in S$, such as the eigenvalues $0 = \mu_0 < \mu_1 \le \mu_2 \le \cdots$ of $-\Delta$ with
Neumann boundary conditions on a bounded smooth domain. Then:

- for every $\mu$, the characteristic polynomial $\det(X I - M(\mu))$ of $M(\mu)$, in the variable
  $X$, is $(X - (1 - \sigma_0/\delta - d_1\mu))(X + \delta + d_2\mu)(X + \ell + d_3\mu)$ (no
  factor involves $\xi$);
- every eigenvalue of $M(\mu)$ has negative real part for every $\mu \in S$ ($E_0$ is linearly
  stable, mode by mode) if and only if $\sigma_0 > \delta$;
- some $M(\mu)$ with $\mu \in S$ has an eigenvalue with positive real part ($E_0$ is linearly
  unstable) if and only if $\sigma_0 < \delta$;
- some $M(\mu)$ with $\mu \in S$ has an eigenvalue with zero real part, and no eigenvalue of any
  $M(\mu)$ with $\mu \in S$ has positive real part ($E_0$ is non-hyperbolic and not unstable), if
  and only if $\sigma_0 = \delta$.

Source: Z. Liu, J. Yu, L. S. Wang, L. Su, Y. Liang, Y. Du and J. Liu, "Computational oncology of
chemotaxis-driven tumour–immune spatial patterning and stability", *Bioengineering* 13(8) (2026),
952, Section 5.1 (Theorem 2, the tumour-free threshold, and its proof, with the linearization (32)
and the modes of the Neumann Laplacian), which is stated there for the Neumann eigenvalues of a
bounded smooth domain under the standing assumptions of Section 4 (positive diffusivities;
$\xi, \sigma_0, \sigma_1, \beta, \alpha, \gamma \ge 0$; $\delta, \ell > 0$), and Section 6.2 (a mode
is stable when every eigenvalue of its matrix lies in the open left half-plane), which is stated
there for the mode matrices of a coexistence equilibrium; the characteristic polynomial, the
statement for any set of modes $S$ with $0 \in S \subseteq [0, \infty)$, nonnegative diffusivities
and any real $\xi, \sigma_0, \sigma_1, \beta, \alpha, \gamma$, and the three equivalences, are
derived here. -/
theorem tumourFree_threshold {d₁ d₂ d₃ ξ σ₀ σ₁ δ β α γ ℓ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hd₃ : 0 ≤ d₃) (hδ : 0 < δ) (hℓ : 0 < ℓ) {S : Set ℝ} (hS₀ : 0 ∈ S)
    (hS : ∀ μ ∈ S, 0 ≤ μ) :
    (∀ μ, (modeMatrix d₁ d₂ d₃ ξ σ₀ σ₁ δ β α γ ℓ μ).charpoly =
      (X - C (1 - σ₀ / δ - d₁ * μ)) * (X - C (-δ - d₂ * μ)) * (X - C (-ℓ - d₃ * μ))) ∧
    ((∀ μ ∈ S, ∀ z : ℂ,
      ((modeMatrix d₁ d₂ d₃ ξ σ₀ σ₁ δ β α γ ℓ μ).charpoly.map (algebraMap ℝ ℂ)).IsRoot z →
        z.re < 0) ↔ δ < σ₀) ∧
    ((∃ μ ∈ S, ∃ z : ℂ,
      ((modeMatrix d₁ d₂ d₃ ξ σ₀ σ₁ δ β α γ ℓ μ).charpoly.map (algebraMap ℝ ℂ)).IsRoot z ∧
        0 < z.re) ↔ σ₀ < δ) ∧
    (((∃ μ ∈ S, ∃ z : ℂ,
      ((modeMatrix d₁ d₂ d₃ ξ σ₀ σ₁ δ β α γ ℓ μ).charpoly.map (algebraMap ℝ ℂ)).IsRoot z ∧
        z.re = 0) ∧
      ∀ μ ∈ S, ∀ z : ℂ,
        ((modeMatrix d₁ d₂ d₃ ξ σ₀ σ₁ δ β α γ ℓ μ).charpoly.map (algebraMap ℝ ℂ)).IsRoot z →
          z.re ≤ 0) ↔ σ₀ = δ) := by
  have hroot := isRoot_modeMatrix_iff d₁ d₂ d₃ ξ σ₀ σ₁ δ β α γ ℓ
  -- The last two eigenvalues are negative on every mode `μ ≥ 0`.
  have hv : ∀ μ, 0 ≤ μ → -δ - d₂ * μ < 0 := fun μ hμ => by nlinarith [mul_nonneg hd₂ hμ]
  have hw : ∀ μ, 0 ≤ μ → -ℓ - d₃ * μ < 0 := fun μ hμ => by nlinarith [mul_nonneg hd₃ hμ]
  have hu : ∀ μ, 0 ≤ μ → 1 - σ₀ / δ - d₁ * μ ≤ 1 - σ₀ / δ := fun μ hμ => by
    nlinarith [mul_nonneg hd₁ hμ]
  have hlt : 1 - σ₀ / δ < 0 ↔ δ < σ₀ := by
    rw [sub_neg, one_lt_div hδ]
  have hgt : 0 < 1 - σ₀ / δ ↔ σ₀ < δ := by
    rw [sub_pos, div_lt_one hδ]
  -- The real parts of the eigenvalues on a mode.
  have hre : ∀ μ (z : ℂ), ((modeMatrix d₁ d₂ d₃ ξ σ₀ σ₁ δ β α γ ℓ μ).charpoly.map
      (algebraMap ℝ ℂ)).IsRoot z →
      z.re = 1 - σ₀ / δ - d₁ * μ ∨ z.re = -δ - d₂ * μ ∨ z.re = -ℓ - d₃ * μ := by
    intro μ z hz
    rcases (hroot μ z).1 hz with h | h | h <;> simp [h]
  have hroot0 : ((modeMatrix d₁ d₂ d₃ ξ σ₀ σ₁ δ β α γ ℓ 0).charpoly.map
      (algebraMap ℝ ℂ)).IsRoot ((1 - σ₀ / δ : ℝ) : ℂ) := by
    rw [hroot]
    left
    simp
  refine ⟨charpoly_modeMatrix d₁ d₂ d₃ ξ σ₀ σ₁ δ β α γ ℓ, ⟨fun h => ?_, fun h μ hμ z hz => ?_⟩,
    ⟨fun ⟨μ, hμ, z, hz, hpos⟩ => ?_, fun h => ⟨0, hS₀, _, hroot0, by simpa using hgt.2 h⟩⟩,
    ⟨fun ⟨⟨μ, hμ, z, hz, hzero⟩, hle⟩ => ?_, fun h => ⟨⟨0, hS₀, _, hroot0, ?_⟩, ?_⟩⟩⟩
  · have := h 0 hS₀ _ hroot0
    simp only [Complex.ofReal_re] at this
    exact hlt.1 this
  · have hμ0 := hS μ hμ
    rcases hre μ z hz with h' | h' | h' <;> rw [h']
    · linarith [hu μ hμ0, hlt.2 h]
    · exact hv μ hμ0
    · exact hw μ hμ0
  · have hμ0 := hS μ hμ
    rcases hre μ z hz with h' | h' | h' <;> rw [h'] at hpos
    · exact hgt.1 (by linarith [hu μ hμ0])
    · linarith [hv μ hμ0]
    · linarith [hw μ hμ0]
  · have hμ0 := hS μ hμ
    have hge : δ ≤ σ₀ := by
      by_contra hne
      have := hle 0 hS₀ _ hroot0
      simp only [Complex.ofReal_re] at this
      linarith [hgt.2 (lt_of_not_ge hne)]
    have hle' : σ₀ ≤ δ := by
      by_contra hne
      rcases hre μ z hz with h' | h' | h' <;> rw [h'] at hzero
      · linarith [hu μ hμ0, hlt.2 (lt_of_not_ge hne)]
      · linarith [hv μ hμ0]
      · linarith [hw μ hμ0]
    exact le_antisymm hle' hge
  · subst h
    simp [div_self hδ.ne']
  · intro μ hμ z hz
    have hμ0 := hS μ hμ
    subst h
    rcases hre μ z hz with h' | h' | h' <;> rw [h']
    · rw [div_self hδ.ne']
      nlinarith [mul_nonneg hd₁ hμ0]
    · exact (hv μ hμ0).le
    · exact (hw μ hμ0).le

private theorem reaction_coexistence_eq_zero {σ₀ σ₁ δ β α γ ℓ u : ℝ} (hℓ : ℓ ≠ 0)
    (hF : coexistenceFunction σ₀ σ₁ δ β α γ ℓ u = 0) :
    reaction σ₀ σ₁ δ β α γ ℓ ![u, 1 - u, chemokineLevel α γ ℓ u] = 0 := by
  ext i
  fin_cases i
  · change u * (1 - u - (1 - u)) = 0
    ring
  · change σ₀ + σ₁ * (chemokineLevel α γ ℓ u / (1 + chemokineLevel α γ ℓ u)) - δ * (1 - u) -
      β * u * (1 - u) = 0
    unfold coexistenceFunction at hF
    linarith
  · change α * u + γ * u * (1 - u) - ℓ * chemokineLevel α γ ℓ u = 0
    unfold chemokineLevel
    field_simp
    ring

/-- **Coexistence equilibria of the chemotactic tumour–immune model.** Let
$\sigma_0, \sigma_1, \delta, \beta, \alpha, \gamma$ be real and $\ell \ne 0$, and let

$$R(u, v, w) = \Big(u(1 - u - v),\ \sigma_0 + \sigma_1\frac{w}{1 + w} - \delta v - \beta u v,\
  \alpha u + \gamma u v - \ell w\Big),$$

with $w/(1 + w)$ read as $0$ at $w = -1$, be the reaction terms $R = (R_1, R_2, R_3)$ of the
chemotactic tumour–immune model $u_t = d_1\Delta u + R_1$,
$v_t = d_2\Delta v - \xi\nabla\cdot(v\nabla w) + R_2$, $w_t = d_3\Delta w + R_3$ for a tumour
density $u$, an immune effector density $v$ and a chemokine concentration $w$, with diffusivities
$d_1, d_2, d_3$, a chemotactic sensitivity $\xi$ and the Laplacian $\Delta$. A spatially homogeneous
coexistence equilibrium is a state $(u^*, v^*, w^*)$ with $u^* > 0$, $v^* > 0$, $w^* > 0$ and
$R(u^*, v^*, w^*) = 0$. Let

$$w(u) = \frac{u\,(\alpha + \gamma(1 - u))}{\ell}, \qquad
  F(u) = \sigma_0 + \sigma_1\frac{w(u)}{1 + w(u)} - (\delta + \beta u)(1 - u),$$

with $w(u)/(1 + w(u))$ read as $0$ when $w(u) = -1$. Then $(u^*, v^*, w^*)$ is a coexistence
equilibrium if and only if $0 < u^* < 1$, $v^* = 1 - u^*$, $w^* = w(u^*)$, $w(u^*) > 0$ and
$F(u^*) = 0$.

Source: Z. Liu, J. Yu, L. S. Wang, L. Su, Y. Liang, Y. Du and J. Liu, "Computational oncology of
chemotaxis-driven tumour–immune spatial patterning and stability", *Bioengineering* 13(8) (2026),
952, Section 5.2 (Eqs. (33)–(37) and the first part of Proposition 4, that every coexistence
equilibrium has this form), which is stated there under the standing assumptions of Section 4
($\sigma_0, \sigma_1, \beta, \alpha, \gamma \ge 0$ and $\delta, \ell > 0$); the converse, and the
statement for any real parameters with $\ell \ne 0$, are derived here. -/
theorem coexistence_iff {σ₀ σ₁ δ β α γ ℓ : ℝ} (hℓ : ℓ ≠ 0) (u v w : ℝ) :
    (0 < u ∧ 0 < v ∧ 0 < w ∧ reaction σ₀ σ₁ δ β α γ ℓ ![u, v, w] = 0) ↔
      (0 < u ∧ u < 1 ∧ v = 1 - u ∧ w = chemokineLevel α γ ℓ u ∧ 0 < chemokineLevel α γ ℓ u ∧
        coexistenceFunction σ₀ σ₁ δ β α γ ℓ u = 0) := by
  constructor
  · rintro ⟨hu, hv, hw, h⟩
    have h0 : u * (1 - u - v) = 0 := congrFun h 0
    have h1 : σ₀ + σ₁ * (w / (1 + w)) - δ * v - β * u * v = 0 := congrFun h 1
    have h2 : α * u + γ * u * v - ℓ * w = 0 := congrFun h 2
    have hv' : v = 1 - u := by
      rcases mul_eq_zero.1 h0 with h0 | h0
      · exact absurd h0 hu.ne'
      · linarith
    subst hv'
    have hw' : w = chemokineLevel α γ ℓ u := by
      unfold chemokineLevel
      field_simp
      linarith
    refine ⟨hu, by linarith, rfl, hw', hw' ▸ hw, ?_⟩
    unfold coexistenceFunction
    rw [← hw']
    linarith
  · rintro ⟨hu, hu1, rfl, rfl, hw, hF⟩
    exact ⟨hu, by linarith, hw, reaction_coexistence_eq_zero hℓ hF⟩

/-- **Existence of a coexistence equilibrium of the chemotactic tumour–immune model.** Let
$\sigma_0, \sigma_1, \delta, \beta$ be real, $\alpha \ge 0$, $\gamma \ge 0$ and $\ell > 0$, and let

$$R(u, v, w) = \Big(u(1 - u - v),\ \sigma_0 + \sigma_1\frac{w}{1 + w} - \delta v - \beta u v,\
  \alpha u + \gamma u v - \ell w\Big),$$

with $w/(1 + w)$ read as $0$ at $w = -1$, be the reaction terms $R = (R_1, R_2, R_3)$ of the
chemotactic tumour–immune model $u_t = d_1\Delta u + R_1$,
$v_t = d_2\Delta v - \xi\nabla\cdot(v\nabla w) + R_2$, $w_t = d_3\Delta w + R_3$ for a tumour
density $u$, an immune effector density $v$ and a chemokine concentration $w$, with diffusivities
$d_1, d_2, d_3$, a chemotactic sensitivity $\xi$ and the Laplacian $\Delta$. Let

$$w(u) = \frac{u\,(\alpha + \gamma(1 - u))}{\ell}, \qquad
  F(u) = \sigma_0 + \sigma_1\frac{w(u)}{1 + w(u)} - (\delta + \beta u)(1 - u),$$

with $w(u)/(1 + w(u))$ read as $0$ when $w(u) = -1$. A spatially homogeneous coexistence equilibrium
is a state with three positive components at which $R$ vanishes. Then:

- if $\sigma_0 < \delta$ and $F(1) > 0$, there is $u^* \in (0, 1)$ with $F(u^*) = 0$,
  $R(u^*, 1 - u^*, w(u^*)) = 0$ and $w(u^*) \ge 0$; if moreover $\alpha > 0$ or $\gamma > 0$,
  $w(u^*) > 0$ and $(u^*, 1 - u^*, w(u^*))$ is a spatially homogeneous coexistence equilibrium;
- $F(1) = \sigma_0 + \sigma_1\alpha/(\alpha + \ell)$;
- $F(1) > 0$ whenever $\sigma_0 > 0$ and $\sigma_1 \ge 0$.

Source: Z. Liu, J. Yu, L. S. Wang, L. Su, Y. Liang, Y. Du and J. Liu, "Computational oncology of
chemotaxis-driven tumour–immune spatial patterning and stability", *Bioengineering* 13(8) (2026),
952, Section 5.2 (Proposition 4 and its proof by the intermediate value theorem, with the value
$F(1)$), which is stated there under the standing assumptions of Section 4
($\sigma_0, \sigma_1, \beta, \alpha, \gamma \ge 0$ and $\delta, \ell > 0$); the statement for any
real $\sigma_0, \sigma_1, \delta, \beta$, the nonnegativity of $w(u^*)$ and its positivity when
$\alpha > 0$ or $\gamma > 0$ are derived here. -/
theorem exists_coexistence {σ₀ σ₁ δ β α γ ℓ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hℓ : 0 < ℓ) :
    (σ₀ < δ → 0 < coexistenceFunction σ₀ σ₁ δ β α γ ℓ 1 →
      ∃ u ∈ Ioo (0 : ℝ) 1, coexistenceFunction σ₀ σ₁ δ β α γ ℓ u = 0 ∧
        reaction σ₀ σ₁ δ β α γ ℓ ![u, 1 - u, chemokineLevel α γ ℓ u] = 0 ∧
        0 ≤ chemokineLevel α γ ℓ u ∧ (0 < α ∨ 0 < γ → 0 < chemokineLevel α γ ℓ u)) ∧
    coexistenceFunction σ₀ σ₁ δ β α γ ℓ 1 = σ₀ + σ₁ * (α / (α + ℓ)) ∧
    (0 < σ₀ → 0 ≤ σ₁ → 0 < coexistenceFunction σ₀ σ₁ δ β α γ ℓ 1) := by
  have hF1 : coexistenceFunction σ₀ σ₁ δ β α γ ℓ 1 = σ₀ + σ₁ * (α / (α + ℓ)) := by
    unfold coexistenceFunction chemokineLevel
    have hαℓ : α + ℓ ≠ 0 := by positivity
    field_simp
    ring
  have hwnn : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ chemokineLevel α γ ℓ u := fun u hu =>
    div_nonneg (mul_nonneg hu.1 (add_nonneg hα (mul_nonneg hγ (by linarith [hu.2])))) hℓ.le
  refine ⟨fun hσ hpos => ?_, hF1, fun hσ₀ hσ₁ => ?_⟩
  · have hcont : ContinuousOn (coexistenceFunction σ₀ σ₁ δ β α γ ℓ) (Icc 0 1) := by
      have hw : Continuous (chemokineLevel α γ ℓ) := by
        unfold chemokineLevel
        fun_prop
      have hq : ContinuousOn (fun u => chemokineLevel α γ ℓ u / (1 + chemokineLevel α γ ℓ u))
          (Icc 0 1) :=
        hw.continuousOn.div (continuous_const.add hw).continuousOn fun u hu => by
          linarith [hwnn u hu]
      unfold coexistenceFunction
      exact ((continuousOn_const.add (continuousOn_const.mul hq)).sub
        ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).mul
          (continuousOn_const.sub continuousOn_id)))
    have hF0 : coexistenceFunction σ₀ σ₁ δ β α γ ℓ 0 = σ₀ - δ := by
      simp [coexistenceFunction, chemokineLevel]
    obtain ⟨u, hu, hFu⟩ := intermediate_value_Ioo zero_le_one hcont
      ⟨by rw [hF0]; linarith, hpos⟩
    refine ⟨u, hu, hFu, reaction_coexistence_eq_zero hℓ.ne' hFu,
      hwnn u ⟨hu.1.le, hu.2.le⟩, fun hαγ => ?_⟩
    unfold chemokineLevel
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have : 0 < α + γ * (1 - u) := by
      rcases hαγ with h | h
      · nlinarith [mul_nonneg hγ h1u.le]
      · nlinarith [mul_pos h h1u]
    exact div_pos (mul_pos hu.1 this) hℓ
  · rw [hF1]
    have : 0 ≤ σ₁ * (α / (α + ℓ)) := mul_nonneg hσ₁ (div_nonneg hα (by positivity))
    linarith

end Domains.Biology.PatternFormation.ChemotacticTumourImmune
