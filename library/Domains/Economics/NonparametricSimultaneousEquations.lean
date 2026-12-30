/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.Jacobian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Nonparametric simultaneous equations model

In the model $U = r(Y, X)$, with $G$ observable endogenous variables $Y$, $K$ observable exogenous
variables $X$ and $G$ unobservables $U$ independent of $X$, the structural functions form the
class $\Gamma$: twice continuously differentiable maps
$\tilde r : \mathbb{R}^{G+K} \to \mathbb{R}^G$ that are one-to-one and onto in $y$ for each $x$,
with positive Jacobian determinant in $y$. Each
has a reduced form, its inverse in $y$. The densities of the unobservables form the class $\Phi$
of continuously differentiable densities on $\mathbb{R}^G$ that are positive everywhere. Given the
known continuous density $f_X$ of $X$, whose support is $\mathbb{R}^K$, each pair in
$\Gamma \times \Phi$ generates a density of $(Y, X)$; two pairs are observationally equivalent when
they generate the same density, a pair is identified when no other pair is observationally
equivalent to it, and the matrix $A$ and the vectors $b$ and $s$ are formed from the Jacobian
matrices of two structural functions and the log-density of the unobservables.

## Conventions

- A point of $\mathbb{R}^{G+K}$ is a pair $(y, x)$, and a point of $\mathbb{R}^{K+G}$ a pair
  $(x, u)$.
- Partial derivatives are the entries of the coordinate Jacobian matrix, jacobianMatrix; the
  gradient of a scalar function is the single row of its Jacobian matrix.
- $|\partial \tilde r / \partial y|$ is the determinant of the Jacobian matrix of
  $y \mapsto \tilde r(y, x)$.
- A density on $\mathbb{R}^n$ has Lebesgue integral $1$.
-/

public section

open MeasureTheory MetaMathlibExt

namespace Domains.Economics.NonparametricSimultaneousEquations

variable {G K : ℕ}

/-- **The class $\Gamma$ of structural functions.** For natural numbers $G$ and $K$, $\Gamma$ is the
set of functions $\tilde r : \mathbb{R}^{G+K} \to \mathbb{R}^G$ such that (i) $\tilde r$ is twice
continuously differentiable; (ii) for each $x \in \mathbb{R}^K$,
$\tilde r(\cdot, x) : \mathbb{R}^G \to \mathbb{R}^G$ is one-to-one and onto; and (iii) the Jacobian
determinant $|\partial \tilde r(y, x)/\partial y|$ is strictly positive at every $(y, x)$, a
normalization.

The encoding of a point of $\mathbb{R}^{G+K}$ as a pair $(y, x)$ with $y \in \mathbb{R}^G$ and
$x \in \mathbb{R}^K$ is introduced here.

Source: as defined on the repository page
[Nonparametric simultaneous equations model](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/nonseparable-and-quantile-models/nonparametric-simultaneous-equations/nonparametric-simultaneous-equations-model.md),
which credits [R. L. Matzkin, *Identification in nonparametric simultaneous equations models*
(Section 2, equations (2.1)–(2.3), the definitions of $\Gamma$ and $\Phi$ and the generated
density)][matzkin2008identification] (not read; unverified). -/
structure StructuralFunction (G K : ℕ) where
  /-- The function $\tilde r$, at the pair $(y, x)$. -/
  toFun : (Fin G → ℝ) × (Fin K → ℝ) → Fin G → ℝ
  /-- $\tilde r$ is twice continuously differentiable. -/
  contDiff : ContDiff ℝ 2 toFun
  /-- For each $x$, $\tilde r(\cdot, x)$ is one-to-one and onto. -/
  bijective : ∀ x, Function.Bijective fun y => toFun (y, x)
  /-- The Jacobian determinant $|\partial \tilde r(y, x)/\partial y|$ is strictly positive. -/
  det_pos : ∀ y x, 0 < (jacobianMatrix (fun y' => toFun (y', x)) y).det

/-- **Reduced form.** For natural numbers $G$ and $K$, let $\Gamma$ be the class of structural
functions $\tilde r : \mathbb{R}^{G+K} \to \mathbb{R}^G$: twice continuously differentiable,
one-to-one and onto in $y$ for each $x$, with positive Jacobian determinant in $y$. For
$\tilde r \in \Gamma$, the reduced form of $\tilde r$ is the function
$\tilde h : \mathbb{R}^{K+G} \to \mathbb{R}^G$ that assigns to $(x, u)$ the unique $y$ with
$u = \tilde r(y, x)$, which exists because $\tilde r(\cdot, x)$ is one-to-one and onto.

The encoding of a point of $\mathbb{R}^{K+G}$ as a pair $(x, u)$ with $x \in \mathbb{R}^K$ and
$u \in \mathbb{R}^G$ is introduced here.

Source: as defined on the repository page
[Nonparametric simultaneous equations model](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/nonseparable-and-quantile-models/nonparametric-simultaneous-equations/nonparametric-simultaneous-equations-model.md),
which credits [R. L. Matzkin, *Identification in nonparametric simultaneous equations models*
(Section 2, equations (2.1)–(2.3), the definitions of $\Gamma$ and $\Phi$ and the generated
density)][matzkin2008identification] (not read; unverified). -/
noncomputable def StructuralFunction.reducedForm (r : StructuralFunction G K)
    (p : (Fin K → ℝ) × (Fin G → ℝ)) : Fin G → ℝ :=
  (Equiv.ofBijective _ (r.bijective p.1)).symm p.2

/-- **The class $\Phi$ of densities.** For a natural number $G$, $\Phi$ is the set of densities
$f_{\tilde U}$ on $\mathbb{R}^G$ that are continuously differentiable and positive everywhere, so
that their support is $\mathbb{R}^G$.

Source: as defined on the repository page
[Nonparametric simultaneous equations model](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/nonseparable-and-quantile-models/nonparametric-simultaneous-equations/nonparametric-simultaneous-equations-model.md),
which credits [R. L. Matzkin, *Identification in nonparametric simultaneous equations models*
(Section 2, equations (2.1)–(2.3), the definitions of $\Gamma$ and $\Phi$ and the generated
density)][matzkin2008identification] (not read; unverified). -/
structure UnobservableDensity (G : ℕ) where
  /-- The density $f_{\tilde U}$. -/
  toFun : (Fin G → ℝ) → ℝ
  /-- $f_{\tilde U}$ is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 toFun
  /-- $f_{\tilde U}$ is positive everywhere. -/
  pos : ∀ u, 0 < toFun u
  /-- $f_{\tilde U}$ has Lebesgue integral $1$. -/
  integral_eq_one : ∫ u, toFun u = 1

/-- **Density of the exogenous variables.** For a natural number $K$, the exogenous variables
$X$ have a known continuous density $f_X$ on $\mathbb{R}^K$ whose support is $\mathbb{R}^K$, read as
$f_X > 0$ everywhere.

This bundling of the page's assumption on $f_X$ as a type is introduced here.

Source: as defined on the repository page
[Nonparametric simultaneous equations model](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/nonseparable-and-quantile-models/nonparametric-simultaneous-equations/nonparametric-simultaneous-equations-model.md),
which credits [R. L. Matzkin, *Identification in nonparametric simultaneous equations models*
(Section 2, equations (2.1)–(2.3), the definitions of $\Gamma$ and $\Phi$ and the generated
density)][matzkin2008identification] (not read; unverified). -/
structure ExogenousDensity (K : ℕ) where
  /-- The density $f_X$. -/
  toFun : (Fin K → ℝ) → ℝ
  /-- $f_X$ is continuous. -/
  continuous : Continuous toFun
  /-- $f_X$ is nonnegative. -/
  nonneg : ∀ x, 0 ≤ toFun x
  /-- $f_X$ has Lebesgue integral $1$. -/
  integral_eq_one : ∫ x, toFun x = 1
  /-- The support of $f_X$ is $\mathbb{R}^K$. -/
  support_eq_univ : Function.support toFun = Set.univ

/-- **Generated density.** For natural numbers $G$ and $K$, let $\Gamma$ be the class of structural
functions $\tilde r : \mathbb{R}^{G+K} \to \mathbb{R}^G$: twice continuously differentiable,
one-to-one and onto in $y$ for each $x$, with positive Jacobian determinant in $y$; let $\Phi$ be
the class of continuously differentiable densities on $\mathbb{R}^G$ that are positive everywhere;
and let $f_X$ be the known continuous density of the exogenous variables $X$, positive everywhere on
$\mathbb{R}^K$. A pair $(\tilde r, f_{\tilde U}) \in \Gamma \times \Phi$ generates the density

$$
f_{Y,X}(y, x; \tilde r, f_{\tilde U}) = f_{\tilde U}(\tilde r(y, x))\,
\Bigl|\frac{\partial \tilde r(y, x)}{\partial y}\Bigr|\, f_X(x), \qquad
(y, x) \in \mathbb{R}^{G+K},
$$

of the observable variables, where $|\partial \tilde r(y, x)/\partial y|$ is the Jacobian
determinant of $y \mapsto \tilde r(y, x)$.

Source: as defined on the repository page
[Nonparametric simultaneous equations model](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/nonseparable-and-quantile-models/nonparametric-simultaneous-equations/nonparametric-simultaneous-equations-model.md),
which credits [R. L. Matzkin, *Identification in nonparametric simultaneous equations models*
(Section 2, equations (2.1)–(2.3), the definitions of $\Gamma$ and $\Phi$ and the generated
density)][matzkin2008identification] (not read; unverified). -/
noncomputable def generatedDensity (fX : ExogenousDensity K)
    (p : StructuralFunction G K × UnobservableDensity G) (z : (Fin G → ℝ) × (Fin K → ℝ)) : ℝ :=
  p.2.toFun (p.1.toFun z) * (jacobianMatrix (fun y => p.1.toFun (y, z.2)) z.1).det * fX.toFun z.2

/-- **Observational equivalence.** For natural numbers $G$ and $K$, let $\Gamma$ be the class of
structural functions $\tilde r : \mathbb{R}^{G+K} \to \mathbb{R}^G$: twice continuously
differentiable, one-to-one and onto in $y$ for each $x$, with positive Jacobian determinant in $y$;
let $\Phi$ be the class of continuously differentiable densities on $\mathbb{R}^G$ that are positive
everywhere; and let $f_X$ be the known continuous density of the exogenous variables $X$, positive
everywhere on $\mathbb{R}^K$. A pair $(\tilde r, f_{\tilde U}) \in \Gamma \times \Phi$ generates the
density $f_{\tilde U}(\tilde r(y, x))\, |\partial \tilde r(y, x)/\partial y|\, f_X(x)$ of the
observable variables, where $|\partial \tilde r(y, x)/\partial y|$ is the Jacobian determinant of
$y \mapsto \tilde r(y, x)$. Two pairs $(\tilde r, f_{\tilde U})$ and $(r, f_U)$ in
$\Gamma \times \Phi$ are observationally equivalent if they generate the same density at every
$(y, x)$.

Source: as defined on the repository page
[Nonparametric simultaneous equations model](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/nonseparable-and-quantile-models/nonparametric-simultaneous-equations/nonparametric-simultaneous-equations-model.md),
which credits [R. L. Matzkin, *Identification in nonparametric simultaneous equations models*
(Section 3, Definitions 3.1–3.2, equation (3.1), and the definitions of $A$, $b$ and $s$ before
Theorem 3.1)][matzkin2008identification] (not read; unverified). -/
def ObservationallyEquivalent (fX : ExogenousDensity K)
    (p q : StructuralFunction G K × UnobservableDensity G) : Prop :=
  ∀ z, generatedDensity fX p z = generatedDensity fX q z

/-- **Identification.** For natural numbers $G$ and $K$, let $\Gamma$ be the class of structural
functions $\tilde r : \mathbb{R}^{G+K} \to \mathbb{R}^G$: twice continuously differentiable,
one-to-one and onto in $y$ for each $x$, with positive Jacobian determinant in $y$; let $\Phi$ be
the class of continuously differentiable densities on $\mathbb{R}^G$ that are positive everywhere;
and let $f_X$ be the known continuous density of the exogenous variables $X$, positive everywhere on
$\mathbb{R}^K$. Two pairs in $\Gamma \times \Phi$ are observationally equivalent if they generate
the same density of the observable variables at every $(y, x)$. A pair $(r, f_U)$ is identified in
$\Gamma \times \Phi$ if no other pair in $\Gamma \times \Phi$ is observationally equivalent to it.

Source: as defined on the repository page
[Nonparametric simultaneous equations model](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/nonseparable-and-quantile-models/nonparametric-simultaneous-equations/nonparametric-simultaneous-equations-model.md),
which credits [R. L. Matzkin, *Identification in nonparametric simultaneous equations models*
(Section 3, Definitions 3.1–3.2, equation (3.1), and the definitions of $A$, $b$ and $s$ before
Theorem 3.1)][matzkin2008identification] (not read; unverified). -/
def IsIdentified (fX : ExogenousDensity K) (p : StructuralFunction G K × UnobservableDensity G) :
    Prop :=
  ∀ q, ObservationallyEquivalent fX q p → q = p

/-- **The matrix $A$.** For natural numbers $G$ and $K$, let $\Gamma$ be the class of structural
functions $\tilde r : \mathbb{R}^{G+K} \to \mathbb{R}^G$: twice continuously differentiable,
one-to-one and onto in $y$ for each $x$, with positive Jacobian determinant in $y$. For
$r, \tilde r \in \Gamma$, at each $(y, x)$ the $G \times K$ matrix

$$
A = \frac{\partial r}{\partial x} - \frac{\partial r}{\partial y}
\Bigl(\frac{\partial \tilde r}{\partial y}\Bigr)^{-1}\frac{\partial \tilde r}{\partial x},
$$

all functions evaluated at $(y, x)$; $\partial \tilde r/\partial y$ is invertible because its
determinant is positive.

Source: as defined on the repository page
[Nonparametric simultaneous equations model](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/nonseparable-and-quantile-models/nonparametric-simultaneous-equations/nonparametric-simultaneous-equations-model.md),
which credits [R. L. Matzkin, *Identification in nonparametric simultaneous equations models*
(Section 3, Definitions 3.1–3.2, equation (3.1), and the definitions of $A$, $b$ and $s$ before
Theorem 3.1)][matzkin2008identification] (not read; unverified). -/
noncomputable def matrixA (r rt : StructuralFunction G K) (y : Fin G → ℝ) (x : Fin K → ℝ) :
    Matrix (Fin G) (Fin K) ℝ :=
  jacobianMatrix (fun x' => r.toFun (y, x')) x -
    jacobianMatrix (fun y' => r.toFun (y', x)) y *
      (jacobianMatrix (fun y' => rt.toFun (y', x)) y)⁻¹ *
        jacobianMatrix (fun x' => rt.toFun (y, x')) x

/-- **The vector $b$.** For natural numbers $G$ and $K$, let $\Gamma$ be the class of structural
functions $\tilde r : \mathbb{R}^{G+K} \to \mathbb{R}^G$: twice continuously differentiable,
one-to-one and onto in $y$ for each $x$, with positive Jacobian determinant in $y$. For
$r, \tilde r \in \Gamma$, at each $(y, x)$ the $K$-vector $b$ with

$$
b' = -\Bigl(\frac{\partial}{\partial x}\log\Bigl|\frac{\partial r}{\partial y}\Bigr| -
\frac{\partial}{\partial x}\log\Bigl|\frac{\partial \tilde r}{\partial y}\Bigr|\Bigr)' +
\Bigl(\frac{\partial}{\partial y}\log\Bigl|\frac{\partial r}{\partial y}\Bigr| -
\frac{\partial}{\partial y}\log\Bigl|\frac{\partial \tilde r}{\partial y}\Bigr|\Bigr)'
\Bigl(\frac{\partial \tilde r}{\partial y}\Bigr)^{-1}\frac{\partial \tilde r}{\partial x},
$$

all functions evaluated at $(y, x)$, where $|\partial r/\partial y|$ and
$|\partial \tilde r/\partial y|$ are the Jacobian determinants of $y \mapsto r(y, x)$ and
$y \mapsto \tilde r(y, x)$; $\partial \tilde r/\partial y$ is invertible because its determinant is
positive.

Source: as defined on the repository page
[Nonparametric simultaneous equations model](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/nonseparable-and-quantile-models/nonparametric-simultaneous-equations/nonparametric-simultaneous-equations-model.md),
which credits [R. L. Matzkin, *Identification in nonparametric simultaneous equations models*
(Section 3, Definitions 3.1–3.2, equation (3.1), and the definitions of $A$, $b$ and $s$ before
Theorem 3.1)][matzkin2008identification] (not read; unverified). -/
noncomputable def vectorB (r rt : StructuralFunction G K) (y : Fin G → ℝ) (x : Fin K → ℝ) :
    Fin K → ℝ :=
  (-(jacobianMatrix (fun x' (_ : Fin 1) =>
        Real.log (jacobianMatrix (fun y' => r.toFun (y', x')) y).det) x -
      jacobianMatrix (fun x' (_ : Fin 1) =>
        Real.log (jacobianMatrix (fun y' => rt.toFun (y', x')) y).det) x) +
    (jacobianMatrix (fun y'' (_ : Fin 1) =>
        Real.log (jacobianMatrix (fun y' => r.toFun (y', x)) y'').det) y -
      jacobianMatrix (fun y'' (_ : Fin 1) =>
        Real.log (jacobianMatrix (fun y' => rt.toFun (y', x)) y'').det) y) *
      (jacobianMatrix (fun y' => rt.toFun (y', x)) y)⁻¹ *
        jacobianMatrix (fun x' => rt.toFun (y, x')) x) 0

/-- **The vector $s$.** For natural numbers $G$ and $K$, let $\Gamma$ be the class of structural
functions $\tilde r : \mathbb{R}^{G+K} \to \mathbb{R}^G$: twice continuously differentiable,
one-to-one and onto in $y$ for each $x$, with positive Jacobian determinant in $y$; and let $\Phi$
be the class of continuously differentiable densities on $\mathbb{R}^G$ that are positive
everywhere. For $r \in \Gamma$ and $f_U \in \Phi$, at each $(y, x)$ the $G$-vector

$$
s = \frac{\partial \log f_U(u)}{\partial u}\Big|_{u = r(y, x)},
$$

where $\log f_U$ is defined because $f_U > 0$.

Source: as defined on the repository page
[Nonparametric simultaneous equations model](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/nonseparable-and-quantile-models/nonparametric-simultaneous-equations/nonparametric-simultaneous-equations-model.md),
which credits [R. L. Matzkin, *Identification in nonparametric simultaneous equations models*
(Section 3, Definitions 3.1–3.2, equation (3.1), and the definitions of $A$, $b$ and $s$ before
Theorem 3.1)][matzkin2008identification] (not read; unverified). -/
noncomputable def vectorS (r : StructuralFunction G K) (f : UnobservableDensity G)
    (y : Fin G → ℝ) (x : Fin K → ℝ) : Fin G → ℝ :=
  jacobianMatrix (fun u (_ : Fin 1) => Real.log (f.toFun u)) (r.toFun (y, x)) 0

theorem StructuralFunction.toFun_reducedForm (r : StructuralFunction G K) (x : Fin K → ℝ)
    (u : Fin G → ℝ) : r.toFun (r.reducedForm (x, u), x) = u := by
  rw [StructuralFunction.reducedForm]
  exact (Equiv.ofBijective _ (r.bijective x)).apply_symm_apply u

theorem StructuralFunction.reducedForm_eq_iff (r : StructuralFunction G K) (x : Fin K → ℝ)
    (u y : Fin G → ℝ) : r.reducedForm (x, u) = y ↔ r.toFun (y, x) = u := by
  rw [StructuralFunction.reducedForm]
  exact (Equiv.ofBijective _ (r.bijective x)).symm_apply_eq.trans eq_comm

theorem generatedDensity_def (fX : ExogenousDensity K)
    (p : StructuralFunction G K × UnobservableDensity G) (z : (Fin G → ℝ) × (Fin K → ℝ)) :
    generatedDensity fX p z =
      p.2.toFun (p.1.toFun z) * (jacobianMatrix (fun y => p.1.toFun (y, z.2)) z.1).det *
        fX.toFun z.2 := by
  rw [generatedDensity]

theorem observationallyEquivalent_iff (fX : ExogenousDensity K)
    (p q : StructuralFunction G K × UnobservableDensity G) :
    ObservationallyEquivalent fX p q ↔
      ∀ y x, p.2.toFun (p.1.toFun (y, x)) * (jacobianMatrix (fun y' => p.1.toFun (y', x)) y).det =
        q.2.toFun (q.1.toFun (y, x)) * (jacobianMatrix (fun y' => q.1.toFun (y', x)) y).det := by
  rw [ObservationallyEquivalent]
  have hpos : ∀ x, fX.toFun x ≠ 0 := fun x => by
    have hx : x ∈ Function.support fX.toFun := by
      rw [fX.support_eq_univ]
      exact Set.mem_univ x
    exact hx
  constructor
  · intro h y x
    have h' := h (y, x)
    rw [generatedDensity_def, generatedDensity_def] at h'
    exact mul_right_cancel₀ (hpos x) h'
  · rintro h ⟨y, x⟩
    rw [generatedDensity_def, generatedDensity_def, h y x]

theorem isIdentified_iff (fX : ExogenousDensity K)
    (p : StructuralFunction G K × UnobservableDensity G) :
    IsIdentified fX p ↔ ∀ q, ObservationallyEquivalent fX q p → q = p := Iff.rfl

theorem matrixA_def (r rt : StructuralFunction G K) (y : Fin G → ℝ) (x : Fin K → ℝ) :
    matrixA r rt y x =
      jacobianMatrix (fun x' => r.toFun (y, x')) x -
        jacobianMatrix (fun y' => r.toFun (y', x)) y *
          (jacobianMatrix (fun y' => rt.toFun (y', x)) y)⁻¹ *
            jacobianMatrix (fun x' => rt.toFun (y, x')) x := by
  rw [matrixA]

theorem vectorB_def (r rt : StructuralFunction G K) (y : Fin G → ℝ) (x : Fin K → ℝ) :
    vectorB r rt y x =
      (-(jacobianMatrix (fun x' (_ : Fin 1) =>
            Real.log (jacobianMatrix (fun y' => r.toFun (y', x')) y).det) x -
          jacobianMatrix (fun x' (_ : Fin 1) =>
            Real.log (jacobianMatrix (fun y' => rt.toFun (y', x')) y).det) x) +
        (jacobianMatrix (fun y'' (_ : Fin 1) =>
            Real.log (jacobianMatrix (fun y' => r.toFun (y', x)) y'').det) y -
          jacobianMatrix (fun y'' (_ : Fin 1) =>
            Real.log (jacobianMatrix (fun y' => rt.toFun (y', x)) y'').det) y) *
          (jacobianMatrix (fun y' => rt.toFun (y', x)) y)⁻¹ *
            jacobianMatrix (fun x' => rt.toFun (y, x')) x) 0 := by
  rw [vectorB]

theorem vectorS_def (r : StructuralFunction G K) (f : UnobservableDensity G) (y : Fin G → ℝ)
    (x : Fin K → ℝ) :
    vectorS r f y x =
      jacobianMatrix (fun u (_ : Fin 1) => Real.log (f.toFun u)) (r.toFun (y, x)) 0 := by
  rw [vectorS]

end Domains.Economics.NonparametricSimultaneousEquations
