/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import MathlibExt.Geometry.BoundaryDifferentialForms

/-!
# The Bochner–Martinelli differential form

On $\mathbb C^n$ with real coordinates $x_1, y_1, \dots, x_n, y_n$, where
$\zeta_j = x_j + i y_j$, this module defines the complex coordinate one-forms $d\zeta_j$ and
$d\bar\zeta_j$, the wedges $A_k$ of $d\bar\zeta_1, d\zeta_1, \dots, d\bar\zeta_n, d\zeta_n$ with
$d\bar\zeta_k$ removed, the Bochner–Martinelli kernel $\omega(\zeta, z)$ and the real orientation
$dx_1 \wedge dy_1 \wedge \cdots \wedge dx_n \wedge dy_n$.

Conventions: a point and a tangent vector of $\mathbb C^n$ are both elements of
`EuclideanSpace ℝ (Fin (n * 2))`, whose coordinates at positions $2j$ and $2j + 1$ are $x_{j+1}$ and
$y_{j+1}$, for indices $j$ in `Fin n` counted from zero; so `complexCoord n j` is $\zeta_{j+1}$,
`conjCoord n j` is $\bar\zeta_{j+1}$ and `wedgeOmitting n k` is $A_{k+1}$. A complex differential
form of degree $m$ takes at each point a real alternating $m$-linear map to $\mathbb C$ (complex
coefficients on the vector space $\mathbb C^n$, not the real half-space `Form`), and a wedge of
complex one-forms is evaluated as a determinant, as `coordinateWedge` does for real coordinate
one-forms. Every definition taking $n$ assumes $n \ge 1$, as the page fixes; the formulas of
`complexCoord`, `conjCoord`, `orderedOneForm` and `realOrientation` do not need it.

## Main definitions

* `complexCoord`, `conjCoord`: the one-forms $d\zeta_j$ and $d\bar\zeta_j$, which are also the
  coordinate functions $\zeta_j$ and $\bar\zeta_j$.
* `wedgeOmitting`: the wedge $A_k$.
* `bochnerMartinelliForm`: the Bochner–Martinelli kernel $\omega(\zeta, z)$.
* `realOrientation`: the real orientation form.

## References

* [Jiří Lebl, *Tasty Bits of Several Complex Variables*][lebl2026scv] (v4.5 (December 9, 2026),
  §5.1, kernel definition and orientation convention preceding and following Theorem 5.1.1,
  p. 157; bidegree convention in Definition 4.4.1, p. 138) (not read; unverified)
-/

@[expose] public noncomputable section

open scoped ComplexConjugate

namespace MathlibExt.Analysis.Complex.BochnerMartinelliForm

variable (n : ℕ)

/-- **Complex coordinates on $\mathbb C^n$.** For an index $j$ counted from zero, the complex
coordinate $\zeta_{j+1} = x_{j+1} + i y_{j+1}$ on $\mathbb C^n$ with real coordinates
$x_1, y_1, \dots, x_n, y_n$, a real-linear map to $\mathbb C$; as a one-form, it is
$d\zeta_{j+1}$. Here $n \ge 1$, as the page fixes; the formula does not use it.

Source: as defined on the repository page `bochner-martinelli-form.md` in the folder
`bochner-martinelli-kernel/` of `graph/roadmap/Analysis/complex-analysis/cauchy-theory/`
`cauchy-green-transform-and-the-d-bar-equation/`, which credits [Jiří Lebl, *Tasty Bits of
Several Complex Variables*][lebl2026scv] (v4.5 (December 9, 2026), §5.1, kernel definition and
orientation convention preceding and following Theorem 5.1.1, p. 157; bidegree convention in
Definition 4.4.1, p. 138) (not read; unverified). -/
@[nolint unusedArguments]
def complexCoord [NeZero n] (j : Fin n) : EuclideanSpace ℝ (Fin (n * 2)) →ₗ[ℝ] ℂ where
  toFun p := (p (finProdFinEquiv (j, 0)) : ℂ) + (p (finProdFinEquiv (j, 1)) : ℂ) * Complex.I
  map_add' p q := by
    simp only [PiLp.add_apply, Complex.ofReal_add]
    ring
  map_smul' c p := by
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
      Complex.real_smul]
    ring

/-- **Conjugate complex coordinates on $\mathbb C^n$.** For an index $j$ counted from zero, the
conjugate coordinate $\bar\zeta_{j+1} = x_{j+1} - i y_{j+1}$, a real-linear map to $\mathbb C$; as
a one-form, it is $d\bar\zeta_{j+1}$. Here $n \ge 1$, as the page fixes; the formula does not use
it.

Source: as defined on the repository page `bochner-martinelli-form.md` in the folder
`bochner-martinelli-kernel/` of `graph/roadmap/Analysis/complex-analysis/cauchy-theory/`
`cauchy-green-transform-and-the-d-bar-equation/`, which credits [Jiří Lebl, *Tasty Bits of
Several Complex Variables*][lebl2026scv] (v4.5 (December 9, 2026), §5.1, kernel definition and
orientation convention preceding and following Theorem 5.1.1, p. 157; bidegree convention in
Definition 4.4.1, p. 138) (not read; unverified). -/
def conjCoord [NeZero n] (j : Fin n) : EuclideanSpace ℝ (Fin (n * 2)) →ₗ[ℝ] ℂ :=
  Complex.conjAe.toLinearMap.comp (complexCoord n j)

/-- **The ordered coordinate one-forms.** The one-forms
$d\bar\zeta_1, d\zeta_1, \dots, d\bar\zeta_n, d\zeta_n$ in this order: position $2j$ carries
$d\bar\zeta_{j+1}$ and position $2j + 1$ carries $d\zeta_{j+1}$, counting from zero. Here
$n \ge 1$, as the page fixes; the formula does not use it.

Source: as defined on the repository page `bochner-martinelli-form.md` in the folder
`bochner-martinelli-kernel/` of `graph/roadmap/Analysis/complex-analysis/cauchy-theory/`
`cauchy-green-transform-and-the-d-bar-equation/`, which credits [Jiří Lebl, *Tasty Bits of
Several Complex Variables*][lebl2026scv] (v4.5 (December 9, 2026), §5.1, kernel definition and
orientation convention preceding and following Theorem 5.1.1, p. 157; bidegree convention in
Definition 4.4.1, p. 138) (not read; unverified). -/
def orderedOneForm [NeZero n] (s : Fin (n * 2)) : EuclideanSpace ℝ (Fin (n * 2)) →ₗ[ℝ] ℂ :=
  if (finProdFinEquiv.symm s).2 = 0 then conjCoord n (finProdFinEquiv.symm s).1
  else complexCoord n (finProdFinEquiv.symm s).1

/-- **Positions with one removed.** For $n \ge 1$ and an index $k$ counted from zero, the
increasing enumeration of the $2n - 1$ positions of the ordered one-forms other than the position
of $d\bar\zeta_{k+1}$.

Source: introduced here, for the wedges $A_k$ of the repository page `bochner-martinelli-form.md`
in the folder `bochner-martinelli-kernel/` of `graph/roadmap/Analysis/complex-analysis/`
`cauchy-theory/cauchy-green-transform-and-the-d-bar-equation/`. -/
def omitIndex [NeZero n] (k : Fin n) (r : Fin (n * 2 - 1)) : Fin (n * 2) :=
  have h : n * 2 - 1 + 1 = n * 2 := by
    have := NeZero.pos n
    omega
  Fin.cast h ((Fin.cast h.symm (finProdFinEquiv (k, 0))).succAbove r)

/-- **The determinant over the reals.** For a natural number $m$, the determinant of complex
$m \times m$ matrices as a real alternating map of the rows.

Source: introduced here, for the wedges $A_k$ of the repository page `bochner-martinelli-form.md`
in the folder `bochner-martinelli-kernel/` of `graph/roadmap/Analysis/complex-analysis/`
`cauchy-theory/cauchy-green-transform-and-the-d-bar-equation/`. -/
def detReal (m : ℕ) : (Fin m → ℂ) [⋀^Fin m]→ₗ[ℝ] ℂ :=
  { (Matrix.detRowAlternating : (Fin m → ℂ) [⋀^Fin m]→ₗ[ℂ] ℂ).toMultilinearMap.restrictScalars ℝ
    with
    map_eq_zero_of_eq' := fun v _ _ h hij => Matrix.detRowAlternating.map_eq_zero_of_eq v h hij }

/-- **The wedge with one antiholomorphic differential removed.** For $n \ge 1$, let $A_k$ denote
the wedge in the order

$$d\bar\zeta_1,\ d\zeta_1,\ldots,d\bar\zeta_n,\ d\zeta_n$$

with just $d\bar\zeta_k$ removed. In particular $d\zeta_k$ remains in its position. It is the real
alternating $(2n - 1)$-linear map to $\mathbb C$ sending tangent vectors
$v_1, \dots, v_{2n-1}$ to the determinant of the matrix whose entry in row $r$ and column $c$
is the $r$-th remaining one-form evaluated at $v_c$.

Source: as defined on the repository page `bochner-martinelli-form.md` in the folder
`bochner-martinelli-kernel/` of `graph/roadmap/Analysis/complex-analysis/cauchy-theory/`
`cauchy-green-transform-and-the-d-bar-equation/`, which credits [Jiří Lebl, *Tasty Bits of
Several Complex Variables*][lebl2026scv] (v4.5 (December 9, 2026), §5.1, kernel definition and
orientation convention preceding and following Theorem 5.1.1, p. 157; bidegree convention in
Definition 4.4.1, p. 138) (not read; unverified). -/
def wedgeOmitting [NeZero n] (k : Fin n) :
    EuclideanSpace ℝ (Fin (n * 2)) [⋀^Fin (n * 2 - 1)]→ₗ[ℝ] ℂ :=
  (detReal (n * 2 - 1)).compLinearMap
    (LinearMap.pi fun r => orderedOneForm n (omitIndex n k r))

/-- **The Bochner–Martinelli differential form.** Fix $n \ge 1$ and $z \in \mathbb C^n$. The
Bochner–Martinelli kernel in the integration variable $\zeta$ is the complex $(n, n-1)$-form

$$\omega(\zeta,z)=\frac{(n-1)!}{(2\pi i)^n}
\sum_{k=1}^n\frac{\bar\zeta_k-\bar z_k}{\|\zeta-z\|^{2n}}A_k,$$

where $\|\cdot\|$ is the Euclidean norm. Its value at $\zeta$ is a real alternating
$(2n - 1)$-linear map to $\mathbb C$. The page's requirement $\zeta \ne z$ is an argument of the
definition; the formula does not use it.

Source: as defined on the repository page `bochner-martinelli-form.md` in the folder
`bochner-martinelli-kernel/` of `graph/roadmap/Analysis/complex-analysis/cauchy-theory/`
`cauchy-green-transform-and-the-d-bar-equation/`, which credits [Jiří Lebl, *Tasty Bits of
Several Complex Variables*][lebl2026scv] (v4.5 (December 9, 2026), §5.1, kernel definition and
orientation convention preceding and following Theorem 5.1.1, p. 157; bidegree convention in
Definition 4.4.1, p. 138) (not read; unverified). -/
@[nolint unusedArguments]
def bochnerMartinelliForm [NeZero n] (z ζ : EuclideanSpace ℝ (Fin (n * 2))) (_h : ζ ≠ z) :
    EuclideanSpace ℝ (Fin (n * 2)) [⋀^Fin (n * 2 - 1)]→ₗ[ℝ] ℂ :=
  (((n - 1).factorial : ℂ) / (2 * Real.pi * Complex.I) ^ n) •
    ∑ k : Fin n, ((conj (complexCoord n k ζ) - conj (complexCoord n k z)) /
      ((‖ζ - z‖ : ℂ) ^ (2 * n))) • wedgeOmitting n k

/-- **The real orientation of $\mathbb C^n$.** The real orientation is
$dx_1\wedge dy_1\wedge\cdots\wedge dx_n\wedge dy_n$ for $\zeta_j=x_j+i y_j$: the coordinate
wedge of all $2n$ real coordinates in this order, evaluated on $2n$ tangent vectors. Here
$n \ge 1$, as the page fixes; the formula does not use it.

Source: as defined on the repository page `bochner-martinelli-form.md` in the folder
`bochner-martinelli-kernel/` of `graph/roadmap/Analysis/complex-analysis/cauchy-theory/`
`cauchy-green-transform-and-the-d-bar-equation/`, which credits [Jiří Lebl, *Tasty Bits of
Several Complex Variables*][lebl2026scv] (v4.5 (December 9, 2026), §5.1, kernel definition and
orientation convention preceding and following Theorem 5.1.1, p. 157; bidegree convention in
Definition 4.4.1, p. 138) (not read; unverified). -/
@[nolint unusedArguments]
def realOrientation [NeZero n] (v : Fin (n * 2) → EuclideanSpace ℝ (Fin (n * 2))) : ℝ :=
  WantedExt.Geometry.BoundaryDifferentialFormsWanted.coordinateWedge id v

end MathlibExt.Analysis.Complex.BochnerMartinelliForm
