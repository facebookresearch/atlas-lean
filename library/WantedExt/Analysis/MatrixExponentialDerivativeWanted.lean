/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Unbundled.AlgebraNorm
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose

/-!
# First-order approximation of the matrix exponential derivative

The direction $J$ perturbs the matrix $Q$, not the time $t$. The approximation $t e^{tQ}J$
keeps the constant term of the conjugated integrand. The affine correction below adds
two constant terms and a term proportional to $t$ to the approximation error.
-/

public section

open NormedSpace (exp)
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {d : ℕ+}

/-- **Directional derivative of the matrix exponential.** For real square matrices $Q,J$ of
positive size and real $t$, the derivative at $\epsilon=0$ of $e^{t(Q+\epsilon J)}$ is the
Fréchet derivative of $A\mapsto e^{tA}$ at $Q$ applied to $J$. It is $e^{tQ}$ times the
oriented integral of $e^{-sQ}Je^{sQ}$ from $0$ to $t$. This integral is the sum over
$n\ge 0$ of

$$\frac{t^{n+1}}{(n+1)!}\sum_{l=0}^n(-1)^l\binom{n}{l} Q^l J Q^{n-l}.$$

For commuting $Q,J$ the derivative is exactly $t e^{tQ}J$. The source states the integral
formula for nonnegative time; the target includes negative time as well.

Source: [G. Didier et al., *On the surprising effectiveness of a simple matrix exponential
derivative approximation, …* (Eqs. (2)–(4), (14)–(15) and text after (15))][didier2024matrixexp]. -/
theorem_wanted exp_smul_directionalDerivative (Q J : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    let D := fderiv ℝ (fun A : Matrix (Fin d) (Fin d) ℝ => exp (t • A)) Q J
    let K := ∫ s in (0 : ℝ)..t, exp ((-s) • Q) * J * exp (s • Q)
    HasDerivAt (fun ε : ℝ => exp (t • (Q + ε • J))) D 0 ∧
      D = exp (t • Q) * K ∧
      HasSum (fun n : ℕ =>
        (t ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) •
          ∑ l ∈ Finset.range (n + 1),
            ((-1 : ℝ) ^ l * n.choose l) • (Q ^ l * J * Q ^ (n - l))) K ∧
      (Commute Q J → D = t • (exp (t • Q) * J))

/-- **Evolution of the first-order error.** For real square matrices $Q,J$ of positive size,
let $E(t)$ be the derivative of $A\mapsto e^{tA}$ at $Q$ in direction $J$, minus $t e^{tQ}J$.
Then $E(0)=0$ and, for every real $t$,

$$E'(t)=QE(t)+Je^{tQ}-e^{tQ}J,\qquad
E(t)=e^{tQ}\int_0^t(e^{-sQ}Je^{sQ}-J)\,ds.$$

The integral is oriented; the target also covers times before zero.

Source: [G. Didier et al., *On the surprising effectiveness of a simple matrix exponential
derivative approximation, …* (Eqs. (7), (12)–(18))][didier2024matrixexp]. -/
theorem_wanted exp_smul_firstOrder_error (Q J : Matrix (Fin d) (Fin d) ℝ) :
    let E := fun t : ℝ => fderiv ℝ (fun A : Matrix (Fin d) (Fin d) ℝ => exp (t • A)) Q J -
      t • (exp (t • Q) * J)
    E 0 = 0 ∧ ∀ t : ℝ,
      HasDerivAt E (Q * E t + J * exp (t • Q) - exp (t • Q) * J) t ∧
      E t = exp (t • Q) * (∫ s in (0 : ℝ)..t, exp ((-s) • Q) * J * exp (s • Q) - J)

/-- **Affine-corrected error bound.** Let $Q,J,R$ be real square matrices of positive size
with $RQR=R$ and $QR=RQ$. Set $U=I-RQ$, $V=I-QR$. Suppose $e^{sQ}U=U$ and $Ve^{sQ}=V$
for all real $s$. In any submultiplicative matrix norm with
$\|Qe^{sQ}\|\le C_0 e^{-\kappa s}$ for $s\ge 0$ and $C_0,\kappa>0$, the derivative
$D_J$ of $A\mapsto e^{tA}$ at $Q$ along $J$ satisfies, for $t\ge 0$,

$$\|RJV+UJR+tUJQR+D_J-t e^{tQ}J\|\le C(1+t)e^{-\kappa t},$$

where $C=C_0(\|UJR^2\|+\|R^2JV\|+\|RJ\|)+C_0^2\|RJR\|$.
The sign of $UJR$ is a correction to the source: (24) prints $-UJR$, not $+UJR$.

Source: [G. Didier et al., *On the surprising effectiveness of a simple matrix exponential
derivative approximation, …* (Eq. (18), Theorem 1, Eqs. (20)–(25))][didier2024matrixexp]. -/
theorem_wanted exp_smul_affine_error_le (Q J R : Matrix (Fin d) (Fin d) ℝ)
    (N : AlgebraNorm ℝ (Matrix (Fin d) (Fin d) ℝ)) (C₀ κ : ℝ) (hC₀ : 0 < C₀) (hκ : 0 < κ)
    (hR : R * Q * R = R) (hcomm : Commute Q R)
    (hleft : ∀ s : ℝ, exp (s • Q) * (1 - R * Q) = 1 - R * Q)
    (hright : ∀ s : ℝ, (1 - Q * R) * exp (s • Q) = 1 - Q * R)
    (hdecay : ∀ s : ℝ, 0 ≤ s → N (Q * exp (s • Q)) ≤ C₀ * Real.exp (-κ * s))
    (t : ℝ) (ht : 0 ≤ t) :
    let U := 1 - R * Q
    let V := 1 - Q * R
    let C := C₀ * (N (U * J * R ^ 2) + N (R ^ 2 * J * V) + N (R * J)) + C₀ ^ 2 * N (R * J * R)
    let D := fderiv ℝ (fun A : Matrix (Fin d) (Fin d) ℝ => exp (t • A)) Q J
    N (R * J * V + U * J * R + t • (U * J * Q * R) + D - t • (exp (t • Q) * J)) ≤
      C * (1 + t) * Real.exp (-κ * t)

/-- **Two classes satisfying the decay hypotheses.** A real square matrix $Q$ of positive
size diagonalizable over $\mathbb C$ with each eigenvalue zero or of negative real part
admits a real $R$ with $RQR=R$, $QR=RQ$, $e^{sQ}(I-RQ)=I-RQ$ and
$(I-QR)e^{sQ}=I-QR$ for all real $s$, and in every submultiplicative matrix norm there
are $C_0,\kappa>0$ with $\|Qe^{sQ}\|\le C_0e^{-\kappa s}$ for all $s\ge 0$.
For symmetric $Q$ with nonpositive eigenvalues its Moore–Penrose inverse works as $R$.

Source: [G. Didier et al., *On the surprising effectiveness of a simple matrix exponential
derivative approximation, …* (Remark 1(ii)–(iii), Eqs. (30)–(33))][didier2024matrixexp]. -/
theorem_wanted exp_smul_decay_conditions (Q : Matrix (Fin d) (Fin d) ℝ) :
    let admissible := fun R : Matrix (Fin d) (Fin d) ℝ =>
      R * Q * R = R ∧ Commute Q R ∧
      (∀ s : ℝ, exp (s • Q) * (1 - R * Q) = 1 - R * Q) ∧
      (∀ s : ℝ, (1 - Q * R) * exp (s • Q) = 1 - Q * R) ∧
      ∀ N : AlgebraNorm ℝ (Matrix (Fin d) (Fin d) ℝ), ∃ C₀ κ : ℝ, 0 < C₀ ∧ 0 < κ ∧
        ∀ s : ℝ, 0 ≤ s → N (Q * exp (s • Q)) ≤ C₀ * Real.exp (-κ * s)
    (∀ (P : (Matrix (Fin d) (Fin d) ℂ)ˣ) (z : Fin d → ℂ),
      Q.map Complex.ofReal * P.val = P.val * diagonal z →
      (∀ i, (z i).re < 0 ∨ z i = 0) → ∃ R, admissible R) ∧
    (Q.IsSymm → (∀ x ∈ spectrum ℝ Q, x ≤ 0) → admissible Q.moorePenrose)

/-- **Dimension-dependent operator-norm bound.** Let $Q$ be real symmetric of positive
size $d$ with largest eigenvalue zero. Suppose $0<\mu_1\le\mu_2$ and each nonzero
eigenvalue has modulus in $[\mu_1 d,\mu_2 d]$. Write $R$ for the Moore–Penrose inverse
and $D_J$ for the derivative of $A\mapsto e^{tA}$ at $Q$ along a real matrix $J$.
For $t\ge 0$ the Euclidean operator norm satisfies

$$\|t(I-RQ)JQR+D_J-t e^{tQ}J\|_{op}\le
\left(\frac{\mu_2}{\mu_1^2}(2/d+\mu_1+\mu_2)(1+t)e^{-t\mu_1d}
+\frac{2}{\mu_1d}\right)\|J\|_{op}.$$

The source assumes a gap below a simple zero in (37). It does not state (39) for the
arbitrary multiplicity of zero allowed here.

Source: [G. Didier et al., *On the surprising effectiveness of a simple matrix exponential
derivative approximation, …* (Theorem 2, Eqs. (37), (39))][didier2024matrixexp]. -/
theorem_wanted exp_smul_operator_error_le_of_isSymm (Q J : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Q.IsSymm) (hzero : 0 ∈ spectrum ℝ Q) (hnonpos : ∀ x ∈ spectrum ℝ Q, x ≤ 0)
    (μ₁ μ₂ : ℝ) (hμ₁ : 0 < μ₁) (hμ₂ : μ₁ ≤ μ₂)
    (hgap : ∀ x ∈ spectrum ℝ Q, x ≠ 0 → μ₁ * (d : ℕ) ≤ |x| ∧ |x| ≤ μ₂ * (d : ℕ))
    (t : ℝ) (ht : 0 ≤ t) :
    let n : ℝ := (d : ℕ)
    let R := Q.moorePenrose
    let D := fderiv ℝ (fun A : Matrix (Fin d) (Fin d) ℝ => exp (t • A)) Q J
    ‖t • ((1 - R * Q) * J * Q * R) + D - t • (exp (t • Q) * J)‖ ≤
      (μ₂ / μ₁ ^ 2 * (2 / n + μ₁ + μ₂) * (1 + t) * Real.exp (-t * μ₁ * n) +
        2 / (μ₁ * n)) * ‖J‖

end Matrix
