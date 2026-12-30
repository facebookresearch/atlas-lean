/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.OjaRuleTendstoOja
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Equilibria and input bias in the inspecific Oja model
-/

namespace WantedExt.Biology.Neuroscience.InspecificOja

open Matrix Module.End OjaRuleWanted Filter Topology

/-- **Equilibria of the inspecific Oja model.** For $n\ge 2$, the error matrix $E$ has
diagonal $q$ and off-diagonal entries $\epsilon$, with $q+(n-1)\epsilon=1$ and
$0<\epsilon<1/n<q<1$. Include also the no-crosstalk endpoint $(q,\epsilon)=(1,0)$.
The real positive semidefinite covariance $C$ has diagonal $v+\delta_j$ for nonincreasing
nonnegative biases and off-diagonal entries $\pm c$. Write $A=EC$.

**Equilibria and reduction without crosstalk (derived here).**
At nonzero learning rate the equilibria satisfy exactly
$Aw=(w^TCw)w$: the origin and the eigenvectors with eigenvalue $\sqrt{w^TCw}^{\,2}$.
At zero rate every weight is stationary. Without crosstalk $A=C$ and the field per unit
learning rate is the ordinary Oja field.

**Convergence of the averaged Oja rule (Oja, 1982; `tendsto_oja`).** For $q=1$, if $C$ has
a simple positive largest eigenvalue with unit eigenvector $u$,
a unit-rate solution on $[0,\infty)$ tends to $u$ or $-u$ according as its initial projection
on $u$ is positive or negative.

For common off-diagonal value $c$ and strictly decreasing biases, $A$ has $n$ distinct real
eigenvalues $\xi_j$ in decreasing order. Rădulescu's Proposition 3.1 concerns $c<0$ only;
the case $c\ge 0$ is derived here.

For $c<0$ put $d_j=v+\delta_j-c$, $f_j=\epsilon d_j+c$ and $\lambda_j=(q-\epsilon)d_j$.
Rădulescu gives the column form of $A-tI$ and the determinant identity (10) in Appendix 2:
in column $j$ the off-diagonal entries are $f_j$ and the diagonal entry is $qd_j+c-t$.
At $t=\lambda_j$ the determinant is $f_j(q-\epsilon)^{n-1}\prod_{i\ne j}(\delta_i-\delta_j)$.
The critical values $e_j=-c/d_j$ of (11) are positive and strictly increasing, the $\lambda_j$
strictly decreasing. The sign of $f_j$ is that of $\epsilon-e_j$.

Rădulescu notes that $v>(n-1)|c|$ puts all thresholds below $1/n$. The weaker sufficient
condition $v+\delta_n>(n-1)|c|$ is derived here. Under this condition, away from the
thresholds, the interlacing of Appendix 2, cases (I)–(III), puts $\xi_j$ below $\lambda_j$
for $\epsilon<e_j$ and above it for $\epsilon>e_j$. For $i<j$ both $\xi_i$ and $\lambda_i$
exceed both $\xi_j$ and $\lambda_j$. The individual crossing statement is derived here:
whenever $e_j<1/n$, $\xi_j$ passes through $\lambda_j$ from below at $e_j$.

For common covariance $c<0$, $0<\epsilon<e_1$ and exactly $k\ge 2$ maximal biases,
Rădulescu's Proposition 3.2 and the theorem closing Appendix 2 give $\lambda_1$ as the
largest eigenvalue with multiplicity $k-1$. The eigenspace dimensions are derived here:
a line for $k=2$ and dimension at least two for $k\ge 3$.

**Two examples (derived here, not in the source).** For three inputs with $v=1$, the
signs $(+,-,-)$ in positions $(12,13,23)$ admit a double
eigenvalue near $1.76273$ at $c\approx 0.112185$, biases near $(1.7032,1.0574,0.9871)$
and $\epsilon\approx 0.0534396$ (within half a unit of the last digit shown throughout).
With common covariance $-0.2$, zero biases and $\epsilon=0.05$, the top eigenvalue $1.02$
is double.

Source: [A. Rădulescu, *Input Statistics and Hebbian Cross-Talk Effects* (inspecific Oja
model, Proposition 3.2 and Appendix 2) (not read; unverified)][radulescu2012input]. -/
public theorem_wanted equilibria_and_input_bias :
    let E (n : ℕ) (q ε : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j => if i = j then q else ε
    (∀ (n : ℕ) (hn : 2 ≤ n) (q ε v c : ℝ) (δ : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ),
      q + (n - 1 : ℝ) * ε = 1 →
      ((0 < ε ∧ ε < 1 / n ∧ 1 / (n : ℝ) < q ∧ q < 1) ∨ (ε = 0 ∧ q = 1)) →
      Antitone δ → (∀ i, 0 ≤ δ i) → C.PosSemidef → (∀ i, C i i = v + δ i) →
      (∀ i j, i ≠ j → C i j = c ∨ C i j = -c) →
      let A := E n q ε * C
      let F (w : Fin n → ℝ) := A *ᵥ w - (w ⬝ᵥ C *ᵥ w) • w
      (∀ w : Fin n → ℝ,
        (∀ γ : ℝ, γ • F w = 0 ↔ γ = 0 ∨ A *ᵥ w = (w ⬝ᵥ C *ᵥ w) • w) ∧
        (F w = 0 ↔ w = 0 ∨ HasEigenvector A.mulVecLin (Real.sqrt (w ⬝ᵥ C *ᵥ w) ^ 2) w)) ∧
      (q = 1 → A = C ∧ F = ojaField C ∧
        ∀ (μ : ℝ) (u : Fin n → ℝ) (z : ℝ → Fin n → ℝ), IsTopEigenvector C μ u →
          (∀ t, 0 ≤ t → HasDerivAt z (F (z t)) t) →
          (0 < z 0 ⬝ᵥ u → Tendsto z atTop (𝓝 u)) ∧
          (z 0 ⬝ᵥ u < 0 → Tendsto z atTop (𝓝 (-u)))) ∧
      ((∀ i j, i ≠ j → C i j = c) →
        let first : Fin n := ⟨0, by omega⟩
        let last : Fin n := ⟨n - 1, by omega⟩
        let d (j : Fin n) := v + δ j - c
        let crit (j : Fin n) := -c / d j
        let f (j : Fin n) := ε * d j + c
        let lam (j : Fin n) := (q - ε) * d j
        (StrictAnti δ → ∃ ξ : Fin n → ℝ, StrictAnti ξ ∧
          (∀ j, HasEigenvalue A.mulVecLin (ξ j)) ∧
          (c < 0 → StrictMono crit ∧ StrictAnti lam ∧
            (∀ j, 0 < crit j ∧ (0 < f j ↔ crit j < ε) ∧ (f j = 0 ↔ ε = crit j) ∧
              (f j < 0 ↔ ε < crit j) ∧
              (∀ t : ℝ, ∀ i, (A - t • (1 : Matrix (Fin n) (Fin n) ℝ)) i j =
                if i = j then q * d j + c - t else f j) ∧
              (A - lam j • (1 : Matrix (Fin n) (Fin n) ℝ)).det =
                f j * (q - ε) ^ (n - 1) * ∏ i ∈ Finset.univ.erase j, (δ i - δ j) ∧
              (crit j < 1 / n → (ε < crit j → ξ j < lam j) ∧
                (ε = crit j → ξ j = lam j) ∧ (crit j < ε → lam j < ξ j))) ∧
            ((n - 1 : ℝ) * |c| < v + δ last → crit last < 1 / n ∧
              ((∀ j, ε ≠ crit j) → ∀ i j, i < j → ξ j < lam i ∧ lam j < ξ i)))) ∧
        (c < 0 → 0 < ε → ε < crit first → ∀ k : ℕ, 2 ≤ k → k ≤ n →
          (∀ i, δ i = δ first ↔ i.val < k) →
          let μ := lam first
          let r := Module.finrank ℝ (eigenspace A.mulVecLin μ)
          IsGreatest {t : ℝ | HasEigenvalue A.mulVecLin t} μ ∧
          A.charpoly.rootMultiplicity μ = k - 1 ∧ (k = 2 → r = 1) ∧ (3 ≤ k → 2 ≤ r)))) ∧
    (∃ c a b d ε μ : ℝ, |c - 0.112185| < 0.0000005 ∧ |a - 1.7032| < 0.00005 ∧
      |b - 1.0574| < 0.00005 ∧ |d - 0.9871| < 0.00005 ∧ |ε - 0.0534396| < 0.00000005 ∧
      |μ - 1.76273| < 0.000005 ∧
      let C := !![1 + a, c, -c; c, 1 + b, -c; -c, -c, 1 + d]
      C.PosSemidef ∧ (E 3 (1 - 2 * ε) ε * C).charpoly.rootMultiplicity μ = 2) ∧
    (let C : Matrix (Fin 3) (Fin 3) ℝ := !![1, -0.2, -0.2; -0.2, 1, -0.2; -0.2, -0.2, 1]
     let A := E 3 0.9 0.05 * C
     IsGreatest {t : ℝ | HasEigenvalue A.mulVecLin t} 1.02 ∧
       A.charpoly.rootMultiplicity 1.02 = 2)

end WantedExt.Biology.Neuroscience.InspecificOja
