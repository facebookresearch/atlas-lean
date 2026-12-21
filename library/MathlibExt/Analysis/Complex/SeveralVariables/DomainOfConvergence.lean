/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.WeightedL1

/-!
# Domain of convergence of a power series at the origin

For complex coefficients $c_\alpha$ indexed by multi-indices $\alpha \in \mathbb{N}_0^n$, write
$z^\alpha = \prod_{j=1}^n z_j^{\alpha_j}$, with factors of exponent zero equal to one. For the
power series $\sum_\alpha c_\alpha z^\alpha$, the set
$W = \{z \in \mathbb{C}^n : \sum_\alpha |c_\alpha z^\alpha| < \infty\}$ is where it converges
absolutely, and its domain of convergence is the interior of $W$ in $\mathbb{C}^n$, which need not
be all of $W$.

## Main definitions

* `MathlibExt.SeveralComplexVariables.absConvergenceSet`: the set $W$.
* `MathlibExt.SeveralComplexVariables.domainOfConvergence`: the interior of $W$.

## Main statements

* `MathlibExt.SeveralComplexVariables.mem_absConvergenceSet_iff`: $z \in W$ exactly when the
  family $|c_\alpha z^\alpha|$ is summable.

## Implementation notes

A power series in $n$ variables is a `MvPowerSeries (Fin n) ℂ`, whose coefficients are indexed by
the multi-indices `Fin n →₀ ℕ`, and $\mathbb{C}^n$ is `Fin n → ℂ` with the product topology. The
absolute convergence at $z$ is the finiteness of the weighted $\ell^1$ norm
`MathlibExt.SeveralComplexVariables.HasL1Bound` at the polyradius $(|z_1|, \dots, |z_n|)$: the
term $|c_\alpha z^\alpha| = |c_\alpha| \prod_j |z_j|^{\alpha_j}$ is the coefficient modulus times
the weight `MathlibExt.SeveralComplexVariables.polyradiusWeight`. `mem_absConvergenceSet_iff`
restates membership as summability of $|c_\alpha z^\alpha|$; a family of nonnegative reals has a
finite sum exactly when it is summable.

## References

* [J. Lebl, *Tasty Bits of Several Complex Variables* (§1.2, pp. 18–19 (multi-indices, monomials
  and absolute convergence) and p. 23 (definition following Proposition 1.2.3))][lebl2026scv]
  (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.SeveralComplexVariables

variable {n : ℕ}

/-- **Absolute convergence set of a power series.** For a power series
$\sum_\alpha c_\alpha z^\alpha$ in $n$ complex variables, with
$z^\alpha = \prod_j z_j^{\alpha_j}$, the set $W$ of the points $z \in \mathbb{C}^n$ with
$\sum_\alpha |c_\alpha z^\alpha| < \infty$: the points at which the series of the moduli
$|c_\alpha| \prod_j |z_j|^{\alpha_j}$ has a finite sum.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§1.2, pp. 18–19 (multi-indices,
monomials and absolute convergence) and p. 23 (definition following Proposition
1.2.3))][lebl2026scv] (not read; unverified). -/
noncomputable def absConvergenceSet (Φ : MvPowerSeries (Fin n) ℂ) : Set (Fin n → ℂ) :=
  {z | HasL1Bound (fun j => ‖z j‖) Φ}

/-- **Domain of convergence of a power series at the origin.** For a power series
$\sum_\alpha c_\alpha z^\alpha$ in $n$ complex variables, the domain of convergence is the
interior in $\mathbb{C}^n$ of the set $W$ of the points $z$ with
$\sum_\alpha |c_\alpha z^\alpha| < \infty$; it need not be all of $W$.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§1.2, pp. 18–19 (multi-indices,
monomials and absolute convergence) and p. 23 (definition following Proposition
1.2.3))][lebl2026scv] (not read; unverified). -/
noncomputable def domainOfConvergence (Φ : MvPowerSeries (Fin n) ℂ) : Set (Fin n → ℂ) :=
  interior (absConvergenceSet Φ)

/-- **Absolute convergence as summability of the moduli.** For a power series
$\sum_\alpha c_\alpha z^\alpha$ in $n$ complex variables and a point $z \in \mathbb{C}^n$, the
point lies in the set $W$ of absolute convergence if and only if the family of the moduli
$|c_\alpha z^\alpha|$, with $z^\alpha = \prod_j z_j^{\alpha_j}$, is summable.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§1.2, pp. 18–19 (multi-indices,
monomials and absolute convergence) and p. 23 (definition following Proposition
1.2.3))][lebl2026scv] (not read; unverified). The proof is derived here. -/
theorem mem_absConvergenceSet_iff (Φ : MvPowerSeries (Fin n) ℂ) (z : Fin n → ℂ) :
    z ∈ absConvergenceSet Φ ↔
      Summable fun α : Fin n →₀ ℕ => ‖MvPowerSeries.coeff α Φ * α.prod fun j k => z j ^ k‖ := by
  simp only [absConvergenceSet, Set.mem_ofPred_eq, HasL1Bound, polyradiusWeight, norm_mul]
  congr! with α
  rw [Finsupp.prod, Finsupp.prod, norm_prod]
  simp [norm_pow]

end MathlibExt.SeveralComplexVariables
