/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Trace
public import MathlibExt.GroupTheory.MinimalNontrivialRepresentationDegree
public import MathlibExt.RepresentationTheory.FourierTransformFiniteGroup

/-!
# Frobenius degree bound and quasirandomness of `SL₂(𝔽_p)`

Every nontrivial complex representation of `SL₂(𝔽_p)`, for an odd prime `p`, has dimension at
least `(p - 1)/2`, which is to say the group is `(p - 1)/2`-quasirandom. Every nontrivial
eigenspace of a convolution operator on the group is such a representation, so each nontrivial
eigenvalue is repeated at least that often, and taking the trace of an even power of the
operator turns a bound on the `ℓ²` norm of a convolution power into a spectral gap.

Convolution and its powers are the repository's `conv` and `convPow`; a measure on the group
is a function `μ : G → ℝ`, symmetric and summing to one, and `convolutionOperator μ` sends `f`
to `μ * f`.

## References

* J. Bourgain and A. Gamburd, *Uniform expansion bounds for Cayley graphs of SL₂(𝔽_p)*,
  Ann. of Math. 167(2):625–642, 2008, Sections 2 and 3, pp. 628–630,
  https://doi.org/10.4007/annals.2008.167.625.
* W. T. Gowers, *Quasirandom groups*, Combin. Probab. Comput. 17(3):363–387, 2008,
  Theorem 3.1 and Section 4, https://doi.org/10.1017/S0963548307008826.
-/

@[expose] public section

namespace WantedExt.GraphTheory.FrobeniusQuasirandomnessSL2

open scoped MatrixGroups
open MathlibExt.RepresentationTheory.FourierTransformFiniteGroup
open MathlibExt.GroupTheory.MinimalNontrivialRepresentationDegreeWanted

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- **A symmetric probability measure on a finite group.** Nonnegative, summing to one, and
unchanged by inversion.

Source: J. Bourgain and A. Gamburd, *Uniform expansion bounds for Cayley graphs of SL₂(𝔽_p)*,
Ann. of Math. 167(2):625–642, 2008, Section 3, Proposition 2 and the display (16), p. 630,
where the measures are the symmetric probability measures on the group,
https://doi.org/10.4007/annals.2008.167.625. -/
def IsSymmetricProbability (μ : G → ℝ) : Prop :=
  (∀ g, 0 ≤ μ g) ∧ ∑ g, μ g = 1 ∧ ∀ g, μ g⁻¹ = μ g

/-- **The convolution operator of a measure.** The linear map sending `f` to `μ * f`, the
repository's `conv μ f`.

Source: J. Bourgain and A. Gamburd, *Uniform expansion bounds for Cayley graphs of SL₂(𝔽_p)*,
Ann. of Math. 167(2):625–642, 2008, Section 2, pp. 628–629, where the spectrum of the
adjacency operator of the Cayley graph of a symmetric generating set `S`, which has the same
eigenvalues as `|S|` times this operator for the uniform measure on `S`, carries the argument,
https://doi.org/10.4007/annals.2008.167.625. -/
def convolutionOperator (μ : G → ℝ) : (G → ℝ) →ₗ[ℝ] (G → ℝ) where
  toFun := conv μ
  map_add' f g := by
    funext x; simp only [conv, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  map_smul' c f := by
    funext x
    simp only [conv, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring

/-- **Frobenius degree bound and the quasirandomness trace criterion for `SL₂(𝔽_p)`.**

Let `p` be an odd prime and `G = SL₂(𝔽_p)`.

* `G` has `p (p² - 1)` elements.
* `G` is `(p - 1)/2`-quasirandom: every nontrivial finite-dimensional complex representation
  of it has dimension at least `(p - 1)/2`.
* For a symmetric probability measure `μ` on `G` and every `k ≥ 1`, the trace of the `2k`-th
  power of the convolution operator is `|G|` times the squared `ℓ²` norm of the `k`-th
  convolution power, and every eigenvalue of the convolution operator on a function summing
  to zero satisfies `((p - 1)/2) λ^{2k} ≤ |G| ‖μ^{*k}‖₂² - 1`.

The eigenvalue clause is the page's `λ₁(μ)`, written as a bound on each eigenvalue of the
operator on the functions orthogonal to the constants rather than on the operator norm there;
for a symmetric measure the operator is self-adjoint, so the two agree.

Source: J. Bourgain and A. Gamburd, *Uniform expansion bounds for Cayley graphs of SL₂(𝔽_p)*,
Ann. of Math. 167(2):625–642, 2008, Section 2: the order of the group is on p. 630, and the degree
bound is their (6) on p. 628, for irreducible representations and attributed to Frobenius. Their
(7) on p. 629 is a trace formula for the adjacency matrix of a Cayley graph; with their (9) and the
display at the top of p. 630 it gives the trace identity for the uniform measure on a symmetric
generating set. Their (12)–(13) on p. 630 combine this with the degree bound for the largest
nontrivial eigenvalue of that matrix, https://doi.org/10.4007/annals.2008.167.625. Extending the
trace identity to every symmetric probability measure and the degree bound to all nontrivial
representations, and stating the combination for every eigenvalue on a mean-zero function with
`|G| ‖μ^{*k}‖₂² - 1` on the right, is proposed here. W. T. Gowers,
*Quasirandom groups*, Combin. Probab. Comput. 17(3):363–387, 2008, states the degree bound as
Theorem 3.1 for `PSL₂(q)` and draws the quasirandomness consequences in Section 4,
https://doi.org/10.1017/S0963548307008826. -/
public theorem_wanted frobeniusDegreeBound_and_traceCriterion
    (p : ℕ) [Fact p.Prime] (hodd : Odd p) :
    Fintype.card SL(2, ZMod p) = p * (p ^ 2 - 1) ∧
    IsQuasirandom SL(2, ZMod p) (((p : ℝ) - 1) / 2) ∧
    (∀ μ : SL(2, ZMod p) → ℝ, IsSymmetricProbability μ → ∀ k : ℕ, 1 ≤ k →
      LinearMap.trace ℝ (SL(2, ZMod p) → ℝ) (convolutionOperator μ ^ (2 * k)) =
          (Fintype.card SL(2, ZMod p) : ℝ) * ∑ x, convPow μ k x ^ 2 ∧
        ∀ (lam : ℝ) (f : SL(2, ZMod p) → ℝ), f ≠ 0 → ∑ x, f x = 0 →
          convolutionOperator μ f = lam • f →
            ((p : ℝ) - 1) / 2 * lam ^ (2 * k) ≤
              (Fintype.card SL(2, ZMod p) : ℝ) * ∑ x, convPow μ k x ^ 2 - 1)

end WantedExt.GraphTheory.FrobeniusQuasirandomnessSL2
