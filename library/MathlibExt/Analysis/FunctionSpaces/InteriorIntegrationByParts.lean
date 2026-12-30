/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.PoissonDirichlet
import MathlibExt.Analysis.PDE.NeumannGraph

/-!
# Integration by parts for interior smooth functions against whole-space tests

For `v ∈ C_c^∞(Ω)` and `φ ∈ C_c^∞(ℝⁿ)`, integration by parts over `Ω` in one coordinate has no
boundary term. Only `v` is supported in `Ω`: the restriction of `φ` to `Ω` need not have compact
support in `Ω`.
-/

public section

open MeasureTheory Set
open scoped ContDiff
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.PDE.NeumannCylinder.Neumann
  (hasGradient_iff hasGradient_test testGrad_ae test_ae)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

namespace MathlibExt.Analysis.FunctionSpaces.InteriorIntegrationByParts

/-- **Integration by parts for interior smooth functions against whole-space tests.** Let
$\Omega \subseteq \mathbb{R}^n$ be open, let $v \in C_c^\infty(\Omega)$ and let
$\varphi \in C_c^\infty(\mathbb{R}^n)$, where $C_c^\infty$ denotes the smooth functions with
compact support in the indicated open set. Then for each coordinate $j$, with $\partial_j$ the
classical partial derivative,
$$-\int_\Omega v\, \partial_j \varphi\, dx = \int_\Omega (\partial_j v)\, \varphi\, dx.$$
The restriction of $\varphi$ to $\Omega$ need not have compact support in $\Omega$. The openness of
$\Omega$ is not used: the identity holds for every set $\Omega$ that contains the support of $v$.

Source: Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, §1.9, Theorem 1.25, proof, p. 23
(the integration-by-parts identity for a compactly supported smooth approximant and a whole-space
test function). -/
theorem neg_setIntegral_mul_partialDeriv_eq {n : ℕ} {Ω : Set (E n)} (_hΩ : IsOpen Ω)
    {v φ : E n → ℝ} (hv : IsTestFunctionOn Ω v) (hφ : IsTestFunctionOn univ φ) (j : Fin n) :
    -∫ x in Ω, v x * partialDeriv j φ x = ∫ x in Ω, partialDeriv j v x * φ x := by
  have h := (hasGradient_iff (test_ae Ω hφ) (testGrad_ae Ω hφ)).1 (hasGradient_test Ω hφ) j v hv
  simp only [mul_comm (v _), mul_comm (partialDeriv j v _)]
  exact h.symm

end MathlibExt.Analysis.FunctionSpaces.InteriorIntegrationByParts
