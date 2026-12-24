/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.NeighboringNewtonEdges

open MvPolynomial MetaMathlibExt
open MathlibExt.Analysis.NeighboringNewtonEdgesAIMSeveralComplexVariablesProblem29Wanted
open scoped ComplexOrder ComplexConjugate

-- The index order is z, conjugate z, w, conjugate w.
example (x : EuclideanSpace ℂ (Fin 2)) :
    evalZW (X 0 * X 3 + X 1 * X 2) x = x 0 * conj (x 1) + conj (x 0) * x 1 := by
  simp [evalZW]

-- An empty Newton diagram has no edges, even though the zero polynomial is psh.
example : IsPlurisubharmonic 0 := by
  refine ⟨fun x => by simp [evalZW], fun x => ?_⟩
  simp only [evalZW, map_zero, Complex.zero_re, complexHessian_const]
  exact Matrix.PosSemidef.zero

example (S : Set (ℕ × ℕ)) : ¬ IsExtremeEdge 0 S := by
  rintro ⟨hs, ⟨e, he, -⟩, -⟩
  simpa [newtonDiagram] using hs he

-- Exponents of z and its conjugate contribute to the same degree.
example : newtonDiagram (X 0 * X 1) = {(2, 0)} := by
  rw [X, X, monomial_mul_monomial]
  ext p
  simp [newtonDiagram, support_monomial, eq_comm]

-- Keeping every bidegree recovers the original coefficients.
example (P : MvPolynomial (Fin 4) ℂ) : truncation P Set.univ = P := by
  simp [truncation]

example : ¬ neighboringEdgesTruncationPsh := neighboringEdgesTruncationPsh_refuted
