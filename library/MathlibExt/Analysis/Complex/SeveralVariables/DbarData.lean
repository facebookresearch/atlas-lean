/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.CauchyGreenParam
public import Mathlib.Topology.Algebra.Support

/-!
# Compactly supported data for the scalar ∂̄ equation

We represent a $(0,1)$-form on $\mathbb C^n$ by its coefficients in the basis $d\bar z_j$.
The data and a candidate primitive are specified separately: compact support of the data
is not a support condition on the primitive.
-/

@[expose] public section

open scoped ContDiff

namespace Complex

variable {n : ℕ}

/-- The support of a $(0,1)$-form with coefficients $g_j : \mathbb C^n \to \mathbb C$ is the
union over $j$ of the closures of $\{z : g_j(z) \ne 0\}$. For $n=0$ the union is empty. -/
noncomputable def dbarDataSupport (g : Fin n → (Fin n → ℂ) → ℂ) : Set (Fin n → ℂ) :=
  ⋃ j, tsupport (g j)

/-- A $(0,1)$-form on $\mathbb C^n$ gives compatible compactly supported data for the scalar
$\bar\partial$ equation if each coefficient $g_j$ is real smooth and the closure of its nonzero
set is compact, and $\partial g_k/\partial\bar z_\ell = \partial g_\ell/\partial\bar z_k$
everywhere for all indices $k,\ell$. For $n=0$ there are no conditions.

Source: [Jiří Lebl, *Tasty Bits of Several Complex Variables* (v4.5, §4.2, Theorem 4.2.1,
equation (4.1), p. 132)][lebl2026scv] (not read; unverified). -/
def IsCompactlySupportedDbarData (g : Fin n → (Fin n → ℂ) → ℂ) : Prop :=
  (∀ j, ContDiff ℝ ∞ (g j)) ∧ (∀ j, HasCompactSupport (g j)) ∧
    ∀ k l z, barDerivAlong (g k) (Pi.single l 1) z = barDerivAlong (g l) (Pi.single k 1) z

/-- A smooth scalar primitive of a $(0,1)$-form with coefficients $g_j$ on $\mathbb C^n$ is a
real smooth function $u : \mathbb C^n \to \mathbb C$ with $\partial u/\partial\bar z_j = g_j$
everywhere for each $j$. For $n=0$ only smoothness is required. -/
def IsSmoothDbarPrimitive (g : Fin n → (Fin n → ℂ) → ℂ) (u : (Fin n → ℂ) → ℂ) : Prop :=
  ContDiff ℝ ∞ u ∧ ∀ j z, barDerivAlong u (Pi.single j 1) z = g j z

end Complex
