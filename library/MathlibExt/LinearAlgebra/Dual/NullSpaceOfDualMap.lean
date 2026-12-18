/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The proof of `LinearMap.finrank_ker_dualMap` generalizes the proof of
`LinearMap.finrank_ker_dualMap_eq_finrank_ker` in
`MathlibExt/LinearAlgebra/LinearMapInvariants.lean`, adapted from:

`Theorems/Thm_LinearMap_finrank_ker_dualMap_eq_finrank_ker.lean` and
`P2M/Sol/S_LinearMap_finrank_ker_dualMap_eq_finrank_ker.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
-/

module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Nullity and singly generated subspaces of a dual map

In finite dimensions, the nullity of a dual map is determined by the nullity of the original map
and the dimensions of its source and target. A generator of the kernel or image of the dual map
determines the image or kernel, respectively, of the original map.
-/

@[expose] public section

namespace LinearMap

open Module

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- **Nullity of the dual of a linear map.** For a linear map $T : V \to W$ between
finite-dimensional vector spaces over a field $K$, let $T^* : W^* \to V^*$ denote composition
with $T$ on linear functionals. Then $\dim \ker T^* = (\dim \ker T + \dim W) - \dim V$,
with subtraction in the natural numbers.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, §3F, 3.128(b), p. 111
(https://linear.axler.net/LADR4e.pdf#page=125), for finite-dimensional real or complex spaces.
The extension to arbitrary fields is derived here. -/
theorem finrank_ker_dualMap [FiniteDimensional K V] [FiniteDimensional K W] (T : V →ₗ[K] W) :
    finrank K (ker T.dualMap) = finrank K (ker T) + finrank K W - finrank K V := by
  have h₁ := Subspace.finrank_add_finrank_dualAnnihilator_eq (range T)
  have h₂ := T.finrank_range_add_finrank_ker
  rw [ker_dualMap_eq_dualAnnihilator_range]
  omega

/-- **Image from a generator of the dual kernel.** Let $T : V \to W$ be a linear map of vector
spaces over a field $K$, with dual map $T^* : W^* \to V^*$. If $\varphi \in W^*$ spans
$\ker T^*$, then $T(V) = \ker \varphi$. The functional may be zero.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
§3F, Exercise 29(a), p. 117 (https://linear.axler.net/LADR4e.pdf#page=131), for
finite-dimensional real or complex spaces. The extension to arbitrary dimension and arbitrary
fields is derived here. -/
theorem range_eq_ker_of_ker_dualMap_eq_span (T : V →ₗ[K] W) {φ : Dual K W}
    (h : ker T.dualMap = K ∙ φ) : range T = ker φ := by
  rwa [← Subspace.dualAnnihilator_inj, ← ker_dualMap_eq_dualAnnihilator_range,
    ← range_dualMap_eq_dualAnnihilator_ker, range_dualMap_dual_eq_span_singleton]

/-- **Kernel from a generator of the dual image.** Let $T : V \to W$ be a linear map of vector
spaces over a field $K$, with dual map $T^* : W^* \to V^*$. If $\psi \in V^*$ spans
$T^*(W^*)$, then $\ker T = \ker \psi$. The functional may be zero.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
§3F, Exercise 29(b), p. 117 (https://linear.axler.net/LADR4e.pdf#page=131), for
finite-dimensional real or complex spaces. The extension to arbitrary dimension and arbitrary
fields is derived here. -/
theorem ker_eq_ker_of_range_dualMap_eq_span (T : V →ₗ[K] W) {ψ : Dual K V}
    (h : range T.dualMap = K ∙ ψ) : ker T = ker ψ := by
  rwa [← Subspace.dualAnnihilator_inj, ← range_dualMap_eq_dualAnnihilator_ker T,
    ← range_dualMap_eq_dualAnnihilator_ker ψ, range_dualMap_dual_eq_span_singleton]

end LinearMap
