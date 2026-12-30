/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# Parallelogram law for the diagonal of a sesquilinear form

The diagonal $q(x) = s(x, x)$ of a sesquilinear form on a complex vector space satisfies the
parallelogram law. No Hermitian symmetry or positivity is assumed, so the diagonal may take any
complex values.

A form that is conjugate-linear in the first variable and linear in the second is a map
`V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ`, the convention Mathlib uses for inner products.

## Main results

* `LinearMap.sesquilinear_parallelogram`: the parallelogram law
  $q(u + v) + q(u - v) = 2 q(u) + 2 q(v)$.

## References

* [Gerald Teschl, *Mathematical Methods in Quantum Mechanics*
  (§0.3, (0.36), p. 21)][teschl2014mathematical] (not read; unverified)
-/

public section

namespace LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **Parallelogram law for the diagonal of a sesquilinear form.** Let $V$ be a complex vector
space and let $s : V \times V \to \mathbb C$ be conjugate-linear in the first variable and linear
in the second. Write $q(x) = s(x, x)$ for its diagonal. Then for all $u, v \in V$,

$$
q(u + v) + q(u - v) = 2 q(u) + 2 q(v).
$$

No Hermitian symmetry or positivity is assumed.

Source: as stated on the repository page `graph/roadmap/Analysis/operator-theory/`
`spectral-theory/partial-hilbert-operators/quadratic-forms-and-friedrichs-extension/`
`sesquilinear-diagonal-parallelogram.md`, which credits [Gerald Teschl, *Mathematical Methods in
Quantum Mechanics* (§0.3, (0.36), p. 21; the note after Theorem 0.23, p. 23; Problem 0.22,
(0.54), p. 25)][teschl2014mathematical] (not read; unverified). -/
theorem sesquilinear_parallelogram (s : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (u v : V) :
    s (u + v) (u + v) + s (u - v) (u - v) = 2 * s u u + 2 * s v v := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  ring

end LinearMap
