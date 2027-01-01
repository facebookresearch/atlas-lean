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
# Polarization of a complex sesquilinear form

A sesquilinear form on a complex vector space is determined by its diagonal: the polarization
identity recovers each value $s(u, v)$ from four values of $q(x) = s(x, x)$. No Hermitian
symmetry or positivity is assumed, so the diagonal may take any complex values.

A form that is conjugate-linear in the first variable and linear in the second is a map
`V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ`, the convention Mathlib uses for inner products.

## Main results

* `LinearMap.sesquilinear_polarization`: the polarization identity
  $4 s(u, v) = q(u + v) - q(u - v) + i\, q(u - i v) - i\, q(u + i v)$.

## References

* [Gerald Teschl, *Mathematical Methods in Quantum Mechanics*
  (§0.3, (0.36), p. 21)][teschl2014mathematical] (not read; unverified)
-/

public section

namespace LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **Polarization of a complex sesquilinear form.** Let $V$ be a complex vector space and let
$s : V \times V \to \mathbb C$ be conjugate-linear in the first variable and linear in the
second. Write $q(x) = s(x, x)$ for its diagonal. Then for all $u, v \in V$,

$$
4 s(u, v) = q(u + v) - q(u - v) + i\, q(u - i v) - i\, q(u + i v),
$$

where $i$ is the imaginary unit. The diagonal need not be real-valued.

Source: as stated on the repository page `graph/roadmap/Analysis/operator-theory/`
`spectral-theory/partial-hilbert-operators/quadratic-forms-and-friedrichs-extension/`
`sesquilinear-diagonal-polarization.md`, which credits [Gerald Teschl, *Mathematical Methods in
Quantum Mechanics* (§0.3, (0.36), p. 21; the note after Theorem 0.23, p. 23; Problem 0.22,
(0.55), p. 25)][teschl2014mathematical] (not read; unverified). -/
theorem sesquilinear_polarization (s : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (u v : V) :
    4 * s u v = s (u + v) (u + v) - s (u - v) (u - v)
      + Complex.I * s (u - Complex.I • v) (u - Complex.I • v)
      - Complex.I * s (u + Complex.I • v) (u + Complex.I • v) := by
  simp only [map_add, map_sub, map_smulₛₗ, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, Complex.conj_I, RingHom.id_apply]
  ring_nf
  rw [Complex.I_sq]
  ring

end LinearMap
