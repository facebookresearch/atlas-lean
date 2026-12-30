/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Curve.LPolynomial

/-!
# A nonconstant function with one simple pole on a curve of genus zero

On a curve of genus $0$ with a rational place $P$, the Riemann–Roch space $L(P)$ has dimension
$2$, so it contains a function $x$ that is not a constant: $x$ has a simple pole at $P$ and no
other pole (`AlgebraicCurve.exists_mem_lSpace_single_notMem_range_of_riemannRoch`, which needs
only genus $0$, the degree of $P$ and the Riemann–Roch formula, not that `F` is the function field
of a curve). It is the first
step of the classical proof that such a curve is the projective line: $x$ then generates the
function field.
Here the Riemann–Roch formula is a hypothesis, in the form of
`AlgebraicCurve.exists_LPolynomial_of_finite_of_riemannRoch`.
-/

set_option autoImplicit false

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- **A nonconstant function in $L(P)$ on a curve of genus $0$.** Let `F` be a field
extension of `K` of genus `genusFF K F = 0`, and assume the Riemann–Roch formula
`ℓ(D) - ℓ(W - D) = deg D + 1 - g` for some divisor `W` and all `D` (the hypothesis `hRR` of
`AlgebraicCurve.exists_LPolynomial_of_finite_of_riemannRoch`). For a place `P` of degree $1$,
some `x ∈ L(P)`, a function with at most a simple pole at `P` and no other pole, is not a
constant. No curve hypothesis on `F / K` is needed; the classical statement, for the function
field of a curve of genus $0$ with a rational place, is the special case `IsCurveOver K F`.

The proof: the formula `hRR` at `D = P` gives `ℓ(P) = deg P + 1 - g + ℓ(W - P) ≥ 2`, while the
constants form a space of dimension $1$. (In genus $0$ the hypothesis `hRR` also gives
`ℓ(0) = 1`, so the constants are all of `L(0)`.)

Source: [J. S. Milne, *Elliptic Curves* (Theorem I.4.13, p. 37, and the argument in the proof of
Proposition I.4.10, p. 35)][milne2006elliptic]; The Stacks Project, Proposition 53.10.4 (Tag 0C6U),
characterization of the projective line. -/
public theorem exists_mem_lSpace_single_notMem_range_of_riemannRoch
    (hRR : ∃ W : Divisor K F, ∀ D : Divisor K F,
      (ell D : ℤ) - (ell (W - D) : ℤ) = Divisor.degree D + 1 - (genusFF K F : ℤ))
    (hg : genusFF K F = 0) {P : Place K F} (hP : P.deg = 1) :
    ∃ x ∈ LSpace (Finsupp.single P 1 : Divisor K F), x ∉ Set.range (algebraMap K F) := by
  obtain ⟨W, hW⟩ := hRR
  have hell := hW (Finsupp.single P 1)
  rw [Divisor.degree_single, hP, hg] at hell
  push_cast at hell
  by_contra hcon
  push Not at hcon
  have hle : LSpace (Finsupp.single P 1 : Divisor K F) ≤
      LinearMap.range (Algebra.linearMap K F) := by
    intro x hx
    obtain ⟨c, rfl⟩ := hcon x hx
    exact ⟨c, rfl⟩
  have h1 := Submodule.finrank_mono hle
  rw [← ell, LinearMap.finrank_range_of_inj (f := Algebra.linearMap K F)
    (algebraMap K F).injective, Module.finrank_self] at h1
  omega

end AlgebraicCurve
