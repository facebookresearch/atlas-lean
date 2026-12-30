/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.MvPolynomial.Basic
public import MathlibExt.Combinatorics.CanonicalLineEhrhartEhrhartRootClassicalBounds

/-!
# Closedness of sums of a bounded number of squares

For a lattice polytope `P ⊆ ℝⁿ` with vertices in `ℤ≥0ⁿ`, the real polynomials of the form
`p₁² + ⋯ + p_r²`, with every `pᵢ` supported on exponent vectors in `P`, form a closed subset
of the coefficient space of the polynomials supported on `2P`.

## References

* Lynn Chua, Daniel Plaumann, Rainer Sinn and Cynthia Vinzant, *Gram Spectrahedra*,
  arXiv:1608.00234v3 (2018), Proposition 3.11(a); Contemporary Mathematics 697 (2017),
  81–105.
-/

@[expose] public section

namespace WantedExt.Algebra.BoundedSquareLengthClosedWanted

open MetaMathlibExt
open scoped Pointwise

/-- **Closedness of sums with bounded square length.** Let `V ⊆ ℤⁿ` be a finite set of
points with nonnegative coordinates and let `P = latticePolytope V` be its convex hull in
`ℝⁿ`, so that `P` is a polytope with vertices in `ℤ≥0ⁿ`; write `2P = {2a : a ∈ P}`. For
`B = P` or `2P`, let `V_B` be the real polynomials in `n` variables whose support (the
exponent vectors of their nonzero coefficients) lies in `B`, that is
`MvPolynomial.restrictSupport ℝ` of the exponent vectors `m` with `(m₁, …, mₙ) ∈ B`.
Identify `V_{2P}` with `ℝ^{S}`, where `S` is the (finite) set of exponent vectors in `2P`,
by sending a polynomial to its coefficients at the exponents in `S`; `ℝ^{S}` carries the
product (Euclidean) topology. Then, for every positive integer `r`, the image under this
identification of the set of polynomials `f ∈ V_{2P}` with `f = p₁² + ⋯ + p_r²` for some
`p₁, …, p_r ∈ V_P` is closed. Zero polynomials are allowed among the `pᵢ`, so this bounds
the number of squares by `r`.

The hypothesis `0 < r` is the source's; the statement also holds for `r = 0`, where the set
is `{0}`, so a proof need not use it.

Source: Lynn Chua, Daniel Plaumann, Rainer Sinn and Cynthia Vinzant, *Gram Spectrahedra*,
arXiv:1608.00234v3 (2 May 2018), https://arxiv.org/abs/1608.00234v3, §1, the support
convention, Proposition 1.1 and Definition 1.3(c), pp. 3–4; §3, Proposition 3.11(a),
p. 13. -/
theorem_wanted isClosed_sumSq_boundedLength {n : ℕ} (V : Finset (Fin n → ℤ))
    (hV : ∀ v ∈ V, ∀ i, 0 ≤ v i) (r : ℕ) (_hr : 0 < r) :
    IsClosed
      ((fun f : MvPolynomial (Fin n) ℝ =>
          fun m : {m : Fin n →₀ ℕ | (fun i => (m i : ℝ)) ∈ (2 : ℝ) • latticePolytope V} =>
            f.coeff m) ''
        {f | f ∈ MvPolynomial.restrictSupport ℝ
              {m : Fin n →₀ ℕ | (fun i => (m i : ℝ)) ∈ (2 : ℝ) • latticePolytope V} ∧
            ∃ p : Fin r → MvPolynomial (Fin n) ℝ,
              (∀ i, p i ∈ MvPolynomial.restrictSupport ℝ
                {m : Fin n →₀ ℕ | (fun j => (m j : ℝ)) ∈ latticePolytope V}) ∧
              f = ∑ i, p i ^ 2})

end WantedExt.Algebra.BoundedSquareLengthClosedWanted
