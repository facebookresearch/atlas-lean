/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.SplittingField.IsSplittingField

/-!
# Coprimality test for polynomial separability

A nonzero polynomial `f` over a field has only simple roots in a splitting field exactly when the
monic greatest common divisor of `f` and its formal derivative is `1`.
-/

namespace MetaMathlibExt

open Polynomial

/-- **Coprimality test for polynomial separability.** Let $F$ be a field, let $f \ne 0$ be a
polynomial over $F$, and let $L$ be a splitting field of $f$ over $F$. Then every root of $f$ in
$L$ has multiplicity one if and only if the monic greatest common divisor of $f$ and its formal
derivative $f'$ in $F[X]$ is $1$. Here the monic greatest common divisor is the normalization
(the monic associate) of the Euclidean greatest common divisor of $f$ and $f'$.

Source: as stated on the repository page
[Coprimality test for polynomial separability](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/separability-and-the-formal-derivative.md),
which credits [J. S. Milne, *Fields and Galois Theory* (v5.10, Chapter 2, Proposition 2.21 and
Definition 2.22, pp. 32–33)][milne2022fields] and K. Conrad, *Separability* (PDF of 21 March
2025, Definition 1.1 and Theorem 2.1, pp. 1–2) (not read; unverified). -/
public theorem rootMultiplicity_eq_one_iff_normalize_gcd_derivative_eq_one {F L : Type*}
    [Field F] [DecidableEq F] [Field L] [Algebra F L] (f : F[X]) (hf : f ≠ 0)
    [IsSplittingField F L f] :
    (∀ a ∈ f.aroots L, (f.map (algebraMap F L)).rootMultiplicity a = 1) ↔
      normalize (EuclideanDomain.gcd f (derivative f)) = 1 := by
  classical
  have hsplit : (f.map (algebraMap F L)).Splits := IsSplittingField.splits L f
  have hf' : f.map (algebraMap F L) ≠ 0 := map_ne_zero hf
  -- The monic gcd is `1` exactly when `f` and `f'` are coprime, that is, when `f` is separable;
  -- since `f` splits in `L`, this means that its roots in `L` have no repetitions.
  rw [normalize_eq_one, EuclideanDomain.gcd_isUnit_iff, ← Polynomial.Separable,
    ← nodup_aroots_iff_of_splits hf hsplit, Multiset.nodup_iff_count_le_one]
  constructor
  · intro h a
    by_cases ha : a ∈ f.aroots L
    · rw [aroots, count_roots]
      exact (h a ha).le
    · rw [Multiset.count_eq_zero.mpr ha]
      exact zero_le_one
  · intro h a ha
    have h1 := h a
    rw [aroots, count_roots] at h1
    have h0 : 0 < (f.map (algebraMap F L)).rootMultiplicity a :=
      (rootMultiplicity_pos hf').mpr ((mem_roots hf').mp (by simpa [aroots] using ha))
    omega

end MetaMathlibExt
