/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Reduced Gale diagrams in codimension two

Let `n ≥ 2` and let `A` be an integer matrix with `n - 2` rows, `n` columns and rank `n - 2`
over `ℚ`, so that its integer kernel is a lattice of rank two. Let `B` be an integer `n × 2`
matrix such that every integer vector `z` with `A z = 0` is `B c` for exactly one `c ∈ ℤ²`.
When every row `bᵢ = (xᵢ, yᵢ)` of `B` is nonzero, the *reduced Gale diagram* of `A` for this
choice of `B` is the list of vectors `(-yᵢ, xᵢ) / gcd(|xᵢ|, |yᵢ|)`: each row turned by a quarter
turn counterclockwise and divided by the positive greatest common divisor of its entries.

The file defines this list and proves that each reduced vector, multiplied by that greatest
common divisor, is the turned row, and that its two entries are coprime.

## References

* [S. Sullivant, *Strongly robust toric ideals in codimension 2*
  (§1, p. 2; §2, pp. 3-4)][sullivant2017strongly]
-/

@[expose] public section

namespace MathlibExt.RingTheory.ReducedGaleDiagram

open Matrix

variable {n : ℕ}

/-- **Reduced Gale diagram in codimension two.** Let `n ≥ 2` and let `A ∈ ℤ^{(n-2)×n}` have
rank `n - 2` over `ℚ`. Let `B ∈ ℤ^{n×2}` be such that every integer vector `z ∈ ℤⁿ` with
`A z = 0` has exactly one expression `z = B c` with `c ∈ ℤ²`, and assume that each row
`bᵢ = (xᵢ, yᵢ)` of `B` is nonzero. The reduced Gale diagram for this choice of `B` is the list,
indexed by `i ∈ Fin n`, of the vectors `(-yᵢ, xᵢ) / gcd(|xᵢ|, |yᵢ|)`, where the greatest common
divisor (`Int.gcd`) is positive; the divisions are exact.

The value depends only on `B`. The hypotheses `n ≥ 2`, the rank of `A`, the unique expression
property of `B` and the nonzero rows are kept as arguments, named with a leading underscore, so
that the definition is used only in this setting.

Source: [S. Sullivant, *Strongly robust toric ideals in codimension 2* (§1, p. 2, Gale transform;
§2, pp. 3-4, reduced Gale configuration)][sullivant2017strongly]; published as
[S. Sullivant, *Strongly robust toric ideals in codimension 2*, J. Algebr. Stat. 10 (2019), no. 1,
128-136 (§2) (not read; unverified)][sullivant2019strongly]. -/
def reducedGaleDiagram (_hn : 2 ≤ n) (A : Matrix (Fin (n - 2)) (Fin n) ℤ)
    (_hA : (A.map (Int.cast : ℤ → ℚ)).rank = n - 2) (B : Matrix (Fin n) (Fin 2) ℤ)
    (_hB : ∀ z : Fin n → ℤ, A *ᵥ z = 0 → ∃! c : Fin 2 → ℤ, z = B *ᵥ c)
    (_hrow : ∀ i, B i ≠ 0) : Matrix (Fin n) (Fin 2) ℤ :=
  fun i => ![-B i 1 / (Int.gcd (B i 0) (B i 1) : ℤ), B i 0 / (Int.gcd (B i 0) (B i 1) : ℤ)]

section Lemmas

variable (hn : 2 ≤ n) (A : Matrix (Fin (n - 2)) (Fin n) ℤ)
  (hA : (A.map (Int.cast : ℤ → ℚ)).rank = n - 2) (B : Matrix (Fin n) (Fin 2) ℤ)
  (hB : ∀ z : Fin n → ℤ, A *ᵥ z = 0 → ∃! c : Fin 2 → ℤ, z = B *ᵥ c)
  (hrow : ∀ i, B i ≠ 0)

@[simp]
theorem reducedGaleDiagram_apply_zero (i : Fin n) :
    reducedGaleDiagram hn A hA B hB hrow i 0 = -B i 1 / (Int.gcd (B i 0) (B i 1) : ℤ) :=
  rfl

@[simp]
theorem reducedGaleDiagram_apply_one (i : Fin n) :
    reducedGaleDiagram hn A hA B hB hrow i 1 = B i 0 / (Int.gcd (B i 0) (B i 1) : ℤ) :=
  rfl

-- Multiplying the i-th reduced vector by the row gcd recovers the rotated row (-yᵢ, xᵢ).
theorem gcd_smul_reducedGaleDiagram (i : Fin n) :
    (Int.gcd (B i 0) (B i 1) : ℤ) • reducedGaleDiagram hn A hA B hB hrow i = ![-B i 1, B i 0] := by
  ext j
  fin_cases j
  · simp only [Fin.zero_eta, Pi.smul_apply, reducedGaleDiagram_apply_zero, smul_eq_mul,
      Matrix.cons_val_zero]
    exact Int.mul_ediv_cancel' ((Int.dvd_neg).2 (Int.gcd_dvd_right _ _))
  · simp only [Fin.mk_one, Pi.smul_apply, reducedGaleDiagram_apply_one, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)

-- The gcd is positive because each row of B is nonzero.
theorem gcd_pos (hrow : ∀ i, B i ≠ 0) (i : Fin n) : 0 < Int.gcd (B i 0) (B i 1) := by
  refine Int.gcd_pos_iff.2 ?_
  by_contra h
  push Not at h
  exact hrow i (by ext j; fin_cases j <;> simp [h.1, h.2])

-- The two entries of each reduced vector are coprime.
theorem gcd_reducedGaleDiagram (i : Fin n) :
    Int.gcd (reducedGaleDiagram hn A hA B hB hrow i 0)
      (reducedGaleDiagram hn A hA B hB hrow i 1) = 1 := by
  rw [reducedGaleDiagram_apply_zero, reducedGaleDiagram_apply_one,
    Int.neg_ediv_of_dvd (Int.gcd_dvd_right _ _), Int.neg_gcd, Int.gcd_comm]
  exact Int.gcd_div_gcd_div_gcd (gcd_pos B hrow i)

end Lemmas

end MathlibExt.RingTheory.ReducedGaleDiagram
