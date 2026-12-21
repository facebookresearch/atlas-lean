/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GaussWantzel
public import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.Data.Nat.Prime.Basic

/-!
# Degree of a constructible real number

A constructible real number is algebraic over `ℚ`, and its simple intermediate field has
finite degree a power of two. The ambient intermediate field supplied by the quadratic-tower
argument has degree a power of two; the simple field's degree divides that degree.

## References

* Joseph Lipman, *Notes and Exercises on Constructibility*, Purdue MA 553, Fall 2009,
  [p. 2, Theorem 2 and the following corollary](
  https://www.math.purdue.edu/~jlipman/553-F09/constructibility-notes.pdf).
* `MathlibExt.NumberTheory.GaussWantzel` supplies `IsConstructible` and the quadratic-tower
  lemma `IsConstructible.exists_pow_two_extension`.
-/

namespace MathlibExt.NumberTheory.GaussWantzelWanted.NumberTheory.GaussWantzel

open IntermediateField Module
open scoped IntermediateField

set_option linter.dupNamespace false in
/-- **Algebraicity and degree of a constructible real number.** If `x : ℝ` is constructible
from the rationals in the sense of `IsConstructible`, then it is algebraic over `ℚ` and the
smallest intermediate field `ℚ⟮x⟯` containing it has degree `2 ^ k` for some `k : ℕ`.
The exponent may be zero, as for rational `x`. The closure operations use Lean's total real
inverse (`0⁻¹ = 0`) and real square root (zero on nonpositive inputs). This is a necessary
condition for constructibility, not a converse.

See Joseph Lipman, *Notes and Exercises on Constructibility*, p. 2, Theorem 2 and its corollary. -/
public theorem IsConstructible.isAlgebraic_and_finrank_adjoin {x : ℝ}
    (hx : IsConstructible x) : IsAlgebraic ℚ x ∧ ∃ k : ℕ, finrank ℚ ℚ⟮x⟯ = 2 ^ k := by
  obtain ⟨K, n, hxK, hn⟩ := hx.exists_pow_two_extension ℚ
  let : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (hn ▸ by positivity)
  have hle : ℚ⟮x⟯ ≤ K := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hxK)
  have hd : finrank ℚ ℚ⟮x⟯ ∣ 2 ^ n := hn ▸ finrank_dvd_of_le_right hle
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨(isAlgebraic_algHom_iff K.val K.val.injective).2
    (IsAlgebraic.of_finite (R := ℚ) (⟨x, hxK⟩ : K)), k, hk⟩

end MathlibExt.NumberTheory.GaussWantzelWanted.NumberTheory.GaussWantzel
