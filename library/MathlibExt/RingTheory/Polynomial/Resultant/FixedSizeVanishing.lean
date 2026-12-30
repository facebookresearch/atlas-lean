/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Vanishing of a resultant at fixed sizes

The sizes of the Sylvester matrix need not be the actual degrees of its two polynomials.
-/

open Polynomial

namespace FixedSizes

variable {K : Type*} [Field K] [IsAlgClosed K]

private lemma full_left (f g : K[X]) (m n : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (ha : f.coeff m ≠ 0) :
    f.resultant g m n = 0 ↔ ∃ x : K, f.eval x = 0 ∧ g.eval x = 0 := by
  obtain rfl := natDegree_eq_of_le_of_coeff_ne_zero hf ha
  rw [coeff_natDegree] at ha
  rw [resultant_eq_prod_eval f g n hg (IsAlgClosed.splits f),
    mul_eq_zero_iff_left (pow_ne_zero n ha), Multiset.prod_eq_zero_iff, Multiset.mem_map]
  simp only [mem_roots (leadingCoeff_ne_zero.mp ha), IsRoot.def]

/-- **Common roots and simultaneous degree drop.** Let `f` and `g` be polynomials over an
algebraically closed field, of degrees at most the positive integers `m` and `n`, respectively.
Either polynomial may be zero. The Sylvester determinant at these fixed sizes vanishes exactly
when the polynomials have a common root in the field or the coefficients of `X^m` in `f` and
`X^n` in `g` both vanish.

Unlike `Polynomial.resultant_eq_zero_iff`, this criterion retains the specified sizes.
It uses `Polynomial.resultant_eq_prod_eval`, `Polynomial.resultant_comm` and
`Polynomial.resultant_eq_zero_of_lt_lt`.

Source: [J. S. Milne, *Algebraic Geometry* (v6.10, 11 November 2024, Notation, p. 6;
Chapter 7, §d, Proposition 7.27 and proof, p. 166, with the converse argument assuming both
top coefficients nonzero; discussion and Proposition 7.28, p. 167, for the simultaneous
degree drop)][milne2024ag] (not read; unverified).

Source: [The Mathlib Community, *Mathlib* (v4.36.0, Polynomial.natDegree_le_iff_coeff_eq_zero
and Polynomial.natDegree_eq_of_le_of_coeff_ne_zero)][mathlib-v4-36-0] (not read; unverified).

Source: [The Mathlib Community, *Mathlib* (v4.36.0, Polynomial.mem_roots and
Multiset.prod_eq_zero_iff)][mathlib-v4-36-0] (not read; unverified). -/
public theorem criterion (f g : K[X]) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    f.resultant g m n = 0 ↔ (∃ x : K, f.eval x = 0 ∧ g.eval x = 0) ∨
      (f.coeff m = 0 ∧ g.coeff n = 0) := by
  by_cases ha : f.coeff m = 0
  · by_cases hb : g.coeff n = 0
    · have hfm := (natDegree_le_pred hf ha).trans_lt (Nat.sub_lt hm Nat.one_pos)
      have hgn := (natDegree_le_pred hg hb).trans_lt (Nat.sub_lt hn Nat.one_pos)
      exact iff_of_true (resultant_eq_zero_of_lt_lt f g m n hfm hgn) (Or.inr ⟨ha, hb⟩)
    · rw [resultant_comm, mul_eq_zero_iff_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)),
        full_left g f n m hg hf hb]
      simp [hb, and_comm]
  · simp [full_left f g m n hf hg ha, ha]

end FixedSizes
