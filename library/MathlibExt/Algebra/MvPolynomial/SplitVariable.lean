/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Real.Basic

/-! # Separating one variable of a multiaffine polynomial -/

@[expose] public section

open MvPolynomial

namespace SplitVariable

/-- **Constant and linear parts in one variable.** Let $f$ be a nonzero real polynomial
in $n\ge 1$ variables, of degree at most one in each variable. Choose one variable $X_i$.
Let $h$ be the result of substituting zero for $X_i$ and leaving every other variable
unchanged, and let $g$ be the formal partial derivative of $f$ with respect to $X_i$.
Both $h$ and $g$ are images of polynomials in the remaining variables under the inclusion
of those variables, and $f=h+X_i g$ as a formal polynomial. The choice of $i$ already
forces $n\ge 1$, and the argument also works for the zero polynomial.

Source: [Petter Brändén, *Polynomials with the half-plane property and matroid theory*
(arXiv:math/0605678v4 (9 May 2007), p. 1 for multiaffinity and §5, the opening of the proof
of Theorem 5.6, implication (2) to (1), p. 10)][branden2007halfplanev4] (not read; unverified).

Source: [The Mathlib Community, *Mathlib* (MvPolynomial.degreeOf_le_iff in
Mathlib/Algebra/MvPolynomial/Degrees.lean, line 235, for the exponent bound and
MvPolynomial.pderiv_monomial in Mathlib/Algebra/MvPolynomial/PDeriv.lean, line 68,
for the derivative)][mathlib-v4-36-0] (not read; unverified). -/
lemma decompose {n : ℕ} (_hn : 1 ≤ n) (f : MvPolynomial (Fin n) ℝ) (_hf : f ≠ 0)
    (h : ∀ j, f.degreeOf j ≤ 1) (i : Fin n) :
    let h₀ := bind₁ (fun j ↦ if j = i then 0 else X j) f
    let g := pderiv i f
    (∃ u v : MvPolynomial {j : Fin n // j ≠ i} ℝ,
      rename Subtype.val u = h₀ ∧ rename Subtype.val v = g) ∧ f = h₀ + X i * g := by
  classical
  intro h₀ g
  have descend (p : MvPolynomial (Fin n) ℝ) (hp : i ∉ p.vars) :
      ∃ q : MvPolynomial {j : Fin n // j ≠ i} ℝ, rename Subtype.val q = p := by
    apply exists_rename_eq_of_vars_subset_range _ _ Subtype.val_injective
    exact fun j hj ↦ ⟨⟨j, ne_of_mem_of_not_mem hj hp⟩, rfl⟩
  obtain ⟨u, hu⟩ := descend h₀ (by
    intro hi
    obtain ⟨j, _, hj⟩ := mem_vars_bind₁ _ _ hi
    by_cases hji : j = i
    · simp [hji] at hj
    · simp [hji, Ne.symm hji] at hj)
  obtain ⟨v, hv⟩ := descend g (by
    intro hi
    obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support i).mp hi
    have hmem : m + Finsupp.single i 1 ∈ f.support := by
      rw [mem_support_iff]
      intro he
      apply mem_support_iff.mp hm
      rw [show g = pderiv i f from rfl, coeff_pderiv, he, zero_mul]
    have hle := degreeOf_le_iff.mp (h i) _ hmem
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
    exact Finsupp.mem_support_iff.mp hmi (by omega))
  refine ⟨⟨u, v, hu, hv⟩, ?_⟩
  let s := {j : Fin n | j ≠ i}
  have hzero : h₀ = aeval (fun j ↦ if j ∈ s then X j else 0) f := by
    simp [h₀, s, ite_not]
  rw [hzero, aeval_ite_mem_eq]
  have deriv : g = ∑ m ∈ f.support, pderiv i (monomial m (f.coeff m)) := by
    rw [← map_sum, ← f.as_sum]
  rw [deriv, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply f.as_sum.trans
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [X_mul_pderiv_monomial]
  have hle := degreeOf_le_iff.mp (h i) m hm
  by_cases hi : m i = 0
  · have hs : (m.support : Set (Fin n)) ⊆ s :=
      fun j hj hji ↦ Finsupp.mem_support_iff.mp hj (hji.symm ▸ hi)
    simp [hs, hi]
  · have hs : ¬(m.support : Set (Fin n)) ⊆ s :=
      fun hsub ↦ hsub (Finsupp.mem_support_iff.mpr hi) rfl
    simp [hs, show m i = 1 by omega]

end SplitVariable
