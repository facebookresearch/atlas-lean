/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Sequence

/-! # Newton products at arbitrary nodes -/

open Finset Polynomial

namespace NewtonFamily

variable {A : Type*} [CommRing A]

/-- The `k`th Newton product is the product of `X - C (a j)` for `j < k`, with repeated nodes
counted at every occurrence. The empty product is one. -/
@[expose] public noncomputable def term (a : ℕ → A) (k : ℕ) : A[X] :=
  Lagrange.nodal (range k) a

-- The top coefficient isolates a scalar without cancelling a possible zero divisor.
private theorem independent (S : Polynomial.Sequence A) (hm : ∀ i, (S i).Monic) :
    LinearIndependent A S := by
  rw [linearIndependent_iff]
  intro l hl
  by_contra hne
  have hs := Finsupp.support_nonempty_iff.mpr hne
  let k := l.support.max' hs
  have hk : k ∈ l.support := max'_mem _ hs
  have h := congrArg (fun p : A[X] => p.coeff k) hl
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, finsetSum_coeff, smul_eq_C_mul,
    coeff_C_mul, coeff_zero] at h
  rw [sum_eq_single_of_mem k hk] at h
  · have hc := (hm k).coeff_natDegree
    rw [S.natDegree_eq] at hc
    rw [hc, mul_one] at h
    exact Finsupp.mem_support_iff.mp hk h
  · intro j hj hjk
    have hlt : j < k := lt_of_le_of_ne (le_max' _ _ hj) hjk
    rw [coeff_eq_zero_of_natDegree_lt ((S.natDegree_eq j).trans_lt hlt), mul_zero]

private theorem exists_basis (a : ℕ → A) : ∃ b : Module.Basis ℕ A A[X], ⇑b = term a := by
  rcases subsingleton_or_nontrivial A with h | h
  · have hs : ⊤ ≤ Submodule.span A (Set.range (term a)) := by
      intro p _
      rw [Subsingleton.elim p 0]
      exact Submodule.zero_mem _
    exact ⟨Module.Basis.mk linearIndependent_of_subsingleton hs, Module.Basis.coe_mk _ _⟩
  · let S : Polynomial.Sequence A :=
      ⟨term a, fun k => by rw [term, Lagrange.degree_nodal, card_range]⟩
    have hm (i : ℕ) : (S i).Monic := Lagrange.nodal_monic
    have hs := S.span (fun i => (hm i).leadingCoeff ▸ isUnit_one)
    exact ⟨Module.Basis.mk (independent S hm) hs.ge, Module.Basis.coe_mk _ _⟩

/-- For any sequence `a` in a commutative ring `A`, the successive Newton products start with
one and form an `A`-module basis of `A[X]`. Each polynomial has a unique finitely supported
family of coefficients in this basis. The nodes may repeat, and `A` may be the zero ring.

Source: [G. Peruginelli, *Integer-valued polynomials over matrices and divided differences*
(§4, paragraph immediately following (6),
arXiv:1301.6332v3, p. 6)][peruginelli2014matrices] (not read; unverified). -/
public theorem basis_and_expansion (a : ℕ → A) :
    term a 0 = 1 ∧ (∃ b : Module.Basis ℕ A A[X], ∀ k, b k = term a k) ∧
      ∀ p : A[X], ∃! l : ℕ →₀ A, Finsupp.linearCombination A (term a) l = p := by
  obtain ⟨b, hb⟩ := exists_basis a
  refine ⟨by simp [term], ⟨b, congrFun hb⟩, fun p => ?_⟩
  simpa only [Module.Basis.repr_symm_apply, hb] using b.repr.symm.bijective.existsUnique p

end NewtonFamily
