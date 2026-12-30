/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HarmonicChernWeilFormulas

/-!
# Contraction of curvature indices

Allowing repetitions in each ordered index family does not affect the
signed minor sum. This makes it possible to move a common matrix factor
around the permutation of the indices.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.HarmonicChernWeilFormulas

open Equiv

variable {R V : Type*} [CommRing R] {r j : ℕ}

private theorem slide_factor (A : Fin j → Matrix (Fin r) (Fin r) R)
    (U : Matrix (Fin r) (Fin r) R) (τ : Perm (Fin j)) :
    (∑ f : Fin j → Fin r, ∏ t, (A t * U) (f t) (f (τ t))) =
      ∑ g : Fin j → Fin r, ∏ t, (U * A t) (g t) (g (τ t)) := by
  classical
  simp only [Matrix.mul_apply, Fintype.prod_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl (Fin r))) _ _ fun g => ?_
  refine Fintype.sum_congr _ _ fun f => ?_
  simp only [Finset.prod_mul_distrib, Equiv.arrowCongr_apply, Equiv.refl_apply,
    Function.comp_apply, Equiv.symm_apply_apply]
  rw [mul_comm]
  congr 1
  simpa using Equiv.prod_comp τ (fun t => U (g (τ.symm t)) (f t))

/-- A repeated family makes two rows equal in `Matrix.det_zero_of_row_eq`.
The cancellation uses the full inner sum over permutations. -/
private theorem sum_index_families (A : Fin j → Matrix (Fin r) (Fin r) R) :
    (∑ f : Fin j ↪ Fin r, ∑ τ : Perm (Fin j), ((τ.sign : ℤ) : R) *
        ∏ t, A t (f t) (f (τ t))) =
      ∑ f : Fin j → Fin r, ∑ τ : Perm (Fin j), ((τ.sign : ℤ) : R) *
        ∏ t, A t (f t) (f (τ t)) := by
  classical
  let D (f : Fin j → Fin r) : Matrix (Fin j) (Fin j) R :=
    Matrix.of fun i t => A t (f t) (f i)
  have hz (f : Fin j → Fin r) (hf : ¬ Function.Injective f) : (D f).det = 0 := by
    obtain ⟨i, k, he, hne⟩ := Function.not_injective_iff.mp hf
    exact Matrix.det_zero_of_row_eq hne (funext fun t => by simp [D, he])
  have h : (∑ f : Fin j ↪ Fin r, (D f).det) = ∑ f : Fin j → Fin r, (D f).det := by
    rw [← Fintype.sum_subtype_add_sum_subtype Function.Injective (fun f => (D f).det)]
    have H : (∑ f : {f : Fin j → Fin r // ¬ Function.Injective f}, (D f).det) = 0 :=
      Finset.sum_eq_zero fun f _ => hz _ f.property
    rw [H, add_zero]
    exact Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding _ _).symm _ _ fun _ => rfl
  simpa only [Matrix.det_apply', D, Matrix.of_apply] using h

private theorem minor_intertwine (A B : Fin j → Matrix (Fin r) (Fin r) R)
    (U V : Matrix (Fin r) (Fin r) R) (hu : U * V = 1)
    (he : ∀ t, B t = V * A t * U) :
    (∑ f : Fin j ↪ Fin r, ∑ τ : Perm (Fin j), ((τ.sign : ℤ) : R) *
        ∏ t, B t (f t) (f (τ t))) =
      ∑ f : Fin j ↪ Fin r, ∑ τ : Perm (Fin j), ((τ.sign : ℤ) : R) *
        ∏ t, A t (f t) (f (τ t)) := by
  rw [sum_index_families, sum_index_families, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun τ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  simp_rw [he]
  rw [slide_factor (fun t => V * A t) U τ]
  simp only [← mul_assoc, hu, one_mul]

private theorem sum_by_slots (Ω : V → V → Matrix (Fin r) (Fin r) R)
    (v : Fin (2 * j) → V) :
    chernWeilSum r j Ω v =
      ∑ σ : Perm (Fin (2 * j)), ((σ.sign : ℤ) : R) *
        ∑ f : Fin j ↪ Fin r, ∑ τ : Perm (Fin j), ((τ.sign : ℤ) : R) *
          ∏ t, Ω (v (σ (pairFirst t))) (v (σ (pairSecond t))) (f t) (f (τ t)) := by
  unfold chernWeilSum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Perm (Fin (2 * j)))))]
  refine Fintype.sum_congr _ _ fun f => ?_
  rw [Finset.sum_comm]
  simp only [mul_assoc, mul_left_comm]

/-- Over a commutative ring, simultaneously replacing every matrix value
`Ω u v` by `V' * Ω u v * U` with `U * V' = 1` preserves the signed
Chern–Weil sum in every degree, on every tuple of arguments. -/
public theorem chernWeilSum_conjugate {Ω Ω' : V → V → Matrix (Fin r) (Fin r) R}
    (U V' : Matrix (Fin r) (Fin r) R) (hu : U * V' = 1)
    (he : ∀ u v, Ω' u v = V' * Ω u v * U) (v : Fin (2 * j) → V) :
    chernWeilSum r j Ω' v = chernWeilSum r j Ω v := by
  rw [sum_by_slots, sum_by_slots]
  refine Fintype.sum_congr _ _ fun σ => congrArg _ ?_
  exact minor_intertwine (fun t => Ω (v (σ (pairFirst t))) (v (σ (pairSecond t))))
    (fun t => Ω' (v (σ (pairFirst t))) (v (σ (pairSecond t)))) U V' hu fun _ => he _ _

/-- Two complex matrix-valued functions of two arguments intertwined by
the same invertible matrix have equal Chern–Weil polynomials in every degree. -/
public theorem chernWeilPolynomial_intertwine {Ω Ω' : V → V → Matrix (Fin r) (Fin r) ℂ}
    {Q : Matrix (Fin r) (Fin r) ℂ} (hQ : IsUnit Q.det)
    (he : ∀ u v, Q * Ω' u v = Ω u v * Q) (v : Fin (2 * j) → V) :
    chernWeilPolynomial r j Ω' v = chernWeilPolynomial r j Ω v := by
  unfold chernWeilPolynomial
  congr 1
  apply chernWeilSum_conjugate Q Q⁻¹ (Matrix.mul_nonsing_inv _ hQ)
  intro u w
  rw [mul_assoc, ← he, ← mul_assoc, Matrix.nonsing_inv_mul _ hQ, one_mul]

end MathlibExt.AlgebraicGeometry.HarmonicChernWeilFormulas
