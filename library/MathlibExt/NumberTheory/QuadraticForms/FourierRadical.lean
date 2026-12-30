/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.NumberTheory.GaussSum
import Mathlib.Analysis.RCLike.Basic

/-!
# Quadratic Fourier sums and their polar radical

## References

* Bill Casselman, [*Quadratic forms over finite fields*](https://personal.math.ubc.ca/~cass/siegel/FiniteFields.pdf), §8, Proposition 8.1 p. 14 and the magnitude remark before Example 5 p. 15.
-/

open Finset ComplexConjugate

namespace FiniteField

private lemma char_linear_sum {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype V]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (A : V →ₗ[F] F) [Decidable (A = 0)] :
    ∑ x : V, ψ (A x) = if A = 0 then (Fintype.card V : ℂ) else 0 := by
  by_cases h : A = 0
  · simp [h]
  rw [ite_eq_right h]
  let e := ψ.compAddMonoidHom A.toAddMonoidHom
  apply AddChar.sum_eq_zero_of_ne_one (ψ := e)
  intro H; apply hψ
  obtain ⟨v, hv⟩ : ∃ v : V, A v ≠ 0 := by contrapose! h; ext v; exact h v
  ext t
  have he := DFunLike.congr_fun H ((t / A v) • v)
  change ψ (A ((t / A v) • v)) = 1 at he
  simpa [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv] using he

open Classical in
/-- **Fourier support of a quadratic phase.** Over a finite field, take a quadratic form $Q$
on a finite vector space $V$, a linear perturbation $L$, and a nontrivial complex additive
character $\psi$. Write $R$ for the radical of the polar form. The sum of $\psi(Q(x)+L(x))$
has squared magnitude $|V||R|$ when its phase restricts trivially to $R$, and vanishes otherwise.
This also applies in characteristic two, where $Q$ need not vanish on $R$.

Source: B. Casselman, [*Quadratic forms over finite fields*](https://personal.math.ubc.ca/~cass/siegel/FiniteFields.pdf),
§8, Proposition 8.1, p. 14, and the remark preceding Example 5, p. 15, for the nondegenerate
magnitude. The radical support criterion with a linear term is derived here by differencing. -/
public theorem quadratic_fourier_normSq {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [Fintype V] (Q : QuadraticForm F V) (L : V →ₗ[F] F) (ψ : AddChar F ℂ)
    (hψ : ψ ≠ 1) :
    let R := LinearMap.ker Q.polarBilin
    Complex.normSq (∑ x : V, ψ (Q x + L x)) =
      if ∀ r : R, ψ (Q r.val + L r.val) = 1 then (Fintype.card V : ℝ) * Nat.card R else 0 := by
  classical
  let R := LinearMap.ker Q.polarBilin
  let f (x : V) := Q x + L x
  have hadd (h x : V) : f (h + x) - f x = f h + Q.polarBilin h x := by
    simp only [f, QuadraticMap.map_add Q, map_add, QuadraticMap.polarBilin_apply_apply]; ring
  let ρ : AddChar R ℂ :=
    { toFun := fun r ↦ ψ (f r.val)
      map_zero_eq_one' := by simp [f]
      map_add_eq_mul' := by
        intro r s; rw [← ψ.map_add_eq_mul]; congr 1
        have hh : Q.polarBilin r.val = 0 := r.prop
        have H := hadd r.val s.val; rw [hh] at H; change f (r.val+s.val) = _; simpa using
          (sub_eq_iff_eq_add.mp H) }
  have hρ : ρ = 1 ↔ ∀ r : R, ψ (Q r.val + L r.val) = 1 := by
    constructor
    · intro h r; exact DFunLike.congr_fun h r
    · intro h; ext r; exact h r
  have H (x : V) : (∑ y : V, ψ (f y - f x)) = ∑ h : V, ψ (f h + Q.polarBilin h x) := by
    rw [← (AddGroup.addRight_bijective x).sum_comp (fun y ↦ ψ (f y - f x))]
    exact sum_congr rfl fun h _ ↦ congrArg ψ (hadd h x)
  have S : ((Complex.normSq (∑ x : V, ψ (f x)) : ℝ) : ℂ) =
      (Fintype.card V : ℂ) * ∑ r : R, ρ r := by
    rw [← Complex.mul_conj, map_sum, mul_sum]
    simp_rw [sum_mul, ← ψ.map_neg_eq_conj, ← ψ.map_add_eq_mul, ← sub_eq_add_neg, H]
    rw [sum_comm]; simp_rw [ψ.map_add_eq_mul, ← mul_sum, char_linear_sum ψ hψ]
    simp only [mul_ite, mul_zero, ← sum_filter]
    rw [mul_sum]
    rw [Finset.sum_subtype (p := fun x ↦ x ∈ R) _ (by intro x; simp [R])]
    exact sum_congr rfl fun x _ ↦ mul_comm _ _
  dsimp only
  by_cases Hρ : ρ = 1
  · rw [Hρ, AddChar.sum_eq_card_of_eq_one rfl, Fintype.card_eq_nat_card (α := R)] at S
    rw [ite_eq_left (hρ.mp Hρ)]; exact_mod_cast S
  · rw [AddChar.sum_eq_zero_of_ne_one Hρ, mul_zero] at S
    rw [ite_eq_right (Hρ ∘ hρ.mpr)]; exact_mod_cast S

end FiniteField
