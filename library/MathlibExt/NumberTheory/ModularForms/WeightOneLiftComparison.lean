/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.UniformBoundModL
public import MathlibExt.RepresentationTheory.FiniteOrderTraceTwo

/-!
# Comparing the lifts of the representations modulo `ℓ` for two primes

Deligne–Serre's §8.6: two representations of `Gal(ℚ̄/ℚ)` with open kernels whose Frobenius
polynomials at the primes outside a finite set `S` are images of the same polynomials over a ring
`O` have, under the Chebotarev density theorem, the same reversed characteristic polynomials
everywhere, as images of polynomials over `O` (`exists_charpolyRev_eq_map`). If moreover the map
from `O` to the coefficients `F₁` of the second representation is injective and the coefficients
`F₀` of the first form a field of characteristic zero, then triviality and Frobenius polynomials
transfer from the second representation to the first (`eq_one_and_charpolyRev_eq_of_chebotarev`),
the trivial action through `Matrix.eq_one_of_pow_eq_one_of_trace_eq_two`. Without these assumptions
the transfer can fail.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial

namespace MetaMathlibExt.WeightOneLiftComparison

local notation "GQ" => AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ

open FrobeniusFillsImage UniformBoundModL

-- Under Chebotarev, two representations of `Gal(ℚ̄/ℚ)` with open kernels whose Frobenius
-- polynomials at the primes outside a finite set `S` are images of the same polynomials `P p` over
-- `O` have, at every `g`, reversed characteristic polynomials that are images of one polynomial
-- over `O`.
theorem exists_charpolyRev_eq_map (hCheb : ChebotarevFrob) {O : Type*} [CommRing O]
    {F₀ F₁ : Type*} [CommRing F₀] [CommRing F₁] (ι₀ : O →+* F₀) (ι₁ : O →+* F₁)
    (ρ₀ : GQ →* GL (Fin 2) F₀) (ρ₁ : GQ →* GL (Fin 2) F₁)
    (h₀ : IsOpen (ρ₀.ker : Set GQ)) (h₁ : IsOpen (ρ₁.ker : Set GQ)) (S : Finset ℕ)
    (P : ℕ → O[X])
    (hP₀ : ∀ p : ℕ, p.Prime → p ∉ S →
      ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
        𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
          (ρ₀ σ : Matrix (Fin 2) (Fin 2) F₀).charpolyRev = (P p).map ι₀)
    (hP₁ : ∀ p : ℕ, p.Prime → p ∉ S →
      ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
        𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
          (ρ₁ σ : Matrix (Fin 2) (Fin 2) F₁).charpolyRev = (P p).map ι₁)
    (g : GQ) :
    ∃ Q : O[X], (ρ₀ g : Matrix (Fin 2) (Fin 2) F₀).charpolyRev = Q.map ι₀ ∧
      (ρ₁ g : Matrix (Fin 2) (Fin 2) F₁).charpolyRev = Q.map ι₁ := by
  have hU : IsOpen ((ρ₀.ker ⊓ ρ₁.ker : Subgroup GQ) : Set GQ) := by
    rw [Subgroup.coe_inf]
    exact h₀.inter h₁
  have hN : (ρ₀.ker ⊓ ρ₁.ker).Normal := by
    have := ρ₀.normal_ker
    have := ρ₁.normal_ker
    infer_instance
  obtain ⟨p, hp, hpS, 𝔭, h𝔭, hp𝔭, σ, hσ, hσg⟩ :=
    hCheb _ hU hN S g
  obtain ⟨hg₀, hg₁⟩ := Subgroup.mem_inf.mp hσg
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hg₀ hg₁
  exact ⟨P p, hg₀ ▸ hP₀ p hp hpS 𝔭 h𝔭 hp𝔭 σ hσ, hg₁ ▸ hP₁ p hp hpS 𝔭 h𝔭 hp𝔭 σ hσ⟩

-- An element of `Gal(ℚ̄/ℚ)` has finite order under a representation with open kernel.
theorem pow_index_ker_eq_one {G : Type*} [Group G] (ρ : GQ →* G) (h : IsOpen (ρ.ker : Set GQ))
    (g : GQ) : ρ g ^ ρ.ker.index = 1 ∧ ρ.ker.index ≠ 0 := by
  have := Subgroup.quotient_finite_of_isOpen ρ.ker h
  refine ⟨?_, Subgroup.index_ne_zero_of_finite⟩
  rw [← map_pow, ← MonoidHom.mem_ker]
  exact Subgroup.pow_index_mem _ g

/-- **Unramifiedness and Frobenius polynomials transfer between representations with the same
character.** Assume that every element of a finite quotient of `Gal(ℚ̄/ℚ)` is the image of an
arithmetic Frobenius element at a prime outside any given finite set (`ChebotarevFrob`, a
consequence of the Chebotarev density theorem). Let `O` be a ring, `F₀` a field of characteristic
zero and `F₁` a ring with ring maps `ι₀ : O → F₀` and an injective `ι₁ : O → F₁`. Fix a finite set
of primes `S` and polynomials `P p` over `O`. Let `ρ₀ : Gal(ℚ̄/ℚ) → GL₂(F₀)` and
`ρ₁ : Gal(ℚ̄/ℚ) → GL₂(F₁)` be representations with open kernels whose Frobenius polynomials
`det (1 - ρ_i(σ) T)` at the primes `p ∉ S` are the images of `P p`. Then for `τ ∈ Gal(ℚ̄/ℚ)`:

1. if `ρ₁(τ) = 1`, then `ρ₀(τ) = 1`;
2. if `det (1 - ρ₁(τ) T)` is the image of `Q ∈ O[X]`, so is `det (1 - ρ₀(τ) T)`.

The transfer is from `ρ₁` to `ρ₀`. In Deligne–Serre's §8.6 this gives another way to see that the
representation `ρ₀` lifted from `𝔽_ℓ` is unramified at an auxiliary prime `ℓ` not dividing the level
`N`: choose a second prime `ℓ' ≠ ℓ`, with lift `ρ₁` unramified outside `Nℓ'`; an element `τ` of an
inertia group at `ℓ` acts trivially under `ρ₁`, so `ρ₀(τ)` has trace `2` and finite order, hence is
`1`. The paper instead identifies the two lifts by its Lemme 3.2. A step of the proof of the page
*Galois representation of a weight-one cuspidal eigenform*.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §8.6, p. 526. -/
theorem eq_one_and_charpolyRev_eq_of_chebotarev (hCheb : ChebotarevFrob) {O : Type*}
    [CommRing O] {F₀ F₁ : Type*} [Field F₀] [CharZero F₀] [CommRing F₁] (ι₀ : O →+* F₀)
    (ι₁ : O →+* F₁) (hι₁ : Function.Injective ι₁)
    (ρ₀ : GQ →* GL (Fin 2) F₀) (ρ₁ : GQ →* GL (Fin 2) F₁)
    (h₀ : IsOpen (ρ₀.ker : Set GQ)) (h₁ : IsOpen (ρ₁.ker : Set GQ)) (S : Finset ℕ)
    (P : ℕ → O[X])
    (hP₀ : ∀ p : ℕ, p.Prime → p ∉ S →
      ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
        𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
          (ρ₀ σ : Matrix (Fin 2) (Fin 2) F₀).charpolyRev = (P p).map ι₀)
    (hP₁ : ∀ p : ℕ, p.Prime → p ∉ S →
      ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
        𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
          (ρ₁ σ : Matrix (Fin 2) (Fin 2) F₁).charpolyRev = (P p).map ι₁)
    (τ : GQ) :
    (ρ₁ τ = 1 → ρ₀ τ = 1) ∧
      ∀ Q : O[X], (ρ₁ τ : Matrix (Fin 2) (Fin 2) F₁).charpolyRev = Q.map ι₁ →
        (ρ₀ τ : Matrix (Fin 2) (Fin 2) F₀).charpolyRev = Q.map ι₀ := by
  obtain ⟨Q, hQ₀, hQ₁⟩ := exists_charpolyRev_eq_map hCheb ι₀ ι₁ ρ₀ ρ₁ h₀ h₁ S P hP₀ hP₁ τ
  refine ⟨fun h1 => ?_, fun Q' hQ' => ?_⟩
  · have hc : ι₁ (Q.coeff 1) = ι₁ (-2) := by
      have := congrArg (fun F => F.coeff 1) hQ₁
      simp only [coeff_map, h1, Units.val_one, Matrix.coeff_charpolyRev_eq_neg_trace,
        Matrix.trace_one, Fintype.card_fin] at this
      rw [← this]
      simp only [map_neg, map_ofNat, Nat.cast_ofNat]
    have htr : (ρ₀ τ : Matrix (Fin 2) (Fin 2) F₀).trace = 2 := by
      have := congrArg (fun F => F.coeff 1) hQ₀
      simp only [coeff_map, Matrix.coeff_charpolyRev_eq_neg_trace, hι₁ hc] at this
      rw [map_neg, map_ofNat, neg_inj] at this
      exact this
    obtain ⟨hpow, hn⟩ := pow_index_ker_eq_one ρ₀ h₀ τ
    have hM : (ρ₀ τ : Matrix (Fin 2) (Fin 2) F₀) ^ ρ₀.ker.index = 1 := by
      rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]
    exact Units.ext (Matrix.eq_one_of_pow_eq_one_of_trace_eq_two (Nat.pos_of_ne_zero hn) hM htr)
  · rw [hQ₁] at hQ'
    rw [hQ₀, Polynomial.map_injective ι₁ hι₁ hQ']

end MetaMathlibExt.WeightOneLiftComparison
