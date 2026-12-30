/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Algebras between perfect rings

An algebra over a perfect ring of characteristic `p` which is itself a perfect ring of
characteristic `p` is formally étale. The tensor product of two such algebras is perfect if it has
characteristic `p`, that is, if it is nonzero.
-/

@[expose] public section

namespace MathlibExt.RingTheory.Perfectoid.PerfectEtale

open TensorProduct

universe u v

variable (p : ℕ) [hp : Fact p.Prime] {A : Type u} {B : Type v} [CommRing A] [CharP A p]
  [PerfectRing A p] [CommRing B] [CharP B p] [PerfectRing B p] [Algebra A B]

include p in
/-- For a prime `p`, a perfect algebra of characteristic `p` over a perfect ring of characteristic
`p` is formally étale. -/
theorem formallyEtale : Algebra.FormallyEtale A B := by
  rw [Algebra.FormallyEtale.iff_comp_bijective]
  intro C _ _ I hI
  have hpC : (p : C) = 0 := by
    rw [← map_natCast (algebraMap A C), CharP.cast_eq_zero, map_zero]
  have hsq : ∀ i ∈ I, i ^ p = 0 := by
    intro i hi
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hp.out.two_le
    have h2 : i ^ 2 = 0 := by
      have : i ^ 2 ∈ I ^ 2 := Ideal.pow_mem_pow hi 2
      rwa [hI, Ideal.mem_bot] at this
    rw [hk, pow_add, h2, zero_mul]
  -- `p`-th powers only depend on classes modulo `I`
  have hpow : ∀ x y : C, Ideal.Quotient.mk I x = Ideal.Quotient.mk I y → x ^ p = y ^ p := by
    intro x y h
    rcases subsingleton_or_nontrivial C with hC | hC
    · exact Subsingleton.elim _ _
    have : CharP C p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpC
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem] at h
    have h1 := hsq _ h
    rw [sub_pow_char] at h1
    exact sub_eq_zero.mp h1
  have hadd : ∀ x y : C, (x + y) ^ p = x ^ p + y ^ p := by
    intro x y
    rcases subsingleton_or_nontrivial C with hC | hC
    · exact Subsingleton.elim _ _
    have : CharP C p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpC
    exact add_pow_char x y p
  have hroot : ∀ b : B, ((frobeniusEquiv B p).symm b) ^ p = b := fun b ↦ by simp
  constructor
  · intro g g' h
    ext b
    rw [← hroot b, map_pow, map_pow]
    exact hpow _ _ (AlgHom.congr_fun h _)
  · intro g
    choose l hl using fun x : C ⧸ I ↦ Ideal.Quotient.mk_surjective x
    have key : ∀ (b : B) (c : C), Ideal.Quotient.mk I c = g ((frobeniusEquiv B p).symm b) →
        l (g ((frobeniusEquiv B p).symm b)) ^ p = c ^ p :=
      fun b c hc ↦ hpow _ _ (by rw [hl, hc])
    refine ⟨
      { toFun := fun b ↦ l (g ((frobeniusEquiv B p).symm b)) ^ p
        map_one' := by rw [key 1 1 (by simp), one_pow]
        map_mul' := fun a b ↦ by
          rw [key (a * b) (l (g ((frobeniusEquiv B p).symm a)) *
            l (g ((frobeniusEquiv B p).symm b)))
            (by rw [map_mul, hl, hl, map_mul, map_mul]), mul_pow]
        map_zero' := by rw [key 0 0 (by simp), zero_pow hp.out.ne_zero]
        map_add' := fun a b ↦ by
          rw [key (a + b) (l (g ((frobeniusEquiv B p).symm a)) +
            l (g ((frobeniusEquiv B p).symm b)))
            (by rw [map_add, hl, hl, map_add, map_add]), hadd]
        commutes' := fun a ↦ ?_ }, ?_⟩
    · have h1 : (frobeniusEquiv B p).symm (algebraMap A B a) =
          algebraMap A B ((frobeniusEquiv A p).symm a) := by
        apply (frobeniusEquiv B p).injective
        rw [RingEquiv.apply_symm_apply, frobeniusEquiv_apply, frobenius_def, ← map_pow]
        congr 1
        simp
      rw [key _ (algebraMap A C ((frobeniusEquiv A p).symm a)) (by
        rw [h1, AlgHom.commutes]; rfl), ← map_pow]
      congr 1
      simp
    · ext b
      change Ideal.Quotient.mk I (l (g ((frobeniusEquiv B p).symm b)) ^ p) = g b
      rw [map_pow, hl, ← map_pow, hroot]

private theorem frobeniusEquiv_symm_smul (a : A) (b : B) : (frobeniusEquiv B p).symm (a • b) =
    (frobeniusEquiv A p).symm a • (frobeniusEquiv B p).symm b := by
  apply (frobeniusEquiv B p).injective
  rw [RingEquiv.apply_symm_apply, Algebra.smul_def, Algebra.smul_def, map_mul,
    RingEquiv.apply_symm_apply, frobeniusEquiv_apply, frobenius_def, ← map_pow]
  simp

/-- For perfect `A`, `B` and `B'`, the ring `B ⊗[A] B'` is perfect if it has characteristic `p`. -/
theorem Internal.perfectRing_tensorProduct {B' : Type*} [CommRing B'] [CharP B' p]
    [PerfectRing B' p] [Algebra A B'] [CharP (B ⊗[A] B') p] : PerfectRing (B ⊗[A] B') p where
  bijective_frobenius := by
    let ψ₀ : B →+ B' →+ B ⊗[A] B' :=
      { toFun := fun b ↦
          { toFun := fun b' ↦ (frobeniusEquiv B p).symm b ⊗ₜ[A] (frobeniusEquiv B' p).symm b'
            map_zero' := by rw [map_zero, tmul_zero]
            map_add' := fun x y ↦ by rw [map_add, tmul_add] }
        map_zero' := by ext; simp
        map_add' := fun x y ↦ by ext; simp [add_tmul] }
    let ψ : B ⊗[A] B' →+ B ⊗[A] B' := liftAddHom ψ₀ fun a b b' ↦ by
      change (frobeniusEquiv B p).symm (a • b) ⊗ₜ[A] (frobeniusEquiv B' p).symm b' =
        (frobeniusEquiv B p).symm b ⊗ₜ[A] (frobeniusEquiv B' p).symm (a • b')
      rw [frobeniusEquiv_symm_smul, frobeniusEquiv_symm_smul, smul_tmul]
    have hψ : ∀ b b', ψ (b ⊗ₜ b') =
        (frobeniusEquiv B p).symm b ⊗ₜ[A] (frobeniusEquiv B' p).symm b' := fun _ _ ↦ rfl
    have h1 : ∀ x, ψ (frobenius _ p x) = x := by
      intro x
      induction x with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul b b' => rw [frobenius_def, Algebra.TensorProduct.tmul_pow, hψ]; simp
    have h2 : ∀ x, frobenius _ p (ψ x) = x := by
      intro x
      induction x with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul b b' => rw [hψ, frobenius_def, Algebra.TensorProduct.tmul_pow]; simp
    exact ⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective h2⟩

end MathlibExt.RingTheory.Perfectoid.PerfectEtale
