/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.PrimeFieldDeRham
public import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.Flat.Basic

/-!
# Division by p on a smooth lift

The specified reduction has kernel equal both to the image and to the kernel of
multiplication by p. Flat base change transports the latter exact sequence to
the lifted ring and to its module of differentials.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DeligneIllusie

open PrimeFieldDeRham FrobeniusGeometry

variable (p : ℕ) [Fact p.Prime]

abbrev W := TruncatedWittVector p 2 (ZMod p)

theorem exists_natCast (x : W p) : ∃ n : ℕ, (n : W p) = x := by
  obtain ⟨a, rfl⟩ := (TruncatedWittVector.zmodEquivTrunc p 2).surjective x
  exact ⟨a.val, by rw [← map_natCast (TruncatedWittVector.zmodEquivTrunc p 2),
    ZMod.natCast_zmod_val]⟩

theorem reduction_eq_zero (x : W p) :
    wittReduction p x = 0 ↔ ∃ y : W p, (p : W p) * y = x := by
  constructor
  · obtain ⟨n, rfl⟩ := exists_natCast p x
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
    rintro ⟨k, rfl⟩
    exact ⟨k, (Nat.cast_mul _ _).symm⟩
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]

theorem ker_reduction :
    RingHom.ker (wittReduction p) = Ideal.span {(p : W p)} := by
  ext x
  rw [RingHom.mem_ker, reduction_eq_zero, Ideal.mem_span_singleton]
  exact exists_congr fun y => eq_comm

theorem mul_eq_zero (x : W p) : (p : W p) * x = 0 ↔ wittReduction p x = 0 := by
  obtain ⟨n, rfl⟩ := exists_natCast p x
  rw [map_natCast, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
    ← (TruncatedWittVector.zmodEquivTrunc p 2).symm.injective.eq_iff, map_zero, map_natCast,
    ZMod.natCast_eq_zero_iff, pow_two, Nat.mul_dvd_mul_iff_left (Fact.out : p.Prime).pos]

theorem p_sq : (p : W p) ^ 2 = 0 := by
  rw [pow_two, mul_eq_zero, map_natCast, ZMod.natCast_self]

/-- In a flat module over the length-two Witt vectors of the prime field, every
element killed by the prime is divisible by it, by `Module.Flat.rTensor_exact`. -/
theorem divisible_of_smul_eq_zero {M : Type} [AddCommGroup M] [Module (W p) M]
    [Module.Flat (W p) M] (x : M) (hx : p • x = 0) : ∃ y : M, p • y = x := by
  let f := (p : W p) • (LinearMap.id : W p →ₗ[W p] W p)
  have hf : Function.Exact f f := fun x => (mul_eq_zero p x).trans (reduction_eq_zero p x)
  have ht := Module.Flat.rTensor_exact M hf
  dsimp only [f] at ht
  rw [LinearMap.rTensor_smul, LinearMap.rTensor_id] at ht
  let e := TensorProduct.lid (W p) M
  obtain ⟨z, hz⟩ := (ht (e.symm x)).mp (by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul,
      ← map_nsmul, hx, map_zero])
  refine ⟨e z, ?_⟩
  simpa only [LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul,
    map_nsmul, LinearEquiv.apply_symm_apply] using congrArg e hz

variable {p} {B A : Type} [CommRing B] [CommRing A]

structure Lift (p : ℕ) [Fact p.Prime] (q : B →+* A) where
  base : W p →+* B
  smooth : base.Smooth
  onto : Function.Surjective q
  kernel : RingHom.ker q = Ideal.span {(p : B)}
  φ : B →+* B
  pow : ∀ b, q (φ b) = q b ^ p

namespace Lift

variable {q : B →+* A} (L : Lift p q)

include L in
theorem reduce (x : B) : q x = 0 ↔ ∃ y : B, (p : B) * y = x := by
  rw [← RingHom.mem_ker, L.kernel, Ideal.mem_span_singleton]
  exact exists_congr fun y => eq_comm

include L in
theorem char : (p : A) = 0 := by
  rw [← map_natCast q, L.reduce]
  exact ⟨1, mul_one _⟩

include L in
theorem cancel (x : B) : (p : B) * x = 0 ↔ q x = 0 := by
  let := L.base.toAlgebra
  have : Algebra.Smooth (W p) B := L.smooth
  constructor
  · intro hx
    rw [L.reduce]
    simpa only [nsmul_eq_mul] using divisible_of_smul_eq_zero p x (by rwa [nsmul_eq_mul])
  · rw [L.reduce]
    rintro ⟨y, rfl⟩
    rw [← mul_assoc, ← pow_two, ← map_natCast L.base, ← map_pow, p_sq, map_zero, zero_mul]

theorem exists_lift (p : ℕ) [Fact p.Prime] (w : W p →+* B) (hs : w.Smooth)
    (q : B →+* A) (hq : Function.Surjective q)
    (hk : RingHom.ker q = Ideal.span {(p : B)}) : Nonempty (Lift p q) := by
  let := w.toAlgebra
  let := (q.comp w).toAlgebra
  have : Algebra.Smooth (W p) B := hs
  have hn : IsNilpotent (RingHom.ker q) := by
    refine ⟨2, ?_⟩
    rw [hk, Ideal.span_singleton_pow, ← map_natCast w, ← map_pow, p_sq, map_zero]
    exact Ideal.span_singleton_eq_bot.mpr rfl
  have hp : (p : A) = 0 := by
    rw [← map_natCast q, ← RingHom.mem_ker, hk]
    exact Ideal.subset_span (Set.mem_singleton _)
  let Q : B →ₐ[W p] A := ⟨q, fun _ => rfl⟩
  let F : B →ₐ[W p] A :=
    ⟨(primePowerEndomorphism A p hp).comp q, fun c => by
      obtain ⟨n, rfl⟩ := exists_natCast p c
      rw [map_natCast, map_natCast]
      exact map_natCast ((primePowerEndomorphism A p hp).comp q) n⟩
  refine ⟨w, hs, hq, hk, (Algebra.FormallySmooth.liftOfSurjective F Q hq hn).toRingHom,
    fun b => ?_⟩
  exact (Algebra.FormallySmooth.liftOfSurjective_apply F Q hq hn b).trans
    (primePowerEndomorphism_apply A p hp (q b))

end Lift

end MathlibExt.AlgebraicGeometry.DeligneIllusie
