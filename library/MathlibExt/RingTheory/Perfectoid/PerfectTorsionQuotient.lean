/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Torsion in perfect rings

In a perfect ring of characteristic `p`, an element annihilated by a power of `w` is annihilated
by every `p`-power root of `w`. The quotient by the `w`-power torsion is again perfect if it has
characteristic `p`, that is, if it is nonzero.
-/

@[expose] public noncomputable section

namespace MathlibExt.RingTheory.Perfectoid.PerfectTorsionQuotient.Internal

open TensorProduct

/-- By `Algebra.TensorProduct.lift`, ring maps agreeing on `R` give `a ⊗ₜ b ↦ k₁ a * k₂ b`. -/
theorem exists_tensor_lift {R S₁ S₂ B : Type*} [CommRing R] [CommRing S₁] [CommRing S₂]
    [CommRing B] [Algebra R S₁] [Algebra R S₂] (k₁ : S₁ →+* B) (k₂ : S₂ →+* B)
    (h : k₁.comp (algebraMap R S₁) = k₂.comp (algebraMap R S₂)) :
    ∃ H : S₁ ⊗[R] S₂ →+* B, ∀ a b, H (a ⊗ₜ b) = k₁ a * k₂ b := by
  let := (k₁.comp (algebraMap R S₁)).toAlgebra
  let k₁' : S₁ →ₐ[R] B := { k₁ with commutes' := fun r ↦ rfl }
  let k₂' : S₂ →ₐ[R] B := { k₂ with commutes' := fun r ↦ (RingHom.congr_fun h r).symm }
  exact ⟨(Algebra.TensorProduct.lift k₁' k₂' fun _ _ ↦ Commute.all _ _).toRingHom,
    fun a b ↦ Algebra.TensorProduct.lift_tmul _ _ _ a b⟩

variable {A : Type*} [CommRing A]

/-- The ideal of `w`-power torsion elements: `Submodule.torsion'` for the powers of `w`. -/
abbrev torsionIdeal (w : A) : Ideal A := Submodule.torsion' A A (Submonoid.powers w)

/-- An element lies in `torsionIdeal w` exactly when a power of `w` annihilates it. -/
theorem mem_torsionIdeal_iff {w x : A} : x ∈ torsionIdeal w ↔ ∃ n : ℕ, w ^ n * x = 0 := by
  rw [Submodule.mem_torsion'_iff]
  constructor
  · rintro ⟨⟨_, n, rfl⟩, hn⟩
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨⟨w ^ n, n, rfl⟩, hn⟩

/-- The image of `w` in the quotient by the `w`-power torsion is a non-zero-divisor. -/
theorem mk_mem_nonZeroDivisors (w : A) :
    Ideal.Quotient.mk (torsionIdeal w) w ∈ nonZeroDivisors (A ⧸ torsionIdeal w) := by
  rw [mem_nonZeroDivisors_iff_left]
  intro b hb
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, mem_torsionIdeal_iff] at hb
  obtain ⟨n, hn⟩ := hb
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_torsionIdeal_iff]
  exact ⟨n + 1, by rw [pow_succ, mul_assoc]; exact hn⟩

variable (p : ℕ) [hp : Fact p.Prime] [CharP A p] [PerfectRing A p]

include p in
/-- A perfect ring of characteristic `p` is reduced. -/
private theorem isReduced_of_perfect : IsReduced A := by
  refine ⟨fun x ⟨n, hn⟩ ↦ ?_⟩
  have h1 : x ^ p ^ n = 0 := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.lt_pow_self hp.out.one_lt : n < p ^ n).le
    rw [hj, pow_add, hn, zero_mul]
  apply (iterateFrobeniusEquiv A p n).injective
  rw [iterateFrobeniusEquiv_def, h1, map_zero]

/-- Power torsion in a perfect ring is annihilated by the `p`-power roots of the element. -/
theorem root_mul_eq_zero {w w' x : A} {k : ℕ} (hw : w' ^ p ^ k = w) (hx : x ∈ torsionIdeal w) :
    w' * x = 0 := by
  obtain ⟨n, hn⟩ := mem_torsionIdeal_iff.mp hx
  have := isReduced_of_perfect (A := A) p
  have h1 : (w' * x) ^ (p ^ k * (n + 1)) = 0 := by
    have h2 : (w' * x) ^ (p ^ k * (n + 1)) = w * x ^ (p ^ k * (n + 1) - 1) * (w ^ n * x) := by
      have hpos : 0 < p ^ k * (n + 1) := Nat.mul_pos (pow_pos hp.out.pos k) n.succ_pos
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [mul_pow, pow_mul, hw, hm, Nat.succ_sub_one, Nat.succ_eq_add_one, pow_succ x, pow_succ w]
      ring
    rw [h2, hn, mul_zero]
  exact pow_eq_zero_iff (Nat.mul_pos (pow_pos hp.out.pos k) n.succ_pos).ne' |>.mp h1

/-- The quotient of a perfect ring by `w`-power torsion is perfect if it has characteristic `p`. -/
theorem perfectRing_quotient (w : A) [CharP (A ⧸ torsionIdeal w) p] :
    PerfectRing (A ⧸ torsionIdeal w) p where
  bijective_frobenius := by
    constructor
    · change Function.Injective (frobenius (A ⧸ torsionIdeal w) p)
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [frobenius_def, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, mem_torsionIdeal_iff] at hx
      obtain ⟨n, hn⟩ := hx
      have := isReduced_of_perfect (A := A) p
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_torsionIdeal_iff]
      refine ⟨n, pow_eq_zero_iff hp.out.ne_zero |>.mp ?_⟩
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
      calc (w ^ n * x) ^ p = w ^ (n * j) * (w ^ n * x ^ p) := by
            rw [mul_pow, hj, Nat.succ_eq_add_one]; ring
        _ = 0 := by rw [hn, mul_zero]
    · intro x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine ⟨Ideal.Quotient.mk _ ((frobeniusEquiv A p).symm x), ?_⟩
      change Ideal.Quotient.mk _ ((frobeniusEquiv A p).symm x) ^ p = _
      rw [← map_pow]
      simp

end MathlibExt.RingTheory.Perfectoid.PerfectTorsionQuotient.Internal
