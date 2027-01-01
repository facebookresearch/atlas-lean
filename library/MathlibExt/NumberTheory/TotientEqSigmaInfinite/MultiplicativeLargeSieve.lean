/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import MathlibExt.NumberTheory.PrimeCounting.WeightedLargeSieve
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.PolyaVinogradov

/-!
# Multiplicative large sieve for prime moduli
-/

namespace MathlibExt.NumberTheory.TotientEqSigmaInfinite

open Finset
open scoped ComplexConjugate

private noncomputable def expSum (N : ℕ) (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ range N, a n * Complex.exp (((2 * Real.pi * (n * x) : ℝ) : ℂ) * Complex.I)

private theorem character_parseval {r : ℕ} [NeZero r] (S : (ZMod r)ˣ → ℂ) :
    ∑ χ : DirichletCharacter ℂ r, ‖∑ u : (ZMod r)ˣ, χ⁻¹ u * S u‖ ^ 2 =
      (r.totient : ℝ) * ∑ u, ‖S u‖ ^ 2 := by
  have hconj (χ : DirichletCharacter ℂ r) (v : (ZMod r)ˣ) : conj (χ⁻¹ v) = χ v := by
    rw [starRingEnd_apply, MulChar.star_apply', inv_inv]
  have hprod (u v : (ZMod r)ˣ) :
      ∑ χ : DirichletCharacter ℂ r, (χ⁻¹ u * S u) * conj (χ⁻¹ v * S v) =
        (if u = v then (r.totient : ℂ) else 0) * (S u * conj (S v)) := by
    have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit (v : ZMod r)
    simp only [Units.val_inj] at h
    rw [← h, sum_mul]
    apply sum_congr rfl
    intro χ _
    rw [map_mul, hconj, MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit, mul_mul_mul_comm]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  simp_rw [hprod]
  simp

private theorem gauss_shift {r : ℕ} [NeZero r] {χ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) (n : ℕ) :
    χ n * gaussSum χ⁻¹ ZMod.stdAddChar =
      ∑ u : (ZMod r)ˣ, χ⁻¹ u *
        Complex.exp (((2 * Real.pi * (n * ((u : ZMod r).val / r : ℝ)) : ℝ) : ℂ) * Complex.I) := by
  have h := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ.inv (n : ZMod r)
  rw [inv_inv] at h
  rw [← h, gaussSum]
  symm
  refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ ?_
  · intro x hx
    have hx' : ¬ IsUnit x := fun hu => hx ⟨hu.unit, hu.unit_spec⟩
    rw [MulChar.map_nonunit _ hx', zero_mul]
  · intro u
    have hcast : (n : ZMod r) * u = ↑(n * (u : ZMod r).val) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [AddChar.mulShift_apply, hcast, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
    push_cast
    congr 2
    ring

open scoped Classical in
private theorem character_bound {r : ℕ} [Fact r.Prime] (N : ℕ) (a : ℕ → ℂ) :
    ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ r), ‖∑ n ∈ range N, a n * χ n‖ ^ 2 ≤
      ∑ u : (ZMod r)ˣ, ‖expSum N a ((u : ZMod r).val / r)‖ ^ 2 := by
  let S (u : (ZMod r)ˣ) := expSum N a ((u : ZMod r).val / r)
  let T (χ : DirichletCharacter ℂ r) := ∑ u : (ZMod r)ˣ, χ⁻¹ u * S u
  have hχsum (χ : DirichletCharacter ℂ r) (hχ : χ ≠ 1) :
      (r : ℝ) * ‖∑ n ∈ range N, a n * χ n‖ ^ 2 = ‖T χ‖ ^ 2 := by
    have hp := isPrimitive_of_prime_of_ne_one (Fact.out : r.Prime) hχ
    have h : (∑ n ∈ range N, a n * χ n) * gaussSum χ⁻¹ ZMod.stdAddChar = T χ := by
      simp only [T, S, expSum, sum_mul, mul_assoc, gauss_shift hp, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun n _ => mul_left_comm ..
    rw [← h, norm_mul, mul_pow, DirichletCharacter.norm_gaussSum_stdAddChar hp.inv,
      Real.sq_sqrt (by positivity), mul_comm]
  -- Only after the Gauss sum step can we add back the trivial character.
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < r by exact_mod_cast NeZero.pos r)
  rw [mul_sum]
  calc
    _ = ∑ χ ∈ univ.erase 1, ‖T χ‖ ^ 2 :=
      sum_congr rfl fun χ hχ => hχsum χ (mem_erase.mp hχ).1
    _ ≤ ∑ χ, ‖T χ‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => sq_nonneg _
    _ = (r.totient : ℝ) * ∑ u, ‖S u‖ ^ 2 := character_parseval S
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le r) (by positivity)

private theorem order_unit_point {r : ℕ} [NeZero r] (u : (ZMod r)ˣ) :
    addOrderOf (ZMod.toAddCircle (u : ZMod r)) = r := by
  have h (n : ℕ) : addOrderOf (ZMod.toAddCircle (u : ZMod r)) ∣ n ↔ r ∣ n := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul, ZMod.toAddCircle_eq_zero,
      nsmul_eq_mul, u.mul_left_eq_zero, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl)

private theorem point_separation {Q : ℕ} {R : Finset ℕ} [∀ r : ↥R, NeZero r.val]
    (hle : ∀ r : ↥R, r.val ≤ Q) (p q : Σ r : ↥R, (ZMod r.val)ˣ) (hpq : p ≠ q) :
    1 / (Q : ℝ) ^ 2 ≤ ‖ZMod.toAddCircle p.2.val - ZMod.toAddCircle q.2.val‖ := by
  rcases p with ⟨r, u⟩
  rcases q with ⟨s, v⟩
  -- The additive order recovers the denominator, so distinct pairs give distinct points.
  have hne : ZMod.toAddCircle u.val - ZMod.toAddCircle v.val ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    have hrs : r = s := Subtype.ext (by simpa only [order_unit_point] using congrArg addOrderOf he)
    subst s
    exact hpq (by rw [Units.ext (ZMod.toAddCircle_inj.mp he)])
  -- Their difference has order at most the product of the denominators.
  have h0 : (r.val * s.val) • (ZMod.toAddCircle u.val - ZMod.toAddCircle v.val) = 0 := by
    simp only [smul_sub, ← map_nsmul, nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_self,
      zero_mul, mul_zero, map_zero, sub_self]
  have hpos : 0 < r.val * s.val := Nat.mul_pos (NeZero.pos _) (NeZero.pos _)
  have hbound : r.val * s.val ≤ Q ^ 2 := by rw [sq]; exact Nat.mul_le_mul (hle r) (hle s)
  have h := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, hpos, h0⟩) hne
  rw [nsmul_eq_mul] at h
  rw [div_le_iff₀' (by exact_mod_cast hpos.trans_le hbound)]
  exact h.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (addOrderOf_le_of_nsmul_eq_zero hpos h0).trans hbound) (norm_nonneg _))

open scoped Classical in
/-- Multiplicative large sieve over prime moduli: for complex numbers `a n` (`n < N`), the sum over
primes `r ≤ Q` and nontrivial Dirichlet characters `χ` modulo `r` of `‖∑_{n<N} a n χ(n)‖²` is at
most `(N + 2 Q²) ∑_{n<N} ‖a n‖²`. -/
public theorem large_sieve_prime_moduli (Q N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ (Finset.range (Q + 1)).filter Nat.Prime,
      ∑ χ ∈ (@Finset.univ (DirichletCharacter ℂ r) (Fintype.ofFinite _)).erase 1,
        ‖∑ n ∈ Finset.range N, a n * χ n‖ ^ 2 ≤
      ((N : ℝ) + 2 * (Q : ℝ) ^ 2) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  by_cases hQ : Q = 0
  · subst Q
    simp only [zero_add, range_one, filter_singleton, Nat.not_prime_zero, ite_false, sum_empty]
    positivity
  let R := (range (Q + 1)).filter Nat.Prime
  have hprime (r : ↥R) : r.val.Prime := (mem_filter.mp r.property).2
  have hle (r : ↥R) : r.val ≤ Q := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp r.property).1)
  let inst (r : ↥R) : NeZero r.val := ⟨(hprime r).ne_zero⟩
  let x (p : Σ r : ↥R, (ZMod r.val)ˣ) : ℝ := p.2.val.val / p.1.val
  have hlarge := PrimeCounting.weightedLargeSieve N x (fun _ => 1 / (Q : ℝ) ^ 2) a
    (by intros; positivity) (by
      intro p q hpq
      rw [AddCircle.coe_sub]
      simpa only [x, ZMod.toAddCircle_apply] using point_separation hle p q hpq)
  rw [← mul_sum, inv_mul_le_iff₀ (by positivity), Fintype.sum_sigma] at hlarge
  rw [← sum_attach R]
  refine le_trans ?_ (hlarge.trans ?_)
  · apply sum_le_sum
    intro r _
    let : Fact r.val.Prime := ⟨hprime r⟩
    exact character_bound N a
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply add_le_add_right
    rw [div_le_iff₀ (by positivity)]
    field_simp
    norm_num

end MathlibExt.NumberTheory.TotientEqSigmaInfinite
