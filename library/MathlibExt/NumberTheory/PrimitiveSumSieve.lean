/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.FiniteFieldJacobiMagnitude
import MathlibExt.NumberTheory.HybridPrimeDivisorBoundsHybridBoundPrimeDivisors
import MathlibExt.NumberTheory.HybridPrimeDivisorBoundsLtSixteenIffProdFirstPrimesLt

/-!
# A prime divisor bound for primitive element sums

For coprime natural numbers `q` and `n`, if some field of size `q ^ n` has no generator `x`
of its multiplicative group for which `x + x⁻¹` is also a generator, then `q ^ n - 1` has at
most fifteen distinct prime factors.

We use Bagger's primorial comparison, but give a direct character sieve for the finite field
step. The substitution `x ↦ x²` reduces the character sums to at most two Jacobi sums. To
absorb this factor of two, we set aside six large primes in the sieve on `x` and impose their
conditions one at a time.

## References

* [G. K. Bagger, *Hybrid Bounds for Prime Divisors* (§6.2, Proposition 10 and Corollary 2,
  p. 20)][bagger2026hybrid].
-/

namespace MetaMathlibExt

open Finset

namespace PrimitiveSum

variable {F : Type} [Field F] [Fintype F]

section Fourier

variable [Fintype (MulChar F ℂ)]

-- Orthogonality for the dual group, with the trivial character also zero at zero.
open Classical in
private lemma sum_eval (t : F) :
    ∑ ρ : MulChar F ℂ, ρ t = if t = 1 then (Fintype.card F - 1 : ℂ) else 0 := by
  by_cases ht : t = 1
  · have hc := MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity F ℂ
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units] at hc
    simp [ht, hc, Nat.cast_sub Fintype.card_pos]
  rw [ite_eq_right ht]
  obtain ⟨η, hη⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity F ℂ ht
  have he : η t * (∑ ρ : MulChar F ℂ, ρ t) = ∑ ρ : MulChar F ℂ, ρ t := by
    rw [mul_sum]
    exact Equiv.sum_comp (Equiv.mulLeft η) (fun ρ : MulChar F ℂ => ρ t)
  by_contra hne
  exact hη ((mul_eq_right₀ hne).mp he)

-- Fourier expansion along the squaring map: only square roots of the twist contribute.
open Classical in
private lemma sum_sq (a : MulChar F ℂ) (g : F → ℂ) :
    ∑ x : F, a x * g (x ^ 2) = ∑ ρ : MulChar F ℂ with ρ ^ 2 = a, ∑ z : F, ρ z * g z := by
  have hq : (Fintype.card F : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by
    exact_mod_cast (Fintype.one_lt_card (α := F)).ne')
  have horth (ρ : MulChar F ℂ) :
      ∑ x : F, (a * (ρ ^ 2)⁻¹) x = if ρ ^ 2 = a then (Fintype.card F : ℂ) - 1 else 0 := by
    split_ifs with h
    · rw [h, mul_inv_cancel, MulChar.sum_one_eq_card_units, Fintype.card_units,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    · exact MulChar.sum_eq_zero_of_ne_one fun he => h (mul_inv_eq_one.mp he).symm
  apply mul_left_cancel₀ hq
  calc
    _ = ∑ x : F, ∑ z : F, (∑ ρ : MulChar F ℂ, ρ (z * (x⁻¹) ^ 2)) * (a x * g z) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x = 0
      · simp [hx, MulChar.map_zero]
      simp_rw [sum_eval, inv_pow, mul_inv_eq_one₀ (pow_ne_zero 2 hx), ite_mul, zero_mul]
      rw [sum_ite_eq' _ (x ^ 2), ite_eq_left (mem_univ _)]
    _ = ∑ ρ : MulChar F ℂ, (∑ x : F, (a * (ρ ^ 2)⁻¹) x) * ∑ z : F, ρ z * g z := by
      simp_rw [sum_mul]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun ρ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [map_mul, map_pow, MulChar.mul_apply, MulChar.inv_apply', MulChar.pow_apply' _ two_ne_zero]
      ring
    _ = _ := by
      rw [mul_sum, sum_filter]
      simp_rw [horth, ite_mul, zero_mul]

open Classical in
omit [Fintype F] in
private lemma card_sq_fiber [Finite F] (a : MulChar F ℂ) :
    #{ρ : MulChar F ℂ | ρ ^ 2 = a} ≤ 2 := by
  obtain ⟨e⟩ := MulChar.mulEquiv_units F ℂ
  let : IsCyclic (MulChar F ℂ) := isCyclic_of_surjective e.symm e.symm.surjective
  by_cases he : ∃ ρ : MulChar F ℂ, ρ ^ 2 = a
  · obtain ⟨ρ, rfl⟩ := he
    refine le_trans ?_ (IsCyclic.card_pow_eq_one_le (α := MulChar F ℂ) (by decide : 0 < 2))
    apply card_le_card_of_injOn (fun σ => σ / ρ)
    · intro σ hσ
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hσ ⊢
      rw [div_pow, hσ, div_self']
    · exact div_left_injective.injOn
  · push Not at he
    simp [he]

end Fourier

-- Center the principal Jacobi sum at the field size, charging its discrepancy of two
-- to the same square-root bound as all the nonprincipal sums.
open Classical in
private lemma jacobi_bound (hq : 2 ≤ Real.sqrt (Fintype.card F)) (ρ ψ : MulChar F ℂ) :
    ‖(∑ z : F, ρ z * ψ (1 + z)) - (if ρ = 1 ∧ ψ = 1 then (Fintype.card F : ℂ) else 0)‖ ≤
      Real.sqrt (Fintype.card F) := by
  have he : ∑ z : F, ρ z * ψ (1 + z) = ρ (-1) * jacobiSum ρ ψ := by
    rw [← Equiv.sum_comp (Equiv.neg F), jacobiSum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [Equiv.neg_apply, ← sub_eq_add_neg, ← mul_assoc, ← map_mul, neg_one_mul]
  rw [he]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)),
      one_mul, jacobiSum_one_one, sub_right_comm, sub_self, zero_sub, norm_neg]
    simpa using hq
  · have hρ : ‖ρ (-1)‖ = 1 :=
      Complex.norm_eq_one_of_mem_rootsOfUnity (ρ.apply_mem_rootsOfUnity (-1 : Fˣ))
    rw [sub_zero, norm_mul, hρ, one_mul, FiniteField.norm_jacobiSum_cases, ite_eq_right h]
    split <;> linarith

open Classical in
/-- For complex multiplicative characters `χ, ψ` of a finite field of size `Q` with `2 ≤ √Q`,
the sum of `χ x * ψ (x + x⁻¹)` over the field differs by at most `2 * √Q` from `Q` when both
characters are trivial and from zero otherwise. -/
public lemma pair_bound (hq : 2 ≤ Real.sqrt (Fintype.card F)) (χ ψ : MulChar F ℂ) :
    ‖(∑ x : F, χ x * ψ (x + x⁻¹)) -
      (if χ = 1 ∧ ψ = 1 then (Fintype.card F : ℂ) else 0)‖ ≤
        2 * Real.sqrt (Fintype.card F) := by
  let := Fintype.ofFinite (MulChar F ℂ)
  let a := χ * ψ⁻¹
  let T : Finset (MulChar F ℂ) := {ρ | ρ ^ 2 = a}
  have hexp : ∑ x : F, χ x * ψ (x + x⁻¹) = ∑ ρ ∈ T, ∑ z : F, ρ z * ψ (1 + z) := by
    rw [← sum_sq a (fun z => ψ (1 + z))]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x = 0
    · simp [hx, MulChar.map_zero]
    rw [show x + x⁻¹ = x⁻¹ * (1 + x ^ 2) by field_simp; ring, map_mul, ← mul_assoc]
    rw [show a = χ * ψ⁻¹ from rfl, MulChar.mul_apply, MulChar.inv_apply']
  have hmain : (if χ = 1 ∧ ψ = 1 then (Fintype.card F : ℂ) else 0) =
      ∑ ρ ∈ T, if ρ = 1 ∧ ψ = 1 then (Fintype.card F : ℂ) else 0 := by
    by_cases hψ : ψ = 1
    · simp [hψ, T, a, eq_comm]
    · simp [hψ]
  rw [hexp, hmain, ← sum_sub_distrib]
  refine (norm_sum_le_of_le T (fun ρ _ => jacobi_bound hq ρ ψ)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_sq_fiber a) (Real.sqrt_nonneg _)

/-! ### A normalized sieve on one coordinate -/

/-- For a character `η` on a field `F : Type` and natural index `p`, assign zero when `η x = 1`
and `1 + 1 / (p - 1)` otherwise, using natural subtraction before casting. -/
@[expose] public noncomputable def factor (p : ℕ) (η : MulChar F ℂ) (x : F) : ℝ :=
  if η x = 1 then 0 else 1 + 1 / ((p - 1 : ℕ) : ℝ)

open Classical in
/-- For a family of characters on a field `F : Type`, multiply the local sieve factors over
the finite index set `S`. The weight at zero is zero even for an empty set. -/
@[expose] public noncomputable def weight (η : ℕ → MulChar F ℂ) (S : Finset ℕ) (x : F) : ℝ :=
  if x = 0 then 0 else ∏ p ∈ S, factor p (η p) x

omit [Fintype F] in
/-- For any family of characters on a field `F : Type` and any finite set of natural
indices, the sieve weight is nonnegative at every field element. -/
public lemma weight_nonneg (η : ℕ → MulChar F ℂ) (S : Finset ℕ) (x : F) :
    0 ≤ weight η S x := by
  unfold weight
  split
  · exact le_rfl
  exact prod_nonneg fun p _ => by unfold factor; split <;> positivity

omit [Fintype F] in
private lemma weight_insert (η : ℕ → MulChar F ℂ) {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) (x : F) :
    weight η (insert p S) x = weight η S x * factor p (η p) x := by
  by_cases hx : x = 0 <;> simp [weight, hx, prod_insert hp, mul_comm]

omit [Fintype F] in
private lemma one_mul_weight (η : ℕ → MulChar F ℂ) (S : Finset ℕ) (x : F) :
    (1 : MulChar F ℂ) x * (weight η S x : ℂ) = weight η S x := by
  by_cases hx : x = 0
  · simp [weight, hx]
  rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr hx), one_mul]

-- The normalized factor is one minus the mean of the nontrivial powers of η.
omit [Fintype F] in
private lemma factor_eq {p : ℕ} (hp : p.Prime) {η : MulChar F ℂ} (hη : orderOf η = p)
    {x : F} (hx : x ≠ 0) :
    (factor p η x : ℂ) = 1 - (∑ i ∈ range (p - 1), (η ^ (i + 1)) x) / (p - 1 : ℕ) := by
  have hn : ((p - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hp.one_lt).ne'
  simp_rw [MulChar.pow_apply' _ (Nat.succ_ne_zero _)]
  unfold factor
  split_ifs with h
  · simp [h, hn]
  have hpow : η x ^ p = 1 := by
    rw [← MulChar.pow_apply' _ hp.ne_zero, ← hη, pow_orderOf_eq_one,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]
  have hs : ∑ i ∈ range (p - 1), η x ^ (i + 1) = -1 := by
    have he := sum_range_succ' (fun i => η x ^ i) (p - 1)
    rw [Nat.sub_add_cancel hp.one_le, geom_sum_eq h, hpow, sub_self, zero_div, pow_zero] at he
    exact eq_neg_of_add_eq_zero_left he.symm
  rw [hs, neg_div, sub_neg_eq_add]
  push_cast
  rfl

open Classical in
/-- Let `f : F → ℂ` and `g : F → F` on a finite field. Suppose that for every multiplicative
character `χ` the sum of `f x * χ (g x)` differs by at most `E` from `M` for the trivial
character and from zero otherwise. Let `S` be a finite set of primes with `η p` of order `p`
for each `p ∈ S`. If no prime in `S` divides the order of `χ`, weighting each term by
`weight η S (g x)` gives the same main term with error at most `2 ^ S.card * E`. -/
public lemma sieve (η : ℕ → MulChar F ℂ) (f : F → ℂ) (g : F → F) (M : ℂ) (E : ℝ)
    (h : ∀ χ : MulChar F ℂ, ‖(∑ x, f x * χ (g x)) - (if χ = 1 then M else 0)‖ ≤ E)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ orderOf (η p) = p)
    (χ : MulChar F ℂ) (hχ : ∀ p ∈ S, ¬p ∣ orderOf χ) :
    ‖(∑ x, f x * (χ (g x) * (weight η S (g x) : ℂ))) - (if χ = 1 then M else 0)‖ ≤
      2 ^ S.card * E := by
  induction S using Finset.induction_on generalizing χ with
  | empty =>
    have he (y : F) : χ y * (weight η ∅ y : ℂ) = χ y := by
      by_cases hy : y = 0 <;> simp [hy, weight, MulChar.map_zero]
    simpa only [he, card_empty, pow_zero, one_mul] using h χ
  | @insert p S hp ih =>
    obtain ⟨hpp, ho⟩ := hS p (mem_insert_self p S)
    have hS' := forall_of_forall_insert hS
    have hχ' := forall_of_forall_insert hχ
    let A (ρ : MulChar F ℂ) := ∑ x, f x * (ρ (g x) * (weight η S (g x) : ℂ))
    let B (i : ℕ) := A (χ * η p ^ (i + 1))
    have hB (i : ℕ) (hi : i ∈ range (p - 1)) : ‖B i‖ ≤ 2 ^ S.card * E := by
      have hpow : orderOf (η p ^ (i + 1)) = p := by
        have hlt : i + 1 < p := by have := mem_range.mp hi; omega
        have hcop : (orderOf (η p)).Coprime (i + 1) := by
          rw [ho]
          exact Nat.coprime_of_lt_prime (Nat.succ_ne_zero _) hlt hpp
        exact hcop.orderOf_pow.trans ho
      have hne : χ * η p ^ (i + 1) ≠ 1 := by
        intro he
        rw [eq_inv_of_mul_eq_one_right he, orderOf_inv] at hpow
        exact hχ p (mem_insert_self p S) (dvd_of_eq hpow.symm)
      have hc : ∀ q ∈ S, ¬q ∣ orderOf (χ * η p ^ (i + 1)) := by
        intro q hq hd
        have hqp := (hS' q hq).1
        have hdiv := hd.trans (Commute.all _ _).orderOf_mul_dvd_mul_orderOf
        rw [hpow] at hdiv
        have hqp' := (hqp.dvd_mul.mp hdiv).resolve_left (hχ' q hq)
        exact hp ((Nat.prime_dvd_prime_iff_eq hqp hpp).mp hqp' ▸ hq)
      simpa only [B, A, ite_eq_right hne, sub_zero] using ih hS' _ hc
    have he : (∑ x, f x * (χ (g x) * (weight η (insert p S) (g x) : ℂ))) =
        A χ - (∑ i ∈ range (p - 1), B i) / (p - 1 : ℕ) := by
      unfold B A
      rw [sum_comm (s := range _), sum_div, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : g x = 0
      · simp [hx, weight]
      rw [weight_insert η hp, Complex.ofReal_mul, factor_eq hpp ho hx]
      simp_rw [MulChar.mul_apply, ← mul_assoc, ← sum_mul, ← mul_sum]
      ring
    rw [he, sub_right_comm, card_insert_of_notMem hp, pow_succ]
    refine (norm_sub_le _ _).trans ?_
    have hsum := norm_sum_le_of_le (range (p - 1)) hB
    rw [sum_const, card_range, nsmul_eq_mul] at hsum
    have hdiv : ‖(∑ i ∈ range (p - 1), B i) / (p - 1 : ℕ)‖ ≤ 2 ^ S.card * E := by
      rw [norm_div, Complex.norm_natCast,
        div_le_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt hpp.one_lt), mul_comm]
      exact hsum
    have hA : ‖A χ - (if χ = 1 then M else 0)‖ ≤ 2 ^ S.card * E := ih hS' _ hχ'
    linarith

-- Apply the sieve first to x + x⁻¹, then to x.
private lemma count_bound (hq : 2 ≤ Real.sqrt (Fintype.card F)) (η : ℕ → MulChar F ℂ)
    (S T : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ orderOf (η p) = p)
    (hT : ∀ p ∈ T, p.Prime ∧ orderOf (η p) = p) :
    |(∑ x : F, weight η S x * weight η T (x + x⁻¹)) - (Fintype.card F : ℝ)| ≤
      2 ^ S.card * (2 ^ T.card * (2 * Real.sqrt (Fintype.card F))) := by
  classical
  have h (χ : MulChar F ℂ) :
      ‖(∑ x : F, (weight η T (x + x⁻¹) : ℂ) * χ x) -
        (if χ = 1 then (Fintype.card F : ℂ) else 0)‖ ≤
        2 ^ T.card * (2 * Real.sqrt (Fintype.card F)) := by
    have hb (ψ : MulChar F ℂ) :
        ‖(∑ x : F, χ x * ψ (x + x⁻¹)) - (if ψ = 1 then
          (if χ = 1 then (Fintype.card F : ℂ) else 0) else 0)‖ ≤
          2 * Real.sqrt (Fintype.card F) := by
      by_cases hψ : ψ = 1 <;> simpa [hψ] using pair_bound hq χ ψ
    have hs := sieve η χ (fun x => x + x⁻¹) _ _ hb T hT 1
      (fun p hp => by simpa using (hT p hp).1.ne_one)
    simpa only [one_mul_weight, ite_true, mul_comm (χ _)] using hs
  have hs := sieve η (fun x => weight η T (x + x⁻¹)) id _ _ h S hS 1
    (fun p hp => by simpa using (hS p hp).1.ne_one)
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  simpa only [id_eq, one_mul_weight, ite_true, Complex.ofReal_sub, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_natCast, mul_comm (weight η S _ : ℂ)] using hs

private lemma primitive (ρ : MulChar F ℂ) {x : F}
    (h : weight (fun p => ρ ^ ((Fintype.card F - 1) / p))
      (Fintype.card F - 1).primeFactors x ≠ 0) : IsPrimitiveRoot x (Fintype.card F - 1) := by
  have hx : x ≠ 0 := by intro he; simp [weight, he] at h
  have hxpow := FiniteField.pow_card_sub_one_eq_one x hx
  suffices orderOf x = Fintype.card F - 1 by rw [← this]; exact IsPrimitiveRoot.orderOf x
  refine orderOf_eq_of_pow_and_pow_div_prime hxpow fun p hp hd he => ?_
  have hN := Nat.sub_pos_of_lt (Fintype.one_lt_card (α := F))
  rw [weight, ite_eq_right hx, prod_ne_zero_iff] at h
  apply h p (Nat.mem_primeFactors.mpr ⟨hp, hd, hN.ne'⟩)
  have hn := Nat.div_pos (Nat.le_of_dvd hN hd) hp.pos
  rw [factor, MulChar.pow_apply' _ hn.ne', ← map_pow, he, map_one, ite_eq_left rfl]

/-! ### Imposing six large primes separately -/

-- At a point that fails the full sieve, at most five of the six enlarged weights
-- can be nonzero. For p ≥ 17, each is at most 17/16 times the initial weight.
omit [Fintype F] in
private lemma missed (η : ℕ → MulChar F ℂ) (T D : Finset ℕ) (hd : D.card = 6)
    (hl : ∀ p ∈ D, 17 ≤ p) (x : F) (hx : weight η T x = 0) :
    ∑ p ∈ D, weight η (insert p (T \ D)) x ≤ 85 / 16 * weight η (T \ D) x := by
  let S := T \ D
  have hnot (p) (hp : p ∈ D) : p ∉ S := fun h => (mem_sdiff.mp h).2 hp
  by_cases hz : weight η S x = 0
  · have hzero (p) (hp : p ∈ D) : weight η (insert p S) x = 0 := by
      rw [weight_insert η (hnot p hp), hz, zero_mul]
    rw [sum_eq_zero hzero, hz, mul_zero]
  have hx0 : x ≠ 0 := by intro he; simp [he, weight] at hz
  have hmiss : ∃ p ∈ D, factor p (η p) x = 0 := by
    by_contra! hg
    change weight η S x ≠ 0 at hz
    rw [weight, ite_eq_right hx0, prod_ne_zero_iff] at hz
    apply (show weight η T x ≠ 0 from ?_) hx
    rw [weight, ite_eq_right hx0, prod_ne_zero_iff]
    intro p hp
    by_cases h : p ∈ D
    · exact hg p h
    · exact hz p (mem_sdiff.mpr ⟨hp, h⟩)
  obtain ⟨r, hr, hr0⟩ := hmiss
  have hzero : weight η (insert r S) x = 0 := by rw [weight_insert η (hnot r hr), hr0, mul_zero]
  rw [← add_sum_erase _ _ hr, hzero, zero_add]
  calc
    _ ≤ ∑ _p ∈ D.erase r, (17 / 16 * weight η S x) := by
      refine sum_le_sum fun p hp => ?_
      have hpD := mem_of_mem_erase hp
      rw [weight_insert η (hnot p hpD), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (weight_nonneg _ _ _)
      have h16 : (16 : ℝ) ≤ (p - 1 : ℕ) := by exact_mod_cast Nat.le_sub_one_of_lt (hl p hpD)
      unfold factor
      split
      · norm_num
      · linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16) h16]
    _ = _ := by
      rw [sum_const, card_erase_of_mem hr, hd, nsmul_eq_mul]
      dsimp [S]
      norm_num
      ring

private lemma error_bound {s t Q : ℕ} (ht : t = s + 6) (hQ : 16 ^ t < Q) :
    2 ^ s * (2 ^ t * (2 * Real.sqrt Q)) ≤ (Q : ℝ) / 32 := by
  have hr : (4 : ℝ) ^ t ≤ Real.sqrt Q := by
    rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul, mul_comm t, pow_mul]
    norm_num
    exact_mod_cast hQ.le
  calc
    _ = 4 ^ t * Real.sqrt Q / 32 := by
      rw [ht, show (4 : ℝ) = 2 ^ 2 by norm_num, pow_right_comm, pow_add]
      ring
    _ ≤ Real.sqrt Q * Real.sqrt Q / 32 := by gcongr
    _ = _ := by rw [Real.mul_self_sqrt (by positivity)]

-- The core count is at most 33Q/32; each of the six one-prime extensions is at least
-- 15Q/16. If every pair missed a condition these estimates would contradict `missed`.
private lemma exists_pair (hw : 16 ≤ (Fintype.card F - 1).primeFactors.card)
    (hsize : 16 ^ (Fintype.card F - 1).primeFactors.card < Fintype.card F) :
    ∃ x : F, IsPrimitiveRoot x (Fintype.card F - 1) ∧
      IsPrimitiveRoot (x + x⁻¹) (Fintype.card F - 1) := by
  let T := (Fintype.card F - 1).primeFactors
  have hlarge : 6 ≤ (T.filter (fun p => 17 ≤ p)).card := by
    have hsmall : (T.filter (fun p => ¬17 ≤ p)).card ≤ 6 := by
      refine (card_le_card (t := (range 17).filter Nat.Prime) ?_).trans (by decide)
      intro p hp
      obtain ⟨hpT, hl⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hpT⟩
    have := card_filter_add_card_filter_not (s := T) (fun p => 17 ≤ p)
    change 16 ≤ T.card at hw
    omega
  obtain ⟨D, hD, hd⟩ := exists_subset_card_eq hlarge
  have hDT : D ⊆ T := hD.trans (filter_subset _ _)
  let S := T \ D
  have hc : T.card = S.card + 6 := by
    unfold S
    rw [card_sdiff_of_subset hDT, hd]
    change 16 ≤ T.card at hw
    omega
  have hN := (Nat.sub_pos_of_lt (Fintype.one_lt_card (α := F))).ne'
  obtain ⟨ρ, hρ⟩ := MulChar.exists_mulChar_orderOf F dvd_rfl (Complex.isPrimitiveRoot_exp _ hN)
  let η : ℕ → MulChar F ℂ := fun p => ρ ^ ((Fintype.card F - 1) / p)
  have hT (p) (hp : p ∈ T) : p.Prime ∧ orderOf (η p) = p := by
    refine ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
    unfold η
    rw [← hρ]
    exact orderOf_pow_orderOf_div (hρ ▸ hN) (hρ ▸ Nat.dvd_of_mem_primeFactors hp)
  have hq : 2 ≤ Real.sqrt (Fintype.card F) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have hexp := Nat.pow_le_pow_right (by decide : 0 < 16) (show 1 ≤ T.card by omega)
    have h4 : 4 ≤ Fintype.card F := le_trans (by decide : 4 ≤ 16 ^ 1) (hexp.trans hsize.le)
    norm_num
    exact_mod_cast h4
  let A (U : Finset ℕ) := ∑ x : F, weight η U x * weight η T (x + x⁻¹)
  have hA (U) (hU : U ⊆ T) : |A U - (Fintype.card F : ℝ)| ≤
      2 ^ U.card * (2 ^ T.card * (2 * Real.sqrt (Fintype.card F))) :=
    count_bound hq η U T (fun p hp => hT p (hU hp)) hT
  have herr := error_bound hc hsize
  have hcore := (abs_le.mp ((hA S sdiff_subset).trans herr)).2
  have hlower : 6 * (15 / 16 * (Fintype.card F : ℝ)) ≤ ∑ p ∈ D, A (insert p S) := by
    calc
      _ = ∑ _p ∈ D, (15 / 16 * (Fintype.card F : ℝ)) := by
        rw [sum_const, hd, nsmul_eq_mul, Nat.cast_ofNat]
      _ ≤ _ := by
        refine sum_le_sum fun p hp => ?_
        have hn : p ∉ S := fun h => (mem_sdiff.mp h).2 hp
        have ha := (abs_le.mp (hA (insert p S) (insert_subset (hDT hp) sdiff_subset))).1
        rw [card_insert_of_notMem hn, pow_succ] at ha
        linarith only [ha, herr]
  by_contra hn
  have hupper : ∑ p ∈ D, A (insert p S) ≤ 85 / 16 * A S := by
    unfold A
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_mul, ← mul_assoc]
    by_cases hy : weight η T (x + x⁻¹) = 0
    · simp [hy]
    have hx : weight η T x = 0 := by
      by_contra hx
      exact hn ⟨x, primitive ρ hx, primitive ρ hy⟩
    exact mul_le_mul_of_nonneg_right (missed η T D hd (fun _ hp => (mem_filter.mp (hD hp)).2) x hx)
      (weight_nonneg _ _ _)
  have hpos : (0 : ℝ) < Fintype.card F := by positivity
  linarith only [hlower, hupper, hcore, hpos]

end PrimitiveSum

/-- **Fields without primitive element sums have few prime factors.** Let $q$ and $n$ be natural
numbers with $\gcd(q, n) = 1$. If it is not the case that every finite field $L$ with $q^n$
elements contains an element $\alpha$ such that both $\alpha$ and $\alpha + \alpha^{-1}$ generate
the multiplicative group $L^\times$, then $q^n - 1$ has at most $15$ distinct prime factors.

The hypothesis $\gcd(q, n) = 1$ is added: the source derives the bound from the Liao–Li–Pu
criterion, which assumes it.

Source: Gustav Kjærbye Bagger, *Hybrid Bounds for Prime Divisors*, INTEGERS 26 (2026),
Article A95, Corollary 2 (`integers-2026-A95-cor-2`). -/
public theorem card_primeFactors_le_fifteen_of_not_mem_primitiveSum {q n : ℕ}
    (hcop : q.Coprime n)
    (h : ¬ ∀ (L : Type) [Field L] [Fintype L], Fintype.card L = q ^ n →
      ∃ α : L, IsPrimitiveRoot α (Fintype.card L - 1) ∧
        IsPrimitiveRoot (α + α⁻¹) (Fintype.card L - 1)) :
    (q ^ n - 1).primeFactors.card ≤ 15 := by
  by_contra! hw
  -- Coprimality gives n = 1 when q = 0, and excludes n = 0 once q > 1.
  have hq : 1 < q := by
    by_contra! hsmall
    interval_cases q
    · simp at hcop
      subst n
      simp at hw
    · simp at hw
  have hn : n ≠ 0 := by
    intro he
    rw [he, Nat.coprime_zero_right] at hcop
    omega
  have hsize := one_lt_pow₀ hq hn
  apply h
  intro L _ _ hL
  apply PrimitiveSum.exists_pair
  · rwa [hL]
  -- With no primes in the exponent, the hybrid bound is the ordinary primorial bound.
  obtain ⟨k, hk, -, hb⟩ := hybrid_bound_prime_divisors 0 id id (by simp)
    (Set.injOn_id _) (by simp) hsize
  have hk' : k 0 = (q ^ n - 1).primeFactors.card := by simpa using hk
  have hb' : 1 + ∏ i ∈ range (q ^ n - 1).primeFactors.card, Nat.nth Nat.Prime i ≤ q ^ n := by
    simpa [hk'] using hb 0 le_rfl
  rw [hL]
  have hprod := mt (lt_sixteen_iff_prod_first_primes_lt (w := (q ^ n - 1).primeFactors.card)
    (by omega)).mpr (by omega)
  rw [Nat.add_comm] at hb'
  exact lt_of_le_of_lt (le_of_not_gt hprod) (Nat.lt_of_succ_le hb')

end MetaMathlibExt
