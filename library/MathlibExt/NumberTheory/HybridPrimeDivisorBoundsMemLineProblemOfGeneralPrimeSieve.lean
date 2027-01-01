/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import MathlibExt.NumberTheory.Cyclotomic.CommonPrimeDivisorEvalPow
public import MathlibExt.NumberTheory.Cyclotomic.ComposedFactorization
public import MathlibExt.NumberTheory.Cyclotomic.PrimeDivisorCongruence
public import MathlibExt.NumberTheory.Cyclotomic.PrimePowerDivisibility
public import MathlibExt.NumberTheory.Cyclotomic.TwoPowRamifiedBound
public import MathlibExt.NumberTheory.HybridPrimeDivisorBoundsHybridBoundPrimeDivisors
public import MathlibExt.NumberTheory.HybridPrimeDivisorBoundsPrimeHybridBound
public import MathlibExt.NumberTheory.HybridPrimeDivisorBoundsLtSixteenIffProdFirstPrimesLt
public import MathlibExt.NumberTheory.HybridPrimeDivisorBoundsRamifiedBoundPrimeDivisors
import MathlibExt.NumberTheory.FiniteFieldLine.PrimeSieve

/-!
# The general prime sieve for the line problem

`MetaMathlibExt.mem_lineProblem_of_general_prime_sieve` finds a generator of the multiplicative
group of a finite field `L` on the line `a ↦ a γ₂ + γ₁` over a subfield `K` with `q` elements.

When the line meets zero, `L = K` and `MetaMathlibExt.mem_lineProblem_of_prime_sieve` applies.
Otherwise the line avoids zero; write `ω` for the number of distinct prime factors of `q^n - 1` and
split them into a sieving set `S`, a set `T` and the remaining core primes. A character sieve over
the core primes then counts the points of the line that are not `p`-th powers for any core prime
`p`: up to an error of
`μ (2^(ω - s - r) - 1) (n - 1) √q` there are `μ q` of them. Among these, a prime of `S` is a
power residue at about a `1/ρ` share, with an error of `(1 - 1/ρ) μ 2^(ω - s - r) (n - 1) √q`,
while a prime `l` of `T` is a power residue at no more than `q / l + (1 - 1/l) (n - 1) √q` points
of the whole line. If no point of the line generated `L^×`, each point counted by the core sieve
would be a power residue for some prime of `S ∪ T`, and adding these bounds contradicts the
threshold. The character sums along the line are bounded by
`MetaMathlibExt.FiniteFieldLine.line_bound`.

## Main results

* `MetaMathlibExt.mem_lineProblem_of_general_prime_sieve`: the general prime sieve for the line
  problem.

## References

* Gustav Kjærbye Bagger, *Hybrid Bounds for Prime Divisors*, INTEGERS 26 (2026), Article A95,
  Proposition 7 (`integers-2026-A95-prop-7`), quoting Bailey, Cohen, Sutherland and Trudgian,
  Lemma 1.
-/

namespace MetaMathlibExt

section Sieve

open Finset

variable {I L : Type} [Field L]

-- A power of a character of prime order `p` with exponent in `[1, p)` survives powers coprime
-- to `p`.
private lemma pow_pow_ne_one {η : MulChar L ℂ} {p m j : ℕ} (hη : orderOf η = p)
    (hc : p.Coprime m) (hj : j ∈ range (p - 1)) : (η ^ (j + 1)) ^ m ≠ 1 := by
  intro h
  rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hη] at h
  have h₁ := Nat.le_of_dvd (Nat.succ_pos j) (hc.dvd_of_dvd_mul_right h)
  have h₂ := mem_range.mp hj
  omega

-- Orthogonality for a test character `η` of prime order `p`.
open Classical in
private lemma mul_sum_filter_eq {p : ℕ} (hp : p.Prime) {η : MulChar L ℂ} (hη : orderOf η = p)
    (v : I → L) (hv : ∀ a, v a ≠ 0) (A : Finset I) (χ : MulChar L ℂ) :
    (p : ℂ) * ∑ a ∈ A with η (v a) = 1, χ (v a) =
      ∑ a ∈ A, χ (v a) + ∑ j ∈ range (p - 1), ∑ a ∈ A, (χ * η ^ (j + 1)) (v a) := by
  rw [sum_filter, mul_sum, sum_comm (s := range (p - 1)), ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have hz : η (v a) ^ p = 1 := by
    rw [← MulChar.pow_apply' η hp.ne_zero, ← hη, pow_orderOf_eq_one,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr (hv a))]
  have hs : ∑ j ∈ range (p - 1), η (v a) ^ (j + 1) + 1 =
      if η (v a) = 1 then (p : ℂ) else 0 := by
    have h := sum_range_succ' (fun j => η (v a) ^ j) (p - 1)
    rw [Nat.sub_add_cancel hp.one_le, pow_zero] at h
    rw [← h]
    split_ifs with h₁
    · simp [h₁]
    · rw [geom_sum_eq h₁, hz, sub_self, zero_div]
  simp only [MulChar.mul_apply, MulChar.pow_apply' _ (Nat.succ_ne_zero _), ← mul_sum]
  rw [show χ (v a) + χ (v a) * ∑ j ∈ range (p - 1), η (v a) ^ (j + 1) =
    χ (v a) * (∑ j ∈ range (p - 1), η (v a) ^ (j + 1) + 1) by ring, hs]
  split_ifs <;> ring

-- The character sieve over a set `U` of core primes: the principal character has error
-- `μ_U (2^|U| - 1) E`, the others `μ_U 2^|U| E`.
open Classical in
private lemma core_estimate [Fintype I] (v : I → L) (hv : ∀ a, v a ≠ 0) {E : ℝ}
    (hb : ∀ χ : MulChar L ℂ, χ ≠ 1 → ‖∑ a, χ (v a)‖ ≤ E)
    (η : ℕ → MulChar L ℂ) (U : Finset ℕ) (hu : ∀ p ∈ U, p.Prime ∧ orderOf (η p) = p)
    (χ : MulChar L ℂ) (hχ : χ = 1 ∨ χ ^ (∏ p ∈ U, p) ≠ 1) :
    ‖∑ a ∈ univ.filter (fun a => ∀ p ∈ U, η p (v a) ≠ 1), χ (v a) -
        (((if χ = 1 then (Fintype.card I : ℝ) * ∏ p ∈ U, (1 - (p : ℝ)⁻¹) else 0 : ℝ)) : ℂ)‖ ≤
      (∏ p ∈ U, (1 - (p : ℝ)⁻¹)) * (2 ^ U.card - if χ = 1 then 1 else 0) * E := by
  induction U using Finset.induction_on generalizing χ with
  | empty =>
    by_cases h : χ = 1
    · subst h
      simp [MulChar.one_apply (isUnit_iff_ne_zero.mpr (hv _))]
    · simpa [h] using hb χ h
  | @insert p U hp ih =>
    obtain ⟨hpp, ho⟩ := hu p (mem_insert_self p U)
    have hu' : ∀ l ∈ U, l.Prime ∧ orderOf (η l) = l := fun l hl => hu l (mem_insert_of_mem hl)
    have hc : p.Coprime (∏ l ∈ U, l) := Nat.coprime_prod_right_iff.mpr fun l hl =>
      (Nat.coprime_primes hpp (hu' l hl).1).mpr (ne_of_mem_of_not_mem hl hp).symm
    rw [prod_insert hp] at hχ
    have htw (j : ℕ) (hj : j ∈ range (p - 1)) : (χ * η p ^ (j + 1)) ^ (∏ l ∈ U, l) ≠ 1 := by
      rcases hχ with rfl | hχ
      · rw [one_mul]
        exact pow_pow_ne_one ho hc hj
      · intro he
        apply hχ
        have hηp : η p ^ p = 1 := by
          have h₁ := pow_orderOf_eq_one (η p)
          rwa [ho] at h₁
        calc χ ^ (p * ∏ l ∈ U, l) = (χ * η p ^ (j + 1)) ^ (p * ∏ l ∈ U, l) := by
              rw [mul_pow, ← pow_mul, show (j + 1) * (p * ∏ l ∈ U, l) =
                p * ((j + 1) * ∏ l ∈ U, l) by ring, pow_mul (η p) p, hηp, one_pow, mul_one]
          _ = 1 := by rw [mul_comm p, pow_mul, he, one_pow]
    have hχU : χ = 1 ∨ χ ^ (∏ l ∈ U, l) ≠ 1 := hχ.imp_right fun hn he =>
      hn (by rw [mul_comm, pow_mul, he, one_pow])
    set A := univ.filter (fun a => ∀ l ∈ U, η l (v a) ≠ 1) with hA
    set d : ℝ := ∏ l ∈ U, (1 - (l : ℝ)⁻¹) with hd
    have hfilt : univ.filter (fun a => ∀ l ∈ insert p U, η l (v a) ≠ 1) =
        A.filter (fun a => ¬ η p (v a) = 1) := by
      ext a
      simp [hA, and_comm]
    set X := ∑ a ∈ A, χ (v a)
    set Z := ∑ j ∈ range (p - 1), ∑ a ∈ A, (χ * η p ^ (j + 1)) (v a)
    have hid := mul_sum_filter_eq hpp ho v hv A χ
    have hsplit := sum_filter_add_sum_filter_not A (fun a => η p (v a) = 1) (fun a => χ (v a))
    have hX := ih hu' χ hχU
    have hZ : ‖Z‖ ≤ (p - 1) * (d * 2 ^ U.card * E) := by
      have h := norm_sum_le_of_le (range (p - 1)) (f := fun j => ∑ a ∈ A, (χ * η p ^ (j + 1)) (v a))
        (n := fun _ => d * 2 ^ U.card * E) (fun j hj => by
          have hne : χ * η p ^ (j + 1) ≠ 1 := fun h1 => htw j hj (by rw [h1, one_pow])
          simpa [hne] using ih hu' (χ * η p ^ (j + 1)) (Or.inr (htw j hj)))
      rwa [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub hpp.one_le, Nat.cast_one] at h
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
    have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
    have hl : 0 ≤ 1 - (p : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hpr)
    set c : ℝ := if χ = 1 then 1 else 0 with hcdef
    set m : ℝ := if χ = 1 then (Fintype.card I : ℝ) * d else 0 with hmdef
    have hm : (if χ = 1 then (Fintype.card I : ℝ) * ∏ l ∈ insert p U, (1 - (l : ℝ)⁻¹) else 0) =
        (1 - (p : ℝ)⁻¹) * m := by
      rw [prod_insert hp, ← hd, hmdef]
      split_ifs <;> ring
    rw [hfilt, hm, eq_sub_of_add_eq' hsplit, prod_insert hp, card_insert_of_notMem hp, pow_succ]
    have hkey : X - ∑ a ∈ A with η p (v a) = 1, χ (v a) - (((1 - (p : ℝ)⁻¹) * m : ℝ) : ℂ) =
        ((1 - (p : ℝ)⁻¹ : ℝ) : ℂ) * (X - (m : ℂ)) - (p : ℂ)⁻¹ * Z := by
      have hY : ∑ a ∈ A with η p (v a) = 1, χ (v a) = (p : ℂ)⁻¹ * (X + Z) := by
        rw [← hid, ← mul_assoc, inv_mul_cancel₀ hp0, one_mul]
      rw [hY]
      push_cast
      field_simp
      ring
    rw [hkey]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl, norm_inv,
      Complex.norm_natCast]
    have hpinv : (p : ℝ)⁻¹ * ((p - 1) * (d * 2 ^ U.card * E)) =
        (1 - (p : ℝ)⁻¹) * (d * 2 ^ U.card * E) := by
      field_simp
    calc (1 - (p : ℝ)⁻¹) * ‖X - (m : ℂ)‖ + (p : ℝ)⁻¹ * ‖Z‖
        ≤ (1 - (p : ℝ)⁻¹) * (d * (2 ^ U.card - c) * E) +
            (p : ℝ)⁻¹ * ((p - 1) * (d * 2 ^ U.card * E)) :=
          add_le_add (mul_le_mul_of_nonneg_left hX hl)
            (mul_le_mul_of_nonneg_left hZ (inv_nonneg.mpr (by positivity)))
      _ = (1 - (p : ℝ)⁻¹) * d * (2 ^ U.card * 2 - c) * E := by
          rw [hpinv]
          ring

-- Turn a twisted orthogonality relation into an upper bound for a count.
private lemma le_of_mul_eq {p : ℕ} (hp : 0 < p) {c B D : ℝ} {Z : ℂ}
    (h : (p : ℂ) * (c : ℂ) = (B : ℂ) + Z) (hZ : ‖Z‖ ≤ (p - 1) * D) :
    c ≤ B / p + (1 - (p : ℝ)⁻¹) * D := by
  have hZr : Z = (((p : ℝ) * c - B : ℝ) : ℂ) := by
    push_cast
    linear_combination -h
  rw [hZr, Complex.norm_real, Real.norm_eq_abs] at hZ
  have h₁ := (le_abs_self _).trans hZ
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h₂ : c = ((p : ℝ) * c) / p := by field_simp
  rw [h₂, div_le_iff₀ hp']
  have h₃ : (B / p + (1 - (p : ℝ)⁻¹) * D) * p = B + (p - 1) * D := by
    field_simp
  rw [h₃]
  linarith

-- The general prime sieve for a family of nonzero elements whose nonprincipal character sums are
-- bounded by `E`.
open Classical in
private lemma exists_primitive_of_sieve [Fintype I] [Fintype L] (v : I → L) (hv : ∀ a, v a ≠ 0)
    {E : ℝ} (hb : ∀ χ : MulChar L ℂ, χ ≠ 1 → ‖∑ a, χ (v a)‖ ≤ E) (S T : Finset ℕ)
    (hS : S ⊆ (Fintype.card L - 1).primeFactors) (hT : T ⊆ (Fintype.card L - 1).primeFactors)
    (hST : Disjoint S T) {δ ε μ : ℝ}
    (hδ : 1 - ∑ p ∈ S, (1 : ℝ) / p = δ) (hε : ∑ l ∈ T, (1 : ℝ) / l = ε)
    (hμ : ∏ p ∈ (Fintype.card L - 1).primeFactors \ (S ∪ T), (1 - (p : ℝ)⁻¹) = μ)
    (hδε : ε < δ * μ)
    (h : E * (2 ^ ((Fintype.card L - 1).primeFactors \ (S ∪ T)).card * μ *
          ((S.card : ℝ) - 1 + 2 * δ) - δ * μ + T.card - ε) <
      Fintype.card I * (δ * μ - ε)) :
    ∃ a, IsPrimitiveRoot (v a) (Fintype.card L - 1) := by
  set N := Fintype.card L - 1 with hNdef
  have hN : 0 < N := Nat.sub_pos_of_lt Fintype.one_lt_card
  obtain ⟨ρ, hρ⟩ := MulChar.exists_mulChar_orderOf L (dvd_refl N)
    (Complex.isPrimitiveRoot_exp N hN.ne')
  let η (p : ℕ) := ρ ^ (N / p)
  have ho (p : ℕ) (hp : p ∈ N.primeFactors) : p.Prime ∧ orderOf (η p) = p := by
    obtain ⟨hpp, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
    have hd := Nat.div_pos (Nat.le_of_dvd hN hdiv) hpp.pos
    refine ⟨hpp, ?_⟩
    unfold η
    rw [orderOf_pow_of_dvd hd.ne' (by rw [hρ]; exact Nat.div_dvd_of_dvd hdiv), hρ,
      Nat.div_div_self hdiv hN.ne']
  set U := N.primeFactors \ (S ∪ T) with hU
  have hu : ∀ p ∈ U, p.Prime ∧ orderOf (η p) = p := fun p hp => ho p (mem_sdiff.mp hp).1
  set A := univ.filter (fun a => ∀ p ∈ U, η p (v a) ≠ 1) with hA
  set W : ℝ := 2 ^ U.card with hW
  set Q : ℝ := (Fintype.card I : ℝ) with hQ
  have hμpos : 0 < μ := by
    rw [← hμ]
    refine prod_pos fun p hp => ?_
    have ht : (1 : ℝ) < p := by exact_mod_cast (hu p hp).1.one_lt
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ ht)
  have hεnn : 0 ≤ ε := hε ▸ sum_nonneg fun l _ => by positivity
  have hδpos : 0 < δ := by
    by_contra hle
    push Not at hle
    nlinarith
  have hone (B : Finset I) : ∑ a ∈ B, (1 : MulChar L ℂ) (v a) = ((B.card : ℝ) : ℂ) := by
    simp [MulChar.one_apply (isUnit_iff_ne_zero.mpr (hv _))]
  have hcop (p : ℕ) (hp : p ∈ S ∪ T) : p.Coprime (∏ l ∈ U, l) := by
    have hpp := (ho p ((union_subset hS hT) hp)).1
    exact Nat.coprime_prod_right_iff.mpr fun l hl =>
      (Nat.coprime_primes hpp (hu l hl).1).mpr fun he => (mem_sdiff.mp hl).2 (he ▸ hp)
  -- the core count
  have hX : Q * μ - μ * (W - 1) * E ≤ A.card := by
    have h₁ := core_estimate v hv hb η U hu 1 (Or.inl rfl)
    rw [hone, ite_eq_left rfl, ite_eq_left rfl, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, hμ] at h₁
    have h₂ := neg_abs_le ((A.card : ℝ) - Fintype.card I * μ)
    rw [← hA] at h₁
    linarith
  -- the primes of `S`
  have hbadS (p : ℕ) (hp : p ∈ S) :
      ((A.filter fun a => η p (v a) = 1).card : ℝ) ≤
        A.card / p + (1 - (p : ℝ)⁻¹) * (μ * W * E) := by
    obtain ⟨hpp, hpo⟩ := ho p (hS hp)
    refine le_of_mul_eq hpp.pos (Z := ∑ j ∈ range (p - 1), ∑ a ∈ A, (1 * η p ^ (j + 1)) (v a))
      ?_ ?_
    · simpa only [hone] using mul_sum_filter_eq hpp hpo v hv A 1
    · have h₁ := norm_sum_le_of_le (range (p - 1))
        (f := fun j => ∑ a ∈ A, (1 * η p ^ (j + 1)) (v a)) (n := fun _ => μ * W * E)
        (fun j hj => by
          have hne := pow_pow_ne_one hpo (hcop p (mem_union_left _ hp)) hj
          have hne' : 1 * η p ^ (j + 1) ≠ 1 := by
            rw [one_mul]
            exact fun h1 => hne (by rw [h1, one_pow])
          have h₂ := core_estimate v hv hb η U hu (1 * η p ^ (j + 1))
            (Or.inr (by rwa [one_mul]))
          rw [ite_eq_right hne', ite_eq_right hne', Complex.ofReal_zero, sub_zero, sub_zero,
            hμ] at h₂
          exact h₂)
      rwa [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub hpp.one_le, Nat.cast_one] at h₁
  -- the primes of `T`
  have hbadT (l : ℕ) (hl : l ∈ T) :
      ((A.filter fun a => η l (v a) = 1).card : ℝ) ≤ Q / l + (1 - (l : ℝ)⁻¹) * E := by
    obtain ⟨hlp, hlo⟩ := ho l (hT hl)
    have hsub : A.filter (fun a => η l (v a) = 1) ⊆ univ.filter (fun a => η l (v a) = 1) :=
      filter_subset_filter _ (subset_univ _)
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    refine le_of_mul_eq hlp.pos
      (Z := ∑ j ∈ range (l - 1), ∑ a ∈ (univ : Finset I), (1 * η l ^ (j + 1)) (v a)) ?_ ?_
    · simpa only [hone, card_univ] using mul_sum_filter_eq hlp hlo v hv univ 1
    · have h₁ := norm_sum_le_of_le (range (l - 1))
        (f := fun j => ∑ a ∈ (univ : Finset I), (1 * η l ^ (j + 1)) (v a)) (n := fun _ => E)
        (fun j hj => by
          have hne := pow_pow_ne_one hlo (Nat.coprime_one_right l) hj
          rw [pow_one] at hne
          exact hb _ (by rwa [one_mul]))
      rwa [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub hlp.one_le, Nat.cast_one] at h₁
  -- every point of the core set fails a test in `S ∪ T`
  by_contra hnone
  have hcover : A ⊆ (S ∪ T).biUnion fun p => A.filter fun a => η p (v a) = 1 := by
    intro a ha
    rw [mem_biUnion]
    by_contra! hpass
    apply hnone
    refine ⟨a, IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_of_pow_and_pow_div_prime
      (FiniteField.pow_card_sub_one_eq_one _ (hv a)) ?_)⟩
    intro p hp hdiv he
    have hm : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdiv, hN.ne'⟩
    have htest : η p (v a) ≠ 1 := by
      by_cases hps : p ∈ S ∪ T
      · exact fun h1 => hpass p hps (mem_filter.mpr ⟨ha, h1⟩)
      · exact (mem_filter.mp ha).2 p (mem_sdiff.mpr ⟨hm, hps⟩)
    apply htest
    unfold η
    rw [MulChar.pow_apply' _ (Nat.div_pos (Nat.le_of_dvd hN hdiv) hp.pos).ne',
      ← map_pow, he, map_one]
  have hcount : (A.card : ℝ) ≤ ∑ p ∈ S, ((A.filter fun a => η p (v a) = 1).card : ℝ) +
      ∑ l ∈ T, ((A.filter fun a => η l (v a) = 1).card : ℝ) := by
    rw [← sum_union hST]
    exact_mod_cast (card_le_card hcover).trans card_biUnion_le
  have hsumS : ∑ p ∈ S, ((A.card : ℝ) / p + (1 - (p : ℝ)⁻¹) * (μ * W * E)) =
      A.card * (1 - δ) + (S.card - (1 - δ)) * (μ * W * E) := by
    have hc : (S.card : ℝ) = ∑ p ∈ S, (1 : ℝ) := by simp
    rw [← hδ, sub_sub_cancel, hc, mul_sum, ← sum_sub_distrib, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by ring
  have hsumT : ∑ l ∈ T, (Q / l + (1 - (l : ℝ)⁻¹) * E) = Q * ε + (T.card - ε) * E := by
    have hc : (T.card : ℝ) = ∑ l ∈ T, (1 : ℝ) := by simp
    rw [← hε, hc, mul_sum, ← sum_sub_distrib, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => by ring
  have hle := hcount.trans (add_le_add ((sum_le_sum hbadS).trans_eq hsumS)
    ((sum_le_sum hbadT).trans_eq hsumT))
  have hδX := mul_le_mul_of_nonneg_left hX hδpos.le
  linarith

end Sieve

-- From the squared threshold to the linear one.
private lemma mul_lt_of_sq_lt {Q x M Δ : ℝ} (hQ : 0 < Q) (hΔ : 0 < Δ)
    (h : x ^ 2 * (M / Δ) ^ 2 < Q) : x * Real.sqrt Q * M < Q * Δ := by
  have h₁ : x * (M / Δ) < Real.sqrt Q := Real.lt_sqrt_of_sq_lt (by rwa [mul_pow])
  have hs : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have h₂ : x * M < Real.sqrt Q * Δ := by
    have h₃ := mul_lt_mul_of_pos_right h₁ hΔ
    rwa [mul_assoc, div_mul_cancel₀ _ hΔ.ne'] at h₃
  calc x * Real.sqrt Q * M = Real.sqrt Q * (x * M) := by ring
    _ < Real.sqrt Q * (Real.sqrt Q * Δ) := mul_lt_mul_of_pos_left h₂ hs
    _ = Q * Δ := by rw [← mul_assoc, Real.mul_self_sqrt hQ.le]

/-- **General prime sieve for the line problem.** Let $q$ and $n$ be natural numbers, let $\omega$
be the number of distinct prime factors of $q^n - 1$, and let $S$ and $T$ be disjoint sets of prime
factors of $q^n - 1$, with $s = |S|$ and $r = |T|$. Let $k$ be the product of the prime factors of
$q^n - 1$ that lie in neither $S$ nor $T$, and put $\delta = 1 - \sum_{\rho \in S} 1/\rho$,
$\varepsilon = \sum_{l \in T} 1/l$ and $\mu = \varphi(k)/k$, where $\varphi$ is Euler's totient
function. Suppose that $\delta\mu > \varepsilon$ and
$$
q > (n - 1)^2 \left(\frac{2^{\omega - s - r} \mu (s - 1 + 2\delta) - \delta\mu + r -
\varepsilon}{\delta\mu - \varepsilon}\right)^2.
$$
Then for all finite fields $K$ and $L$ with $L$ an extension of $K$, $|K| = q$ and $[L : K] = n$,
and all nonzero $\gamma_1, \gamma_2 \in L$ with $K(\gamma_1/\gamma_2) = L$, there is $a \in K$
such that $a\gamma_2 + \gamma_1$ generates the multiplicative group $L^\times$.

Source: Gustav Kjærbye Bagger, *Hybrid Bounds for Prime Divisors*, INTEGERS 26 (2026),
Article A95, Proposition 7 (`integers-2026-A95-prop-7`), quoting Bailey, Cohen, Sutherland and
Trudgian, Lemma 1. -/
public theorem mem_lineProblem_of_general_prime_sieve {q n : ℕ}
    (S T : Finset ℕ) (hS : S ⊆ (q ^ n - 1).primeFactors) (hT : T ⊆ (q ^ n - 1).primeFactors)
    (hST : Disjoint S T)
    (hδε : ∑ l ∈ T, (1 : ℚ) / l < (1 - ∑ ρ ∈ S, (1 : ℚ) / ρ) *
      (((∏ ρ ∈ (q ^ n - 1).primeFactors \ (S ∪ T), ρ).totient : ℚ) /
        (∏ ρ ∈ (q ^ n - 1).primeFactors \ (S ∪ T), ρ : ℕ)))
    (hbound : ((n : ℚ) - 1) ^ 2 *
        ((2 ^ ((q ^ n - 1).primeFactors.card - S.card - T.card) *
              (((∏ ρ ∈ (q ^ n - 1).primeFactors \ (S ∪ T), ρ).totient : ℚ) /
                (∏ ρ ∈ (q ^ n - 1).primeFactors \ (S ∪ T), ρ : ℕ)) *
              ((S.card : ℚ) - 1 + 2 * (1 - ∑ ρ ∈ S, (1 : ℚ) / ρ)) -
            (1 - ∑ ρ ∈ S, (1 : ℚ) / ρ) *
              (((∏ ρ ∈ (q ^ n - 1).primeFactors \ (S ∪ T), ρ).totient : ℚ) /
                (∏ ρ ∈ (q ^ n - 1).primeFactors \ (S ∪ T), ρ : ℕ)) +
            T.card - ∑ l ∈ T, (1 : ℚ) / l) /
          ((1 - ∑ ρ ∈ S, (1 : ℚ) / ρ) *
              (((∏ ρ ∈ (q ^ n - 1).primeFactors \ (S ∪ T), ρ).totient : ℚ) /
                (∏ ρ ∈ (q ^ n - 1).primeFactors \ (S ∪ T), ρ : ℕ)) -
            ∑ l ∈ T, (1 : ℚ) / l)) ^ 2 < q)
    (K L : Type) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    (hK : Fintype.card K = q) (hL : Module.finrank K L = n) (γ₁ γ₂ : L) (h₁ : γ₁ ≠ 0)
    (h₂ : γ₂ ≠ 0) (hgen : IntermediateField.adjoin K {γ₁ / γ₂} = ⊤) :
    ∃ a : K, IsPrimitiveRoot (algebraMap K L a * γ₂ + γ₁) (Fintype.card L - 1) := by
  subst hK hL
  by_cases hz : ∃ a : K, algebraMap K L a * γ₂ + γ₁ = 0
  · -- the line meets zero, so `γ₁ / γ₂ ∈ K` and `L = K`
    obtain ⟨a, ha⟩ := hz
    have hmem : γ₁ / γ₂ ∈ (⊥ : IntermediateField K L) := by
      rw [IntermediateField.mem_bot]
      refine ⟨-a, ?_⟩
      rw [map_neg, eq_div_iff h₂]
      linear_combination -ha
    have hn : Module.finrank K L = 1 := by
      have he := (IntermediateField.finrank_adjoin_simple_eq_one_iff (F := K)
        (α := γ₁ / γ₂)).mpr hmem
      rwa [hgen, IntermediateField.finrank_top'] at he
    refine mem_lineProblem_of_prime_sieve ∅ (Finset.empty_subset _) (by simp) ?_ K L rfl rfl
      γ₁ γ₂ h₁ h₂ hgen
    rw [hn]
    simpa using (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℚ) < Fintype.card K)
  push Not at hz
  have hcard : Fintype.card L = Fintype.card K ^ Module.finrank K L :=
    Module.card_eq_pow_finrank
  have hU : ∀ p ∈ (Fintype.card K ^ Module.finrank K L - 1).primeFactors \ (S ∪ T), p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
  have hk0 : (∏ ρ ∈ (Fintype.card K ^ Module.finrank K L - 1).primeFactors \ (S ∪ T), ρ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hU p hp).ne_zero
  have hcardU : ((Fintype.card K ^ Module.finrank K L - 1).primeFactors \ (S ∪ T)).card =
      (Fintype.card K ^ Module.finrank K L - 1).primeFactors.card - S.card - T.card := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hS hT),
      Finset.card_union_of_disjoint hST, Nat.sub_sub]
  generalize hδq : (1 - ∑ ρ ∈ S, (1 : ℚ) / ρ) = δ at hδε hbound
  generalize hεq : ∑ l ∈ T, (1 : ℚ) / l = ε at hδε hbound
  generalize hμq : (((∏ ρ ∈ (Fintype.card K ^ Module.finrank K L - 1).primeFactors \ (S ∪ T),
    ρ).totient : ℚ) / (∏ ρ ∈ (Fintype.card K ^ Module.finrank K L - 1).primeFactors \ (S ∪ T),
      ρ : ℕ)) = μ at hδε hbound
  have hμ : ∏ p ∈ (Fintype.card L - 1).primeFactors \ (S ∪ T), (1 - (p : ℝ)⁻¹) = (μ : ℝ) := by
    have htot := Nat.totient_eq_mul_prod_factors
      (∏ ρ ∈ (Fintype.card K ^ Module.finrank K L - 1).primeFactors \ (S ∪ T), ρ)
    rw [Nat.primeFactors_prod hU] at htot
    rw [hcard, ← hμq, htot, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hk0)]
    push_cast
    rfl
  have hΔ : (0 : ℝ) < δ * μ - ε := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hδε
    push_cast at h
    linarith
  have hQ : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hb := (Rat.cast_lt (K := ℝ)).mpr hbound
  push_cast at hb
  have hth := mul_lt_of_sq_lt hQ hΔ hb
  refine exists_primitive_of_sieve (fun a : K => algebraMap K L a * γ₂ + γ₁) hz
    (FiniteFieldLine.line_bound h₂ hgen) S T (by rwa [hcard]) (by rwa [hcard]) hST
    (δ := δ) (ε := ε) (μ := μ) (by rw [← hδq]; push_cast; rfl) (by rw [← hεq]; push_cast; rfl)
    hμ (by exact_mod_cast hδε) ?_
  rw [hcard, hcardU]
  exact hth

end MetaMathlibExt
