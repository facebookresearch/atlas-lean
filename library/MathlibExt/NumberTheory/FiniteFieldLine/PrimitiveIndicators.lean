/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib

/-!
# Prime tests along an indexed family of nonzero elements

Fourier estimates on the whole family give estimates after imposing the tests in the
complement of the sieving set. The remaining tests are imposed by a union bound.
-/

open Finset

namespace MetaMathlibExt.FiniteFieldLine

variable {I L : Type} [Fintype I] [Field L]

open Classical in
private noncomputable def keep (v : I → L) (η : ℕ → MulChar L ℂ) (U : Finset ℕ) : Finset I :=
  univ.filter fun a => ∀ p ∈ U, η p (v a) ≠ 1

private noncomputable def density (U : Finset ℕ) : ℝ := ∏ p ∈ U, (1 - 1 / (p : ℝ))

open Classical in
omit [Fintype I] in
private lemma single_test {p : ℕ} (hp : p.Prime) {η : MulChar L ℂ} (hη : orderOf η = p)
    (v : I → L) (hv : ∀ a, v a ≠ 0) (A : Finset I) (χ : MulChar L ℂ) :
    (∑ a ∈ A with η (v a) = 1, χ (v a)) = (∑ a ∈ A, χ (v a)) / p +
      (∑ i ∈ range (p - 1), ∑ a ∈ A, (χ * η ^ (i + 1)) (v a)) / p := by
  have hpn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [sum_filter, sum_comm (s := range (p - 1)), sum_div, sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  let z := η (v a)
  have hz : z ^ p = 1 := by
    rw [show z = η (v a) from rfl, ← MulChar.pow_apply' η hp.ne_zero,
      ← hη, pow_orderOf_eq_one, MulChar.one_apply (isUnit_iff_ne_zero.mpr (hv _))]
  have hs : ∑ i ∈ range p, z ^ i = if z = 1 then (p : ℂ) else 0 := by
    split_ifs with h
    · simp [h]
    · rw [geom_sum_eq h, hz, sub_self, zero_div]
  have hs' : (∑ i ∈ range (p - 1), z ^ (i + 1)) + 1 = if z = 1 then (p : ℂ) else 0 := by
    simpa only [Nat.sub_add_cancel hp.pos, pow_zero] using
      (sum_range_succ' (fun i => z ^ i) (p - 1)).symm.trans (by
        rw [Nat.sub_add_cancel hp.pos]; exact hs)
  simp only [MulChar.mul_apply, MulChar.pow_apply' _ (Nat.succ_ne_zero _), ← mul_sum]
  change (if z = 1 then χ (v a) else 0) = χ (v a) / p +
    χ (v a) * (∑ i ∈ range (p - 1), z ^ (i + 1)) / p
  rw [← add_div, ← mul_one_add, add_comm 1, hs']
  split <;> simp [hpn]

open Classical in
omit [Fintype I] in
private lemma test_error {p m : ℕ} (hp : p.Prime) (hc : p.Coprime m)
    {η : MulChar L ℂ} (hη : orderOf η = p) (v : I → L) (hv : ∀ a, v a ≠ 0)
    (A : Finset I) {D : ℝ} (hs : ∀ ξ : MulChar L ℂ, ξ ^ m ≠ 1 → ‖∑ a ∈ A, ξ (v a)‖ ≤ D)
    (χ : MulChar L ℂ) (hχ : χ = 1 ∨ χ ^ (p * m) ≠ 1) :
    ‖(∑ a ∈ A with η (v a) = 1, χ (v a)) - (∑ a ∈ A, χ (v a)) / p‖ ≤
      (1 - 1 / (p : ℝ)) * D := by
  have hn (i : ℕ) (hi : i ∈ range (p - 1)) : (χ * η ^ (i + 1)) ^ m ≠ 1 := by
    intro he
    rcases hχ with rfl | hχ
    · rw [one_mul, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hη] at he
      have hdiv := hc.dvd_of_dvd_mul_right he
      have hlt := mem_range.mp hi
      have := Nat.le_of_dvd (Nat.succ_pos i) hdiv
      omega
    · apply hχ
      have hpow := congrArg (· ^ p) he
      rw [← pow_mul, mul_comm m p, mul_pow, pow_mul (η ^ _), ← pow_mul η,
        mul_comm (i + 1) p, pow_mul η, ← hη, pow_orderOf_eq_one, one_pow, one_pow,
        mul_one, one_pow, hη] at hpow
      exact hpow
  rw [single_test hp hη v hv A χ, add_sub_cancel_left, norm_div, Complex.norm_natCast]
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  apply (div_le_iff₀ hpr).mpr
  have h := norm_sum_le_of_le (range (p - 1))
    (fun i hi => hs (χ * η ^ (i + 1)) (hn i hi))
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub hp.pos, Nat.cast_one] at h
  exact h.trans_eq (by field_simp)

open Classical in
private lemma core_bound (v : I → L) (hv : ∀ a, v a ≠ 0) {E : ℝ} (hE : 0 ≤ E)
    (hb : ∀ χ : MulChar L ℂ, χ ≠ 1 → ‖∑ a, χ (v a)‖ ≤ E)
    (η : ℕ → MulChar L ℂ) (U : Finset ℕ) (hu : ∀ p ∈ U, p.Prime ∧ orderOf (η p) = p)
    (χ : MulChar L ℂ) (hχ : χ = 1 ∨ χ ^ (∏ p ∈ U, p) ≠ 1) :
    ‖(∑ a ∈ keep v η U, χ (v a)) - (if χ = 1 then (Fintype.card I : ℂ) * density U else 0)‖ ≤
      density U * 2 ^ U.card * E := by
  induction U using Finset.induction_on generalizing χ with
  | empty =>
    by_cases he : χ = 1
    · subst χ
      simpa [keep, density, MulChar.one_apply (isUnit_iff_ne_zero.mpr (hv _))] using hE
    · simpa [keep, density, he] using hb χ he
  | @insert p U hp ih =>
    obtain ⟨hpp, ho⟩ := hu p (mem_insert_self p U)
    have hu' : ∀ l ∈ U, l.Prime ∧ orderOf (η l) = l :=
      fun l hl => hu l (mem_insert_of_mem hl)
    have hc : p.Coprime (∏ l ∈ U, l) := Nat.coprime_prod_right_iff.mpr fun l hl =>
      (Nat.coprime_primes hpp (hu' l hl).1).mpr (ne_of_mem_of_not_mem hl hp).symm
    rw [prod_insert hp] at hχ
    have he := test_error hpp hc ho v hv (keep v η U)
      (D := density U * 2 ^ U.card * E) (fun ξ hξ => by
        have hne : ξ ≠ 1 := by intro h; simp [h] at hξ
        simpa [hne] using ih hu' ξ (Or.inr hξ)) χ hχ
    have hprev := ih hu' χ (hχ.imp_right fun hn ht => hn (by rw [mul_comm, pow_mul, ht, one_pow]))
    let l : ℝ := 1 - 1 / (p : ℝ)
    have hpos : 0 ≤ l := sub_nonneg.mpr
      (div_le_self (by norm_num) (by exact_mod_cast hpp.one_le))
    have hk : keep v η (insert p U) = (keep v η U).filter (fun a => ¬η p (v a) = 1) := by
      ext a
      simp [keep, and_comm]
    have hf := sum_filter_add_sum_filter_not (keep v η U) (fun a => η p (v a) = 1)
      (fun a => χ (v a))
    have hd : density (insert p U) = l * density U := prod_insert hp
    have hm : (if χ = 1 then (Fintype.card I : ℂ) * density (insert p U) else 0) =
        (l : ℂ) * (if χ = 1 then (Fintype.card I : ℂ) * density U else 0) := by
      rw [hd, Complex.ofReal_mul]; split <;> ring
    rw [hk, hm, eq_sub_of_add_eq' hf, hd, card_insert_of_notMem hp, pow_succ]
    refine le_trans ?_ (show l * (density U * 2 ^ U.card * E) + l * (density U * 2 ^ U.card * E)
      ≤ l * density U * (2 ^ U.card * 2) * E from by apply le_of_eq; ring)
    have hl := mul_le_mul_of_nonneg_left hprev hpos
    conv_lhs at hl => rw [← abs_of_nonneg hpos, ← Real.norm_eq_abs, ← Complex.norm_real,
      ← norm_mul]
    refine le_trans ?_ (add_le_add hl he)
    refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
    congr 1
    simp only [l, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
    ring

variable [Fintype L]

/-- For a finite family `v` of nonzero elements of a finite field `L`, suppose all
nonprincipal character sums have norm at most `E ≥ 0`. Let `S` consist of primes dividing
`|L| - 1`, with `δ = 1 - ∑ p ∈ S, 1/p > 0`, and let `u` count the other prime divisors.
If `2^u ((|S| - 1)/δ + 2) E < |I|`, some `v a` generates the multiplicative group. -/
public theorem exists_primitive (v : I → L) (hv : ∀ a, v a ≠ 0) {E : ℝ} (hE : 0 ≤ E)
    (hb : ∀ χ : MulChar L ℂ, χ ≠ 1 → ‖∑ a, χ (v a)‖ ≤ E)
    (S : Finset ℕ) (hS : S ⊆ (Fintype.card L - 1).primeFactors)
    (hδ : 0 < 1 - ∑ p ∈ S, (1 : ℝ) / p)
    (h : 2 ^ ((Fintype.card L - 1).primeFactors.card - S.card) *
      (((S.card : ℝ) - 1) / (1 - ∑ p ∈ S, (1 : ℝ) / p) + 2) * E < Fintype.card I) :
    ∃ a, IsPrimitiveRoot (v a) (Fintype.card L - 1) := by
  classical
  let N := Fintype.card L - 1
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
  let U := N.primeFactors \ S
  let A := keep v η U
  let B := 2 ^ U.card * E
  let D := density U * B
  have hu : ∀ p ∈ U, p.Prime ∧ orderOf (η p) = p := fun p hp => ho p (mem_sdiff.mp hp).1
  have hd : 0 < density U := by
    apply prod_pos
    intro p hp
    have ht : (1 : ℝ) < p := by exact_mod_cast (hu p hp).1.one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith : (0 : ℝ) < p)).mpr ht)
  have hc (χ : MulChar L ℂ) (hχ : χ = 1 ∨ χ ^ (∏ p ∈ U, p) ≠ 1) :
      ‖(∑ a ∈ A, χ (v a)) - (if χ = 1 then (Fintype.card I : ℂ) * density U else 0)‖ ≤ D := by
    by_cases h : χ = 1 <;> simpa only [D, B, mul_assoc, h, ite_true, ite_false] using
      core_bound v hv hE hb η U hu χ hχ
  have one (T : Finset I) : (∑ a ∈ T, (1 : MulChar L ℂ) (v a)) = (T.card : ℂ) := by
    simp [MulChar.one_apply (isUnit_iff_ne_zero.mpr (hv _))]
  have hsize : (Fintype.card I : ℝ) * density U - D ≤ A.card := by
    have ht := hc 1 (Or.inl rfl)
    rw [one, ite_eq_left rfl, norm_sub_rev] at ht
    have he := (Complex.re_le_norm _).trans ht
    simp at he
    linarith
  let bad (p : ℕ) := {a ∈ A | η p (v a) = 1}
  have herr (p : ℕ) (hp : p ∈ S) :
      ((bad p).card : ℝ) ≤ (A.card : ℝ) / p + (1 - 1 / (p : ℝ)) * D := by
    obtain ⟨hpp, he⟩ := ho p (hS hp)
    have hcop : p.Coprime (∏ l ∈ U, l) := Nat.coprime_prod_right_iff.mpr fun l hl =>
      (Nat.coprime_primes hpp (hu l hl).1).mpr (ne_of_mem_of_not_mem hp (mem_sdiff.mp hl).2)
    have ht := test_error hpp hcop he v hv A (D := D) (fun ξ hξ => by
      have hne : ξ ≠ 1 := by intro hx; simp [hx] at hξ
      simpa [hne] using hc ξ (Or.inr hξ)) 1 (Or.inl rfl)
    rw [one, one] at ht
    have hr := (Complex.re_le_norm _).trans ht
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.ofReal_re] at hr
    exact sub_le_iff_le_add'.mp hr
  by_contra hnone
  have hcover : (A.card : ℝ) ≤ ∑ p ∈ S, ((bad p).card : ℝ) := by
    simp only [bad, ← sum_boole]
    rw [sum_comm, show (A.card : ℝ) = ∑ _ ∈ A, (1 : ℝ) by simp]
    refine sum_le_sum fun a ha => ?_
    have hex : ∃ p ∈ S, η p (v a) = 1 := by
      by_contra! hpass
      apply hnone
      refine ⟨a, IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_of_pow_and_pow_div_prime
        (FiniteField.pow_card_sub_one_eq_one _ (hv a)) ?_)⟩
      intro p hp hdiv he
      have hm : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdiv, hN.ne'⟩
      have htest : η p (v a) ≠ 1 := by
        by_cases hps : p ∈ S
        · exact hpass p hps
        · exact (mem_filter.mp ha).2 p (mem_sdiff.mpr ⟨hm, hps⟩)
      apply htest
      unfold η
      rw [MulChar.pow_apply' _ (Nat.div_pos (Nat.le_of_dvd hN hdiv) hp.pos).ne',
        ← map_pow, he, map_one]
    obtain ⟨p, hp, he⟩ := hex
    calc
      (1 : ℝ) = (if η p (v a) = 1 then 1 else 0) := (ite_eq_left he).symm
      _ ≤ _ := single_le_sum (f := fun l => if η l (v a) = 1 then (1 : ℝ) else 0)
        (fun _ _ => by split <;> norm_num) hp
  let T := ∑ p ∈ S, (1 : ℝ) / p
  have htotal : (A.card : ℝ) ≤ A.card * T + (S.card - T) * D := by
    refine hcover.trans ((sum_le_sum herr).trans_eq ?_)
    simp only [sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul,
      mul_one, T, mul_sum, mul_one_div]
  have hweak : (1 - T) * ((Fintype.card I : ℝ) * density U - D) ≤ (S.card - T) * D :=
    (mul_le_mul_of_nonneg_left hsize hδ.le).trans (by linarith)
  have hstrict : B * (((S.card : ℝ) - 1) / (1 - T) + 2) < Fintype.card I := by
    unfold B U
    rw [card_sdiff_of_subset hS]
    exact (mul_right_comm _ _ _).trans_lt h
  have hpos := mul_lt_mul_of_pos_left hstrict (mul_pos (show 0 < 1 - T from hδ) hd)
  have hcancel : (1 - T) * density U * (B * (((S.card : ℝ) - 1) / (1 - T) + 2)) =
      density U * B * (S.card - 1 + 2 * (1 - T)) := by
    have hd0 : 1 - T ≠ 0 := hδ.ne'
    field_simp
  rw [hcancel] at hpos
  unfold D at hweak
  linarith

end MetaMathlibExt.FiniteFieldLine
