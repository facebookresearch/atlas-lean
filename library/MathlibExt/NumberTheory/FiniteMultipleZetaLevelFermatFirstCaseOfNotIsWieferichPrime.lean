/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.FLT.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import MathlibExt.NumberTheory.WieferichPrime
public import MathlibExt.NumberTheory.FiniteMultipleZetaLevelColoredFiniteMZVOneEqPowMulSumProd
public import MathlibExt.NumberTheory.FiniteMultipleZetaLevelExistsBoundBernoulliIffFiniteIInter
public import MathlibExt.NumberTheory.FiniteMultipleZetaLevelFermatQuotientTwo
public import
  MathlibExt.NumberTheory.FiniteMultipleZetaLevelExistsBoundFermatQuotientIffFiniteIInter
public import MathlibExt.NumberTheory.FiniteMultipleZetaLevelReversal
public import MathlibExt.NumberTheory.FiniteMultipleZetaLevelTwoMulColoredFiniteMZVTwelve

import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Algebra.DualNumber

/-!
# Wieferich's criterion for the first case of Fermat's Last Theorem

`MetaMathlibExt.fermat_first_case_of_not_isWieferichPrime` rules out a Fermat triple
with all entries prime to the prime exponent when the exponent is non-Wieferich.
For odd primes, Jacobi sums express a product of cyclotomic factors as a p-th power
times a unit. Reduction modulo two controls the order of the quotient of that unit
by its complex conjugate. Evaluating the product in the dual numbers over `ZMod p`
then shows that the half-harmonic sum vanishes. Eisenstein's congruence gives the
Wieferich condition. Parity alone rules out the exponent two.

## References

* Seki, *Regular Primes, Non-Wieferich Primes, and Finite Multiple Zeta Values of
  Level N*, INTEGERS 24 (2024), Article A22, Theorem 2.
-/

namespace MetaMathlibExt

open Finset NumberField IsCyclotomicExtension

noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

variable {q : ℕ} [hq : Fact q.Prime]
variable {R : Type} [CommRing R]

-- Write exponents in the prime field, so reducing a product of exponents is automatic.
private def rt (w : R) (a : ZMod p) := w ^ a.val

private lemma rt_cast {w : R} (hw : w ^ p = 1) (i : ℕ) :
    rt w (i : ZMod p) = w ^ i := by
  rw [rt, ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div i p, pow_add, pow_mul, hw, one_pow, mul_one]

private lemma rt_add {w : R} (hw : w ^ p = 1) (a b : ZMod p) :
    rt w (a + b) = rt w a * rt w b := by
  simpa [Nat.cast_add, pow_add, rt] using rt_cast hw (a.val + b.val)

private lemma rt_mul {w : R} (hw : w ^ p = 1) (a b : ZMod p) :
    rt w (a * b) = (rt w a) ^ b.val := by
  simpa [Nat.cast_mul, pow_mul, rt] using rt_cast hw (a.val * b.val)

private lemma rt_inj {w : R} (hw : IsPrimitiveRoot w p) :
    Function.Injective (rt (p := p) w) := by
  intro a b h
  have e := hw.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h
  simpa using congrArg (Nat.cast : ℕ → ZMod p) e

-- Lift the power residue character with a prescribed choice of primitive root.
private lemma lift_char {t : ZMod q} (ht : IsPrimitiveRoot t p) {w : R}
    (hw : IsPrimitiveRoot w p) {k : ℕ} (hk : k * p = q - 1) :
    ∃ χ : MulChar (ZMod q) R, ∀ u : (ZMod q)ˣ,
      ∃ a : ZMod p, rt t a = (u : ZMod q) ^ k ∧ χ u = rt w a := by
  have hex (u : (ZMod q)ˣ) : ∃ a : ZMod p, rt t a = (u : ZMod q) ^ k := by
    obtain ⟨i, _, hi⟩ := ht.eq_pow_of_pow_eq_one (ξ := (u : ZMod q) ^ k)
      (by rw [← pow_mul, hk, ZMod.pow_card_sub_one_eq_one u.ne_zero])
    exact ⟨i, (rt_cast ht.pow_eq_one i).trans hi⟩
  choose e he using hex
  let f (u : (ZMod q)ˣ) := ((hw.isUnit hp.out.ne_zero).unit ^ (e u).val)
  have hf (u : (ZMod q)ˣ) : (f u : R) = rt w (e u) := by simp [f, rt]
  have hmul (u v : (ZMod q)ˣ) : f (u * v) = f u * f v := by
    have h : e (u * v) = e u + e v := rt_inj ht (by
      rw [he, rt_add ht.pow_eq_one, he, he, Units.val_mul, mul_pow])
    apply Units.ext
    rw [Units.val_mul, hf, hf, hf, h, rt_add hw.pow_eq_one]
  let g : (ZMod q)ˣ →* Rˣ := MonoidHom.mk' f hmul
  exact ⟨MulChar.ofUnitHom g, fun u ↦ ⟨e u, he u,
    (MulChar.ofUnitHom_coe g u).trans (hf u)⟩⟩

-- In the upper half, precisely one binomial term survives summation over the units.
private lemma jacobi_nonzero {m : ℕ} (hm : m < q - 1) (h2 : q - 1 ≤ 2 * m) :
    (∑ x : ZMod q, x ^ m * (1 - x) ^ m) ≠ 0 := by
  have hpos : 0 < m := by omega
  have hs (n : ℕ) (hn : 0 < n) :
      (∑ x : ZMod q, x ^ n) = if q - 1 ∣ n then -1 else 0 := by
    rw [← sum_erase_add _ _ (mem_univ (0 : ZMod q)), zero_pow hn.ne', add_zero]
    have h := FiniteField.sum_pow_units (ZMod q) n
    rw [ZMod.card] at h
    rw [← h]
    exact sum_bij' (fun x hx ↦ Units.mk0 x (mem_erase.mp hx).1)
      (fun u _ ↦ (u : ZMod q)) (fun _ _ ↦ mem_univ _)
      (fun u _ ↦ mem_erase.mpr ⟨u.ne_zero, mem_univ _⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ Units.ext rfl) (fun _ _ ↦ rfl)
  have expand (x : ZMod q) : x ^ m * (1 - x) ^ m =
      ∑ i ∈ range (m + 1), x ^ (m + i) * ((-1) ^ i * m.choose i) := by
    rw [sub_eq_neg_add, add_pow, mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [one_pow, neg_pow, pow_add]; ring
  rw [sum_congr rfl (fun x _ ↦ expand x), sum_comm, sum_eq_single (q - 1 - m)]
  · rw [← sum_mul, hs _ (by omega), ite_eq_left (by rw [Nat.add_sub_of_le hm.le])]
    refine mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (mul_ne_zero
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_)
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have hf : q ∣ m.factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial (n := m) (k := q - 1 - m) (by omega)]
      exact (hd.mul_right _).mul_right _
    have aux (n : ℕ) (hn : n < q) : ¬ q ∣ n.factorial := by
      induction n with
      | zero => exact hq.out.not_dvd_one
      | succ n ih =>
        rw [Nat.factorial_succ, hq.out.dvd_mul]
        exact not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by omega) hn, ih (by omega)⟩
    exact aux m (by omega) hf
  · intro i hi hi'
    have hi := mem_range.mp hi
    rw [← sum_mul, hs _ (by omega), ite_eq_right, zero_mul]
    intro h
    obtain ⟨l, hl⟩ := h
    have : l < 2 := by
      by_contra! hh
      have := Nat.mul_le_mul_left (q - 1) hh
      omega
    interval_cases l <;> simp at hl <;> omega
  · simp only [mem_range]; omega

private lemma coprime_test {a b : R} (hd : a ∣ (q : R))
    (h : ∀ (F : Type) [Field F] (f : R →+* F) (_s : ZMod q →+* F),
      f b = 0 → f a ≠ 0) : IsCoprime a b := by
  by_contra hab
  have hn : Ideal.span ({a, b} : Set R) ≠ ⊤ := fun e ↦
    hab (Ideal.mem_span_pair.mp (e.symm ▸ Submodule.mem_top : (1 : R) ∈ Ideal.span {a, b}))
  obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal _ hn
  let instLocalAuto1 := Ideal.Quotient.field M
  let f := Ideal.Quotient.mk M
  have ha : f a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (le (Ideal.subset_span (by simp)))
  have hb : f b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (le (Ideal.subset_span (by simp)))
  have : CharP (R ⧸ M) q := (CharP.charP_iff_prime_eq_zero hq.out).mpr (by
    obtain ⟨c, hc⟩ := hd
    rw [← map_natCast f, hc, map_mul, ha, zero_mul])
  exact h _ f (ZMod.castHom (dvd_refl q) _) hb ha

private lemma jacobi_image {F : Type} [Field F] (f : R →+* F) (s : ZMod q →+* F)
    {χ : MulChar (ZMod q) R} {m : ℕ} (hm : m < q - 1) (h2 : q - 1 ≤ 2 * m)
    (h : ∀ u : (ZMod q)ˣ, f (χ u) = s ((u : ZMod q) ^ m)) :
    f (jacobiSum χ χ) ≠ 0 := by
  have he (x : ZMod q) : f (χ x) = s (x ^ m) := by
    by_cases hx : x = 0
    · rw [hx, MulChar.map_nonunit χ (by simp), map_zero, zero_pow (by omega), map_zero]
    exact h (Units.mk0 x hx)
  simpa only [jacobiSum, map_sum, map_mul, he, map_zero]
    using s.injective.ne (jacobi_nonzero hm h2)

-- Pair x with 1-x. Only the value at 1/2 contributes in characteristic two.
private lemma jacobi_two {S : Type} [CommRing S] (ρ : R →+* S) (hρ : (2 : S) = 0)
    (χ : MulChar (ZMod q) R) (hχ : χ ^ p = 1) (h2 : 2 < q) :
    ρ (jacobiSum χ χ) ^ p = 1 := by
  have ht : (2 : ZMod q) ≠ 0 := by
    simpa using (ZMod.natCast_eq_zero_iff 2 q).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) h2)
  let a := (2 : ZMod q)⁻¹
  have ha : 1 - a = a := by
    rw [sub_eq_iff_eq_add, ← two_mul, mul_inv_cancel₀ ht]
  rw [jacobiSum, map_sum, ← sum_erase_add _ _ (mem_univ a)]
  have hz : ∑ x ∈ univ.erase a, ρ (χ x * χ (1 - x)) = 0 := by
    refine sum_involution (fun x _ ↦ 1 - x) ?_ ?_ ?_ ?_
    · intro x _
      rw [sub_sub_cancel, mul_comm (χ (1 - x)), ← two_mul, hρ, zero_mul]
    · intro x hx _ he
      apply (mem_erase.mp hx).1
      apply mul_left_cancel₀ ht
      rw [mul_inv_cancel₀ ht, two_mul, ← sub_eq_iff_eq_add.mp he]
    · intro x hx
      refine mem_erase.mpr ⟨fun he ↦ (mem_erase.mp hx).1 ?_, mem_univ _⟩
      exact sub_right_injective (he.trans ha.symm)
    · intro x _
      exact sub_sub_cancel 1 x
  rw [hz, zero_add, ha, ← map_pow, mul_pow, ← MulChar.pow_apply' χ hp.out.ne_zero,
    hχ, MulChar.one_apply (inv_ne_zero ht).isUnit, one_mul, map_one]

private lemma jacobi_pair [IsDomain R] [CharZero R] (χ : MulChar (ZMod q) R)
    (hχ : χ ≠ 1) (hs : χ * χ ≠ 1) :
    jacobiSum χ χ * jacobiSum χ⁻¹ χ⁻¹ = q := by
  let f := algebraMap R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective R _
  have h := (MulChar.ringHomComp_ne_one_iff hf).mpr hχ
  have e := jacobiSum_mul_jacobiSum_inv
    (show ringChar (FractionRing R) ≠ ringChar (ZMod q) by
      rw [ringChar.eq_zero]; exact (CharP.ringChar_ne_zero_of_finite _).symm) h h
    (by rw [← MulChar.ringHomComp_mul]; exact (MulChar.ringHomComp_ne_one_iff hf).mpr hs)
  apply hf
  rw [map_mul, map_natCast]
  simpa only [MulChar.ringHomComp_inv, jacobiSum_ringHomComp, ZMod.card] using e

private def lower (p : ℕ) := (Ioo 0 p).filter (fun a ↦ 2 * a < p)
private def upper (p : ℕ) := (Ioo 0 p).filter (fun a ↦ ¬ 2 * a < p)

private def fac (p : ℕ) (w : R) (x y : ℤ) (a : ℕ) :=
  (y : R) + rt w (a : ZMod p)⁻¹ * x

private lemma fac_image {x y : ℤ} {w : R} (hw : w ^ p = 1)
    {a : ℕ} (ha : a ∈ Ioo 0 p) (hx : (x : ZMod q) ≠ 0)
    {F : Type} [Field F] (f : R →+* F) (s : ZMod q →+* F)
    (h : f (fac p w x y a) = 0) : f w = s ((-(y : ZMod q) / x) ^ a) := by
  have ha' : (a : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff a p).not.mpr
    (Nat.not_dvd_of_pos_of_lt (mem_Ioo.mp ha).1 (mem_Ioo.mp ha).2)
  have e : f (rt w (a : ZMod p)⁻¹) = s (-(y : ZMod q) / x) := by
    rw [map_div₀, eq_div_iff (by simpa using s.injective.ne hx)]
    simp only [fac, map_add, map_mul, map_intCast] at h
    rw [map_neg, map_intCast, map_intCast]
    exact eq_neg_of_add_eq_zero_right h
  rw [map_pow, ← e, ← map_pow]
  have hh : rt w (a : ZMod p)⁻¹ ^ a = w := by
    have hh := rt_mul hw (a : ZMod p)⁻¹ a
    rw [inv_mul_cancel₀ ha', ZMod.val_natCast_of_lt (mem_Ioo.mp ha).2] at hh
    exact hh.symm.trans (by simpa using rt_cast hw 1)
  rw [hh]

private lemma char_props [Nontrivial R] {t : ZMod q} (ht : IsPrimitiveRoot t p)
    {w : R} (hw : IsPrimitiveRoot w p) {k : ℕ} (hk : k * p = q - 1) (hp2 : 2 < p)
    {χ : MulChar (ZMod q) R}
    (he : ∀ u : (ZMod q)ˣ, ∃ a : ZMod p, rt t a = (u : ZMod q) ^ k ∧ χ u = rt w a) :
    χ ^ p = 1 ∧ χ ≠ 1 ∧ χ * χ ≠ 1 := by
  have hc : χ ^ p = 1 := by
    refine MulChar.ext fun u ↦ ?_
    obtain ⟨a, _, h⟩ := he u
    rw [MulChar.pow_apply' χ hp.out.ne_zero, h, rt, pow_right_comm, hw.pow_eq_one,
      one_pow, MulChar.one_apply_coe]
  have hn (i : ℕ) (hi : 0 < i) (hip : i < p) : χ ^ i ≠ 1 := by
    obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod q)ˣ)
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card] at hu
    obtain ⟨a, ha, e⟩ := he u
    intro h
    have heq : (χ u) ^ i = 1 := by rw [← MulChar.pow_apply' χ hi.ne', h,
      MulChar.one_apply_coe]
    rw [e, rt, ← pow_mul, hw.pow_eq_one_iff_dvd] at heq
    have hd : orderOf u ∣ k * i := orderOf_dvd_of_pow_eq_one (by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one, pow_mul, ← ha, rt, ← pow_mul,
        ht.pow_eq_one_iff_dvd]
      exact heq)
    rw [hu, ← hk] at hd
    have hk0 : 0 < k := Nat.pos_of_ne_zero (by
      intro h0; rw [h0, zero_mul] at hk; have := hq.out.one_lt; omega)
    exact Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hk0 hi) (Nat.mul_lt_mul_of_pos_left hip hk0) hd
  exact ⟨hc, by simpa using hn 1 (by decide) (by omega),
    by simpa [sq] using hn 2 (by decide) hp2⟩

private lemma pair_coprime {x y : ℤ} (hx : (x : ZMod q) ≠ 0)
    {t : ZMod q} (ht : IsPrimitiveRoot t p) (ht' : t = -(y : ZMod q) / x)
    {w : R} (hw : IsPrimitiveRoot w p) {k : ℕ} (hk : k * p = q - 1)
    {χ : MulChar (ZMod q) R}
    (he : ∀ u : (ZMod q)ˣ, ∃ a : ZMod p, rt t a = (u : ZMod q) ^ k ∧ χ u = rt w a)
    (hJ : jacobiSum χ χ * jacobiSum χ⁻¹ χ⁻¹ = q) :
    IsCoprime (jacobiSum χ χ) ((y + x : ℤ) * (∏ a ∈ upper p, fac p w x y a)) ∧
      IsCoprime (jacobiSum χ⁻¹ χ⁻¹) (∏ a ∈ lower p, fac p w x y a) := by
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by
    intro h0; rw [h0, zero_mul] at hk; have := hq.out.one_lt; omega)
  have red {F : Type} [Field F] (f : R →+* F) (s : ZMod q →+* F)
      {a : ℕ} (ha : a ∈ Ioo 0 p) (h : f (fac p w x y a) = 0) (u : (ZMod q)ˣ) :
      f (χ u) = s ((u : ZMod q) ^ (k * a)) := by
    obtain ⟨b, hb, hb'⟩ := he u
    rw [hb', rt, map_pow, fac_image hw.pow_eq_one ha hx f s h, ← ht', ← map_pow,
      pow_right_comm, pow_mul, ← hb, rt]
  have hJ₁ : jacobiSum χ χ ∣ (q : R) := ⟨_, hJ.symm⟩
  refine ⟨IsCoprime.mul_right (coprime_test hJ₁ ?_) (IsCoprime.prod_right ?_),
    IsCoprime.prod_right ?_⟩
  · intro F _ f s h
    have hh : (y : ZMod q) + x = 0 := s.injective (by simpa using h)
    exact absurd (ht'.trans (by rw [eq_neg_of_add_eq_zero_left hh, neg_neg, div_self hx]))
      (ht.ne_one hp.out.one_lt)
  · intro a ha
    obtain ⟨ha, hu⟩ := mem_filter.mp ha
    refine coprime_test hJ₁ fun F _ f s h ↦ jacobi_image f s (m := k * a) ?_ ?_
      (red f s ha h)
    · rw [← hk]; exact Nat.mul_lt_mul_of_pos_left (mem_Ioo.mp ha).2 hk0
    · rw [← hk, mul_left_comm]; exact Nat.mul_le_mul_left _ (le_of_not_gt hu)
  · intro a ha
    obtain ⟨ha, hl⟩ := mem_filter.mp ha
    obtain ⟨ha0, hap⟩ := mem_Ioo.mp ha
    have hd : jacobiSum χ⁻¹ χ⁻¹ ∣ (q : R) := by rw [← hJ]; exact dvd_mul_left _ _
    refine coprime_test hd fun F _ f s h ↦ jacobi_image f s (m := k * (p - a)) ?_ ?_ ?_
    · rw [← hk]; exact Nat.mul_lt_mul_of_pos_left (by omega) hk0
    · rw [← hk, mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)
    intro u
    have e := red f s ha h u
    have hn : f (χ u) ≠ 0 := by
      rw [e, ← map_zero s]
      exact s.injective.ne (pow_ne_zero _ u.ne_zero)
    apply mul_left_cancel₀ hn
    rw [← map_mul, ← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply_coe, map_one,
      e, ← map_mul, ← pow_add, ← Nat.mul_add, Nat.add_sub_of_le hap.le, hk,
      ZMod.pow_card_sub_one_eq_one u.ne_zero, map_one]

variable {S : Type} [CommRing S]

-- For a split prime, the two complementary Jacobi sums separate the two half products.
private lemma prime_split [IsDomain R] [CharZero R] (ρ : R →+* S) (hρ : (2 : S) = 0)
    (hp2 : 2 < p) {w : R} (hw : IsPrimitiveRoot w p) (hd : w - 1 ∣ (p : R))
    {x y : ℤ} (hx : (x : ZMod q) ≠ 0) (hpq : ¬ q ∣ p)
    (he : (x : ZMod q) ^ p + (y : ZMod q) ^ p = 0) :
    ∃ b c : R, b * c = q ∧ ρ b ^ p = 1 ∧
      IsCoprime b ((y + x : ℤ) * (∏ a ∈ upper p, fac p w x y a)) ∧
      IsCoprime c (∏ a ∈ lower p, fac p w x y a) := by
  let t : ZMod q := -y / (x : ZMod q)
  by_cases ht : t = 1
  · refine ⟨1, q, one_mul _, by simp, isCoprime_one_left, IsCoprime.prod_right ?_⟩
    intro a ha
    refine coprime_test (dvd_refl (q : R)) fun F _ f s h ↦ ?_
    have e := fac_image hw.pow_eq_one (mem_filter.mp ha).1 hx f s h
    change f w = s (t ^ a) at e
    rw [ht, one_pow, map_one] at e
    obtain ⟨d, hd⟩ := hd
    have hz := congrArg f hd
    rw [map_natCast, map_mul, map_sub, e, map_one, sub_self, zero_mul] at hz
    exact False.elim (hpq ((ZMod.natCast_eq_zero_iff p q).mp
      (s.injective (by rw [map_natCast, map_zero, hz]))))
  have ht1 : t ^ p = 1 := by
    dsimp [t]
    rw [div_pow, (hp.out.odd_of_ne_two (by omega)).neg_pow, div_eq_iff (pow_ne_zero _ hx),
      one_mul, ← eq_neg_of_add_eq_zero_left he]
  have ht' : IsPrimitiveRoot t p := orderOf_eq_prime ht1 ht ▸ IsPrimitiveRoot.orderOf t
  have hdiv := (ht'.pow_eq_one_iff_dvd _).mp
    (ZMod.pow_card_sub_one_eq_one (ht'.ne_zero hp.out.ne_zero))
  obtain ⟨k, hk⟩ := hdiv
  have hk' : k * p = q - 1 := (Nat.mul_comm _ _).trans hk.symm
  obtain ⟨χ, hχ⟩ := lift_char ht' hw hk'
  obtain ⟨hc, hn, hs⟩ := char_props ht' hw hk' hp2 hχ
  have hJ := jacobi_pair χ hn hs
  have hq2 : 2 < q := by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.out.one_lt) (show p ∣ q - 1 from ⟨_, hk⟩)
    omega
  exact ⟨_, _, hJ, jacobi_two ρ hρ χ hc hq2, pair_coprime hx ht' rfl hw hk' hχ hJ⟩

omit hp in
private lemma factor_split {A C : R} (ρ : R →+* S) (n : ℕ) (hn : n ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ∣ n →
      ∃ b c : R, b * c = q ∧ ρ b ^ p = 1 ∧ IsCoprime b C ∧ IsCoprime c A) :
    ∃ b c : R, b * c = n ∧ ρ b ^ p = 1 ∧ IsCoprime b C ∧ IsCoprime c A := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => exact ⟨1, 1, by simp, by simp, isCoprime_one_left, isCoprime_one_left⟩
  | prime q hq => exact h q hq dvd_rfl
  | mul m n ih jh =>
    obtain ⟨b, c, hbc, hb, hb', hc'⟩ := ih (left_ne_zero_of_mul hn)
      (fun q hq hd ↦ h q hq (hd.mul_right n))
    obtain ⟨d, e, hde, hd, hd', he'⟩ := jh (right_ne_zero_of_mul hn)
      (fun q hq hf ↦ h q hq (hf.mul_left m))
    exact ⟨b * d, c * e, by rw [mul_mul_mul_comm, hbc, hde, Nat.cast_mul],
      by rw [map_mul, mul_pow, hb, hd, one_mul], hb'.mul_left hd', hc'.mul_left he'⟩

private lemma fac_prod [IsDomain R] {w : R} (hw : IsPrimitiveRoot w p)
    (ho : Odd p) (x y : ℤ) :
    (∏ a ∈ lower p, fac p w x y a) * ((y + x : ℤ) * (∏ a ∈ upper p, fac p w x y a)) =
      (x : R) ^ p + (y : R) ^ p := by
  classical
  rw [mul_left_comm, lower, upper, prod_filter_mul_prod_filter_not,
    add_comm (_ ^ p), hw.pow_add_pow_eq_prod_add_mul _ _ ho]
  have h0 : fac p w x y 0 = ((y + x : ℤ) : R) := by simp [fac, rt]
  rw [← h0, ← prod_insert (by simp : 0 ∉ Ioo 0 p),
    show insert 0 (Ioo 0 p) = range p by ext; simp; have := hp.out.pos; omega]
  refine prod_bij (fun a _ ↦ rt w (a : ZMod p)⁻¹) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro a _
    rw [Polynomial.mem_nthRootsFinset hp.out.pos, rt, pow_right_comm, hw.pow_eq_one, one_pow]
  · intro a ha b hb he
    have h := congrArg ZMod.val (inv_injective (rt_inj hw he))
    rwa [ZMod.val_natCast_of_lt (mem_range.mp ha), ZMod.val_natCast_of_lt (mem_range.mp hb)] at h
  · intro z hz
    obtain ⟨i, _, hi⟩ := hw.eq_pow_of_pow_eq_one
      ((Polynomial.mem_nthRootsFinset hp.out.pos 1).mp hz)
    exact ⟨(i : ZMod p)⁻¹.val, mem_range.mpr (ZMod.val_lt _),
      by rw [ZMod.natCast_zmod_val, inv_inv, rt_cast hw.pow_eq_one, hi]⟩

open Polynomial TrivSqZeroExt NumberField.IsCMField

-- Up to a unit, the first half product is a p-th power with prescribed reduction.
private lemma half_power [IsDomain R] [CharZero R] (ρ : R →+* S) (hρ : (2 : S) = 0)
    (hp2 : 2 < p) {w : R} (hw : IsPrimitiveRoot w p) (hd : w - 1 ∣ (p : R))
    {x y z : ℤ} (hz : (z : ZMod p) ≠ 0) (he : x ^ p + y ^ p = z ^ p)
    (hc : ∀ q : ℕ, q.Prime → q ∣ z.natAbs → (x : ZMod q) ≠ 0) :
    ∃ (b : R) (u : Rˣ), ρ b ^ p = 1 ∧
      b ^ p * ↑u = ∏ a ∈ lower p, fac p w x y a := by
  let A := ∏ a ∈ lower p, fac p w x y a
  let C := ((y + x : ℤ) : R) * ∏ a ∈ upper p, fac p w x y a
  have hz' : z ≠ 0 := by rintro rfl; simp at hz
  obtain ⟨b, c, hbc, hb, hb', hc'⟩ := factor_split (A := A) (C := C) (p := p)
    ρ z.natAbs (Int.natAbs_ne_zero.mpr hz') (by
      intro q hq hqz
      let instLocalAuto2 : Fact q.Prime := ⟨hq⟩
      have hqz' : (z : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        (Int.natAbs_dvd_natAbs.mp (by simpa using hqz))
      apply prime_split ρ hρ hp2 hw hd (hc q hq hqz)
      · intro h
        have hqp := (Nat.prime_dvd_prime_iff_eq hq hp.out).mp h
        subst q
        contradiction
      · simpa [hqz', zero_pow hp.out.ne_zero] using congrArg (Int.cast : ℤ → ZMod q) he)
  have he' : A * C = (z : R) ^ p := by
    rw [show A * C = _ from fac_prod hw (hp.out.odd_of_ne_two (by omega)) x y]
    exact_mod_cast he
  have hass : Associated (b ^ p * c ^ p) (A * C) := by
    rw [← mul_pow, he', hbc, ← Int.cast_natCast, Int.natCast_natAbs]
    have ha : Associated (↑|z| : R) (↑z : R) := by
      rcases le_total 0 z with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Int.cast_neg]
        exact ⟨-1, by simp⟩
    obtain ⟨v, hv⟩ := ha
    exact ⟨v ^ p, by rw [Units.val_pow_eq_pow_val, ← mul_pow, hv]⟩
  have hA : Associated (b ^ p) A := associated_of_dvd_dvd
    (hb'.pow_left.dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans hass.dvd))
    (hc'.symm.pow_right.dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans hass.symm.dvd))
  obtain ⟨u, hu⟩ := hA
  exact ⟨b, u, hb, hu⟩

-- Reduction to one in characteristic two excludes p-torsion.
private lemma order_prime_to (ρ : R →+* S) [Nontrivial S] [IsDomain R]
    (hρ : (2 : S) = 0) (ho : Odd p) (t : Rˣ) (ht : IsOfFinOrder t) (h : ρ t = 1) :
    ¬ p ∣ orderOf t := by
  intro hd
  let v := t ^ (orderOf t / p)
  have hv : orderOf v = p := orderOf_pow_orderOf_div ht.orderOf_pos.ne' hd
  have hv1 : (v : R) ≠ 1 := fun he ↦ hp.out.ne_one
    (hv.symm.trans (orderOf_eq_one_iff.mpr (Units.ext he)))
  have hvp : (v : R) ^ p = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hv, pow_orderOf_eq_one, Units.val_one]
  have hsum := (mul_eq_zero.mp ((geom_sum_mul (v : R) p).trans
    (sub_eq_zero.mpr hvp))).resolve_right (sub_ne_zero.mpr hv1)
  have hvρ : ρ v = 1 := by simp [v, h]
  have h0 : (p : S) = 0 := by simpa [hvρ] using congrArg ρ hsum
  obtain ⟨k, hk⟩ := ho
  rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, hρ, zero_mul, zero_add] at h0
  exact one_ne_zero h0

private abbrev D (p : ℕ) := TrivSqZeroExt (ZMod p) (ZMod p)

private def jet (a : ZMod p) : D p := ⟨1, a⟩

private lemma two_ne (hp2 : 2 < p) : (2 : ZMod p) ≠ 0 := by
  simpa using (ZMod.natCast_eq_zero_iff 2 p).not.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) hp2)

-- The linear term of the cyclotomic polynomial vanishes at one modulo p.
private lemma first_order (hp2 : 2 < p) {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    ∃ f : 𝓞 K →+* D p, f hζ.toInteger = jet 1 := by
  let e : D p := jet 1
  have hm : minpoly ℤ hζ.integralPowerBasis.gen = cyclotomic p ℤ := by
    rw [hζ.integralPowerBasis_gen]
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ K
      (IsIntegralClosure.isIntegral _ K _), map_cyclotomic]
    exact (cyclotomic_eq_minpoly_rat hζ hp.out.pos).symm
  have hsum : (∑ i ∈ range p, (i : ZMod p)) = 0 := by
    apply mul_right_cancel₀ (two_ne hp2)
    rw [← Nat.cast_sum, ← Nat.cast_ofNat, ← Nat.cast_mul, sum_range_id_mul_two,
      Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]
  have he : aeval e (minpoly ℤ hζ.integralPowerBasis.gen) = 0 := by
    rw [hm, cyclotomic_prime, map_sum]
    simp only [map_pow, aeval_X]
    apply TrivSqZeroExt.ext
    · rw [fst_sum]
      simp only [fst_pow, show e.fst = 1 from rfl, one_pow, sum_const, card_range,
        nsmul_eq_mul, mul_one, ZMod.natCast_self, fst_zero]
    · rw [snd_sum]
      simp only [snd_pow, show e.fst = 1 from rfl, show e.snd = 1 from rfl, one_pow,
        one_smul, nsmul_eq_mul, mul_one, hsum, snd_zero]
  exact ⟨(hζ.integralPowerBasis.lift e he).toRingHom,
    by rw [← hζ.integralPowerBasis_gen]; exact PowerBasis.lift_gen _ _ _⟩

-- Logarithmic derivatives add under multiplication.
private def slope (d : D p) (a : ZMod p) := d.snd = d.fst * a

private lemma slope_mul {d e : D p} {a b : ZMod p} (h : slope d a) (g : slope e b) :
    slope (d * e) (a + b) := by
  unfold slope at *
  rw [snd_mul, fst_mul, h, g]
  simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

private lemma slope_pow {d : D p} {a : ZMod p} (h : slope d a) (n : ℕ) :
    slope (d ^ n) (n * a) := by
  induction n with
  | zero => simp [slope]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact slope_mul ih h

private lemma slope_prod (s : Finset ℕ) (d : ℕ → D p) (a : ℕ → ZMod p)
    (h : ∀ i, slope (d i) (a i)) : slope (∏ i ∈ s, d i) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simp [slope]
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact slope_mul (h i) ih

private lemma unit_slope {w b : R} {x y : ℤ} (hxy : (y : ZMod p) + x ≠ 0)
    (u : Rˣ) (hu : b ^ p * ↑u = ∏ i ∈ lower p, fac p w x y i)
    (f : R →+* D p) (a : ZMod p) (hf : f w = jet a) :
    slope (f u) (a * ((x : ZMod p) / (y + (x : ZMod p)) *
      ∑ i ∈ lower p, (i : ZMod p)⁻¹)) := by
  let d (i : ℕ) := f (fac p w x y i)
  have hfst (i : ℕ) : (d i).fst = (y : ZMod p) + x := by
    unfold d
    rw [fac, map_add, map_mul, rt, map_pow, hf, fst_add, fst_mul,
      fst_pow, map_intCast, map_intCast, fst_intCast, fst_intCast, show (jet a).fst = 1 from rfl]
    simp
  have h (i : ℕ) : slope (d i) (a * (x / ((y : ZMod p) + x) * (i : ZMod p)⁻¹)) := by
    rw [slope, hfst]
    unfold d fac rt
    rw [map_add, map_mul, map_pow, hf, snd_add, snd_mul, snd_pow,
      show (jet a).fst = 1 from rfl, show (jet a).snd = a from rfl]
    simp [nsmul_eq_mul, MulOpposite.smul_eq_mul_unop]
    field_simp
  have H := slope_prod (lower p) _ _ h
  have H0 : (∏ i ∈ lower p, d i).fst ≠ 0 := by
    change (fstHom (ZMod p) (ZMod p) (ZMod p)) _ ≠ 0
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun i _ ↦ by
      change (d i).fst ≠ 0
      rwa [hfst]
  have he : ∏ i ∈ lower p, d i = f b ^ p * f u := by
    unfold d
    rw [← map_prod, ← hu, map_mul, map_pow]
  rw [he, fst_mul] at H0
  rw [← mul_sum, ← mul_sum, he, slope, snd_mul, snd_pow, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul, smul_zero, add_zero, fst_mul, mul_assoc, smul_eq_mul] at H
  exact mul_left_cancel₀ (left_ne_zero_of_mul H0) H

private lemma mod_two_exists (K : Type) [Field K] [NumberField K] :
    ∃ I : Ideal (𝓞 K), I ≠ ⊤ ∧ (2 : 𝓞 K ⧸ I) = 0 := by
  refine ⟨Ideal.span {2}, ?_, ?_⟩
  · rw [Ne, Ideal.span_singleton_eq_top]
    intro h
    have hn := h.map (Algebra.norm ℤ)
    rw [← Nat.cast_ofNat, Algebra.norm_natCast, RingOfIntegers.rank] at hn
    have htwo := isUnit_of_dvd_unit
      (dvd_pow_self (2 : ℤ) (Module.finrank_pos (R := ℚ) (M := K)).ne') hn
    norm_num [Int.isUnit_iff] at htwo
  · rw [← map_ofNat (Ideal.Quotient.mk (Ideal.span {(2 : 𝓞 K)}))]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private lemma conj_jet {w v : R} (hv : v * w = 1) (f : R →+* D p)
    (hf : f w = jet 1) : f v = jet (-1) := by
  have hm := congrArg f hv
  rw [map_mul, hf, map_one] at hm
  have he : jet (-1 : ZMod p) * jet 1 = 1 := by
    apply TrivSqZeroExt.ext
    · rw [fst_mul]; exact one_mul _
    · rw [snd_mul, snd_one]
      change (1 : ZMod p) • (1 : ZMod p) + MulOpposite.op (1 : ZMod p) • (-1 : ZMod p) = 0
      simp
  calc
    f v = f v * (jet 1 * jet (-1)) := by rw [mul_comm (jet 1), he, mul_one]
    _ = _ := by rw [← mul_assoc, hm, one_mul]

private lemma conj_fixed {K : Type} [Field K] [NumberField K] [IsCMField K]
    [Nontrivial S] (ρ : 𝓞 K →+* S) (hρ : (2 : S) = 0) (ho : Odd p)
    (u : (𝓞 K)ˣ) (hu : ρ u = ρ (ringOfIntegersComplexConj K u)) :
    ∃ n : ℕ, ¬ p ∣ n ∧ (↑u : 𝓞 K) ^ n = (ringOfIntegersComplexConj K u) ^ n := by
  let t := (unitsMulComplexConjInv K u).val
  let v := unitsComplexConj K u
  have ht : IsOfFinOrder t := (CommGroup.mem_torsion _).mp
    (unitsMulComplexConjInv K u).property
  have he : t * v = u := by simp [t, v, unitsMulComplexConjInv_apply]
  have htρ : ρ t = 1 := by
    apply (v.isUnit.map ρ).mul_left_inj.mp
    rw [one_mul, ← map_mul, ← Units.val_mul, he]
    exact hu
  refine ⟨orderOf t, order_prime_to ρ hρ ho _ ht htρ, ?_⟩
  have hv : u ^ orderOf t = v ^ orderOf t := by
    calc
      _ = (t * v) ^ orderOf t := by rw [he]
      _ = _ := by rw [mul_pow, pow_orderOf_eq_one, one_mul]
  change (↑u : 𝓞 K) ^ orderOf t = (↑v : 𝓞 K) ^ orderOf t
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, hv]

private lemma real_slope {u : Rˣ} {a : ZMod p} (hp2 : 2 < p) (f g : R →+* D p)
    (hf : slope (f u) a) (hg : slope (g u) (-a)) {n : ℕ} (hn : ¬ p ∣ n)
    (he : f u ^ n = g u ^ n) : a = 0 := by
  have h₁ := slope_pow hf n
  have h₂ := slope_pow hg n
  rw [he] at h₁
  have h0 : (g u ^ n).fst ≠ 0 :=
    (((u.isUnit.map g).pow n).map (fstHom (ZMod p) (ZMod p) (ZMod p))).ne_zero
  have h := mul_left_cancel₀ ((ZMod.natCast_eq_zero_iff n p).not.mpr hn)
    (mul_left_cancel₀ h0 (h₁.symm.trans h₂))
  exact (mul_eq_zero.mp ((two_mul a).trans (eq_neg_iff_add_eq_zero.mp h))).resolve_left
    (two_ne hp2)

omit hp in
private lemma same_reduction (ρ σ : R →+* S) (hρ : (2 : S) = 0)
    {w b u : R} {x y : ℤ} (hx : 2 ∣ x)
    (hu : b ^ p * u = ∏ i ∈ lower p, fac p w x y i)
    (hb : (ρ.prod σ) b ^ p = 1) : ρ u = σ u := by
  have h (f : R →+* S) (hf : f b ^ p = 1) :
      f u = ∏ _i ∈ lower p, (y : S) := by
    have h1 := congrArg f hu
    obtain ⟨k, rfl⟩ := hx
    simpa [map_prod, hf, fac, map_ofNat, hρ] using h1
  exact (h ρ (congrArg Prod.fst hb)).trans (h σ (congrArg Prod.snd hb)).symm

private lemma half_zero (hp2 : 2 < p) {x y z : ℤ} (hx : (x : ZMod p) ≠ 0)
    (hz : (z : ZMod p) ≠ 0) (he : x ^ p + y ^ p = z ^ p) (hx2 : 2 ∣ x)
    (hc : ∀ q : ℕ, q.Prime → q ∣ z.natAbs → (x : ZMod q) ≠ 0) :
    ∑ i ∈ lower p, (i : ZMod p)⁻¹ = 0 := by
  let K := CyclotomicField p ℚ
  let instLocalAuto3 : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let hζ := zeta_spec p ℚ K
  let w := hζ.toInteger
  have hw : IsPrimitiveRoot w p := hζ.toInteger_isPrimitiveRoot
  let instLocalAuto4 : IsCMField K := Rat.isCMField K (S := {p}) ⟨_, rfl, hp2⟩
  let c := (ringOfIntegersComplexConj K).toRingEquiv.toRingHom
  obtain ⟨I, hI, hρ⟩ := mod_two_exists K
  let instLocalAuto5 : Nontrivial (𝓞 K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  let ρ := Ideal.Quotient.mk I
  obtain ⟨b, u, hb, hu⟩ := half_power (ρ.prod (ρ.comp c)) (by exact Prod.ext hρ hρ)
    hp2 hw hζ.toInteger_sub_one_dvd_prime' hz he hc
  obtain ⟨n, hn, hne⟩ := conj_fixed ρ hρ (hp.out.odd_of_ne_two (by omega)) u
    (same_reduction ρ (ρ.comp c) hρ hx2 hu hb)
  obtain ⟨f, hf⟩ := first_order hp2 hζ
  have hw' : c w * w = 1 := by
    let v := (hw.isUnit hp.out.ne_zero).unit
    have hv : v ∈ NumberField.Units.torsion K := (CommGroup.mem_torsion _).mpr
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp.out.pos, Units.ext
        (by rw [Units.val_pow_eq_pow_val]; exact hw.pow_eq_one)⟩)
    have heq : c w = (↑(v⁻¹) : 𝓞 K) :=
      congrArg Units.val (unitsComplexConj_torsion K ⟨v, hv⟩)
    rw [heq]
    exact v.inv_val
  have hxy : (y : ZMod p) + x ≠ 0 := by
    have h : (x : ZMod p) + y = z := by
      simpa [ZMod.pow_card] using congrArg (Int.cast : ℤ → ZMod p) he
    rwa [add_comm, h]
  have h1 := unit_slope hxy u hu f 1 hf
  have h2 := unit_slope hxy u hu (f.comp c) (-1) (conj_jet hw' f hf)
  rw [one_mul] at h1
  rw [neg_one_mul] at h2
  have h := real_slope hp2 f (f.comp c) h1 h2 hn (by
    rw [RingHom.comp_apply, ← map_pow, ← map_pow]
    exact congrArg f hne)
  exact (mul_eq_zero.mp h).resolve_left (div_ne_zero hx hxy)

private lemma criterion (hp2 : 2 < p)
    (hs : ∑ i ∈ lower p, (i : ZMod p)⁻¹ = 0) : p.IsWieferichPrime := by
  have h := fermatQuotient_two_mul_eq_neg_sum (N := 1) hp.out (by omega) hp.out.not_dvd_one
  have he : (Ioo 0 p).filter (fun m => 0 < m ∧ 2 * m < p) = lower p := by
    ext m
    simp only [mem_filter, mem_Ioo, lower]
    omega
  have h' : (2 : ZMod p) * ↑((2 ^ (p - 1) - 1) / p : ℕ) = 0 := by
    simpa [he, hs] using h
  have hd := (ZMod.natCast_eq_zero_iff _ p).mp ((mul_eq_zero.mp h').resolve_left (two_ne hp2))
  have hdiv : p ∣ 2 ^ (p - 1) - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow (p - 1) 2 (by decide))).mp
      (Nat.ModEq.pow_card_sub_one_eq_one hp.out
        (hp.out.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt (by decide) hp2)).symm).symm
  exact ⟨hp.out, by rw [sq]; exact (Nat.dvd_div_iff_mul_dvd hdiv).mp hd⟩

-- At least one entry is even, including when the exponent is two.
omit hp in
private lemma even_entry {x y z : ℤ} (he : x ^ p + y ^ p = z ^ p) :
    2 ∣ x ∨ 2 ∣ y ∨ 2 ∣ z := by
  by_contra! h
  have h1 (a : ℤ) (ha : ¬ 2 ∣ a) : (a : ZMod 2) = 1 := by
    have H : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
    exact H _ ((ZMod.intCast_zmod_eq_zero_iff_dvd a 2).not.mpr (by simpa using ha))
  have h2 : (1 : ZMod 2) + 1 = 1 := by
    simpa [h1 _ h.1, h1 _ h.2.1, h1 _ h.2.2] using congrArg (Int.cast : ℤ → ZMod 2) he
  exact absurd h2 (by decide)

private lemma primitive_case (hp2 : 2 < p) {x y z : ℤ}
    (hx : (x : ZMod p) ≠ 0) (hy : (y : ZMod p) ≠ 0) (hz : (z : ZMod p) ≠ 0)
    (he : x ^ p + y ^ p = z ^ p)
    (hc : ∀ q : ℕ, q.Prime → (x : ZMod q) = 0 → (y : ZMod q) = 0 →
      (z : ZMod q) = 0 → False) : p.IsWieferichPrime := by
  have step {a b c : ℤ} (ha : (a : ZMod p) ≠ 0) (hz' : (c : ZMod p) ≠ 0)
      (he' : a ^ p + b ^ p = c ^ p) (ha2 : 2 ∣ a)
      (hc' : ∀ q : ℕ, q.Prime → (a : ZMod q) = 0 → (b : ZMod q) = 0 →
        (c : ZMod q) = 0 → False) : p.IsWieferichPrime := by
    apply criterion hp2 (half_zero hp2 ha hz' he' ha2 ?_)
    intro q hq hd hqa
    let instLocalAuto6 : Fact q.Prime := ⟨hq⟩
    have hqc : (c : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (Int.natAbs_dvd_natAbs.mp (by simpa using hd))
    have hb : (b : ZMod q) ^ p = 0 := by
      simpa [hqa, hqc, zero_pow hp.out.ne_zero] using congrArg (Int.cast : ℤ → ZMod q) he'
    exact hc' q hq hqa (eq_zero_of_pow_eq_zero hb) hqc
  rcases even_entry he with h | h | h
  · exact step hx hz he h hc
  · exact step hy hz ((add_comm _ _).trans he) h (fun q hq a b ↦ hc q hq b a)
  · have ho := hp.out.odd_of_ne_two (by omega)
    have hrot : z ^ p + (-y) ^ p = x ^ p := by
      rw [ho.neg_pow, ← he, add_neg_cancel_right]
    exact step hz hx hrot h fun q hq a b c ↦ hc q hq c (by simpa using b) a

-- Divide common prime factors out before applying the cyclotomic argument.
private lemma reduce_case (hp2 : 2 < p) (x y z : ℤ)
    (hx : (x : ZMod p) ≠ 0) (hy : (y : ZMod p) ≠ 0) (hz : (z : ZMod p) ≠ 0)
    (he : x ^ p + y ^ p = z ^ p) : p.IsWieferichPrime := by
  by_cases hc : ∃ q : ℕ, q.Prime ∧ (x : ZMod q) = 0 ∧ (y : ZMod q) = 0 ∧ (z : ZMod q) = 0
  · obtain ⟨q, hq, hqx, hqy, hqz⟩ := hc
    obtain ⟨a, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x q).mp hqx
    obtain ⟨b, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y q).mp hqy
    obtain ⟨c, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z q).mp hqz
    rw [Int.cast_mul] at hx hy hz
    rw [mul_pow, mul_pow, mul_pow, ← mul_add] at he
    have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
    exact reduce_case hp2 a b c (right_ne_zero_of_mul hx) (right_ne_zero_of_mul hy)
      (right_ne_zero_of_mul hz) (mul_left_cancel₀ (pow_ne_zero _ hq0) he)
  · apply primitive_case hp2 hx hy hz he
    exact fun q hq a b c ↦ hc ⟨q, hq, a, b, c⟩
termination_by z.natAbs
decreasing_by
  subst z
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hc : c ≠ 0 := by rintro rfl; simp at hz
  simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt (Int.natAbs_pos.mpr hc)

end

@[expose] public section

/-- **Wieferich's criterion for the first case of Fermat's Last Theorem.** Let $p$ be a prime
that is not a Wieferich prime, that is, $p^2 \nmid 2^{p-1} - 1$. Then there are no integers
$x, y, z$ with $p \nmid xyz$ and $x^p + y^p = z^p$.

Source: Seki, *Regular Primes, Non-Wieferich Primes, and Finite Multiple Zeta Values of
Level N*, INTEGERS 24 (2024), Article A22, Theorem 2 (`integers-2024-A22-thm-2`). -/
public theorem fermat_first_case_of_not_isWieferichPrime {p : ℕ} (hp : p.Prime)
    (hW : ¬ p.IsWieferichPrime) (x y z : ℤ) (hxyz : ¬ (p : ℤ) ∣ x * y * z) :
    x ^ p + y ^ p ≠ z ^ p := by
  intro he
  let instLocalAuto7 : Fact p.Prime := ⟨hp⟩
  have h : ((x * y * z : ℤ) : ZMod p) ≠ 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr hxyz
  rw [Int.cast_mul, Int.cast_mul, mul_ne_zero_iff, mul_ne_zero_iff] at h
  by_cases h2 : p = 2
  · subst p
    rcases even_entry he with hx | hy | hz
    · exact hxyz ((hx.mul_right y).mul_right z)
    · exact hxyz ((hy.mul_left x).mul_right z)
    · exact hxyz (hz.mul_left _)
  · have hp2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h2)
    exact hW (reduce_case hp2 x y z h.1.1 h.1.2 h.2 he)

end

end MetaMathlibExt
