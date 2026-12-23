/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Group.Finset.Preimage
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.MulChar.Lemmas
import MathlibExt.NumberTheory.DirichletCharacter.PrimitiveEquiv
import MathlibExt.NumberTheory.DirichletPolynomial.DivisorMoments
import MathlibExt.NumberTheory.ModularInverseProductMean

/-!
# Twisted fourth moment of weighted odd character sums

The proof of `MetaMathlibExt.odd_character_twisted_weighted_sum_fourth_moment` reduces every odd
character to the primitive character inducing it, writes the weighted sum of a primitive odd
character as a Gauss sum times a cotangent sum, and evaluates the twisted fourth moment of the
cotangent sums over primitive characters by orthogonality: the diagonal gives an Euler product,
the other terms are smaller by a power of the modulus.
-/

namespace MetaMathlibExt

@[expose] public section

open Complex Finset

/-- **Xu–Zhang constant.** For a natural number $q$, the Xu–Zhang constant $C_q$ is the product
over the prime factors $p$ of $q$, with $p^\alpha$ the exact power of $p$ dividing $q$,
$$C_q = \prod_{p^\alpha \parallel q} \left(1 + \frac{2p^3 + p^2 - 1}{(p^2 + 1)(p^2 + p + 1)} -
\frac{1}{p^{3(\alpha - 1)} (p^2 + p + 1)}\right).$$
For $q = 1$, and by convention for $q = 0$, there are no prime factors, so $C_0 = C_1 = 1$.

Source: O. Bordellès and L. Tóth, *Mean Values of the Product of an Integer and Its Modular
Inverse*, INTEGERS 24 (2024), Article A33, equation (4), quoting Z. Xu and W. Zhang, *Fourth
power mean of character sums*, Acta Arith. 135 (2008), Lemma 9. -/
public noncomputable def xuZhangConstant (q : ℕ) : ℝ :=
  ∏ p ∈ q.primeFactors,
    (1 + (2 * (p : ℝ) ^ 3 + (p : ℝ) ^ 2 - 1) / (((p : ℝ) ^ 2 + 1) * ((p : ℝ) ^ 2 + p + 1)) -
      1 / ((p : ℝ) ^ (3 * (q.factorization p - 1)) * ((p : ℝ) ^ 2 + p + 1)))

section Proof

/-- The weighted character sum `∑_{a=1}^n a χ(a)`. -/
private noncomputable def wsum (n : ℕ) (χ : DirichletCharacter ℂ n) : ℂ :=
  ∑ a ∈ Icc 1 n, (a : ℂ) * χ a

/-- The cotangent sum `∑_{1 ≤ k ≤ (f-1)/2} cot(π k / f) ψ(k)`. -/
private noncomputable def halfCot (f : ℕ) (ψ : DirichletCharacter ℂ f) : ℂ :=
  ∑ k ∈ Icc 1 ((f - 1) / 2), (Real.cot (Real.pi * k / f) : ℂ) * ψ k

/-- The Euler factor `∏_{p ∣ q} (1 - ψ(p))`. -/
private noncomputable def eulerFactor (q : ℕ) {f : ℕ} (ψ : DirichletCharacter ℂ f) : ℂ :=
  ∏ p ∈ q.primeFactors, (1 - ψ p)

open Classical in
/-- The twisted fourth moment over the primitive odd characters of level `f`. -/
private noncomputable def primSum (q f ℓ : ℕ) : ℂ :=
  ∑ ψ : DirichletCharacter ℂ f with ψ.IsPrimitive ∧ ψ.Odd,
    starRingEnd ℂ (ψ (2 ^ ℓ)) * ((‖eulerFactor q ψ‖ ^ 4 * ‖halfCot f ψ‖ ^ 4 : ℝ) : ℂ)

/-- The number `∑_{d ∣ f} φ(d) μ(f/d)` of primitive characters of level `f`. -/
private noncomputable def primCount (f : ℕ) : ℝ :=
  ∑ d ∈ f.divisors, (d.totient : ℝ) * (ArithmeticFunction.moebius (f / d) : ℝ)

/-- The local factor at a prime `p ∣ q` of the diagonal constant at level `f`. -/
private noncomputable def localRatio (p f : ℕ) : ℝ :=
  if p ∣ f then ((p : ℝ) - 1) ^ 3 * ((p : ℝ) + 1) ^ 3 / ((p : ℝ) ^ 4 * ((p : ℝ) ^ 2 + 1))
  else 2 * ((p : ℝ) - 1) ^ 3 * (3 * p + 1) / ((p : ℝ) ^ 2 * ((p : ℝ) ^ 2 + 1))

/-- The main term of `primSum q f ℓ`. -/
private noncomputable def primMain (q f ℓ : ℕ) : ℝ :=
  primCount f * (f : ℝ) ^ 4 * (3 * ℓ + 5) / (72 * 2 ^ (ℓ + 1)) *
    ∏ p ∈ q.primeFactors, localRatio p f

/-- Divisor bound: `d(n) ≤ C n^ε`. -/
private lemma card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 1 / ε ≤ K := exists_nat_ge (1 / ε)
  have hKε : 1 ≤ (K : ℝ) * ε := by
    rw [div_le_iff₀ hε] at hK
    linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set B : ℝ := max 1 (1 / (ε * Real.log 2)) with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB2 : 1 / (ε * Real.log 2) ≤ B := le_max_right _ _
  refine ⟨B ^ (2 ^ K), by positivity, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hloc : ∀ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ≤
      (if p < 2 ^ K then B else 1) * (p : ℝ) ^ ((n.factorization p : ℝ) * ε) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    set a := n.factorization p
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    split_ifs with hsmall
    · have h1 : 1 + (a : ℝ) * ε * Real.log 2 ≤ (2 : ℝ) ^ ((a : ℝ) * ε) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        have := Real.add_one_le_exp (Real.log 2 * ((a : ℝ) * ε))
        nlinarith [this]
      have h2 : (2 : ℝ) ^ ((a : ℝ) * ε) ≤ (p : ℝ) ^ ((a : ℝ) * ε) :=
        Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
      have h3 : (a : ℝ) + 1 ≤ B * (1 + (a : ℝ) * ε * Real.log 2) := by
        have hεl : 0 < ε * Real.log 2 := mul_pos hε hlog
        have key : (a : ℝ) ≤ B * ((a : ℝ) * ε * Real.log 2) := by
          have : (a : ℝ) = (1 / (ε * Real.log 2)) * ((a : ℝ) * ε * Real.log 2) := by
            field_simp
          calc (a : ℝ) = (1 / (ε * Real.log 2)) * ((a : ℝ) * ε * Real.log 2) := this
            _ ≤ B * ((a : ℝ) * ε * Real.log 2) := by
              apply mul_le_mul_of_nonneg_right hB2
              positivity
        nlinarith
      calc (a : ℝ) + 1 ≤ B * (1 + (a : ℝ) * ε * Real.log 2) := h3
        _ ≤ B * (p : ℝ) ^ ((a : ℝ) * ε) := by
          apply mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    · push Not at hsmall
      have hpK : (2 : ℝ) ^ K ≤ p := by exact_mod_cast hsmall
      have h1 : (a : ℝ) + 1 ≤ (2 : ℝ) ^ a := by
        have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) a
        norm_num at this
        linarith
      have h2 : (2 : ℝ) ^ a ≤ (p : ℝ) ^ ((a : ℝ) * ε) := by
        calc (2 : ℝ) ^ a = (2 : ℝ) ^ ((a : ℝ)) := (Real.rpow_natCast _ _).symm
          _ ≤ (2 : ℝ) ^ ((K : ℝ) * ((a : ℝ) * ε)) := by
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
              nlinarith
          _ = ((2 : ℝ) ^ K) ^ ((a : ℝ) * ε) := by
              rw [Real.rpow_mul (by norm_num)]
              norm_cast
          _ ≤ (p : ℝ) ^ ((a : ℝ) * ε) := Real.rpow_le_rpow (by positivity) hpK (by positivity)
      simpa using h1.trans h2
  have hprod : (n.divisors.card : ℝ) ≤ ∏ p ∈ n.primeFactors,
      (if p < 2 ^ K then B else 1) * (p : ℝ) ^ ((n.factorization p : ℝ) * ε) := by
    rw [Nat.card_divisors hn0]
    push_cast
    gcongr with p hp
    exact hloc p hp
  rw [Finset.prod_mul_distrib] at hprod
  have hsmallprod : ∏ p ∈ n.primeFactors, (if p < 2 ^ K then B else 1) ≤ B ^ (2 ^ K) := by
    rw [← Finset.prod_filter, Finset.prod_const]
    apply pow_le_pow_right₀ hB1
    calc (n.primeFactors.filter (· < 2 ^ K)).card ≤ (Finset.range (2 ^ K)).card :=
          card_le_card (fun p hp => by
            simp only [mem_filter] at hp
            exact mem_range.mpr hp.2)
      _ = 2 ^ K := card_range _
  have hnε : ∏ p ∈ n.primeFactors, (p : ℝ) ^ ((n.factorization p : ℝ) * ε) = (n : ℝ) ^ ε := by
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn0]
    push_cast
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  rw [hnε] at hprod
  calc (n.divisors.card : ℝ) ≤ (∏ p ∈ n.primeFactors, (if p < 2 ^ K then B else 1)) *
        (n : ℝ) ^ ε := hprod
    _ ≤ B ^ (2 ^ K) * (n : ℝ) ^ ε := by
        apply mul_le_mul_of_nonneg_right hsmallprod (by positivity)

private lemma sum_Icc_zmod {f : ℕ} [NeZero f] (F : ZMod f → ℂ) :
    ∑ c ∈ Icc 1 f, F (c : ZMod f) = ∑ x : ZMod f, F x := by
  have hf : 1 ≤ f := Nat.one_le_iff_ne_zero.mpr (NeZero.ne f)
  refine Finset.sum_nbij' (fun c => (c : ZMod f)) (fun x => if x = 0 then f else x.val)
    (by simp) (fun x _ => ?_) (fun c hc => ?_) (fun x _ => ?_) (fun _ _ => rfl)
  · by_cases hx : x = 0
    · simp [hx, hf]
    · have h1 : x.val ≠ 0 := (ZMod.val_ne_zero x).mpr hx
      have h2 := ZMod.val_lt x
      simp only [hx, ite_false, Finset.mem_Icc]
      omega
  · simp only [Finset.mem_Icc] at hc
    by_cases h0 : (c : ZMod f) = 0
    · simp only [h0, ite_true]
      obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff c f).mp h0
      rcases k with _ | _ | k
      · omega
      · omega
      · nlinarith
    · simp only [h0, ite_false]
      have hcf : c ≠ f := by
        intro hcf
        rw [hcf] at h0
        exact h0 (ZMod.natCast_self f)
      exact ZMod.val_cast_of_lt (by omega)
  · by_cases hx : x = 0
    · simp [hx]
    · simp [hx]

private lemma sum_Icc_char_eq_zero {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1) :
    ∑ c ∈ Icc 1 f, ψ c = 0 := by
  rw [sum_Icc_zmod (fun x => ψ x)]
  exact MulChar.sum_eq_zero_of_ne_one hψ

/-- Weighted sum over `m` periods. -/
private lemma wsum_periods {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1) (m : ℕ) :
    ∑ b ∈ Icc 1 (m * f), (b : ℂ) * ψ b = m * wsum f ψ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Icc 1 ((m + 1) * f) =
        Icc 1 (m * f) ∪ (Icc 1 f).map (addLeftEmbedding (m * f)) := by
      ext b
      simp only [mem_union, mem_Icc, mem_map, addLeftEmbedding_apply]
      constructor
      · intro hb
        by_cases h : b ≤ m * f
        · exact Or.inl ⟨hb.1, h⟩
        · refine Or.inr ⟨b - m * f, ⟨by omega, ?_⟩, by omega⟩
          have : b ≤ m * f + f := by nlinarith [hb.2]
          omega
      · rintro (hb | ⟨c, hc, rfl⟩)
        · exact ⟨hb.1, le_trans hb.2 (Nat.mul_le_mul_right _ (Nat.le_succ m))⟩
        · constructor
          · omega
          · nlinarith [hc.2]
    have hdisj : Disjoint (Icc 1 (m * f)) ((Icc 1 f).map (addLeftEmbedding (m * f))) := by
      rw [disjoint_left]
      intro b hb hb'
      simp only [mem_Icc, mem_map, addLeftEmbedding_apply] at hb hb'
      obtain ⟨c, hc, rfl⟩ := hb'
      omega
    rw [hsplit, sum_union hdisj, sum_map, ih]
    simp only [addLeftEmbedding_apply]
    have hper (c : ℕ) : ψ ((m * f + c : ℕ) : ZMod f) = ψ (c : ZMod f) := by
      congr 1
      push_cast
      simp
    simp_rw [hper]
    push_cast
    simp_rw [add_mul, sum_add_distrib, ← mul_sum, sum_Icc_char_eq_zero ψ hψ]
    unfold wsum
    ring

/-- `ψ` as an arithmetic function. -/
private noncomputable def charArith {f : ℕ} (ψ : DirichletCharacter ℂ f) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else ψ n, rfl⟩

private lemma charArith_isMultiplicative {f : ℕ} (ψ : DirichletCharacter ℂ f) :
    (charArith ψ).IsMultiplicative := by
  refine ⟨by simp [charArith], fun {m n} _ => ?_⟩
  simp only [charArith, ArithmeticFunction.coe_mk, mul_eq_zero]
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  simp [hm, hn, map_mul]

private lemma sum_moebius_mul_char {q f : ℕ} (hq : q ≠ 0) (ψ : DirichletCharacter ℂ f) :
    ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) * ψ d = eulerFactor q ψ := by
  unfold eulerFactor
  have h := (charArith_isMultiplicative ψ).prodPrimeFactors_one_sub (charArith ψ) hq
  have h1 : ∀ p ∈ q.primeFactors, charArith ψ p = ψ p := fun p hp => by
    simp [charArith, (Nat.prime_of_mem_primeFactors hp).ne_zero]
  have h2 : ∀ d ∈ q.divisors, charArith ψ d = ψ d := fun d hd => by
    simp [charArith, Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)]
  rw [prod_congr rfl (fun p hp => by rw [h1 p hp])] at h
  rw [h]
  exact sum_congr rfl fun d hd => by rw [h2 d hd]

private lemma coprime_indicator_eq_sum_moebius {q : ℕ} (hq : q ≠ 0) (a : ℕ) :
    (if a.Coprime q then (1 : ℂ) else 0) =
      ∑ d ∈ q.divisors with d ∣ a, (ArithmeticFunction.moebius d : ℂ) := by
  have hg : Nat.gcd a q ≠ 0 := Nat.gcd_ne_zero_right hq
  have hsets : q.divisors.filter (· ∣ a) = (Nat.gcd a q).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hdq, -⟩, hda⟩
      exact ⟨⟨hda, hdq⟩, hg⟩
    · rintro ⟨⟨hda, hdq⟩, -⟩
      exact ⟨⟨hdq, hq⟩, hda⟩
  rw [hsets]
  have := congrArg (fun F : ArithmeticFunction ℂ => F (Nat.gcd a q))
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
    ArithmeticFunction.intCoe_apply] at this
  rw [this]

private lemma sum_filter_dvd_Icc {q d : ℕ} (hd : d ∣ q) (hd0 : 0 < d) (F : ℕ → ℂ) :
    ∑ a ∈ (Icc 1 q).filter (d ∣ ·), F a = ∑ b ∈ Icc 1 (q / d), F (d * b) := by
  refine Finset.sum_nbij' (fun a => a / d) (fun b => d * b) (fun a ha => ?_) (fun b hb => ?_)
    (fun a ha => ?_) (fun b _ => ?_) (fun a ha => ?_)
  · simp only [mem_filter, mem_Icc] at ha
    obtain ⟨⟨h1, h2⟩, ⟨c, rfl⟩⟩ := ha
    simp only [mem_Icc]
    rw [Nat.mul_div_cancel_left c hd0]
    refine ⟨by rcases c with _ | c <;> simp_all, ?_⟩
    exact (Nat.le_div_iff_mul_le hd0).mpr (by linarith [mul_comm d c])
  · simp only [mem_Icc] at hb
    simp only [mem_filter, mem_Icc, dvd_mul_right, and_true]
    refine ⟨by nlinarith [hb.1], ?_⟩
    calc d * b ≤ d * (q / d) := Nat.mul_le_mul_left d hb.2
      _ = q := Nat.mul_div_cancel' hd
  · simp only [mem_filter] at ha
    exact Nat.mul_div_cancel' ha.2
  · exact Nat.mul_div_cancel_left b hd0
  · simp only [mem_filter] at ha
    rw [Nat.mul_div_cancel' ha.2]

/-- The weighted sum of a character in terms of the primitive character inducing it. -/
private lemma wsum_eq_conductor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.Odd) :
    wsum q χ = ((q : ℂ) / χ.conductor) * eulerFactor q χ.primitiveCharacter *
      wsum χ.conductor χ.primitiveCharacter := by
  set f := χ.conductor with hf
  set ψ := χ.primitiveCharacter with hψdef
  have hq : q ≠ 0 := NeZero.ne q
  have : NeZero f := ⟨χ.conductor_ne_zero⟩
  have hf0 : f ≠ 0 := NeZero.ne f
  have hfq : f ∣ q := χ.conductor_dvd_level
  have hχψ : DirichletCharacter.changeLevel hfq ψ = χ := χ.changeLevel_primitiveCharacter
  have hψ1 : ψ ≠ 1 := by
    intro h
    have h1 : χ = 1 := by rw [← hχψ, h, map_one]
    have h2 := hχ
    rw [DirichletCharacter.Odd, h1, MulChar.one_apply (isUnit_one.neg)] at h2
    norm_num at h2
  -- restrict to residues coprime to `q`
  have hA : wsum q χ = ∑ a ∈ Icc 1 q, ∑ d ∈ q.divisors with d ∣ a,
      (ArithmeticFunction.moebius d : ℂ) * ((a : ℂ) * ψ a) := by
    unfold wsum
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_mul, ← coprime_indicator_eq_sum_moebius hq a]
    split_ifs with hcop
    · rw [one_mul]
      congr 1
      have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hfq (a := (a : ℤ))
        (Nat.isCoprime_iff_coprime.mpr hcop)
      rw [hχψ] at h1
      simpa using h1
    · rw [zero_mul]
      have : ¬ IsUnit (a : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
      rw [MulChar.map_nonunit _ this, mul_zero]
  have hB : wsum q χ = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
      ∑ b ∈ Icc 1 (q / d), ((d * b : ℕ) : ℂ) * ψ (d * b : ℕ) := by
    rw [hA, sum_comm' (t' := q.divisors) (s' := fun d => (Icc 1 q).filter (d ∣ ·))]
    · refine sum_congr rfl fun d hd => ?_
      rw [← mul_sum]
      congr 1
      exact sum_filter_dvd_Icc (Nat.dvd_of_mem_divisors hd) (Nat.pos_of_mem_divisors hd) _
    · intro a d
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      tauto
  have hC : ∀ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
      ∑ b ∈ Icc 1 (q / d), ((d * b : ℕ) : ℂ) * ψ (d * b : ℕ) =
      (ArithmeticFunction.moebius d : ℂ) * ψ d * (((q : ℂ) / f) * wsum f ψ) := by
    intro d hd
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hsplit : ∑ b ∈ Icc 1 (q / d), ((d * b : ℕ) : ℂ) * ψ (d * b : ℕ) =
        (d : ℂ) * ψ d * ∑ b ∈ Icc 1 (q / d), (b : ℂ) * ψ b := by
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      push_cast
      rw [map_mul]
      ring
    rw [hsplit]
    by_cases hψd : ψ d = 0
    · simp [hψd]
    have hunit : IsUnit (d : ZMod f) := by
      by_contra h
      exact hψd (MulChar.map_nonunit _ h)
    have hcop : d.Coprime f := (ZMod.isUnit_iff_coprime d f).mp hunit
    have hfqd : f ∣ q / d := by
      have : f ∣ d * (q / d) := by rwa [Nat.mul_div_cancel' hdq]
      exact hcop.symm.dvd_of_dvd_mul_left this
    obtain ⟨m, hm⟩ := hfqd
    rw [hm, mul_comm f m, wsum_periods ψ hψ1 m]
    have hqd : q = d * (m * f) := by rw [mul_comm m f, ← hm, Nat.mul_div_cancel' hdq]
    have hcast : (d : ℂ) * (m : ℂ) = (q : ℂ) / f := by
      rw [eq_div_iff (Nat.cast_ne_zero.mpr hf0), hqd]
      push_cast
      ring
    calc (ArithmeticFunction.moebius d : ℂ) * ((d : ℂ) * ψ d * ((m : ℂ) * wsum f ψ))
        = (ArithmeticFunction.moebius d : ℂ) * ψ d * (((d : ℂ) * (m : ℂ)) * wsum f ψ) := by ring
      _ = _ := by rw [hcast]
  rw [hB, sum_congr rfl hC, ← sum_mul, sum_moebius_mul_char hq ψ]
  ring

private lemma sum_range_zmod {f : ℕ} [NeZero f] (F : ZMod f → ℂ) :
    ∑ c ∈ range f, F (c : ZMod f) = ∑ x : ZMod f, F x := by
  refine Finset.sum_nbij' (fun c => (c : ZMod f)) (fun x => x.val) (by simp)
    (fun x _ => by simpa using ZMod.val_lt x) (fun c hc => ?_) (fun x _ => by simp) (fun _ _ => rfl)
  exact ZMod.val_cast_of_lt (by simpa using hc)

private lemma alg_cot (u v : ℂ) (h3 : v * u = 1) (hvu : v - u ≠ 0) (hne : 1 - v ^ 2 ≠ 0) :
    1 - 1 / (1 - v ^ 2) = 1 / 2 + I / 2 * ((u + v) / 2 / ((v - u) * I / 2)) := by
  have hI : I ≠ 0 := I_ne_zero
  have e1 : I / 2 * ((u + v) / 2 / ((v - u) * I / 2)) = (u + v) / (2 * (v - u)) := by
    field_simp
  rw [e1]
  rw [div_add_div _ _ two_ne_zero (mul_ne_zero two_ne_zero hvu), one_sub_div hne,
    div_eq_div_iff hne (mul_ne_zero two_ne_zero (mul_ne_zero two_ne_zero hvu))]
  linear_combination (4 * v) * h3

/-- `1 - 1/(1 - e^{-2iθ})` in terms of `cot θ`. -/
private lemma one_sub_inv_one_sub_exp {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    1 - 1 / (1 - exp (-(2 * θ * I))) = 1 / 2 + I / 2 * (Real.cot θ : ℂ) := by
  have hs : Complex.sin θ ≠ 0 := by exact_mod_cast hθ
  have hcot : (Real.cot θ : ℂ) = Complex.cos θ / Complex.sin θ := by
    rw [Real.cot_eq_cos_div_sin]
    push_cast
    rfl
  have hsin : Complex.sin θ = (exp (-(θ * I)) - exp (θ * I)) * I / 2 := by
    rw [Complex.sin]
    ring_nf
  have hcos : Complex.cos θ = (exp (θ * I) + exp (-(θ * I))) / 2 := by
    rw [Complex.cos]
    ring_nf
  have h2 : exp (-(2 * θ * I)) = exp (-(θ * I)) ^ 2 := by
    rw [← exp_nat_mul]
    ring_nf
  have h3 : exp (-(θ * I)) * exp (θ * I) = 1 := by rw [← exp_add]; simp
  have hvu : exp (-(θ * I)) - exp (θ * I) ≠ 0 := by
    intro h
    apply hs
    rw [hsin, h]
    ring
  have hne : 1 - exp (-(θ * I)) ^ 2 ≠ 0 := by
    intro h
    apply hvu
    have h4 : exp (-(θ * I)) * (exp (-(θ * I)) - exp (θ * I)) = 0 := by
      linear_combination -h - h3
    rcases mul_eq_zero.mp h4 with h6 | h6
    · exact absurd h6 (exp_ne_zero _)
    · exact h6
  rw [hcot, hsin, hcos, h2]
  exact alg_cot _ _ h3 hvu hne

/-- The weighted exponential sum in terms of a cotangent. -/
private lemma sum_Icc_mul_exp_neg {f k : ℕ} (hf : 2 ≤ f) (hk1 : 1 ≤ k) (hkf : k < f) :
    ∑ a ∈ Icc 1 f, (a : ℂ) * exp (2 * Real.pi * I * (-(k * a : ℂ)) / f) =
      f * (1 / 2 + I / 2 * (Real.cot (Real.pi * k / f) : ℂ)) := by
  have hf0 : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsplit : Icc 1 f = insert f (Icc 1 (f - 1)) := by
    ext a
    simp only [mem_insert, mem_Icc]
    omega
  rw [hsplit, sum_insert (by simp only [mem_Icc]; omega),
    MetaMathlibExt.sum_mul_additive_character hf
    (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega))]
  have hfull : exp (2 * Real.pi * I * (-(k * f : ℂ)) / f) = 1 := by
    rw [show 2 * Real.pi * I * (-(k * f : ℂ)) / f = (-(k : ℤ) : ℂ) * (2 * Real.pi * I) by
      rw [div_eq_iff hf0]
      push_cast
      ring]
    have h := exp_int_mul_two_pi_mul_I (-(k : ℤ))
    push_cast at h ⊢
    exact h
  rw [hfull, mul_one]
  have hθ : Real.sin (Real.pi * k / f) ≠ 0 := by
    apply ne_of_gt
    apply Real.sin_pos_of_pos_of_lt_pi
    · have : (0 : ℝ) < k := by exact_mod_cast hk1
      positivity
    · rw [div_lt_iff₀ (by exact_mod_cast (show 0 < f by omega))]
      have : (k : ℝ) < f := by exact_mod_cast hkf
      nlinarith [Real.pi_pos]
  have key := one_sub_inv_one_sub_exp hθ
  have hw : exp (2 * Real.pi * I * (-(k : ℂ)) / f) =
      exp (-(2 * ((Real.pi * k / f : ℝ) : ℂ) * I)) := by
    congr 1
    push_cast
    ring
  rw [hw, ← key]
  ring

/-- Values of a primitive character through its Gauss sum. -/
private lemma char_eq_gauss_inversion {f : ℕ} [NeZero f] {ψ : DirichletCharacter ℂ f}
    (hψ : ψ.IsPrimitive) (a : ZMod f) :
    ψ a * gaussSum ψ⁻¹ ZMod.stdAddChar = ∑ x : ZMod f, ψ⁻¹ x * ZMod.stdAddChar (a * x) := by
  have h := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hψ.inv a
  rw [inv_inv] at h
  rw [← h, gaussSum]
  simp only [AddChar.mulShift_apply]

private lemma gaussSum_inv_ne_zero {f : ℕ} [NeZero f] {ψ : DirichletCharacter ℂ f}
    (hψ : ψ.IsPrimitive) :
    gaussSum ψ⁻¹ ZMod.stdAddChar ≠ 0 := by
  intro h
  have := DirichletCharacter.norm_gaussSum_stdAddChar hψ.inv
  rw [h, norm_zero] at this
  have hf : (0 : ℝ) < f := by exact_mod_cast NeZero.pos f
  have := Real.sqrt_pos.mpr hf
  linarith

private lemma cot_pi_sub' (x : ℝ) : Real.cot (Real.pi - x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

/-- The full cotangent sum of an odd character is twice the half sum. -/
private lemma sum_zmod_cot_eq_two_halfCot {f : ℕ} [NeZero f] (hodd : Odd f)
    {ψ : DirichletCharacter ℂ f}
    (hψ : ψ.Odd) :
    ∑ x : ZMod f, ψ x * (Real.cot (Real.pi * x.val / f) : ℂ) = 2 * halfCot f ψ := by
  have hS : ∑ x : ZMod f, ψ x * (Real.cot (Real.pi * x.val / f) : ℂ) =
      ∑ k ∈ range f, ψ k * (Real.cot (Real.pi * k / f) : ℂ) := by
    rw [← sum_range_zmod]
    refine sum_congr rfl fun k hk => ?_
    rw [ZMod.val_cast_of_lt (mem_range.mp hk)]
  rw [hS]
  obtain ⟨h, hf⟩ := hodd
  have hhalf : (f - 1) / 2 = h := by omega
  rw [halfCot, hhalf]
  have hrange : range f = insert 0 (Icc 1 h ∪ Icc (h + 1) (2 * h)) := by
    ext k
    simp only [mem_range, mem_insert, mem_union, mem_Icc]
    omega
  have hdisj : Disjoint (Icc 1 h) (Icc (h + 1) (2 * h)) := by
    rw [disjoint_left]
    intro k hk hk'
    simp only [mem_Icc] at hk hk'
    omega
  rw [hrange, sum_insert (by simp), sum_union hdisj]
  have h0 : ψ ((0 : ℕ) : ZMod f) * (Real.cot (Real.pi * ((0 : ℕ) : ℝ) / f) : ℂ) = 0 := by
    simp [Real.cot_eq_cos_div_sin]
  have hrefl : ∑ k ∈ Icc (h + 1) (2 * h), ψ k * (Real.cot (Real.pi * k / f) : ℂ) =
      ∑ k ∈ Icc 1 h, ψ k * (Real.cot (Real.pi * k / f) : ℂ) := by
    refine Finset.sum_nbij' (fun k => f - k) (fun k => f - k) (fun k hk => ?_) (fun k hk => ?_)
      (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_)
    · simp only [mem_Icc] at hk ⊢
      omega
    · simp only [mem_Icc] at hk ⊢
      omega
    · simp only [mem_Icc] at hk
      omega
    · simp only [mem_Icc] at hk
      omega
    · simp only [mem_Icc] at hk
      have hkf : k ≤ f := by omega
      have hcast : ((f - k : ℕ) : ZMod f) = -(k : ZMod f) := by
        rw [Nat.cast_sub hkf, ZMod.natCast_self, zero_sub]
      have hfR : (f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcot : Real.cot (Real.pi * ((f - k : ℕ) : ℝ) / f) = -Real.cot (Real.pi * k / f) := by
        rw [← cot_pi_sub']
        congr 1
        rw [Nat.cast_sub hkf]
        field_simp
      rw [hcast, hψ.eval_neg, hcot]
      push_cast
      ring
  rw [h0, hrefl, zero_add, ← two_mul]
  congr 1
  exact sum_congr rfl fun k _ => mul_comm _ _

private lemma inv_char_neg {f : ℕ} {ψ : DirichletCharacter ℂ f} (hψ : ψ.Odd) (x : ZMod f) :
    ψ⁻¹ (-x) = -ψ⁻¹ x := by
  rw [← MulChar.star_apply', ← MulChar.star_apply', hψ.eval_neg, star_neg]

private lemma stdAddChar_mul_neg {f : ℕ} [NeZero f] (a : ℕ) (x : ZMod f) :
    ZMod.stdAddChar ((a : ZMod f) * -x) = exp (2 * Real.pi * I * (-((x.val : ℂ) * a)) / f) := by
  have hx : ((a : ZMod f) * -x) = ((-((x.val * a : ℕ) : ℤ) : ℤ) : ZMod f) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  rw [hx, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

private lemma norm_wsum_pow_four_of_isPrimitive {f : ℕ} [NeZero f] (hfodd : Odd f)
    {ψ : DirichletCharacter ℂ f} (hψ : ψ.IsPrimitive) (hodd : ψ.Odd) :
    ‖wsum f ψ‖ ^ 4 = (f : ℝ) ^ 2 * ‖halfCot f ψ‖ ^ 4 := by
  set τ := gaussSum ψ⁻¹ ZMod.stdAddChar with hτdef
  have hτn : ‖τ‖ = Real.sqrt f := DirichletCharacter.norm_gaussSum_stdAddChar hψ.inv
  have hf1 : f ≠ 1 := by
    rintro rfl
    have h := hodd
    rw [DirichletCharacter.Odd] at h
    have : (-1 : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [this, map_one] at h
    norm_num at h
  have hf2 : 2 ≤ f := by
    have := NeZero.ne f
    omega
  have hψ1 : ψ⁻¹ ≠ 1 := by
    intro h
    have h1 : ψ = 1 := inv_eq_one.mp h
    have h2 := hodd
    rw [DirichletCharacter.Odd, h1, MulChar.one_apply (isUnit_one.neg)] at h2
    norm_num at h2
  have hnt : Nontrivial (ZMod f) := ZMod.nontrivial_iff.mpr hf1
  have hψ0 : ψ⁻¹ 0 = 0 := MulChar.map_nonunit _ not_isUnit_zero
  -- the weighted sum through the Gauss sum of `ψ⁻¹`
  have h1 : wsum f ψ * τ = ∑ x : ZMod f, ψ⁻¹ x *
      ∑ a ∈ Icc 1 f, (a : ℂ) * ZMod.stdAddChar ((a : ZMod f) * x) := by
    unfold wsum
    rw [sum_mul]
    simp_rw [mul_assoc, hτdef, char_eq_gauss_inversion hψ, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun a _ => by ring
  -- reflect `x ↦ -x`
  have h2 : ∑ x : ZMod f, ψ⁻¹ x * ∑ a ∈ Icc 1 f, (a : ℂ) * ZMod.stdAddChar ((a : ZMod f) * x) =
      -∑ x : ZMod f, ψ⁻¹ x * ∑ a ∈ Icc 1 f, (a : ℂ) *
        exp (2 * Real.pi * I * (-((x.val : ℂ) * a)) / f) := by
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.neg (ZMod f)) _ _ (fun x => ?_)
    simp only [Equiv.neg_apply, inv_char_neg hodd, ← stdAddChar_mul_neg, neg_neg]
    ring
  -- evaluate the inner sums
  have h3 : ∀ x : ZMod f, ψ⁻¹ x * ∑ a ∈ Icc 1 f, (a : ℂ) *
        exp (2 * Real.pi * I * (-((x.val : ℂ) * a)) / f) =
      ψ⁻¹ x * (f * (1 / 2 + I / 2 * (Real.cot (Real.pi * x.val / f) : ℂ))) := by
    intro x
    by_cases hx : x = 0
    · rw [hx, hψ0, zero_mul, zero_mul]
    · congr 1
      exact sum_Icc_mul_exp_neg hf2 (Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero x).mpr hx))
        (ZMod.val_lt x)
  simp_rw [h3] at h2
  have h4 : ∑ x : ZMod f, ψ⁻¹ x * (f * (1 / 2 + I / 2 * (Real.cot (Real.pi * x.val / f) : ℂ))) =
      I * f / 2 * ∑ x : ZMod f, ψ⁻¹ x * (Real.cot (Real.pi * x.val / f) : ℂ) := by
    have hz : ∑ x : ZMod f, ψ⁻¹ x = 0 := MulChar.sum_eq_zero_of_ne_one hψ1
    have : ∀ x : ZMod f, ψ⁻¹ x * (f * (1 / 2 + I / 2 * (Real.cot (Real.pi * x.val / f) : ℂ))) =
        f / 2 * ψ⁻¹ x + I * f / 2 * (ψ⁻¹ x * (Real.cot (Real.pi * x.val / f) : ℂ)) :=
      fun x => by ring
    simp_rw [this]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hz, mul_zero, zero_add]
  -- conjugate cotangent sum
  have h5 : ∑ x : ZMod f, ψ⁻¹ x * (Real.cot (Real.pi * x.val / f) : ℂ) =
      star (2 * halfCot f ψ) := by
    rw [← sum_zmod_cot_eq_two_halfCot hfodd hodd, star_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [star_mul', ← MulChar.star_apply', Complex.star_def, Complex.conj_ofReal]
  rw [h4, h5] at h2
  rw [h2] at h1
  -- take norms
  have hn : ‖wsum f ψ‖ * Real.sqrt f = f * ‖halfCot f ψ‖ := by
    rw [← hτn, ← norm_mul, h1, norm_neg, norm_mul, norm_star, norm_mul]
    have : ‖I * (f : ℂ) / 2‖ = f / 2 := by
      rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_natCast, one_mul]
      norm_num
    rw [this]
    norm_num
    ring
  have hfpos : (0 : ℝ) < f := by exact_mod_cast NeZero.pos f
  have hsq : Real.sqrt f ^ 2 = f := Real.sq_sqrt hfpos.le
  have hs0 : 0 < Real.sqrt f := Real.sqrt_pos.mpr hfpos
  have hw : ‖wsum f ψ‖ = Real.sqrt f * ‖halfCot f ψ‖ := by
    have : ‖wsum f ψ‖ * Real.sqrt f = Real.sqrt f * ‖halfCot f ψ‖ * Real.sqrt f := by
      rw [hn, show Real.sqrt f * ‖halfCot f ψ‖ * Real.sqrt f = Real.sqrt f ^ 2 * ‖halfCot f ψ‖ by
        ring, hsq]
    exact mul_right_cancel₀ hs0.ne' this
  rw [hw, mul_pow, show Real.sqrt f ^ 4 = (Real.sqrt f ^ 2) ^ 2 by ring, hsq]

/-- A character changed to a higher level is odd exactly when it was odd. -/
private lemma odd_changeLevel_iff {f q : ℕ} [NeZero q] (hfq : f ∣ q) (ψ : DirichletCharacter ℂ f) :
    (DirichletCharacter.changeLevel hfq ψ).Odd ↔ ψ.Odd := by
  have h := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hfq (a := (-1 : ℤ))
    (isCoprime_one_left.neg_left)
  simp only [Int.cast_neg, Int.cast_one] at h
  simp only [DirichletCharacter.Odd, h]

open Classical in
/-- A sum over the odd characters of level `q` as a sum over the primitive odd characters
inducing them. -/
private lemma sum_odd_eq_sum_conductor {q : ℕ} [NeZero q]
    (H : (f : ℕ) → DirichletCharacter ℂ f → ℂ) :
    ∑ χ : DirichletCharacter ℂ q with χ.Odd, H χ.conductor χ.primitiveCharacter =
      ∑ f ∈ q.divisors, ∑ ψ : DirichletCharacter ℂ f with ψ.IsPrimitive ∧ ψ.Odd, H f ψ := by
  have hq : q ≠ 0 := NeZero.ne q
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun χ : DirichletCharacter ℂ q => χ.conductor)
    (t := q.divisors) (fun χ _ => Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, hq⟩)]
  refine sum_congr rfl fun f hf => ?_
  have hfq : f ∣ q := Nat.dvd_of_mem_divisors hf
  symm
  refine Finset.sum_bij (fun ψ _ => DirichletCharacter.changeLevel hfq ψ) ?_ ?_ ?_ ?_
  · intro ψ hψ
    simp only [mem_filter, mem_univ, true_and] at hψ ⊢
    exact ⟨(odd_changeLevel_iff hfq ψ).mpr hψ.2,
      (DirichletCharacter.conductor_changeLevel ψ hfq).trans hψ.1⟩
  · intro a _ b _ h
    exact DirichletCharacter.changeLevel_injective hfq h
  · intro χ hχ
    simp only [mem_filter, mem_univ, true_and] at hχ
    obtain ⟨hodd, hcond⟩ := hχ
    have hft : χ.FactorsThrough f := by
      rw [← hcond]
      exact χ.factorsThrough_conductor
    have heq : χ = DirichletCharacter.changeLevel hfq hft.χ₀ := hft.eq_changeLevel
    refine ⟨hft.χ₀, ?_, heq.symm⟩
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rw [DirichletCharacter.isPrimitive_def]
      rw [← DirichletCharacter.conductor_changeLevel hft.χ₀ hfq, ← heq, hcond]
    · rw [← odd_changeLevel_iff hfq, ← heq]
      exact hodd
  · intro ψ hψ
    simp only [mem_filter, mem_univ, true_and] at hψ
    have h := (DirichletCharacter.equivPrimitiveInducer q hq).apply_symm_apply
      ⟨f, hfq, ψ, hψ.1⟩
    have key := congrArg (fun p : DirichletCharacter.PrimitiveInducer ℂ q => H p.level p.char) h
    exact key.symm

open Classical in
/-- The twisted fourth moment as a sum over the levels of the inducing primitive characters. -/
private lemma twisted_moment_eq_sum_primSum (ℓ : ℕ) {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q) :
    ∑ χ : DirichletCharacter ℂ q with χ.Odd,
        starRingEnd ℂ (χ (2 ^ ℓ)) * (‖∑ a ∈ Icc 1 q, (a : ℂ) * χ a‖ ^ 4 : ℝ) =
      ∑ f ∈ q.divisors, (((q : ℝ) / f) ^ 4 * (f : ℝ) ^ 2 : ℝ) * primSum q f ℓ := by
  have : NeZero q := ⟨by omega⟩
  let H : (f : ℕ) → DirichletCharacter ℂ f → ℂ := fun f ψ =>
    (((q : ℝ) / f) ^ 4 * (f : ℝ) ^ 2 : ℝ) * (starRingEnd ℂ (ψ (2 ^ ℓ)) *
      ((‖eulerFactor q ψ‖ ^ 4 * ‖halfCot f ψ‖ ^ 4 : ℝ) : ℂ))
  have hterm : ∀ χ : DirichletCharacter ℂ q, χ.Odd →
      starRingEnd ℂ (χ (2 ^ ℓ)) * (‖∑ a ∈ Icc 1 q, (a : ℂ) * χ a‖ ^ 4 : ℝ) =
        H χ.conductor χ.primitiveCharacter := by
    intro χ hχ
    have h2 : χ (2 ^ ℓ) = χ.primitiveCharacter (2 ^ ℓ) := by
      have hcop : IsCoprime ((2 ^ ℓ : ℕ) : ℤ) (q : ℤ) := by
        rw [Nat.isCoprime_iff_coprime]
        exact Nat.Coprime.pow_left ℓ (Nat.coprime_two_left.mpr hodd)
      have h := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ.primitiveCharacter
        χ.conductor_dvd_level hcop
      rw [χ.changeLevel_primitiveCharacter] at h
      simpa using h
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hfodd : Odd χ.conductor := hodd.of_dvd_nat χ.conductor_dvd_level
    have hψodd : χ.primitiveCharacter.Odd := by
      rw [← odd_changeLevel_iff χ.conductor_dvd_level, χ.changeLevel_primitiveCharacter]
      exact hχ
    have hn := norm_wsum_pow_four_of_isPrimitive hfodd χ.primitiveCharacter_isPrimitive hψodd
    change starRingEnd ℂ (χ (2 ^ ℓ)) * ((‖wsum q χ‖ ^ 4 : ℝ) : ℂ) = _
    rw [wsum_eq_conductor χ hχ, norm_mul, norm_mul, mul_pow, mul_pow, hn, h2]
    have hq' : ‖(q : ℂ) / χ.conductor‖ = (q : ℝ) / χ.conductor := by
      rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
    rw [hq']
    simp only [H]
    push_cast
    ring
  rw [sum_congr rfl (fun χ hχ => hterm χ (mem_filter.mp hχ).2), sum_odd_eq_sum_conductor H]
  refine sum_congr rfl fun f _ => ?_
  simp only [H, primSum]
  rw [mul_sum]

/-- The index pairs `(n, k)` with `n ∣ q` and `1 ≤ k ≤ (f - 1) / 2`. -/
private def idx (q f : ℕ) : Finset (ℕ × ℕ) :=
  q.divisors ×ˢ Icc 1 ((f - 1) / 2)

/-- The weight `μ(n) cot(π k / f)` of the index pair `(n, k)`. -/
private noncomputable def wt (f : ℕ) (j : ℕ × ℕ) : ℝ :=
  (ArithmeticFunction.moebius j.1 : ℝ) * Real.cot (Real.pi * j.2 / f)

open Classical in
/-- The congruence sum: quadruples of index pairs with arguments coprime to `f` and
`n₁k₁n₂k₂ ≡ σ 2^ℓ n₃k₃n₄k₄ (mod d)`. -/
private noncomputable def congSum (q f d ℓ : ℕ) (σ : ℤ) : ℝ :=
  ∑ i ∈ idx q f, ∑ j ∈ idx q f, ∑ k ∈ idx q f, ∑ l ∈ idx q f,
    if (i.1 * i.2 * (j.1 * j.2)).Coprime f ∧ (k.1 * k.2 * (l.1 * l.2)).Coprime f ∧
        (d : ℤ) ∣ ((i.1 * i.2 * (j.1 * j.2) : ℕ) : ℤ) -
          σ * ((2 ^ ℓ * (k.1 * k.2 * (l.1 * l.2)) : ℕ) : ℤ)
    then wt f i * wt f j * wt f k * wt f l else 0

open Classical in
/-- The diagonal sum: quadruples with `n₁k₁n₂k₂ = 2^ℓ n₃k₃n₄k₄`, arguments coprime to `f`. -/
private noncomputable def diagSum (q f ℓ : ℕ) : ℝ :=
  ∑ i ∈ idx q f, ∑ j ∈ idx q f, ∑ k ∈ idx q f, ∑ l ∈ idx q f,
    if (i.1 * i.2 * (j.1 * j.2)).Coprime f ∧ (k.1 * k.2 * (l.1 * l.2)).Coprime f ∧
        i.1 * i.2 * (j.1 * j.2) = 2 ^ ℓ * (k.1 * k.2 * (l.1 * l.2))
    then wt f i * wt f j * wt f k * wt f l else 0

/-- The diagonal constant at level `f`. -/
private noncomputable def diagConst (q f ℓ : ℕ) : ℝ :=
  Real.pi ^ 4 * (3 * ℓ + 5) / (72 * 2 ^ ℓ) * ∏ p ∈ q.primeFactors, localRatio p f

private lemma conj_char_eq {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) {b : ℤ}
    (hb : IsCoprime b d) :
    starRingEnd ℂ (χ b) = χ ((b : ZMod d)⁻¹) := by
  set u := ZMod.unitOfIsCoprime b hb
  have hu : (u : ZMod d) = (b : ZMod d) := ZMod.coe_unitOfIsCoprime b hb
  rw [← hu, ZMod.inv_coe_unit, ← Complex.star_def, MulChar.star_apply', MulChar.inv_apply,
    Ring.inverse_unit]

/-- Orthogonality for the characters of level `f` whose conductor divides `d`. -/
private lemma sum_conductor_dvd {f d : ℕ} [NeZero f] (hd : d ∣ f) {a b : ℤ} (ha : IsCoprime a f)
    (hb : IsCoprime b f) :
    ∑ ψ : DirichletCharacter ℂ f with ψ.conductor ∣ d, ψ a * starRingEnd ℂ (ψ b) =
      (d.totient : ℂ) * (if (d : ℤ) ∣ a - b then 1 else 0) := by
  have : NeZero d := ⟨fun h => by subst h; exact NeZero.ne f (Nat.eq_zero_of_zero_dvd hd)⟩
  have hdz : (d : ℤ) ∣ (f : ℤ) := Int.natCast_dvd_natCast.mpr hd
  have hda : IsCoprime a d := ha.of_isCoprime_of_dvd_right hdz
  have hdb : IsCoprime b d := hb.of_isCoprime_of_dvd_right hdz
  have hbu : IsUnit (b : ZMod d) := by
    have := (ZMod.unitOfIsCoprime b hdb).isUnit
    rwa [ZMod.coe_unitOfIsCoprime] at this
  -- the sum over the characters of level `d`
  have hd_sum : ∑ χ : DirichletCharacter ℂ d, χ a * starRingEnd ℂ (χ b) =
      (d.totient : ℂ) * (if (d : ℤ) ∣ a - b then 1 else 0) := by
    have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hbu (a : ZMod d)
    simp_rw [conj_char_eq _ hdb]
    rw [show ∑ χ : DirichletCharacter ℂ d, χ a * χ ((b : ZMod d)⁻¹) =
      ∑ χ : DirichletCharacter ℂ d, χ ((b : ZMod d)⁻¹) * χ a from
        sum_congr rfl fun χ _ => mul_comm _ _, h]
    have hiff : (b : ZMod d) = (a : ZMod d) ↔ (d : ℤ) ∣ a - b :=
      ZMod.intCast_eq_intCast_iff_dvd_sub b a d
    by_cases hdiv : (d : ℤ) ∣ a - b
    · simp [hiff.mpr hdiv, hdiv]
    · simp [mt hiff.mp hdiv, hdiv]
  rw [← hd_sum]
  symm
  refine Finset.sum_bij (fun χ _ => DirichletCharacter.changeLevel hd χ) ?_ ?_ ?_ ?_
  · intro χ _
    simp only [mem_filter, mem_univ, true_and]
    rw [DirichletCharacter.conductor_changeLevel χ hd]
    exact χ.conductor_dvd_level
  · intro χ₁ _ χ₂ _ h
    exact DirichletCharacter.changeLevel_injective hd h
  · intro ψ hψ
    simp only [mem_filter, mem_univ, true_and] at hψ
    have hft : ψ.FactorsThrough d := by
      rw [← DirichletCharacter.mem_conductorSet_iff] -- placeholder
      exact (DirichletCharacter.mem_conductorSet_iff_conductor_dvd ψ hd).mpr hψ
    exact ⟨hft.χ₀, mem_univ _, hft.eq_changeLevel.symm⟩
  · intro χ _
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hd ha,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hd hb]

private lemma sum_moebius_divisors_eq (m : ℕ) :
    ∑ e ∈ m.divisors, (ArithmeticFunction.moebius e : ℂ) = if m = 1 then 1 else 0 := by
  have := congrArg (fun F : ArithmeticFunction ℂ => F m)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
    ArithmeticFunction.intCoe_apply] using this

private lemma sum_moebius_conductor {f c : ℕ} (hf : f ≠ 0) (hc : c ∣ f) :
    ∑ d ∈ f.divisors, (if c ∣ d then (ArithmeticFunction.moebius (f / d) : ℂ) else 0) =
      if c = f then 1 else 0 := by
  have hc0 : c ≠ 0 := fun h => hf (Nat.eq_zero_of_zero_dvd (h ▸ hc))
  rw [← sum_filter]
  have : ∑ d ∈ f.divisors with c ∣ d, (ArithmeticFunction.moebius (f / d) : ℂ) =
      ∑ e ∈ (f / c).divisors, (ArithmeticFunction.moebius e : ℂ) := by
    refine Finset.sum_nbij' (fun d => f / d) (fun e => f / e) (fun d hd => ?_) (fun e he => ?_)
      (fun d hd => ?_) (fun e he => ?_) (fun _ _ => rfl)
    · simp only [mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨hdf, -⟩, hcd⟩ := hd
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdf (Nat.pos_of_ne_zero hf)
      have h1 : f = (f / d) * (d / c) * c := by
        rw [mul_assoc, Nat.div_mul_cancel hcd, Nat.div_mul_cancel hdf]
      have h2 : f / c = (f / d) * (d / c) :=
        Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hc0) h1
      refine ⟨⟨d / c, h2⟩, ?_⟩
      rw [h2]
      have : f / d ≠ 0 := (Nat.div_ne_zero_iff_of_dvd hdf).mpr ⟨hf, hd0.ne'⟩
      have : d / c ≠ 0 := (Nat.div_ne_zero_iff_of_dvd hcd).mpr ⟨hd0.ne', hc0⟩
      positivity
    · simp only [mem_filter, Nat.mem_divisors] at he ⊢
      obtain ⟨hef, -⟩ := he
      have hfc : f / c ∣ f := Nat.div_dvd_of_dvd hc
      have he_f : e ∣ f := hef.trans hfc
      refine ⟨⟨Nat.div_dvd_of_dvd he_f, hf⟩, ?_⟩
      refine ⟨(f / c) / e, ?_⟩
      have he0 : 0 < e := Nat.pos_of_dvd_of_pos hef
        (Nat.pos_of_ne_zero ((Nat.div_ne_zero_iff_of_dvd hc).mpr ⟨hf, hc0⟩))
      apply Nat.div_eq_of_eq_mul_left he0
      rw [mul_assoc, Nat.div_mul_cancel hef, Nat.mul_div_cancel' hc]
    · simp only [mem_filter, Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1 hf
    · simp only [Nat.mem_divisors] at he
      exact Nat.div_div_self (he.1.trans (Nat.div_dvd_of_dvd hc)) hf
  rw [this, sum_moebius_divisors_eq]
  congr 1
  apply propext
  constructor
  · intro h
    have := Nat.div_mul_cancel hc
    rw [h, one_mul] at this
    exact this
  · intro h
    rw [h, Nat.div_self (Nat.pos_of_ne_zero hf)]

open Classical in
private lemma sum_isPrimitive_eq {f : ℕ} [NeZero f] (G : DirichletCharacter ℂ f → ℂ) :
    ∑ ψ : DirichletCharacter ℂ f with ψ.IsPrimitive, G ψ =
      ∑ d ∈ f.divisors, (ArithmeticFunction.moebius (f / d) : ℂ) *
        ∑ ψ : DirichletCharacter ℂ f with ψ.conductor ∣ d, G ψ := by
  have hf : f ≠ 0 := NeZero.ne f
  simp_rw [mul_sum, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun ψ _ => ?_
  have h := sum_moebius_conductor hf ψ.conductor_dvd_level
  have : ∑ d ∈ f.divisors, (if ψ.conductor ∣ d then (ArithmeticFunction.moebius (f / d) : ℂ) * G ψ
      else 0) = (∑ d ∈ f.divisors, (if ψ.conductor ∣ d then
        (ArithmeticFunction.moebius (f / d) : ℂ) else 0)) * G ψ := by
    rw [sum_mul]
    exact sum_congr rfl fun d _ => by split_ifs <;> simp
  rw [this, h, DirichletCharacter.isPrimitive_def]
  split_ifs <;> simp

open Classical in
/-- Orthogonality over the primitive characters of level `f`. -/
private lemma sum_isPrimitive_orth {f : ℕ} [NeZero f] {a b : ℤ} (ha : IsCoprime a f)
    (hb : IsCoprime b f) :
    ∑ ψ : DirichletCharacter ℂ f with ψ.IsPrimitive, ψ a * starRingEnd ℂ (ψ b) =
      ∑ d ∈ f.divisors, (ArithmeticFunction.moebius (f / d) : ℂ) * ((d.totient : ℂ) *
        (if (d : ℤ) ∣ a - b then 1 else 0)) := by
  rw [sum_isPrimitive_eq]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_conductor_dvd (Nat.dvd_of_mem_divisors hd) ha hb]

private lemma char_neg_one_sq {f : ℕ} (ψ : DirichletCharacter ℂ f) :
    ψ (-1) = 1 ∨ ψ (-1) = -1 := by
  rcases ψ.even_or_odd with h | h
  · exact Or.inl h
  · exact Or.inr h

open Classical in
/-- Orthogonality over the primitive odd characters of level `f`. -/
private lemma sum_isPrimitive_odd_orth {f : ℕ} [NeZero f] (x y : ℕ) :
    ∑ ψ : DirichletCharacter ℂ f with ψ.IsPrimitive ∧ ψ.Odd, ψ x * starRingEnd ℂ (ψ y) =
      if x.Coprime f ∧ y.Coprime f then
        ((1 / 2 * ∑ d ∈ f.divisors, (d.totient : ℝ) * (ArithmeticFunction.moebius (f / d) : ℝ) *
          ((if (d : ℤ) ∣ (x : ℤ) - y then 1 else 0) - (if (d : ℤ) ∣ (x : ℤ) + y then 1 else 0)) :
            ℝ) : ℂ)
      else 0 := by
  split_ifs with hcop
  · obtain ⟨hx, hy⟩ := hcop
    have hxz : IsCoprime (x : ℤ) f := Nat.isCoprime_iff_coprime.mpr hx
    have hyz : IsCoprime (y : ℤ) f := Nat.isCoprime_iff_coprime.mpr hy
    have hnx : IsCoprime (-(x : ℤ)) f := hxz.neg_left
    -- odd characters through `(1 - ψ(-1)) / 2`
    have hodd : ∀ ψ : DirichletCharacter ℂ f, (if ψ.Odd then ψ x * starRingEnd ℂ (ψ y) else 0) =
        1 / 2 * (ψ x * starRingEnd ℂ (ψ y)) -
          1 / 2 * (ψ ((-(x : ℤ) : ℤ) : ZMod f) * starRingEnd ℂ (ψ y)) := by
      intro ψ
      have hneg : ψ ((-(x : ℤ) : ℤ) : ZMod f) = ψ (-1) * ψ x := by
        rw [← map_mul]
        push_cast
        ring_nf
      rw [hneg]
      rcases char_neg_one_sq ψ with h | h
      · have : ¬ ψ.Odd := by
          intro ho
          rw [DirichletCharacter.Odd, h] at ho
          norm_num at ho
        rw [ite_eq_right_iff.mpr (fun h0 => absurd h0 this), h]
        ring
      · have : ψ.Odd := h
        rw [ite_eq_left_iff.mpr (fun h0 => absurd this h0), h]
        ring
    rw [← Finset.filter_filter, Finset.sum_filter]
    simp_rw [hodd]
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
    have h1 := sum_isPrimitive_orth hxz hyz
    have h2 := sum_isPrimitive_orth hnx hyz
    simp only [Int.cast_natCast] at h1 h2
    rw [h1, h2]
    push_cast
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    have hdvd : ((d : ℤ) ∣ -(x : ℤ) - y) ↔ ((d : ℤ) ∣ (x : ℤ) + y) := by
      rw [show -(x : ℤ) - y = -((x : ℤ) + y) by ring, dvd_neg]
    by_cases h₁ : (d : ℤ) ∣ (x : ℤ) - y <;> by_cases h₂ : (d : ℤ) ∣ (x : ℤ) + y <;>
      simp [h₁, h₂, hdvd] <;> ring
  · refine sum_eq_zero fun ψ _ => ?_
    rcases not_and_or.mp hcop with h | h
    · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime]), zero_mul]
    · rw [MulChar.map_nonunit ψ (show ¬ IsUnit (y : ZMod f) by rwa [ZMod.isUnit_iff_coprime]),
        map_zero, mul_zero]

/-- Moving an outer sum inside four nested sums. -/
private lemma sum_comm4 {α β M : Type*} [AddCommMonoid M] (s : Finset α) (t : Finset β)
    (F : α → β → β → β → β → M) :
    ∑ a ∈ s, ∑ i ∈ t, ∑ j ∈ t, ∑ k ∈ t, ∑ l ∈ t, F a i j k l =
      ∑ i ∈ t, ∑ j ∈ t, ∑ k ∈ t, ∑ l ∈ t, ∑ a ∈ s, F a i j k l := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]

/-- Reversing the order of four nested sums. -/
private lemma sum_rev4 {β M : Type*} [AddCommMonoid M] (t : Finset β)
    (F : β → β → β → β → M) :
    ∑ i ∈ t, ∑ j ∈ t, ∑ k ∈ t, ∑ l ∈ t, F i j k l =
      ∑ l ∈ t, ∑ k ∈ t, ∑ j ∈ t, ∑ i ∈ t, F i j k l := by
  calc ∑ i ∈ t, ∑ j ∈ t, ∑ k ∈ t, ∑ l ∈ t, F i j k l
      = ∑ j ∈ t, ∑ i ∈ t, ∑ k ∈ t, ∑ l ∈ t, F i j k l := sum_comm
    _ = ∑ j ∈ t, ∑ k ∈ t, ∑ i ∈ t, ∑ l ∈ t, F i j k l :=
        sum_congr rfl fun j _ => sum_comm
    _ = ∑ j ∈ t, ∑ k ∈ t, ∑ l ∈ t, ∑ i ∈ t, F i j k l :=
        sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_comm
    _ = ∑ k ∈ t, ∑ j ∈ t, ∑ l ∈ t, ∑ i ∈ t, F i j k l := sum_comm
    _ = ∑ k ∈ t, ∑ l ∈ t, ∑ j ∈ t, ∑ i ∈ t, F i j k l :=
        sum_congr rfl fun k _ => sum_comm
    _ = ∑ l ∈ t, ∑ k ∈ t, ∑ j ∈ t, ∑ i ∈ t, F i j k l := sum_comm

/-- Orthogonality over the primitive odd characters turns `primSum` into congruence sums. -/
private lemma primSum_eq_congSum (ℓ : ℕ) {q f : ℕ} (hq : 3 ≤ q) (hodd : Odd q) (hfq : f ∣ q) :
    primSum q f ℓ = ((1 / 2 * ∑ d ∈ f.divisors, (d.totient : ℝ) *
      (ArithmeticFunction.moebius (f / d) : ℝ) * (congSum q f d ℓ 1 - congSum q f d ℓ (-1)) : ℝ)
        : ℂ) := by
  have hq0 : q ≠ 0 := by omega
  have : NeZero f := ⟨fun h => hq0 (Nat.eq_zero_of_zero_dvd (h ▸ hfq))⟩
  have hfodd : Odd f := hodd.of_dvd_nat hfq
  have h2f : (2 ^ ℓ).Coprime f := Nat.Coprime.pow_left ℓ (Nat.coprime_two_left.mpr hfodd)
  -- the product of the Euler factor and the cotangent sum as one weighted sum
  have hEH : ∀ ψ : DirichletCharacter ℂ f, eulerFactor q ψ * halfCot f ψ =
      ∑ i ∈ idx q f, (wt f i : ℂ) * ψ (i.1 * i.2 : ℕ) := by
    intro ψ
    rw [← sum_moebius_mul_char hq0 ψ, halfCot, sum_mul_sum, idx, sum_product]
    refine sum_congr rfl fun n _ => sum_congr rfl fun k _ => ?_
    simp only [wt]
    push_cast
    rw [map_mul]
    ring
  -- the twisted fourth power as a fourfold sum
  have hpow : ∀ ψ : DirichletCharacter ℂ f, starRingEnd ℂ (ψ (2 ^ ℓ)) *
      ((‖eulerFactor q ψ‖ ^ 4 * ‖halfCot f ψ‖ ^ 4 : ℝ) : ℂ) =
      ∑ i ∈ idx q f, ∑ j ∈ idx q f, ∑ k ∈ idx q f, ∑ l ∈ idx q f,
        ((wt f i * wt f j * wt f k * wt f l : ℝ) : ℂ) *
          (ψ (i.1 * i.2 * (j.1 * j.2) : ℕ) *
            starRingEnd ℂ (ψ (2 ^ ℓ * (k.1 * k.2 * (l.1 * l.2)) : ℕ))) := by
    intro ψ
    have hnorm : ((‖eulerFactor q ψ‖ ^ 4 * ‖halfCot f ψ‖ ^ 4 : ℝ) : ℂ) =
        (eulerFactor q ψ * halfCot f ψ) * (eulerFactor q ψ * halfCot f ψ) *
          (starRingEnd ℂ (eulerFactor q ψ * halfCot f ψ) *
            starRingEnd ℂ (eulerFactor q ψ * halfCot f ψ)) := by
      rw [← mul_pow, ← norm_mul]
      set S := eulerFactor q ψ * halfCot f ψ
      have h := Complex.mul_conj S
      rw [Complex.normSq_eq_norm_sq] at h
      have : ((‖S‖ ^ 4 : ℝ) : ℂ) = ((‖S‖ ^ 2 : ℝ) : ℂ) ^ 2 := by push_cast; ring
      rw [this, ← h]
      ring
    rw [hnorm, hEH ψ, map_sum]
    simp only [sum_mul, mul_sum]
    rw [sum_rev4 (idx q f) (fun i j k l => ((wt f i * wt f j * wt f k * wt f l : ℝ) : ℂ) *
      (ψ (i.1 * i.2 * (j.1 * j.2) : ℕ) *
        starRingEnd ℂ (ψ (2 ^ ℓ * (k.1 * k.2 * (l.1 * l.2)) : ℕ))))]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun d _ => ?_
    simp only [map_mul, Complex.conj_ofReal, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    push_cast
    ring
  -- orthogonality
  unfold primSum
  simp_rw [hpow]
  rw [sum_comm4]
  have hRHS : (1 / 2 * ∑ d ∈ f.divisors, (d.totient : ℝ) *
      (ArithmeticFunction.moebius (f / d) : ℝ) * (congSum q f d ℓ 1 - congSum q f d ℓ (-1)) : ℝ) =
      ∑ i ∈ idx q f, ∑ j ∈ idx q f, ∑ k ∈ idx q f, ∑ l ∈ idx q f,
        (if (i.1 * i.2 * (j.1 * j.2)).Coprime f ∧ (k.1 * k.2 * (l.1 * l.2)).Coprime f then
          wt f i * wt f j * wt f k * wt f l * (1 / 2 * ∑ d ∈ f.divisors, (d.totient : ℝ) *
            (ArithmeticFunction.moebius (f / d) : ℝ) *
              ((if (d : ℤ) ∣ ((i.1 * i.2 * (j.1 * j.2) : ℕ) : ℤ) -
                  ((2 ^ ℓ * (k.1 * k.2 * (l.1 * l.2)) : ℕ) : ℤ) then 1 else 0) -
                (if (d : ℤ) ∣ ((i.1 * i.2 * (j.1 * j.2) : ℕ) : ℤ) +
                  ((2 ^ ℓ * (k.1 * k.2 * (l.1 * l.2)) : ℕ) : ℤ) then 1 else 0)))
        else 0) := by
    unfold congSum
    simp only [← sum_sub_distrib, mul_sum]
    rw [sum_comm4]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => ?_
    by_cases hc : (i.1 * i.2 * (j.1 * j.2)).Coprime f ∧ (k.1 * k.2 * (l.1 * l.2)).Coprime f
    · rw [ite_eq_left hc]
      refine sum_congr rfl fun d _ => ?_
      simp only [and_iff_right hc.1, and_iff_right hc.2, one_mul, neg_one_mul, sub_neg_eq_add]
      split_ifs <;> ring
    · rw [ite_eq_right hc]
      refine sum_eq_zero fun d _ => ?_
      have h0 : ∀ P : Prop, ∀ _ : Decidable P,
          (if (i.1 * i.2 * (j.1 * j.2)).Coprime f ∧ (k.1 * k.2 * (l.1 * l.2)).Coprime f ∧ P
            then wt f i * wt f j * wt f k * wt f l else 0) = 0 := by
        intro P _
        rw [ite_eq_right]
        exact fun h => hc ⟨h.1, h.2.1⟩
      rw [h0, h0, sub_zero, mul_zero, mul_zero]
  rw [hRHS]
  simp only [Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => ?_
  rw [← mul_sum, sum_isPrimitive_odd_orth]
  have hcop : (2 ^ ℓ * (k.1 * k.2 * (l.1 * l.2))).Coprime f ↔
      (k.1 * k.2 * (l.1 * l.2)).Coprime f := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨fun h => h.2, fun h => ⟨h2f, h⟩⟩
  simp only [hcop]
  split_ifs
  · exact (Complex.ofReal_mul _ _).symm
  · rw [mul_zero, Complex.ofReal_zero]

/-- A set with at most one element in each block `[j d, (j + 1) d)` has small harmonic sum
above `L`. -/
private lemma sum_inv_sparse {S : Finset ℕ} {d X : ℕ} (hd : 1 ≤ d) (hS : S ⊆ Icc 1 X)
    (hsep : ∀ u ∈ S, ∀ u' ∈ S, u / d = u' / d → u = u') {L : ℝ} (hL : 1 ≤ L)
    (hLS : ∀ u ∈ S, L ≤ u) :
    ∑ u ∈ S, (1 : ℝ) / u ≤ 1 / L + (harmonic X : ℝ) / d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  -- split by whether the block index is zero
  rw [← sum_filter_add_sum_filter_not S (fun u => u / d = 0)]
  have h0 : ∑ u ∈ S.filter (fun u => u / d = 0), (1 : ℝ) / u ≤ 1 / L := by
    have hcard : (S.filter (fun u => u / d = 0)).card ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      simp only [mem_filter] at ha hb
      exact hsep a ha.1 b hb.1 (by rw [ha.2, hb.2])
    calc ∑ u ∈ S.filter (fun u => u / d = 0), (1 : ℝ) / u
        ≤ ∑ u ∈ S.filter (fun u => u / d = 0), 1 / L := by
          refine sum_le_sum fun u hu => ?_
          have := hLS u (mem_filter.mp hu).1
          exact one_div_le_one_div_of_le (by linarith) this
      _ = (S.filter (fun u => u / d = 0)).card * (1 / L) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 1 * (1 / L) := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 1 / L := one_mul _
  have h1 : ∑ u ∈ S.filter (fun u => ¬ u / d = 0), (1 : ℝ) / u ≤ (harmonic X : ℝ) / d := by
    -- inject into the block indices `1, …, X`
    calc ∑ u ∈ S.filter (fun u => ¬ u / d = 0), (1 : ℝ) / u
        ≤ ∑ u ∈ S.filter (fun u => ¬ u / d = 0), (1 : ℝ) / (d * (u / d : ℕ)) := by
          refine sum_le_sum fun u hu => ?_
          simp only [mem_filter] at hu
          have hj : 0 < u / d := Nat.pos_of_ne_zero hu.2
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast Nat.mul_div_le u d
      _ = ∑ j ∈ (S.filter (fun u => ¬ u / d = 0)).image (· / d), (1 : ℝ) / (d * j) := by
          rw [sum_image]
          intro a ha b hb hab
          exact hsep a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
      _ ≤ ∑ j ∈ Icc 1 X, (1 : ℝ) / (d * j) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro j hj
            simp only [mem_image, mem_filter] at hj
            obtain ⟨u, ⟨huS, hu0⟩, rfl⟩ := hj
            have := hS huS
            simp only [mem_Icc] at this ⊢
            exact ⟨Nat.pos_of_ne_zero hu0, (Nat.div_le_self u d).trans this.2⟩
          · intro j _ _
            positivity
      _ = (harmonic X : ℝ) / d := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum, sum_div]
          refine sum_congr rfl fun j _ => ?_
          push_cast
          field_simp
  linarith

/-- Grouping pairs `(k₁, k₂)` by their product. -/
private lemma sum_pairs_le {h : ℕ} (G : ℕ → ℝ) (hG : ∀ u, 0 ≤ G u) :
    ∑ k1 ∈ Icc 1 h, ∑ k2 ∈ Icc 1 h, G (k1 * k2) / ((k1 : ℝ) * k2) ≤
      ∑ u ∈ Icc 1 (h * h), (u.divisors.card : ℝ) * G u / u := by
  rw [← sum_product']
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 * x.2) (t := Icc 1 (h * h))
    (fun x hx => by
      simp only [mem_product, mem_Icc] at hx ⊢
      exact ⟨Nat.mul_le_mul hx.1.1 hx.2.1, Nat.mul_le_mul hx.1.2 hx.2.2⟩)]
  refine sum_le_sum fun u hu => ?_
  have hfib : ∑ x ∈ (Icc 1 h ×ˢ Icc 1 h).filter (fun x : ℕ × ℕ => x.1 * x.2 = u),
      G (x.1 * x.2) / ((x.1 : ℝ) * x.2) =
      ((Icc 1 h ×ˢ Icc 1 h).filter (fun x : ℕ × ℕ => x.1 * x.2 = u)).card * (G u / u) := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun x hx => ?_
    simp only [mem_filter] at hx
    rw [hx.2]
    push_cast
    rw [← Nat.cast_mul, hx.2]
    ring
  rw [hfib]
  have hcard : ((Icc 1 h ×ˢ Icc 1 h).filter (fun x : ℕ × ℕ => x.1 * x.2 = u)).card ≤
      u.divisors.card := by
    have hu0 : u ≠ 0 := by simp only [mem_Icc] at hu; omega
    apply card_le_card_of_injOn (fun x => x.1)
    · intro x hx
      have hx' := (mem_filter.mp (mem_coe.mp hx))
      change x.1 ∈ u.divisors
      rw [Nat.mem_divisors]
      exact ⟨⟨x.2, hx'.2.symm⟩, hu0⟩
    · intro x hx y hy hxy
      simp only [coe_filter, mem_product, mem_Icc] at hx hy
      simp only at hxy
      have h1 : x.1 ≠ 0 := by
        have := hx.1.1.1
        omega
      ext
      · exact hxy
      · have : x.1 * x.2 = x.1 * y.2 := by rw [hx.2, ← hy.2, hxy]
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h1) this
  have hGu : 0 ≤ G u / u := div_nonneg (hG u) (Nat.cast_nonneg u)
  calc (((Icc 1 h ×ˢ Icc 1 h).filter (fun x : ℕ × ℕ => x.1 * x.2 = u)).card : ℝ) * (G u / u)
      ≤ (u.divisors.card : ℝ) * (G u / u) := by
        apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hGu
    _ = (u.divisors.card : ℝ) * G u / u := by ring

/-- In one residue class (after a coprime multiplier) distinct elements lie in distinct blocks. -/
private lemma sep_of_dvd {A d u u' : ℕ} (hAd : Nat.Coprime A d) {c : ℤ}
    (hu : (d : ℤ) ∣ ((A * u : ℕ) : ℤ) - c) (hu' : (d : ℤ) ∣ ((A * u' : ℕ) : ℤ) - c)
    (hblk : u / d = u' / d) : u = u' := by
  have h1 : (d : ℤ) ∣ (A : ℤ) * ((u : ℤ) - u') := by
    have := dvd_sub hu hu'
    push_cast at this
    have e : (A : ℤ) * u - c - (A * u' - c) = A * (u - u') := by ring
    rwa [e] at this
  have hcop : IsCoprime (d : ℤ) (A : ℤ) := Nat.isCoprime_iff_coprime.mpr hAd.symm
  have h2 : (d : ℤ) ∣ (u : ℤ) - u' := hcop.dvd_of_dvd_mul_left h1
  have hmod : u % d = u' % d := by
    have h3 : (u : ℤ) % d = (u' : ℤ) % d := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      (Int.emod_eq_zero_of_dvd h2)
    exact_mod_cast h3
  rw [← Nat.div_add_mod u d, ← Nat.div_add_mod u' d, hblk, hmod]

/-- Off-diagonal congruence solutions are rare. -/
private lemma offdiag_count {A B d h : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hd : 1 ≤ d)
    (hAd : Nat.Coprime A d) (hBd : Nat.Coprime B d) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {T : ℝ} (hT0 : 0 ≤ T) (hT : ∀ u ∈ Icc 1 (h * h), (u.divisors.card : ℝ) ≤ T) :
    ∑ k1 ∈ Icc 1 h, ∑ k2 ∈ Icc 1 h, ∑ k3 ∈ Icc 1 h, ∑ k4 ∈ Icc 1 h,
      (if (d : ℤ) ∣ ((A * (k1 * k2) : ℕ) : ℤ) - σ * ((B * (k3 * k4) : ℕ) : ℤ) ∧
          ((A * (k1 * k2) : ℕ) : ℤ) ≠ σ * ((B * (k3 * k4) : ℕ) : ℤ)
        then (1 : ℝ) / ((k1 : ℝ) * k2 * k3 * k4) else 0) ≤
      T ^ 2 * (harmonic (h * h) : ℝ) * (2 * A + 2 * B + 2 * (harmonic (h * h) : ℝ)) / d := by
  classical
  set X := h * h with hX
  set H : ℝ := (harmonic X : ℝ) with hH
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hH0 : 0 ≤ H := by
    rw [hH, harmonic_eq_sum_Icc]
    push_cast
    positivity
  have hHsum : ∑ v ∈ Icc 1 X, (1 : ℝ) / v = H := by
    rw [hH, harmonic_eq_sum_Icc]
    push_cast
    exact sum_congr rfl fun v _ => one_div _
  -- the condition as a function of `u = k₁k₂` and `v = k₃k₄`
  let P : ℕ → ℕ → Prop := fun u v => (d : ℤ) ∣ ((A * u : ℕ) : ℤ) - σ * ((B * v : ℕ) : ℤ) ∧
      ((A * u : ℕ) : ℤ) ≠ σ * ((B * v : ℕ) : ℤ)
  let G : ℕ → ℕ → ℝ := fun u v => if P u v then 1 else 0
  have hG0 : ∀ u v, 0 ≤ G u v := fun u v => by
    simp only [G]
    split_ifs <;> norm_num
  -- one residue class at a time
  let G1 : ℕ → ℕ → ℝ := fun u v =>
    if (d : ℤ) ∣ ((A * u : ℕ) : ℤ) - σ * ((B * v : ℕ) : ℤ) ∧ d ≤ 2 * (A * u) then 1 else 0
  let G2 : ℕ → ℕ → ℝ := fun u v =>
    if (d : ℤ) ∣ ((A * u : ℕ) : ℤ) - σ * ((B * v : ℕ) : ℤ) ∧ d ≤ 2 * (B * v) then 1 else 0
  have hGsplit : ∀ u v, G u v ≤ G1 u v + G2 u v := by
    intro u v
    simp only [G, G1, G2]
    split_ifs with hP h1 h2 h2 <;> norm_num
    exfalso
    obtain ⟨hdvd, hne⟩ := hP
    have hz : ((A * u : ℕ) : ℤ) - σ * ((B * v : ℕ) : ℤ) ≠ 0 := sub_ne_zero.mpr hne
    have hle : (d : ℤ) ≤ |((A * u : ℕ) : ℤ) - σ * ((B * v : ℕ) : ℤ)| :=
      Int.le_of_dvd (abs_pos.mpr hz) ((dvd_abs _ _).mpr hdvd)
    have hx : (0 : ℤ) ≤ ((A * u : ℕ) : ℤ) := Nat.cast_nonneg _
    have hy : (0 : ℤ) ≤ ((B * v : ℕ) : ℤ) := Nat.cast_nonneg _
    have habs : |((A * u : ℕ) : ℤ) - σ * ((B * v : ℕ) : ℤ)| ≤
        ((A * u : ℕ) : ℤ) + ((B * v : ℕ) : ℤ) := by
      rcases hσ with rfl | rfl
      · rw [one_mul, abs_le]
        constructor <;> linarith
      · rw [neg_one_mul, sub_neg_eq_add, abs_of_nonneg (by linarith)]
    have h1' : ¬ (d ≤ 2 * (A * u)) := fun h => h1 ⟨hdvd, h⟩
    have h2' : ¬ (d ≤ 2 * (B * v)) := fun h => h2 ⟨hdvd, h⟩
    push Not at h1' h2'
    have : (d : ℤ) ≤ ((A * u : ℕ) : ℤ) + ((B * v : ℕ) : ℤ) := hle.trans habs
    omega
  -- a residue class above `d / (2a)`
  have hclass : ∀ (a : ℕ) (c : ℤ), 1 ≤ a → Nat.Coprime a d →
      ∑ u ∈ (Icc 1 X).filter (fun u => (d : ℤ) ∣ ((a * u : ℕ) : ℤ) - c ∧ d ≤ 2 * (a * u)),
        (1 : ℝ) / u ≤ (2 * a + H) / d := by
    intro a c ha had
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    set L : ℝ := max 1 (d / (2 * a))
    have hL1 : 1 ≤ L := le_max_left _ _
    have hsp := sum_inv_sparse (S := (Icc 1 X).filter (fun u => (d : ℤ) ∣ ((a * u : ℕ) : ℤ) - c ∧
        d ≤ 2 * (a * u))) (d := d) (X := X) hd (filter_subset _ _)
      (fun u hu u' hu' hblk => sep_of_dvd had (mem_filter.mp hu).2.1 (mem_filter.mp hu').2.1 hblk)
      hL1 (fun u hu => by
        obtain ⟨hu1, -, hu2⟩ := (mem_filter.mp hu)
        have hu1' : (1 : ℝ) ≤ u := by exact_mod_cast (mem_Icc.mp hu1).1
        apply max_le hu1'
        rw [div_le_iff₀ (by positivity)]
        have : (d : ℝ) ≤ 2 * (a * u) := by exact_mod_cast hu2
        linarith)
    have hLinv : 1 / L ≤ 2 * a / d := by
      by_cases hcase : (d : ℝ) / (2 * a) ≤ 1
      · have : L = 1 := max_eq_left hcase
        rw [this, div_one, le_div_iff₀ hdR]
        rw [div_le_iff₀ (by positivity)] at hcase
        linarith
      · push Not at hcase
        have : L = d / (2 * a) := max_eq_right hcase.le
        rw [this, one_div_div]
    calc _ ≤ 1 / L + H / d := hsp
      _ ≤ 2 * a / d + H / d := by linarith
      _ = (2 * a + H) / d := by ring
  -- Steps: group pairs, bound divisor counts, then the two classes
  have hterm : ∀ k1 k2 k3 k4 : ℕ,
      (if (d : ℤ) ∣ ((A * (k1 * k2) : ℕ) : ℤ) - σ * ((B * (k3 * k4) : ℕ) : ℤ) ∧
          ((A * (k1 * k2) : ℕ) : ℤ) ≠ σ * ((B * (k3 * k4) : ℕ) : ℤ)
        then (1 : ℝ) / ((k1 : ℝ) * k2 * k3 * k4) else 0) =
      (G (k1 * k2) (k3 * k4) / ((k3 : ℝ) * k4)) / ((k1 : ℝ) * k2) := by
    intro k1 k2 k3 k4
    simp only [G, P]
    split_ifs
    · rw [div_div, one_div, one_div]
      ring_nf
    · simp
  have hτ0 : ∀ u : ℕ, (0 : ℝ) ≤ (u.divisors.card : ℝ) := fun u => Nat.cast_nonneg _
  calc _ = ∑ k1 ∈ Icc 1 h, ∑ k2 ∈ Icc 1 h,
        (∑ k3 ∈ Icc 1 h, ∑ k4 ∈ Icc 1 h, G (k1 * k2) (k3 * k4) / ((k3 : ℝ) * k4)) /
          ((k1 : ℝ) * k2) := by
        refine sum_congr rfl fun k1 _ => sum_congr rfl fun k2 _ => ?_
        rw [sum_div]
        refine sum_congr rfl fun k3 _ => ?_
        rw [sum_div]
        exact sum_congr rfl fun k4 _ => hterm k1 k2 k3 k4
    _ ≤ ∑ k1 ∈ Icc 1 h, ∑ k2 ∈ Icc 1 h,
        (∑ v ∈ Icc 1 X, (v.divisors.card : ℝ) * G (k1 * k2) v / v) / ((k1 : ℝ) * k2) := by
        refine sum_le_sum fun k1 _ => sum_le_sum fun k2 _ => ?_
        exact div_le_div_of_nonneg_right (sum_pairs_le (G (k1 * k2)) (hG0 _)) (by positivity)
    _ ≤ ∑ u ∈ Icc 1 X, (u.divisors.card : ℝ) *
        (∑ v ∈ Icc 1 X, (v.divisors.card : ℝ) * G u v / v) / u :=
        sum_pairs_le (fun u => ∑ v ∈ Icc 1 X, (v.divisors.card : ℝ) * G u v / v)
          (fun u => sum_nonneg fun v _ => div_nonneg (mul_nonneg (hτ0 v) (hG0 u v))
            (Nat.cast_nonneg v))
    _ ≤ ∑ u ∈ Icc 1 X, ∑ v ∈ Icc 1 X, T ^ 2 * (G u v / ((u : ℝ) * v)) := by
        refine sum_le_sum fun u hu => ?_
        rw [mul_sum, sum_div]
        refine sum_le_sum fun v hv => ?_
        have h1 := hT u hu
        have h2 := hT v hv
        have hG := hG0 u v
        have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg u
        have hv : (0 : ℝ) ≤ v := Nat.cast_nonneg v
        rw [show (u.divisors.card : ℝ) * ((v.divisors.card : ℝ) * G u v / v) / u =
          ((u.divisors.card : ℝ) * v.divisors.card) * (G u v / (u * v)) by
            ring]
        apply mul_le_mul_of_nonneg_right _ (div_nonneg hG (mul_nonneg hu hv))
        rw [sq]
        exact mul_le_mul h1 h2 (hτ0 v) hT0
    _ ≤ ∑ u ∈ Icc 1 X, ∑ v ∈ Icc 1 X, T ^ 2 *
        (G1 u v / ((u : ℝ) * v) + G2 u v / ((u : ℝ) * v)) := by
        refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← add_div]
        exact div_le_div_of_nonneg_right (hGsplit u v) (by positivity)
    _ = T ^ 2 * ((∑ v ∈ Icc 1 X, (1 / (v : ℝ)) * ∑ u ∈ Icc 1 X, G1 u v / u) +
        ∑ u ∈ Icc 1 X, (1 / (u : ℝ)) * ∑ v ∈ Icc 1 X, G2 u v / v) := by
        simp only [mul_add, sum_add_distrib, ← mul_sum]
        congr 2
        · rw [sum_comm]
          refine sum_congr rfl fun v _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun u _ => ?_
          rw [div_mul_eq_div_div, mul_comm]
          ring
        · refine sum_congr rfl fun u _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun v _ => ?_
          ring
    _ ≤ T ^ 2 * ((∑ v ∈ Icc 1 X, (1 / (v : ℝ)) * ((2 * A + H) / d)) +
        ∑ u ∈ Icc 1 X, (1 / (u : ℝ)) * ((2 * B + H) / d)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add
        · refine sum_le_sum fun v _ => ?_
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have e : ∑ u ∈ Icc 1 X, G1 u v / u = ∑ u ∈ (Icc 1 X).filter (fun u =>
              (d : ℤ) ∣ ((A * u : ℕ) : ℤ) - σ * ((B * v : ℕ) : ℤ) ∧ d ≤ 2 * (A * u)),
                (1 : ℝ) / u := by
            rw [sum_filter]
            refine sum_congr rfl fun u _ => ?_
            simp only [G1]
            split_ifs <;> simp
          rw [e]
          exact hclass A _ hA hAd
        · refine sum_le_sum fun u _ => ?_
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have e : ∑ v ∈ Icc 1 X, G2 u v / v = ∑ v ∈ (Icc 1 X).filter (fun v =>
              (d : ℤ) ∣ ((B * v : ℕ) : ℤ) - σ * ((A * u : ℕ) : ℤ) ∧ d ≤ 2 * (B * v)),
                (1 : ℝ) / v := by
            rw [sum_filter]
            refine sum_congr rfl fun v _ => ?_
            simp only [G2]
            have hiff : (d : ℤ) ∣ ((A * u : ℕ) : ℤ) - σ * ((B * v : ℕ) : ℤ) ↔
                (d : ℤ) ∣ ((B * v : ℕ) : ℤ) - σ * ((A * u : ℕ) : ℤ) := by
              rcases hσ with rfl | rfl
              · simp only [one_mul]
                rw [← dvd_neg, neg_sub]
              · simp only [neg_one_mul, sub_neg_eq_add]
                rw [add_comm]
            simp only [hiff]
            split_ifs <;> simp
          rw [e]
          exact hclass B _ hB hBd
    _ = T ^ 2 * H * (2 * A + 2 * B + 2 * H) / d := by
        rw [← sum_mul, ← sum_mul, hHsum]
        ring

/-- `0 < cot x < 1 / x` on `(0, π/2)`. -/
private lemma cot_pos_lt_inv {x : ℝ} (h0 : 0 < x) (h1 : x < Real.pi / 2) :
    0 < Real.cot x ∧ Real.cot x < 1 / x := by
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1
  have hlt := Real.lt_tan h0 h1
  have hcot : Real.cot x = 1 / Real.tan x := by
    rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, one_div_div]
  rw [hcot]
  exact ⟨by positivity, one_div_lt_one_div_of_lt h0 hlt⟩

/-- `|cot(π k / f)| ≤ f / k` for `1 ≤ k ≤ (f - 1) / 2`. -/
private lemma abs_cot_le {f k : ℕ} (hk : 1 ≤ k) (hkf : k ≤ (f - 1) / 2) :
    |Real.cot (Real.pi * k / f)| ≤ f / k := by
  have hf : 3 ≤ f := by omega
  have hfR : (0 : ℝ) < f := by positivity
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have h2k : (2 * k : ℝ) < f := by
    have : 2 * k < f := by omega
    exact_mod_cast this
  have hx0 : 0 < Real.pi * k / f := by positivity
  have hx1 : Real.pi * k / f < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hfR two_pos]
    nlinarith [Real.pi_pos]
  obtain ⟨hpos, hlt⟩ := cot_pos_lt_inv hx0 hx1
  rw [abs_of_pos hpos]
  calc Real.cot (Real.pi * k / f) ≤ 1 / (Real.pi * k / f) := hlt.le
    _ = f / (Real.pi * k) := by rw [one_div_div]
    _ ≤ f / k := by
        apply div_le_div_of_nonneg_left hfR.le hkR
        nlinarith [Real.pi_gt_three]

/-- Reordering four sums over a product set. -/
private lemma sum_prod4 {M : Type*} [AddCommMonoid M] (D K : Finset ℕ)
    (Φ : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → M) :
    ∑ i ∈ D ×ˢ K, ∑ j ∈ D ×ˢ K, ∑ k ∈ D ×ˢ K, ∑ l ∈ D ×ˢ K, Φ i j k l =
      ∑ n1 ∈ D, ∑ n2 ∈ D, ∑ n3 ∈ D, ∑ n4 ∈ D, ∑ k1 ∈ K, ∑ k2 ∈ K, ∑ k3 ∈ K, ∑ k4 ∈ K,
        Φ (n1, k1) (n2, k2) (n3, k3) (n4, k4) := by
  simp only [sum_product]
  refine sum_congr rfl fun n1 _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n2 _ => ?_
  -- now: ∑ k1, ∑ k2, ∑ n3, ∑ k3, ∑ n4, ∑ k4
  have h1 : ∀ k1 k2 n3, ∑ k3 ∈ K, ∑ n4 ∈ D, ∑ k4 ∈ K, Φ (n1, k1) (n2, k2) (n3, k3) (n4, k4) =
      ∑ n4 ∈ D, ∑ k3 ∈ K, ∑ k4 ∈ K, Φ (n1, k1) (n2, k2) (n3, k3) (n4, k4) :=
    fun _ _ _ => sum_comm
  simp_rw [h1]
  calc ∑ k1 ∈ K, ∑ k2 ∈ K, ∑ n3 ∈ D, ∑ n4 ∈ D, ∑ k3 ∈ K, ∑ k4 ∈ K,
        Φ (n1, k1) (n2, k2) (n3, k3) (n4, k4)
      = ∑ k1 ∈ K, ∑ n3 ∈ D, ∑ k2 ∈ K, ∑ n4 ∈ D, ∑ k3 ∈ K, ∑ k4 ∈ K,
        Φ (n1, k1) (n2, k2) (n3, k3) (n4, k4) := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ n3 ∈ D, ∑ k1 ∈ K, ∑ k2 ∈ K, ∑ n4 ∈ D, ∑ k3 ∈ K, ∑ k4 ∈ K,
        Φ (n1, k1) (n2, k2) (n3, k3) (n4, k4) := sum_comm
    _ = ∑ n3 ∈ D, ∑ k1 ∈ K, ∑ n4 ∈ D, ∑ k2 ∈ K, ∑ k3 ∈ K, ∑ k4 ∈ K,
        Φ (n1, k1) (n2, k2) (n3, k3) (n4, k4) :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ n3 ∈ D, ∑ n4 ∈ D, ∑ k1 ∈ K, ∑ k2 ∈ K, ∑ k3 ∈ K, ∑ k4 ∈ K,
        Φ (n1, k1) (n2, k2) (n3, k3) (n4, k4) := sum_congr rfl fun _ _ => sum_comm

open Classical in
/-- The off-diagonal part of the congruence sums. -/
private noncomputable def offSum (q f d ℓ : ℕ) (σ : ℤ) : ℝ :=
  ∑ i ∈ idx q f, ∑ j ∈ idx q f, ∑ k ∈ idx q f, ∑ l ∈ idx q f,
    if (i.1 * i.2 * (j.1 * j.2)).Coprime f ∧ (k.1 * k.2 * (l.1 * l.2)).Coprime f ∧
        (d : ℤ) ∣ ((i.1 * i.2 * (j.1 * j.2) : ℕ) : ℤ) -
          σ * ((2 ^ ℓ * (k.1 * k.2 * (l.1 * l.2)) : ℕ) : ℤ) ∧
        ((i.1 * i.2 * (j.1 * j.2) : ℕ) : ℤ) ≠ σ * ((2 ^ ℓ * (k.1 * k.2 * (l.1 * l.2)) : ℕ) : ℤ)
    then wt f i * wt f j * wt f k * wt f l else 0

private lemma congSum_one_sub_diagSum (q f d ℓ : ℕ) :
    congSum q f d ℓ 1 - diagSum q f ℓ = offSum q f d ℓ 1 := by
  unfold congSum diagSum offSum
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => ?_
  simp only [one_mul]
  by_cases he : i.1 * i.2 * (j.1 * j.2) = 2 ^ ℓ * (k.1 * k.2 * (l.1 * l.2))
  · have hd : (d : ℤ) ∣ ((i.1 * i.2 * (j.1 * j.2) : ℕ) : ℤ) -
        ((2 ^ ℓ * (k.1 * k.2 * (l.1 * l.2)) : ℕ) : ℤ) := by rw [he, sub_self]; exact dvd_zero _
    by_cases hc : (i.1 * i.2 * (j.1 * j.2)).Coprime f ∧ (k.1 * k.2 * (l.1 * l.2)).Coprime f
    · rw [ite_eq_left ⟨hc.1, hc.2, hd⟩, ite_eq_left ⟨hc.1, hc.2, he⟩,
        ite_eq_right (fun h => h.2.2.2 (by rw [he])), sub_self]
    · rw [ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩), ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩),
        ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩), sub_self]
  · have hne : ((i.1 * i.2 * (j.1 * j.2) : ℕ) : ℤ) ≠
        ((2 ^ ℓ * (k.1 * k.2 * (l.1 * l.2)) : ℕ) : ℤ) := fun h => he (by exact_mod_cast h)
    rw [ite_eq_right (show ¬((i.1 * i.2 * (j.1 * j.2)).Coprime f ∧
      (k.1 * k.2 * (l.1 * l.2)).Coprime f ∧
      i.1 * i.2 * (j.1 * j.2) = 2 ^ ℓ * (k.1 * k.2 * (l.1 * l.2))) from
        fun h => he h.2.2), sub_zero]
    by_cases hc : (i.1 * i.2 * (j.1 * j.2)).Coprime f ∧ (k.1 * k.2 * (l.1 * l.2)).Coprime f ∧
        (d : ℤ) ∣ ((i.1 * i.2 * (j.1 * j.2) : ℕ) : ℤ) -
          ((2 ^ ℓ * (k.1 * k.2 * (l.1 * l.2)) : ℕ) : ℤ)
    · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hc.2.1, hc.2.2, hne⟩]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩)]

private lemma congSum_neg_one (q f d ℓ : ℕ) (hf : 3 ≤ f) :
    congSum q f d ℓ (-1) = offSum q f d ℓ (-1) := by
  unfold congSum offSum
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => ?_
  by_cases hc : (i.1 * i.2 * (j.1 * j.2)).Coprime f
  · have hx : i.1 * i.2 * (j.1 * j.2) ≠ 0 := by
      intro h0
      rw [h0, Nat.coprime_zero_left] at hc
      omega
    have hne : ((i.1 * i.2 * (j.1 * j.2) : ℕ) : ℤ) ≠
        (-1) * ((2 ^ ℓ * (k.1 * k.2 * (l.1 * l.2)) : ℕ) : ℤ) := by
      have h1 : (0 : ℤ) < ((i.1 * i.2 * (j.1 * j.2) : ℕ) : ℤ) := by
        exact_mod_cast Nat.pos_of_ne_zero hx
      have h2 : (0 : ℤ) ≤ ((2 ^ ℓ * (k.1 * k.2 * (l.1 * l.2)) : ℕ) : ℤ) := Nat.cast_nonneg _
      intro h
      linarith
    by_cases hc' : (k.1 * k.2 * (l.1 * l.2)).Coprime f ∧
        (d : ℤ) ∣ ((i.1 * i.2 * (j.1 * j.2) : ℕ) : ℤ) -
        (-1) * ((2 ^ ℓ * (k.1 * k.2 * (l.1 * l.2)) : ℕ) : ℤ)
    · rw [ite_eq_left ⟨hc, hc'.1, hc'.2⟩, ite_eq_left ⟨hc, hc'.1, hc'.2, hne⟩]
    · rw [ite_eq_right (fun h => hc' ⟨h.2.1, h.2.2⟩), ite_eq_right (fun h => hc' ⟨h.2.1, h.2.2.1⟩)]
  · rw [ite_eq_right (fun h => hc h.1), ite_eq_right (fun h => hc h.1)]

/-- `|μ(n) cot(π k / f)| ≤ f / k` on the index pairs. -/
private lemma abs_wt_le {q f : ℕ} {i : ℕ × ℕ} (hi : i ∈ idx q f) : |wt f i| ≤ f / i.2 := by
  simp only [idx, mem_product, mem_Icc] at hi
  rw [wt, abs_mul]
  have hμ : |(ArithmeticFunction.moebius i.1 : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hc := abs_cot_le (f := f) hi.2.1 hi.2.2
  calc |(ArithmeticFunction.moebius i.1 : ℝ)| * |Real.cot (Real.pi * i.2 / f)|
      ≤ 1 * (f / i.2) := mul_le_mul hμ hc (abs_nonneg _) zero_le_one
    _ = f / i.2 := one_mul _

/-- Absolute value of a fourfold sum. -/
private lemma abs_sum4_le {β : Type*} (t : Finset β) (F : β → β → β → β → ℝ) :
    |∑ i ∈ t, ∑ j ∈ t, ∑ k ∈ t, ∑ l ∈ t, F i j k l| ≤
      ∑ i ∈ t, ∑ j ∈ t, ∑ k ∈ t, ∑ l ∈ t, |F i j k l| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  exact abs_sum_le_sum_abs _ _

open Classical in
/-- The off-diagonal sums through the fourfold counts. -/
private lemma abs_offSum_le {q f d ℓ : ℕ} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hd : 1 ≤ d) (hdf : d ∣ f) (hfodd : Odd f) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : ∀ u ∈ Icc 1 ((f - 1) / 2 * ((f - 1) / 2)), (u.divisors.card : ℝ) ≤ T) :
    |offSum q f d ℓ σ| ≤ ∑ n1 ∈ q.divisors, ∑ n2 ∈ q.divisors, ∑ n3 ∈ q.divisors,
      ∑ n4 ∈ q.divisors, if (n1 * n2).Coprime f ∧ (n3 * n4).Coprime f then
        (f : ℝ) ^ 4 * (T ^ 2 * (harmonic ((f - 1) / 2 * ((f - 1) / 2)) : ℝ) *
          (2 * ((n1 * n2 : ℕ) : ℝ) + 2 * ((2 ^ ℓ * (n3 * n4) : ℕ) : ℝ) +
            2 * (harmonic ((f - 1) / 2 * ((f - 1) / 2)) : ℝ)) / d) else 0 := by
  set h := (f - 1) / 2
  have h2f : (2 ^ ℓ).Coprime f := Nat.Coprime.pow_left ℓ (Nat.coprime_two_left.mpr hfodd)
  -- the majorant of a term
  let Ψ : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℝ := fun i j k l =>
    if (i.1 * j.1).Coprime f ∧ (k.1 * l.1).Coprime f then
      (f : ℝ) ^ 4 * (if (d : ℤ) ∣ ((i.1 * j.1 * (i.2 * j.2) : ℕ) : ℤ) -
          σ * ((2 ^ ℓ * (k.1 * l.1) * (k.2 * l.2) : ℕ) : ℤ) ∧
          ((i.1 * j.1 * (i.2 * j.2) : ℕ) : ℤ) ≠ σ * ((2 ^ ℓ * (k.1 * l.1) * (k.2 * l.2) : ℕ) : ℤ)
        then (1 : ℝ) / ((i.2 : ℝ) * j.2 * k.2 * l.2) else 0) else 0
  have hterm : ∀ i ∈ idx q f, ∀ j ∈ idx q f, ∀ k ∈ idx q f, ∀ l ∈ idx q f,
      |(if (i.1 * i.2 * (j.1 * j.2)).Coprime f ∧ (k.1 * k.2 * (l.1 * l.2)).Coprime f ∧
          (d : ℤ) ∣ ((i.1 * i.2 * (j.1 * j.2) : ℕ) : ℤ) -
            σ * ((2 ^ ℓ * (k.1 * k.2 * (l.1 * l.2)) : ℕ) : ℤ) ∧
          ((i.1 * i.2 * (j.1 * j.2) : ℕ) : ℤ) ≠
            σ * ((2 ^ ℓ * (k.1 * k.2 * (l.1 * l.2)) : ℕ) : ℤ)
        then wt f i * wt f j * wt f k * wt f l else 0)| ≤ Ψ i j k l := by
    intro i hi j hj k hk l hl
    have ex : i.1 * i.2 * (j.1 * j.2) = i.1 * j.1 * (i.2 * j.2) := by ring
    have ey : 2 ^ ℓ * (k.1 * k.2 * (l.1 * l.2)) = 2 ^ ℓ * (k.1 * l.1) * (k.2 * l.2) := by ring
    have hΨ0 : 0 ≤ Ψ i j k l := by
      simp only [Ψ]
      split_ifs <;> positivity
    split_ifs with hc
    · obtain ⟨hc1, hc2, hD, hne⟩ := hc
      have hc1' : (i.1 * j.1).Coprime f :=
        Nat.Coprime.coprime_dvd_left ⟨i.2 * j.2, by rw [ex]⟩ hc1
      have hc2' : (k.1 * l.1).Coprime f :=
        Nat.Coprime.coprime_dvd_left ⟨k.2 * l.2, by ring⟩ hc2
      rw [ex, ey] at hD hne
      simp only [Ψ, ite_eq_left (And.intro hc1' hc2'), ite_eq_left (And.intro hD hne)]
      rw [abs_mul, abs_mul, abs_mul]
      have hi' := abs_wt_le hi
      have hj' := abs_wt_le hj
      have hk' := abs_wt_le hk
      have hl' := abs_wt_le hl
      calc |wt f i| * |wt f j| * |wt f k| * |wt f l|
          ≤ (f / i.2) * (f / j.2) * (f / k.2) * (f / l.2) := by
            gcongr
      _ = (f : ℝ) ^ 4 * (1 / ((i.2 : ℝ) * j.2 * k.2 * l.2)) := by ring
    · rw [abs_zero]
      exact hΨ0
  calc |offSum q f d ℓ σ| ≤ ∑ i ∈ idx q f, ∑ j ∈ idx q f, ∑ k ∈ idx q f, ∑ l ∈ idx q f,
        Ψ i j k l := by
        unfold offSum
        refine (abs_sum4_le _ _).trans ?_
        exact sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum fun k hk =>
          sum_le_sum fun l hl => hterm i hi j hj k hk l hl
    _ = _ := by
        rw [idx, sum_prod4]
    _ ≤ _ := by
        refine sum_le_sum fun n1 hn1 => sum_le_sum fun n2 hn2 => sum_le_sum fun n3 hn3 =>
          sum_le_sum fun n4 hn4 => ?_
        simp only [Ψ]
        split_ifs with hc
        · simp_rw [← mul_sum]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h1 : ∀ n ∈ q.divisors, 1 ≤ n := fun n hn => Nat.pos_of_mem_divisors hn
          have hA : 1 ≤ n1 * n2 := Nat.mul_le_mul (h1 n1 hn1) (h1 n2 hn2)
          have hB : 1 ≤ 2 ^ ℓ * (n3 * n4) :=
            Nat.mul_le_mul (Nat.one_le_two_pow) (Nat.mul_le_mul (h1 n3 hn3) (h1 n4 hn4))
          have hAd : (n1 * n2).Coprime d := hc.1.coprime_dvd_right hdf
          have hBd : (2 ^ ℓ * (n3 * n4)).Coprime d :=
            (Nat.Coprime.mul_left h2f hc.2).coprime_dvd_right hdf
          exact offdiag_count hA hB hd hAd hBd hσ hT0 hT
        · simp

/-- Outside the diagonal the congruence sums are small. -/
private lemma congSum_offDiag_bound (ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q f d : ℕ, 3 ≤ q → Odd q → f ∣ q → d ∣ f →
      |congSum q f d ℓ 1 - diagSum q f ℓ| ≤ C * (q : ℝ) ^ (2 + ε) * (f : ℝ) ^ 2 / d ∧
      |congSum q f d ℓ (-1)| ≤ C * (q : ℝ) ^ (2 + ε) * (f : ℝ) ^ 2 / d := by
  set η := ε / 16 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨C₁, hC₁, hdiv⟩ := card_divisors_le_rpow hη0
  set CH : ℝ := 1 + 2 / η with hCH
  have hCH0 : 0 ≤ CH := by positivity
  set C : ℝ := C₁ ^ 6 * CH * (2 + 2 ^ (ℓ + 1) + 2 * CH) with hC
  refine ⟨C, by positivity, fun q f d hq hodd hfq hdf => ?_⟩
  have hq0 : q ≠ 0 := by omega
  have hfodd : Odd f := hodd.of_dvd_nat hfq
  have hf0 : 0 < f := Nat.pos_of_dvd_of_pos hfq (by omega)
  have hd : 1 ≤ d := Nat.pos_of_dvd_of_pos hdf hf0
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hfR : (0 : ℝ) < f := by exact_mod_cast hf0
  have hfq' : (f : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (by omega) hfq
  by_cases hf3 : 3 ≤ f
  swap
  · -- level one: every sum is empty
    have hf1 : f = 1 := by
      obtain ⟨m, hm⟩ := hfodd
      omega
    subst hf1
    have hidx : idx q 1 = ∅ := by simp [idx]
    simp only [congSum, diagSum, hidx, sum_empty, sub_self, abs_zero]
    constructor <;> positivity
  rw [congSum_one_sub_diagSum, congSum_neg_one q f d ℓ hf3]
  -- the bound for both signs
  suffices key : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      |offSum q f d ℓ σ| ≤ C * (q : ℝ) ^ (2 + ε) * (f : ℝ) ^ 2 / d from
    ⟨key 1 (Or.inl rfl), key (-1) (Or.inr rfl)⟩
  intro σ hσ
  set h := (f - 1) / 2 with hh
  set T : ℝ := C₁ * (q : ℝ) ^ (2 * η) with hT
  have hT0 : 0 ≤ T := by positivity
  have hhq : ((h * h : ℕ) : ℝ) ≤ (q : ℝ) ^ (2 : ℕ) := by
    have h1 : h * h ≤ q * q := Nat.mul_le_mul (by omega) (by omega) |>.trans
      (Nat.mul_le_mul (Nat.le_of_dvd (by omega) hfq) (Nat.le_of_dvd (by omega) hfq))
    rw [sq]
    exact_mod_cast h1
  have hTbound : ∀ u ∈ Icc 1 (h * h), (u.divisors.card : ℝ) ≤ T := by
    intro u hu
    have hu1 := (mem_Icc.mp hu).1
    have hu2 := (mem_Icc.mp hu).2
    calc (u.divisors.card : ℝ) ≤ C₁ * (u : ℝ) ^ η := hdiv u hu1
      _ ≤ C₁ * ((q : ℝ) ^ (2 : ℕ)) ^ η := by
          gcongr
          exact (Nat.cast_le.mpr hu2).trans hhq
      _ = T := by
          rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
  have hbound := abs_offSum_le (q := q) (ℓ := ℓ) hσ hd hdf hfodd hT0 hTbound
  set H : ℝ := (harmonic (h * h) : ℝ) with hH
  have hH0 : 0 ≤ H := by
    rw [hH, harmonic_eq_sum_Icc]
    push_cast
    positivity
  have hHle : H ≤ CH * (q : ℝ) ^ η := by
    have h1 : H ≤ 1 + Real.log (h * h : ℕ) := by
      rw [hH]
      exact_mod_cast harmonic_le_one_add_log (h * h)
    have h2 : Real.log (h * h : ℕ) ≤ 2 * Real.log q := by
      by_cases h0 : h * h = 0
      · rw [h0, Nat.cast_zero, Real.log_zero]
        have := Real.log_nonneg hqR
        linarith
      · rw [← Real.log_rpow (by linarith : (0 : ℝ) < q)]
        apply Real.log_le_log (by positivity)
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact hhq
    have h3 : Real.log q ≤ (q : ℝ) ^ η / η := Real.log_le_rpow_div (by linarith) hη0
    have h4 : (1 : ℝ) ≤ (q : ℝ) ^ η := Real.one_le_rpow hqR hη0.le
    calc H ≤ 1 + 2 * ((q : ℝ) ^ η / η) := by linarith
      _ ≤ (q : ℝ) ^ η + 2 / η * (q : ℝ) ^ η := by
          have : 2 * ((q : ℝ) ^ η / η) = 2 / η * (q : ℝ) ^ η := by ring
          linarith
      _ = CH * (q : ℝ) ^ η := by rw [hCH]; ring
  -- every term of the outer sums
  set Q : ℝ := (q : ℝ) ^ 2 / (f : ℝ) ^ 2 with hQ
  set M : ℝ := (f : ℝ) ^ 4 * (T ^ 2 * H * ((2 + 2 ^ (ℓ + 1)) * Q + 2 * H) / d) with hM
  have hM0 : 0 ≤ M := by positivity
  have hsmall : ∀ n ∈ q.divisors, n.Coprime f → (n : ℝ) * f ≤ q := by
    intro n hn hcop
    exact_mod_cast Nat.le_of_dvd (by omega)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop (Nat.dvd_of_mem_divisors hn) hfq)
  have hpair : ∀ n ∈ q.divisors, ∀ n' ∈ q.divisors, (n * n').Coprime f →
      ((n * n' : ℕ) : ℝ) ≤ Q := by
    intro n hn n' hn' hcop
    have h1 := hsmall n hn (Nat.Coprime.coprime_mul_right hcop)
    have h2 := hsmall n' hn' (Nat.Coprime.coprime_mul_left hcop)
    rw [hQ, le_div_iff₀ (by positivity)]
    push_cast
    calc (n : ℝ) * n' * (f : ℝ) ^ 2 = ((n : ℝ) * f) * ((n' : ℝ) * f) := by ring
      _ ≤ (q : ℝ) * q := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (q : ℝ) ^ 2 := by ring
  have hterm : ∀ n1 ∈ q.divisors, ∀ n2 ∈ q.divisors, ∀ n3 ∈ q.divisors, ∀ n4 ∈ q.divisors,
      (if (n1 * n2).Coprime f ∧ (n3 * n4).Coprime f then
        (f : ℝ) ^ 4 * (T ^ 2 * H * (2 * ((n1 * n2 : ℕ) : ℝ) + 2 * ((2 ^ ℓ * (n3 * n4) : ℕ) : ℝ) +
          2 * H) / d) else 0) ≤ M := by
    intro n1 hn1 n2 hn2 n3 hn3 n4 hn4
    split_ifs with hc
    · have hA := hpair n1 hn1 n2 hn2 hc.1
      have hB := hpair n3 hn3 n4 hn4 hc.2
      have hB' : ((2 ^ ℓ * (n3 * n4) : ℕ) : ℝ) ≤ 2 ^ ℓ * Q := by
        push_cast
        push_cast at hB
        exact mul_le_mul_of_nonneg_left hB (by positivity)
      rw [hM]
      gcongr
      have : (2 : ℝ) ^ (ℓ + 1) = 2 * 2 ^ ℓ := by ring
      rw [this]
      nlinarith
    · exact hM0
  have hsum : |offSum q f d ℓ σ| ≤ (q.divisors.card : ℝ) ^ 4 * M := by
    refine hbound.trans ?_
    calc _ ≤ ∑ n1 ∈ q.divisors, ∑ n2 ∈ q.divisors, ∑ n3 ∈ q.divisors, ∑ n4 ∈ q.divisors, M :=
          sum_le_sum fun n1 hn1 => sum_le_sum fun n2 hn2 => sum_le_sum fun n3 hn3 =>
            sum_le_sum fun n4 hn4 => hterm n1 hn1 n2 hn2 n3 hn3 n4 hn4
      _ = (q.divisors.card : ℝ) ^ 4 * M := by
          simp only [sum_const, nsmul_eq_mul]
          ring
  -- the final arithmetic
  have hcard : (q.divisors.card : ℝ) ≤ C₁ * (q : ℝ) ^ η := hdiv q (by omega)
  have hqη : (1 : ℝ) ≤ (q : ℝ) ^ η := Real.one_le_rpow hqR hη0.le
  have hf4 : (f : ℝ) ^ 4 * Q = (f : ℝ) ^ 2 * (q : ℝ) ^ 2 := by
    rw [hQ]
    field_simp
  have hf4' : (f : ℝ) ^ 4 ≤ (f : ℝ) ^ 2 * (q : ℝ) ^ 2 := by
    have : (f : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by gcongr
    nlinarith [sq_nonneg (f : ℝ)]
  refine hsum.trans ?_
  calc (q.divisors.card : ℝ) ^ 4 * M
      ≤ (C₁ * (q : ℝ) ^ η) ^ 4 * ((f : ℝ) ^ 4 * ((C₁ * (q : ℝ) ^ (2 * η)) ^ 2 *
          (CH * (q : ℝ) ^ η) * ((2 + 2 ^ (ℓ + 1)) * Q + 2 * (CH * (q : ℝ) ^ η)) / d)) := by
        rw [hM, hT]
        gcongr
    _ = C₁ ^ 6 * CH * ((q : ℝ) ^ η) ^ 9 * ((2 + 2 ^ (ℓ + 1)) * ((f : ℝ) ^ 4 * Q) +
          2 * CH * (q : ℝ) ^ η * (f : ℝ) ^ 4) / d := by
        rw [show (q : ℝ) ^ (2 * η) = ((q : ℝ) ^ η) ^ 2 by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          ring_nf]
        ring
    _ ≤ C₁ ^ 6 * CH * ((q : ℝ) ^ η) ^ 10 * ((2 + 2 ^ (ℓ + 1)) * ((f : ℝ) ^ 2 * (q : ℝ) ^ 2) +
          2 * CH * ((f : ℝ) ^ 2 * (q : ℝ) ^ 2)) / d := by
        rw [hf4]
        apply div_le_div_of_nonneg_right _ hdR.le
        have hp9 : (0 : ℝ) ≤ ((q : ℝ) ^ η) ^ 9 := by positivity
        have h10 : ((q : ℝ) ^ η) ^ 10 = ((q : ℝ) ^ η) ^ 9 * (q : ℝ) ^ η := by ring
        rw [h10]
        have hA : 0 ≤ (2 + 2 ^ (ℓ + 1) : ℝ) * ((f : ℝ) ^ 2 * (q : ℝ) ^ 2) := by positivity
        have hB : (q : ℝ) ^ η * (f : ℝ) ^ 4 ≤ (q : ℝ) ^ η * ((f : ℝ) ^ 2 * (q : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hf4' (by positivity)
        have key : (2 + 2 ^ (ℓ + 1)) * ((f : ℝ) ^ 2 * (q : ℝ) ^ 2) +
            2 * CH * (q : ℝ) ^ η * (f : ℝ) ^ 4 ≤
            (q : ℝ) ^ η * ((2 + 2 ^ (ℓ + 1)) * ((f : ℝ) ^ 2 * (q : ℝ) ^ 2) +
              2 * CH * ((f : ℝ) ^ 2 * (q : ℝ) ^ 2)) := by
          nlinarith
        calc C₁ ^ 6 * CH * ((q : ℝ) ^ η) ^ 9 * ((2 + 2 ^ (ℓ + 1)) * ((f : ℝ) ^ 2 * (q : ℝ) ^ 2) +
              2 * CH * (q : ℝ) ^ η * (f : ℝ) ^ 4)
            ≤ C₁ ^ 6 * CH * ((q : ℝ) ^ η) ^ 9 * ((q : ℝ) ^ η * ((2 + 2 ^ (ℓ + 1)) *
              ((f : ℝ) ^ 2 * (q : ℝ) ^ 2) + 2 * CH * ((f : ℝ) ^ 2 * (q : ℝ) ^ 2))) := by
              gcongr
          _ = _ := by ring
    _ = C * (((q : ℝ) ^ η) ^ 10 * (q : ℝ) ^ 2) * (f : ℝ) ^ 2 / d := by
        rw [hC]
        ring
    _ ≤ C * (q : ℝ) ^ (2 + ε) * (f : ℝ) ^ 2 / d := by
        gcongr
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_add (by positivity)]
        apply Real.rpow_le_rpow_of_exponent_le hqR
        rw [hη]
        push_cast
        linarith

/-- The weight `μ(n) / k` of the index pair `(n, k)`. -/
private noncomputable def wt' (j : ℕ × ℕ) : ℝ :=
  (ArithmeticFunction.moebius j.1 : ℝ) / j.2

open Classical in
/-- The diagonal sum with the weights `μ(n) / k`. -/
private noncomputable def diagSum' (q f ℓ : ℕ) : ℝ :=
  ∑ i ∈ idx q f, ∑ j ∈ idx q f, ∑ k ∈ idx q f, ∑ l ∈ idx q f,
    if (i.1 * i.2 * (j.1 * j.2)).Coprime f ∧ (k.1 * k.2 * (l.1 * l.2)).Coprime f ∧
        i.1 * i.2 * (j.1 * j.2) = 2 ^ ℓ * (k.1 * k.2 * (l.1 * l.2))
    then wt' i * wt' j * wt' k * wt' l else 0

open Classical in
/-- The indicator of the integers coprime to `f`. -/
private noncomputable def gA (f : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≠ 0 ∧ n.Coprime f then 1 else 0, by simp⟩

open Classical in
/-- `μ(n) n` on the divisors of `q` coprime to `f`. -/
private noncomputable def hA (q f : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≠ 0 ∧ n ∣ q ∧ n.Coprime f then (ArithmeticFunction.moebius n : ℝ) * n else 0,
    by simp⟩

/-- The coefficients `A = g * g * h * h` of the diagonal series. -/
private noncomputable def coefA (q f : ℕ) : ArithmeticFunction ℝ :=
  gA f * gA f * hA q f * hA q f

/-- The terms of the diagonal series. -/
private noncomputable def diagTerm (q f ℓ m : ℕ) : ℝ :=
  coefA q f (2 ^ ℓ * m) * coefA q f m / (2 ^ ℓ * (m : ℝ) ^ 2)

/-- `|cot x - 1/x| ≤ 2x` on `(0, π/2)`. -/
private lemma abs_cot_sub_inv_le {x : ℝ} (h0 : 0 < x) (h1 : x < Real.pi / 2) :
    |Real.cot x - 1 / x| ≤ 2 * x := by
  obtain ⟨hpos, hlt⟩ := cot_pos_lt_inv h0 h1
  rw [abs_of_neg (by linarith), neg_sub]
  by_cases hx1 : 1 ≤ x
  · have : 1 / x ≤ 1 := by rw [div_le_one h0]; exact hx1
    linarith
  · push Not at hx1
    have hs := Real.sin_bound (x := x) (by rw [abs_of_pos h0]; exact hx1.le)
    have hc := Real.cos_bound (x := x) (by rw [abs_of_pos h0]; exact hx1.le)
    rw [abs_of_pos h0] at hs hc
    have hsin : 2 / Real.pi * x ≤ Real.sin x := Real.mul_le_sin h0.le h1.le
    have hsin0 : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
    have hcot : Real.cot x = Real.cos x / Real.sin x := Real.cot_eq_cos_div_sin x
    have hkey : 1 / x - Real.cot x = (Real.sin x - x * Real.cos x) / (x * Real.sin x) := by
      rw [hcot]
      field_simp
    rw [hkey, div_le_iff₀ (by positivity)]
    have habs1 := abs_le.mp hs
    have habs2 := abs_le.mp hc
    have hx4 : x ^ 4 ≤ x ^ 3 := pow_le_pow_of_le_one h0.le hx1.le (by norm_num)
    have hx5 : x ^ 5 ≤ x ^ 3 := pow_le_pow_of_le_one h0.le hx1.le (by norm_num)
    have hnum : Real.sin x - x * Real.cos x ≤ x ^ 3 / 2 := by
      nlinarith [habs1.2, habs2.1]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hden : x ^ 3 / 2 ≤ 2 * x * (x * Real.sin x) := by
      have : 2 / Real.pi * x ≥ x / 2 := by
        rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
        nlinarith
      nlinarith
    linarith

/-- Pairs `(k₃, k₄)` with `B k₃ k₄ = c`. -/
private lemma sum_fiber_inv_le (K : ℕ) {B c : ℕ} (hB : 1 ≤ B) (hc : 1 ≤ c) :
    ∑ k3 ∈ Icc 1 K, ∑ k4 ∈ Icc 1 K, (if B * (k3 * k4) = c then (1 : ℝ) / ((k3 : ℝ) * k4) else 0) ≤
      (c.divisors.card : ℝ) * B / c := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  rw [← sum_product']
  have hval : ∀ x ∈ Icc 1 K ×ˢ Icc 1 K, (if B * (x.1 * x.2) = c then (1 : ℝ) / ((x.1 : ℝ) * x.2)
      else 0) = if B * (x.1 * x.2) = c then (B : ℝ) / c else 0 := by
    intro x _
    split_ifs with h
    · have h' : (B : ℝ) * ((x.1 : ℝ) * x.2) = c := by exact_mod_cast h
      have hx : ((x.1 : ℝ) * x.2) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at h'
        linarith
      rw [eq_div_iff hcR.ne', ← h']
      field_simp
      exact div_self hx
    · rfl
  rw [sum_congr rfl hval, ← sum_filter, sum_const, nsmul_eq_mul]
  have hcard : ((Icc 1 K ×ˢ Icc 1 K).filter (fun x : ℕ × ℕ => B * (x.1 * x.2) = c)).card ≤
      c.divisors.card := by
    apply card_le_card_of_injOn (fun x => x.1)
    · intro x hx
      have hx' := mem_filter.mp (mem_coe.mp hx)
      change x.1 ∈ c.divisors
      rw [Nat.mem_divisors]
      exact ⟨⟨B * x.2, by rw [← hx'.2]; ring⟩, by omega⟩
    · intro x hx y hy hxy
      have hx' := mem_filter.mp (mem_coe.mp hx)
      have hy' := mem_filter.mp (mem_coe.mp hy)
      simp only at hxy
      have hx1 : 0 < x.1 := by
        have := (mem_Icc.mp (mem_product.mp hx'.1).1).1
        omega
      ext
      · exact hxy
      · have h1 : B * (x.1 * x.2) = B * (x.1 * y.2) := by rw [hx'.2, ← hy'.2, hxy]
        have h2 : x.1 * x.2 = x.1 * y.2 := Nat.eq_of_mul_eq_mul_left (by omega) h1
        exact Nat.eq_of_mul_eq_mul_left hx1 h2
  calc (((Icc 1 K ×ˢ Icc 1 K).filter (fun x : ℕ × ℕ => B * (x.1 * x.2) = c)).card : ℝ) *
        ((B : ℝ) / c) ≤ (c.divisors.card : ℝ) * ((B : ℝ) / c) := by
        gcongr
    _ = (c.divisors.card : ℝ) * B / c := by ring

private lemma sum_inv_sq_le (K : ℕ) : ∑ k ∈ Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (K + 1)
  have e : Icc 1 K = Ioo 0 (K + 1) := by
    ext k
    simp only [mem_Icc, mem_Ioo]
    omega
  rw [e]
  simp only [one_div]
  simpa using h

/-- One of the four terms of the diagonal cotangent error. -/
private lemma diag_term_bound {A B h : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : ∀ c ∈ Icc 1 (A * (h * h)), (c.divisors.card : ℝ) ≤ T) :
    ∑ k1 ∈ Icc 1 h, ∑ k2 ∈ Icc 1 h, ∑ k3 ∈ Icc 1 h, ∑ k4 ∈ Icc 1 h,
      (if A * (k1 * k2) = B * (k3 * k4) then (k1 : ℝ) / ((k2 : ℝ) * k3 * k4) else 0) ≤
        2 * h * T * B / A := by
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  calc _ = ∑ k1 ∈ Icc 1 h, ∑ k2 ∈ Icc 1 h, ((k1 : ℝ) / k2) *
        ∑ k3 ∈ Icc 1 h, ∑ k4 ∈ Icc 1 h,
          (if B * (k3 * k4) = A * (k1 * k2) then (1 : ℝ) / ((k3 : ℝ) * k4) else 0) := by
        refine sum_congr rfl fun k1 _ => sum_congr rfl fun k2 _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun k3 _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun k4 _ => ?_
        by_cases hc : A * (k1 * k2) = B * (k3 * k4)
        · rw [ite_eq_left hc, ite_eq_left hc.symm]
          field_simp
        · rw [ite_eq_right hc, ite_eq_right (Ne.symm hc), mul_zero]
    _ ≤ ∑ k1 ∈ Icc 1 h, ∑ k2 ∈ Icc 1 h, ((k1 : ℝ) / k2) * (T * B / (A * (k1 * k2) : ℕ)) := by
        refine sum_le_sum fun k1 hk1 => sum_le_sum fun k2 hk2 => ?_
        have h1 := (mem_Icc.mp hk1)
        have h2 := (mem_Icc.mp hk2)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hc1 : 1 ≤ A * (k1 * k2) := Nat.mul_le_mul hA (Nat.mul_le_mul h1.1 h2.1)
        refine (sum_fiber_inv_le h hB hc1).trans ?_
        have hcT := hT (A * (k1 * k2)) (mem_Icc.mpr ⟨hc1,
          Nat.mul_le_mul_left A (Nat.mul_le_mul h1.2 h2.2)⟩)
        gcongr
    _ = ∑ k1 ∈ Icc 1 h, ∑ k2 ∈ Icc 1 h, T * B / A * (1 / (k2 : ℝ) ^ 2) := by
        refine sum_congr rfl fun k1 hk1 => sum_congr rfl fun k2 hk2 => ?_
        have h1 : (0 : ℝ) < k1 := by exact_mod_cast (mem_Icc.mp hk1).1
        have h2 : (0 : ℝ) < k2 := by exact_mod_cast (mem_Icc.mp hk2).1
        push_cast
        field_simp
    _ = h * (T * B / A * ∑ k2 ∈ Icc 1 h, (1 / (k2 : ℝ) ^ 2)) := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul, ← mul_sum]
        simp
    _ ≤ h * (T * B / A * 2) := by
        gcongr
        exact sum_inv_sq_le h
    _ = 2 * h * T * B / A := by ring

/-- Swapping the two pairs of a fourfold sum. -/
private lemma sum_swap_pairs {M : Type*} [AddCommMonoid M] (t : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → M) :
    ∑ a ∈ t, ∑ b ∈ t, ∑ c ∈ t, ∑ d ∈ t, F a b c d =
      ∑ c ∈ t, ∑ d ∈ t, ∑ a ∈ t, ∑ b ∈ t, F a b c d := by
  calc ∑ a ∈ t, ∑ b ∈ t, ∑ c ∈ t, ∑ d ∈ t, F a b c d
      = ∑ a ∈ t, ∑ c ∈ t, ∑ b ∈ t, ∑ d ∈ t, F a b c d := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ c ∈ t, ∑ a ∈ t, ∑ b ∈ t, ∑ d ∈ t, F a b c d := sum_comm
    _ = ∑ c ∈ t, ∑ a ∈ t, ∑ d ∈ t, ∑ b ∈ t, F a b c d :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ c ∈ t, ∑ d ∈ t, ∑ a ∈ t, ∑ b ∈ t, F a b c d := sum_congr rfl fun _ _ => sum_comm

/-- The four terms of the diagonal cotangent error. -/
private lemma diag_err_k_bound {A B h : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : ∀ c ∈ Icc 1 ((A + B) * (h * h)), (c.divisors.card : ℝ) ≤ T) :
    ∑ k1 ∈ Icc 1 h, ∑ k2 ∈ Icc 1 h, ∑ k3 ∈ Icc 1 h, ∑ k4 ∈ Icc 1 h,
      (if A * (k1 * k2) = B * (k3 * k4) then
        (k1 : ℝ) / ((k2 : ℝ) * k3 * k4) + (k2 : ℝ) / ((k1 : ℝ) * k3 * k4) +
          (k3 : ℝ) / ((k4 : ℝ) * k1 * k2) + (k4 : ℝ) / ((k3 : ℝ) * k1 * k2) else 0) ≤
      4 * h * T * ((B : ℝ) / A + (A : ℝ) / B) := by
  have hTA : ∀ c ∈ Icc 1 (A * (h * h)), (c.divisors.card : ℝ) ≤ T := fun c hc =>
    hT c (mem_Icc.mpr ⟨(mem_Icc.mp hc).1, (mem_Icc.mp hc).2.trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right A B))⟩)
  have hTB : ∀ c ∈ Icc 1 (B * (h * h)), (c.divisors.card : ℝ) ≤ T := fun c hc =>
    hT c (mem_Icc.mpr ⟨(mem_Icc.mp hc).1, (mem_Icc.mp hc).2.trans
      (Nat.mul_le_mul_right _ (Nat.le_add_left B A))⟩)
  have e : ∀ k1 k2 k3 k4 : ℕ, (if A * (k1 * k2) = B * (k3 * k4) then
        (k1 : ℝ) / ((k2 : ℝ) * k3 * k4) + (k2 : ℝ) / ((k1 : ℝ) * k3 * k4) +
          (k3 : ℝ) / ((k4 : ℝ) * k1 * k2) + (k4 : ℝ) / ((k3 : ℝ) * k1 * k2) else 0) =
      (if A * (k1 * k2) = B * (k3 * k4) then (k1 : ℝ) / ((k2 : ℝ) * k3 * k4) else 0) +
      (if A * (k2 * k1) = B * (k3 * k4) then (k2 : ℝ) / ((k1 : ℝ) * k3 * k4) else 0) +
      (if B * (k3 * k4) = A * (k1 * k2) then (k3 : ℝ) / ((k4 : ℝ) * k1 * k2) else 0) +
      (if B * (k4 * k3) = A * (k1 * k2) then (k4 : ℝ) / ((k3 : ℝ) * k1 * k2) else 0) := by
    intro k1 k2 k3 k4
    rw [mul_comm k2 k1, mul_comm k4 k3]
    by_cases hc : A * (k1 * k2) = B * (k3 * k4)
    · simp only [hc, ite_true]
    · simp only [hc, Ne.symm hc, ite_false, add_zero]
  simp_rw [e, sum_add_distrib]
  have t1 := diag_term_bound hA hB hT0 hTA
  have t2 : ∑ k1 ∈ Icc 1 h, ∑ k2 ∈ Icc 1 h, ∑ k3 ∈ Icc 1 h, ∑ k4 ∈ Icc 1 h,
      (if A * (k2 * k1) = B * (k3 * k4) then (k2 : ℝ) / ((k1 : ℝ) * k3 * k4) else 0) ≤
        2 * h * T * B / A := by
    rw [sum_comm]
    exact diag_term_bound hA hB hT0 hTA
  have t3 : ∑ k1 ∈ Icc 1 h, ∑ k2 ∈ Icc 1 h, ∑ k3 ∈ Icc 1 h, ∑ k4 ∈ Icc 1 h,
      (if B * (k3 * k4) = A * (k1 * k2) then (k3 : ℝ) / ((k4 : ℝ) * k1 * k2) else 0) ≤
        2 * h * T * A / B := by
    rw [sum_swap_pairs]
    exact diag_term_bound hB hA hT0 hTB
  have t4 : ∑ k1 ∈ Icc 1 h, ∑ k2 ∈ Icc 1 h, ∑ k3 ∈ Icc 1 h, ∑ k4 ∈ Icc 1 h,
      (if B * (k4 * k3) = A * (k1 * k2) then (k4 : ℝ) / ((k3 : ℝ) * k1 * k2) else 0) ≤
        2 * h * T * A / B := by
    rw [sum_swap_pairs]
    rw [sum_comm]
    exact diag_term_bound hB hA hT0 hTB
  have : 2 * (h : ℝ) * T * B / A + 2 * h * T * B / A + 2 * h * T * A / B + 2 * h * T * A / B =
      4 * h * T * ((B : ℝ) / A + (A : ℝ) / B) := by ring
  linarith

/-- A product of four factors against another. -/
private lemma abs_prod4_sub_le {a1 a2 a3 a4 b1 b2 b3 b4 M1 M2 M3 M4 : ℝ}
    (ha2 : |a2| ≤ M2) (ha3 : |a3| ≤ M3) (ha4 : |a4| ≤ M4)
    (hb1 : |b1| ≤ M1) (hb2 : |b2| ≤ M2) (hb3 : |b3| ≤ M3) :
    |a1 * a2 * a3 * a4 - b1 * b2 * b3 * b4| ≤
      |a1 - b1| * M2 * M3 * M4 + M1 * |a2 - b2| * M3 * M4 + M1 * M2 * |a3 - b3| * M4 +
        M1 * M2 * M3 * |a4 - b4| := by
  have e : a1 * a2 * a3 * a4 - b1 * b2 * b3 * b4 = (a1 - b1) * a2 * a3 * a4 +
      b1 * (a2 - b2) * a3 * a4 + b1 * b2 * (a3 - b3) * a4 + b1 * b2 * b3 * (a4 - b4) := by ring
  rw [e]
  have hM1 : 0 ≤ M1 := (abs_nonneg _).trans hb1
  have hM2 : 0 ≤ M2 := (abs_nonneg _).trans hb2
  have hM3 : 0 ≤ M3 := (abs_nonneg _).trans hb3
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · rw [abs_mul, abs_mul, abs_mul]
    gcongr
  · rw [abs_mul, abs_mul, abs_mul]
    gcongr
  · rw [abs_mul, abs_mul, abs_mul]
    gcongr
  · rw [abs_mul, abs_mul, abs_mul]
    gcongr

/-- `|μ(n) cot(π k / f) - (f / π) μ(n) / k| ≤ 7 k / f` on the index pairs. -/
private lemma abs_wt_sub_le {q f : ℕ} {i : ℕ × ℕ} (hi : i ∈ idx q f) :
    |wt f i - (f : ℝ) / Real.pi * wt' i| ≤ 7 * i.2 / f := by
  simp only [idx, mem_product, mem_Icc] at hi
  have hf : 3 ≤ f := by omega
  have hfR : (0 : ℝ) < f := by positivity
  have hkR : (0 : ℝ) < i.2 := by exact_mod_cast hi.2.1
  have h2k : (2 * i.2 : ℝ) < f := by
    have : 2 * i.2 < f := by omega
    exact_mod_cast this
  have hx0 : 0 < Real.pi * i.2 / f := by positivity
  have hx1 : Real.pi * i.2 / f < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hfR two_pos]
    nlinarith [Real.pi_pos]
  have hc := abs_cot_sub_inv_le hx0 hx1
  have e : wt f i - (f : ℝ) / Real.pi * wt' i = (ArithmeticFunction.moebius i.1 : ℝ) *
      (Real.cot (Real.pi * i.2 / f) - 1 / (Real.pi * i.2 / f)) := by
    simp only [wt, wt']
    field_simp
  rw [e, abs_mul]
  have hμ : |(ArithmeticFunction.moebius i.1 : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  calc |(ArithmeticFunction.moebius i.1 : ℝ)| * |Real.cot (Real.pi * i.2 / f) -
        1 / (Real.pi * i.2 / f)| ≤ 1 * (2 * (Real.pi * i.2 / f)) :=
        mul_le_mul hμ hc (abs_nonneg _) zero_le_one
    _ ≤ 7 * i.2 / f := by
        rw [one_mul, ← mul_div_assoc, div_le_div_iff_of_pos_right hfR]
        nlinarith [Real.pi_lt_d2]

/-- `|(f / π) μ(n) / k| ≤ f / k`. -/
private lemma abs_wt'_le {q f : ℕ} {i : ℕ × ℕ} (hi : i ∈ idx q f) :
    |(f : ℝ) / Real.pi * wt' i| ≤ f / i.2 := by
  simp only [idx, mem_product, mem_Icc] at hi
  have hkR : (0 : ℝ) < i.2 := by exact_mod_cast hi.2.1
  have hμ : |(ArithmeticFunction.moebius i.1 : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  simp only [wt']
  rw [abs_mul, abs_div, abs_div, abs_of_pos Real.pi_pos, Nat.abs_cast, Nat.abs_cast]
  have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  calc (f : ℝ) / Real.pi * (|(ArithmeticFunction.moebius i.1 : ℝ)| / i.2)
      ≤ (f : ℝ) / 1 * (1 / i.2) := by
        gcongr
    _ = f / i.2 := by ring

private lemma gA_isMultiplicative (f : ℕ) : (gA f).IsMultiplicative := by
  refine ⟨by simp [gA], fun {m n} hmn => ?_⟩
  simp only [gA, ArithmeticFunction.coe_mk, Nat.coprime_mul_iff_left, mul_ne_zero_iff]
  split_ifs <;> first | (exfalso; tauto) | norm_num

private lemma hA_isMultiplicative (q f : ℕ) : (hA q f).IsMultiplicative := by
  refine ⟨by simp [hA], fun {m n} hmn => ?_⟩
  simp only [hA, ArithmeticFunction.coe_mk]
  have hdvd : m * n ∣ q ↔ m ∣ q ∧ n ∣ q :=
    ⟨fun h => ⟨(dvd_mul_right m n).trans h, (dvd_mul_left n m).trans h⟩,
      fun h => hmn.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases hm : m ≠ 0 ∧ m ∣ q ∧ m.Coprime f <;> by_cases hn : n ≠ 0 ∧ n ∣ q ∧ n.Coprime f
  · rw [ite_eq_left hm, ite_eq_left hn, ite_eq_left ⟨mul_ne_zero hm.1 hn.1,
      hdvd.mpr ⟨hm.2.1, hn.2.1⟩, Nat.Coprime.mul_left hm.2.2 hn.2.2⟩,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn]
    push_cast
    ring
  · rw [ite_eq_left hm, ite_eq_right hn, mul_zero, ite_eq_right]
    rintro ⟨h1, h2, h3⟩
    exact hn ⟨right_ne_zero_of_mul h1, (hdvd.mp h2).2, Nat.Coprime.coprime_mul_left h3⟩
  · rw [ite_eq_right hm, zero_mul, ite_eq_right]
    rintro ⟨h1, h2, h3⟩
    exact hm ⟨left_ne_zero_of_mul h1, (hdvd.mp h2).1, Nat.Coprime.coprime_mul_right h3⟩
  · rw [ite_eq_right hm, zero_mul, ite_eq_right]
    rintro ⟨h1, h2, h3⟩
    exact hm ⟨left_ne_zero_of_mul h1, (hdvd.mp h2).1, Nat.Coprime.coprime_mul_right h3⟩

private lemma coefA_isMultiplicative (q f : ℕ) : (coefA q f).IsMultiplicative :=
  (((gA_isMultiplicative f).mul (gA_isMultiplicative f)).mul (hA_isMultiplicative q f)).mul
    (hA_isMultiplicative q f)

/-- A Dirichlet convolution at a prime power. -/
private lemma mul_apply_prime_pow (F G : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (F * G) (p ^ e) = ∑ i ∈ range (e + 1), F (p ^ i) * G (p ^ (e - i)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => F a * G b),
    Nat.divisors_prime_pow hp, sum_map]
  refine sum_congr rfl fun i hi => ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (mem_range.mp hi)) hp.pos]

private lemma gA_prime_pow {f p : ℕ} (hp : p.Prime) (i : ℕ) :
    gA f (p ^ i) = if p ∣ f ∧ i ≠ 0 then 0 else 1 := by
  simp only [gA, ArithmeticFunction.coe_mk, ne_eq, pow_ne_zero i hp.ne_zero, not_false_eq_true,
    true_and]
  by_cases hi : i = 0
  · simp [hi]
  · have : (p ^ i).Coprime f ↔ ¬ p ∣ f := by
      rw [Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hi), hp.coprime_iff_not_dvd]
    by_cases hpf : p ∣ f
    · rw [ite_eq_right (by rw [this]; exact fun h => h hpf), ite_eq_left ⟨hpf, hi⟩]
    · rw [ite_eq_left (this.mpr hpf), ite_eq_right (fun h => hpf h.1)]

private lemma hA_prime_pow {q f p : ℕ} (hp : p.Prime) (i : ℕ) :
    hA q f (p ^ i) = if i = 0 then 1 else if i = 1 ∧ p ∣ q ∧ ¬ p ∣ f then -(p : ℝ) else 0 := by
  simp only [hA, ArithmeticFunction.coe_mk, ne_eq, pow_ne_zero i hp.ne_zero, not_false_eq_true,
    true_and]
  rcases i with _ | _ | i
  · simp
  · simp only [zero_add, pow_one, one_ne_zero, ite_false, true_and, hp.coprime_iff_not_dvd,
      ArithmeticFunction.moebius_apply_prime hp]
    split_ifs <;> push_cast <;> ring
  · have hμ : ArithmeticFunction.moebius (p ^ (i + 2)) = 0 :=
      ArithmeticFunction.moebius_apply_prime_pow hp (by omega) |>.trans (by simp)
    simp only [hμ, Int.cast_zero, zero_mul, ite_self, show i + 2 ≠ 0 by omega,
      show i + 2 ≠ 1 by omega, false_and, ite_false]

private lemma coefA_eq (q f : ℕ) : coefA q f = (gA f * gA f) * (hA q f * hA q f) := by
  rw [coefA, mul_assoc]

private lemma gg_prime_pow {f p : ℕ} (hp : p.Prime) (e : ℕ) :
    (gA f * gA f) (p ^ e) = if p ∣ f then (if e = 0 then 1 else 0) else (e + 1 : ℝ) := by
  rw [mul_apply_prime_pow _ _ hp]
  simp only [gA_prime_pow hp]
  by_cases hpf : p ∣ f
  · simp only [hpf, true_and, ite_true]
    rcases e with _ | e
    · simp
    · rw [ite_eq_right (by omega)]
      refine sum_eq_zero fun i hi => ?_
      by_cases hi0 : i = 0
      · simp [hi0]
      · simp [hi0]
  · simp only [hpf, false_and, ite_false, mul_one, sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring

private lemma hh_prime_pow {q f p : ℕ} (hp : p.Prime) (e : ℕ) :
    (hA q f * hA q f) (p ^ e) = if p ∣ q ∧ ¬ p ∣ f then
      ((if e = 0 then 1 else 0) - (if e = 1 then 2 * (p : ℝ) else 0) +
        (if e = 2 then (p : ℝ) ^ 2 else 0)) else (if e = 0 then 1 else 0) := by
  rw [mul_apply_prime_pow _ _ hp]
  simp only [hA_prime_pow hp]
  rcases e with _ | _ | _ | e
  · simp
  · simp only [sum_range_succ, sum_range_zero]
    split_ifs <;> simp_all
    ring
  · simp only [sum_range_succ, sum_range_zero]
    split_ifs <;> simp_all
    ring
  · have hr : (if e + 3 = 0 then (1 : ℝ) else 0) = 0 := ite_eq_right (by omega)
    have hz : ∑ i ∈ range (e + 3 + 1), (if i = 0 then (1 : ℝ) else
        if i = 1 ∧ p ∣ q ∧ ¬ p ∣ f then -(p : ℝ) else 0) *
        (if e + 3 - i = 0 then 1 else if e + 3 - i = 1 ∧ p ∣ q ∧ ¬ p ∣ f then -(p : ℝ) else 0)
          = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
      by_cases h0 : i = 0
      · rw [ite_eq_right (show ¬ (e + 3 - i = 0) by omega), ite_eq_right (show ¬ (e + 3 - i = 1 ∧
          p ∣ q ∧ ¬ p ∣ f) by omega), mul_zero]
      · by_cases h1 : i = 1
        · rw [ite_eq_right (show ¬ (e + 3 - i = 0) by omega), ite_eq_right (show ¬ (e + 3 - i = 1 ∧
            p ∣ q ∧ ¬ p ∣ f) by omega), mul_zero]
        · rw [ite_eq_right h0, ite_eq_right (show ¬ (i = 1 ∧ p ∣ q ∧ ¬ p ∣ f) by tauto), zero_mul]
    rw [hz]
    split_ifs <;> simp_all

private lemma sum_range_mul_ind (e c : ℕ) (hc : c ≤ e) :
    ∑ i ∈ range (e + 1), ((i : ℝ) + 1) * (if e - i = c then 1 else 0) = (e - c : ℕ) + 1 := by
  rw [sum_eq_single (e - c)]
  · rw [ite_eq_left (by omega), mul_one]
  · intro i hi hne
    rw [ite_eq_right (by have := Nat.lt_succ_iff.mp (mem_range.mp hi); omega), mul_zero]
  · intro h
    exact absurd (mem_range.mpr (by omega)) h

private lemma coefA_prime_pow_of_not_dvd {q f p : ℕ} (hp : p.Prime) (hfq : f ∣ q) (hpq : ¬ p ∣ q)
    (e : ℕ) : coefA q f (p ^ e) = e + 1 := by
  have hpf : ¬ p ∣ f := fun h => hpq (h.trans hfq)
  rw [coefA_eq, mul_apply_prime_pow _ _ hp]
  simp only [gg_prime_pow hp, hh_prime_pow hp, hpf, hpq, false_and, ite_false]
  rw [sum_eq_single e]
  · simp
  · intro i hi hne
    rw [ite_eq_right (by have := Nat.lt_succ_iff.mp (mem_range.mp hi); omega), mul_zero]
  · intro h
    exact absurd (mem_range.mpr (by omega)) h

private lemma coefA_prime_pow_of_dvd_f {q f p : ℕ} (hp : p.Prime) (hpf : p ∣ f) (e : ℕ) :
    coefA q f (p ^ e) = if e = 0 then 1 else 0 := by
  rw [coefA_eq, mul_apply_prime_pow _ _ hp]
  simp only [gg_prime_pow hp, hh_prime_pow hp, hpf, not_true_eq_false, and_false, ite_false,
    ite_true]
  rcases e with _ | e
  · simp
  · rw [ite_eq_right (by omega)]
    refine sum_eq_zero fun i hi => ?_
    by_cases h0 : i = 0
    · simp [h0]
    · simp [h0]

private lemma coefA_prime_pow_of_dvd_q {q f p : ℕ} (hp : p.Prime) (hpq : p ∣ q) (hpf : ¬ p ∣ f)
    {e : ℕ} (he : 1 ≤ e) :
    coefA q f (p ^ e) = (1 - (p : ℝ)) ^ 2 * e + (1 - (p : ℝ) ^ 2) := by
  rw [coefA_eq, mul_apply_prime_pow _ _ hp]
  simp only [gg_prime_pow hp, hh_prime_pow hp, hpf, hpq, not_false_eq_true, and_self, ite_true,
    ite_false]
  have e1 : ∀ i ∈ range (e + 1), ((i : ℝ) + 1) * ((if e - i = 0 then 1 else 0) -
      (if e - i = 1 then 2 * (p : ℝ) else 0) + (if e - i = 2 then (p : ℝ) ^ 2 else 0)) =
      ((i : ℝ) + 1) * (if e - i = 0 then 1 else 0) -
        2 * p * (((i : ℝ) + 1) * (if e - i = 1 then 1 else 0)) +
        (p : ℝ) ^ 2 * (((i : ℝ) + 1) * (if e - i = 2 then 1 else 0)) := by
    intro i _
    split_ifs <;> ring
  rw [sum_congr rfl e1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    sum_range_mul_ind e 0 (by omega), sum_range_mul_ind e 1 he]
  rcases Nat.lt_or_ge e 2 with h2 | h2
  · have he1 : e = 1 := by omega
    subst he1
    have hz : ∑ i ∈ range (1 + 1), ((i : ℝ) + 1) * (if 1 - i = 2 then 1 else 0) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      rw [ite_eq_right (by omega), mul_zero]
    rw [hz]
    push_cast
    ring
  · rw [sum_range_mul_ind e 2 h2]
    push_cast [show 1 ≤ e by omega, h2, Nat.sub_zero]
    ring

/-- A quadratic polynomial times a geometric sequence. -/
private lemma hasSum_quad_geom {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (a b c : ℝ) :
    HasSum (fun e : ℕ => (a * (e : ℝ) ^ 2 + b * e + c) * r ^ e)
      (a * (r * (1 + r) / (1 - r) ^ 3) + b * (r / (1 - r) ^ 2) + c / (1 - r)) := by
  have hr : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have h1r : (1 - r) ≠ 0 := by linarith
  have g0 : HasSum (fun e : ℕ => r ^ e) (1 / (1 - r)) := by
    rw [one_div]; exact hasSum_geometric_of_lt_one h0 h1
  have g1 : HasSum (fun e : ℕ => (e : ℝ) * r ^ e) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hr
  have g2' := hasSum_choose_mul_geometric_of_norm_lt_one' (R := ℝ) 2 hr
  have g2 : HasSum (fun e : ℕ => (e : ℝ) ^ 2 * r ^ e) (r * (1 + r) / (1 - r) ^ 3) := by
    have hc : ∀ e : ℕ, (((e + 2).choose 2 : ℕ) : ℝ) = ((e : ℝ) + 2) * (e + 1) / 2 := by
      intro e
      rw [Nat.cast_choose_two]
      push_cast
      ring
    have := ((g2'.mul_left 2).sub (g1.mul_left 3)).sub (g0.mul_left 2)
    convert this using 1
    · funext e
      rw [hc]
      ring
    · rw [Ring.inverse_eq_inv, inv_pow]
      field_simp
      ring
  convert ((g2.mul_left a).add (g1.mul_left b)).add (g0.mul_left c) using 1
  · funext e
    ring
  · ring

/-- The normalised diagonal terms. -/
private noncomputable def dnorm (q f ℓ m : ℕ) : ℝ :=
  coefA q f (2 ^ ℓ * m) * coefA q f m / ((ℓ + 1) * (m : ℝ) ^ 2)

private lemma coprime_two_pow_of_odd {m : ℕ} (hm : ¬ 2 ∣ m) (ℓ : ℕ) : m.Coprime (2 ^ ℓ) :=
  Nat.Coprime.pow_right ℓ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm).symm

private lemma dnorm_mul_of_odd {q f ℓ m n : ℕ} (hodd : Odd q) (hfq : f ∣ q) (hmn : m.Coprime n)
    (hm : ¬ 2 ∣ m) : dnorm q f ℓ (m * n) = dnorm q f ℓ m * dnorm q f ℓ n := by
  have hA := coefA_isMultiplicative q f
  have h2q : ¬ 2 ∣ q := fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
  have hA2 : coefA q f (2 ^ ℓ) = ℓ + 1 := coefA_prime_pow_of_not_dvd Nat.prime_two hfq h2q ℓ
  have hm2 := coprime_two_pow_of_odd hm ℓ
  have e1 : coefA q f (2 ^ ℓ * (m * n)) = coefA q f m * coefA q f (2 ^ ℓ * n) := by
    rw [show 2 ^ ℓ * (m * n) = m * (2 ^ ℓ * n) by ring]
    exact hA.map_mul_of_coprime (Nat.Coprime.mul_right hm2 hmn)
  have e2 : coefA q f (m * n) = coefA q f m * coefA q f n := hA.map_mul_of_coprime hmn
  have e3 : coefA q f (2 ^ ℓ * m) = (ℓ + 1) * coefA q f m := by
    rw [hA.map_mul_of_coprime hm2.symm, hA2]
  unfold dnorm
  rw [e1, e2, e3]
  have hl : ((ℓ : ℝ) + 1) ≠ 0 := by positivity
  by_cases hm0 : m = 0
  · subst hm0
    simp
  by_cases hn0 : n = 0
  · subst hn0
    simp
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  push_cast
  field_simp

private lemma dnorm_mul {q f ℓ m n : ℕ} (hodd : Odd q) (hfq : f ∣ q) (hmn : m.Coprime n) :
    dnorm q f ℓ (m * n) = dnorm q f ℓ m * dnorm q f ℓ n := by
  by_cases hm : 2 ∣ m
  · have hn : ¬ 2 ∣ n := fun hn => by
      have := Nat.dvd_gcd hm hn
      rw [hmn] at this
      omega
    rw [mul_comm m n, mul_comm (dnorm q f ℓ m)]
    exact dnorm_mul_of_odd hodd hfq hmn.symm hn
  · exact dnorm_mul_of_odd hodd hfq hmn hm

private lemma dnorm_one {q f ℓ : ℕ} (hodd : Odd q) (hfq : f ∣ q) : dnorm q f ℓ 1 = 1 := by
  have h2q : ¬ 2 ∣ q := fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
  have hA2 : coefA q f (2 ^ ℓ) = ℓ + 1 := coefA_prime_pow_of_not_dvd Nat.prime_two hfq h2q ℓ
  have hA1 : coefA q f 1 = 1 := (coefA_isMultiplicative q f).map_one
  unfold dnorm
  rw [mul_one, hA2, hA1]
  have hl : ((ℓ : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  norm_num

private lemma abs_mul_apply_le (F G : ArithmeticFunction ℝ) {α CF CG : ℝ}
    (hF : ∀ m, 1 ≤ m → |F m| ≤ CF * (m : ℝ) ^ α) (hG : ∀ m, 1 ≤ m → |G m| ≤ CG * (m : ℝ) ^ α)
    (n : ℕ) : |(F * G) n| ≤ CF * CG * (n.divisors.card : ℝ) * (n : ℝ) ^ α := by
  have hCF : 0 ≤ CF := by
    have := (abs_nonneg _).trans (hF 1 le_rfl)
    simpa using this
  have hCG : 0 ≤ CG := by
    have := (abs_nonneg _).trans (hG 1 le_rfl)
    simpa using this
  rw [ArithmeticFunction.mul_apply]
  calc |∑ x ∈ n.divisorsAntidiagonal, F x.1 * G x.2|
      ≤ ∑ x ∈ n.divisorsAntidiagonal, |F x.1| * |G x.2| := by
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact sum_congr rfl fun x _ => abs_mul _ _
    _ ≤ ∑ x ∈ n.divisorsAntidiagonal, CF * CG * (n : ℝ) ^ α := by
        refine sum_le_sum fun x hx => ?_
        have hx' := Nat.mem_divisorsAntidiagonal.mp hx
        have hne : x.1 * x.2 ≠ 0 := by rw [hx'.1]; exact hx'.2
        have h1 : 1 ≤ x.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul hne)
        have h2 : 1 ≤ x.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul hne)
        calc |F x.1| * |G x.2| ≤ (CF * (x.1 : ℝ) ^ α) * (CG * (x.2 : ℝ) ^ α) :=
              mul_le_mul (hF _ h1) (hG _ h2) (abs_nonneg _) (by positivity)
          _ = CF * CG * ((x.1 : ℝ) * x.2) ^ α := by
              rw [Real.mul_rpow (by positivity) (by positivity)]
              ring
          _ = CF * CG * (n : ℝ) ^ α := by
              rw [← Nat.cast_mul, hx'.1]
    _ = CF * CG * (n.divisors.card : ℝ) * (n : ℝ) ^ α := by
        rw [sum_const, nsmul_eq_mul, ← Nat.map_div_right_divisors, card_map]
        ring

private lemma abs_coefA_le {q : ℕ} (hq0 : q ≠ 0) (f : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, 1 ≤ n → |coefA q f n| ≤ K * (n : ℝ) ^ ((1 : ℝ) / 4) := by
  obtain ⟨Cτ, hCτ, hτ⟩ := card_divisors_le_rpow (show (0 : ℝ) < 1 / 12 by norm_num)
  have hg : ∀ m, 1 ≤ m → |gA f m| ≤ 1 * (m : ℝ) ^ (0 : ℝ) := by
    intro m _
    simp only [gA, ArithmeticFunction.coe_mk, Real.rpow_zero, mul_one]
    split_ifs <;> norm_num
  have hh : ∀ α : ℝ, 0 ≤ α → ∀ m, 1 ≤ m → |hA q f m| ≤ q * (m : ℝ) ^ α := by
    intro α hα m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ α := Real.one_le_rpow (by exact_mod_cast hm) hα
    simp only [hA, ArithmeticFunction.coe_mk]
    split_ifs with hc
    · rw [abs_mul, Nat.abs_cast]
      have hμ : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have hmq : (m : ℝ) ≤ q := by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hc.2.1
      calc |(ArithmeticFunction.moebius m : ℝ)| * (m : ℝ) ≤ 1 * q :=
            mul_le_mul hμ hmq (Nat.cast_nonneg _) zero_le_one
        _ ≤ q * (m : ℝ) ^ α := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
    · rw [abs_zero]
      positivity
  -- three convolutions
  have h1 : ∀ m, 1 ≤ m → |(gA f * gA f) m| ≤ Cτ * (m : ℝ) ^ ((1 : ℝ) / 12) := by
    intro m hm
    have := abs_mul_apply_le (gA f) (gA f) hg hg m
    calc |(gA f * gA f) m| ≤ 1 * 1 * (m.divisors.card : ℝ) * (m : ℝ) ^ (0 : ℝ) := this
      _ ≤ Cτ * (m : ℝ) ^ ((1 : ℝ) / 12) := by
          rw [Real.rpow_zero, mul_one, one_mul, one_mul]
          exact hτ m hm
  have h2 : ∀ m, 1 ≤ m → |(gA f * gA f * hA q f) m| ≤
      Cτ * q * Cτ * (m : ℝ) ^ ((2 : ℝ) / 12) := by
    intro m hm
    have := abs_mul_apply_le (gA f * gA f) (hA q f) h1
      (hh (1 / 12) (by norm_num)) m
    calc _ ≤ Cτ * q * (m.divisors.card : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 12) := this
      _ ≤ Cτ * q * (Cτ * (m : ℝ) ^ ((1 : ℝ) / 12)) * (m : ℝ) ^ ((1 : ℝ) / 12) := by
          gcongr
          exact hτ m hm
      _ = Cτ * q * Cτ * (m : ℝ) ^ ((2 : ℝ) / 12) := by
          rw [show (2 : ℝ) / 12 = 1 / 12 + 1 / 12 by norm_num,
            Real.rpow_add (by exact_mod_cast hm)]
          ring
  refine ⟨Cτ * q * Cτ * q * Cτ, by positivity, fun n hn => ?_⟩
  have := abs_mul_apply_le (gA f * gA f * hA q f) (hA q f) h2
    (hh (2 / 12) (by norm_num)) n
  calc |coefA q f n| ≤ Cτ * q * Cτ * q * (n.divisors.card : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 12) := this
    _ ≤ Cτ * q * Cτ * q * (Cτ * (n : ℝ) ^ ((1 : ℝ) / 12)) * (n : ℝ) ^ ((2 : ℝ) / 12) := by
        gcongr
        exact hτ n hn
    _ = Cτ * q * Cτ * q * Cτ * (n : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [show (1 : ℝ) / 4 = 1 / 12 + 2 / 12 by norm_num,
          Real.rpow_add (by exact_mod_cast hn)]
        ring

private lemma summable_dnorm {q f ℓ : ℕ} (hq0 : q ≠ 0) : Summable (fun n => ‖dnorm q f ℓ n‖) := by
  obtain ⟨K, hK, hA⟩ := abs_coefA_le hq0 f
  have hs : Summable (fun n : ℕ => K ^ 2 * 2 ^ ℓ * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hs
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [dnorm]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := hA n hn
  have h2 := hA (2 ^ ℓ * n) (Nat.mul_le_mul Nat.one_le_two_pow hn)
  have hpow : ((2 ^ ℓ * n : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 ^ ℓ * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    push_cast
    rw [Real.mul_rpow (by positivity) (by positivity)]
    gcongr
    calc ((2 : ℝ) ^ ℓ) ^ ((1 : ℝ) / 4) ≤ ((2 : ℝ) ^ ℓ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by norm_num)
      _ = 2 ^ ℓ := Real.rpow_one _
  rw [Real.norm_eq_abs, dnorm, abs_div, abs_mul]
  have hden : |((ℓ : ℝ) + 1) * (n : ℝ) ^ 2| = ((ℓ : ℝ) + 1) * (n : ℝ) ^ 2 :=
    abs_of_pos (by positivity)
  rw [hden]
  have hn14 : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  calc |coefA q f (2 ^ ℓ * n)| * |coefA q f n| / (((ℓ : ℝ) + 1) * (n : ℝ) ^ 2)
      ≤ (K * (2 ^ ℓ * (n : ℝ) ^ ((1 : ℝ) / 4))) * (K * (n : ℝ) ^ ((1 : ℝ) / 4)) /
          (1 * (n : ℝ) ^ 2) := by
        apply div_le_div₀ (by positivity) _ (by positivity)
        · gcongr
          linarith [Nat.cast_nonneg (α := ℝ) ℓ]
        · exact mul_le_mul (h2.trans (by gcongr)) h1 (abs_nonneg _) (by positivity)
    _ = K ^ 2 * 2 ^ ℓ * ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ) ^ 2) := by
        ring
    _ = K ^ 2 * 2 ^ ℓ * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
        congr 1
        rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast, ← Real.rpow_sub (by positivity),
          ← Real.rpow_neg (by positivity)]
        norm_num

private lemma two_not_dvd_of_odd {q : ℕ} (hodd : Odd q) : ¬ 2 ∣ q :=
  fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)

private lemma hasSum_dnorm_two {q f ℓ : ℕ} (hodd : Odd q) (hfq : f ∣ q) :
    HasSum (fun e => dnorm q f ℓ (2 ^ e)) (16 * (3 * ℓ + 5) / (27 * (ℓ + 1))) := by
  have h2q := two_not_dvd_of_odd hodd
  have hl : ((ℓ : ℝ) + 1) ≠ 0 := by positivity
  have he : ∀ e : ℕ, dnorm q f ℓ (2 ^ e) =
      (1 / ((ℓ : ℝ) + 1) * (e : ℝ) ^ 2 + ((ℓ : ℝ) + 2) / (ℓ + 1) * e + 1) * (1 / 4 : ℝ) ^ e := by
    intro e
    unfold dnorm
    rw [← pow_add, coefA_prime_pow_of_not_dvd Nat.prime_two hfq h2q,
      coefA_prime_pow_of_not_dvd Nat.prime_two hfq h2q]
    push_cast
    rw [div_pow, one_pow, show (4 : ℝ) ^ e = ((2 : ℝ) ^ e) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    field_simp
    ring
  have := hasSum_quad_geom (r := 1 / 4) (by norm_num) (by norm_num) (1 / ((ℓ : ℝ) + 1))
    (((ℓ : ℝ) + 2) / (ℓ + 1)) 1
  convert this using 1
  · funext e
    exact he e
  · field_simp
    ring

private lemma dnorm_odd_prime_pow {q f ℓ p : ℕ} (hodd : Odd q) (hfq : f ∣ q) (hp : p.Prime)
    (hp2 : p ≠ 2) (e : ℕ) :
    dnorm q f ℓ (p ^ e) = (coefA q f (p ^ e)) ^ 2 * (1 / (p : ℝ) ^ 2) ^ e := by
  have h2q := two_not_dvd_of_odd hodd
  have hl : ((ℓ : ℝ) + 1) ≠ 0 := by positivity
  have hcop : (2 ^ ℓ).Coprime (p ^ e) := Nat.Coprime.pow ℓ e
    ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2))
  unfold dnorm
  rw [(coefA_isMultiplicative q f).map_mul_of_coprime hcop,
    coefA_prime_pow_of_not_dvd Nat.prime_two hfq h2q]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpe : (1 / (p : ℝ) ^ 2) ^ e = 1 / ((p : ℝ) ^ e) ^ 2 := by
    rw [div_pow, one_pow, ← pow_mul, ← pow_mul, mul_comm]
  rw [hpe, Nat.cast_pow]
  have hpe0 : ((p : ℝ) ^ e) ≠ 0 := pow_ne_zero e hp0
  field_simp

private lemma hasSum_dnorm_not_dvd {q f ℓ p : ℕ} (hodd : Odd q) (hfq : f ∣ q) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpq : ¬ p ∣ q) :
    HasSum (fun e => dnorm q f ℓ (p ^ e))
      ((1 + 1 / (p : ℝ) ^ 2) / (1 - 1 / (p : ℝ) ^ 2) ^ 3) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hy0 : (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2 := by positivity
  have hy1 : 1 / (p : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have := hasSum_quad_geom hy0 hy1 1 2 1
  convert this using 1
  · funext e
    rw [dnorm_odd_prime_pow hodd hfq hp hp2, coefA_prime_pow_of_not_dvd hp hfq hpq]
    ring
  · have h1y : (1 - 1 / (p : ℝ) ^ 2) ≠ 0 := by linarith
    field_simp
    ring

private lemma hasSum_dnorm_dvd_f {q f ℓ p : ℕ} (hodd : Odd q) (hfq : f ∣ q) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpf : p ∣ f) : HasSum (fun e => dnorm q f ℓ (p ^ e)) 1 := by
  have : (fun e => dnorm q f ℓ (p ^ e)) = fun e => if e = 0 then 1 else 0 := by
    funext e
    rw [dnorm_odd_prime_pow hodd hfq hp hp2, coefA_prime_pow_of_dvd_f hp hpf]
    split_ifs with h
    · simp [h]
    · simp
  rw [this]
  exact hasSum_ite_eq 0 1

private lemma hasSum_dnorm_dvd_q {q f ℓ p : ℕ} (hodd : Odd q) (hfq : f ∣ q) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpq : p ∣ q) (hpf : ¬ p ∣ f) :
    HasSum (fun e => dnorm q f ℓ (p ^ e)) (2 * (p : ℝ) ^ 2 * (3 * p + 1) / ((p : ℝ) + 1) ^ 3) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  set y : ℝ := 1 / (p : ℝ) ^ 2 with hy
  have hy0 : (0 : ℝ) ≤ y := by positivity
  have hy1 : y < 1 := by
    rw [hy, div_lt_one (by positivity)]
    nlinarith
  set α : ℝ := (1 - (p : ℝ)) ^ 2 with hα
  set β : ℝ := 1 - (p : ℝ) ^ 2 with hβ
  have hq := hasSum_quad_geom hy0 hy1 (α ^ 2) (2 * α * β) (β ^ 2)
  have h0 := hasSum_ite_eq (0 : ℕ) (1 - β ^ 2)
  have hsum := hq.add h0
  convert hsum using 1
  · funext e
    rw [dnorm_odd_prime_pow hodd hfq hp hp2]
    rcases Nat.eq_zero_or_pos e with rfl | he
    · rw [pow_zero, (coefA_isMultiplicative q f).map_one]
      simp
    · rw [coefA_prime_pow_of_dvd_q hp hpq hpf he, ite_eq_right (by omega), add_zero]
      ring
  · have h1y : (1 - y) ≠ 0 := by linarith
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have hp1' : (p : ℝ) + 1 ≠ 0 := by positivity
    rw [hy, hα, hβ]
    have hpm : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
    ring

/-- `n ↦ 1 / n^(k+1)` as a completely multiplicative function. -/
private noncomputable def invPowSucc (k : ℕ) : ℕ →*₀ ℝ where
  toFun n := ((n : ℝ) ^ (k + 1))⁻¹
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    push_cast
    rw [mul_pow, mul_inv]

private lemma hasProd_invPowSucc (k : ℕ) (hk : 1 ≤ k) :
    HasProd (fun p : Nat.Primes => (1 - ((p : ℝ) ^ (k + 1))⁻¹)⁻¹)
      (∑' n : ℕ, ((n : ℝ) ^ (k + 1))⁻¹) := by
  have e1 : ∀ n : ℕ, invPowSucc k n = ((n : ℝ) ^ (k + 1))⁻¹ := fun n => rfl
  have hs : Summable (fun n : ℕ => ‖invPowSucc k n‖) := by
    simp only [e1, norm_inv, norm_pow, Real.norm_natCast]
    exact Real.summable_nat_pow_inv.mpr (by omega)
  have h := EulerProduct.eulerProduct_completely_multiplicative_hasProd hs
  simp only [e1] at h
  exact h

private lemma hasProd_zeta_ratio :
    HasProd (fun p : Nat.Primes => (1 + 1 / (p : ℝ) ^ 2) / (1 - 1 / (p : ℝ) ^ 2) ^ 3)
      (5 * Real.pi ^ 4 / 72) := by
  have H2 := hasProd_invPowSucc 1 le_rfl
  have H4 := hasProd_invPowSucc 3 (by norm_num)
  have t2 : ∑' n : ℕ, ((n : ℝ) ^ (1 + 1))⁻¹ = Real.pi ^ 2 / 6 := by
    rw [← hasSum_zeta_two.tsum_eq]
    exact tsum_congr fun n => by rw [one_div]
  have t4 : ∑' n : ℕ, ((n : ℝ) ^ (3 + 1))⁻¹ = Real.pi ^ 4 / 90 := by
    rw [← hasSum_zeta_four.tsum_eq]
    exact tsum_congr fun n => by rw [one_div]
  rw [t2] at H2
  rw [t4] at H4
  have hpi : Real.pi ^ 4 / 90 ≠ 0 := by positivity
  have H := (H2.pow 4).mul (H4.inv₀ hpi)
  convert H using 1
  · funext p
    have hp1 : (1 : ℝ) < p := by exact_mod_cast p.prop.one_lt
    set y : ℝ := 1 / (p : ℝ) ^ 2 with hy
    have hy0 : 0 < y := by positivity
    have hy1 : y < 1 := by rw [hy, div_lt_one (by positivity)]; nlinarith
    have e2 : ((p : ℝ) ^ (1 + 1))⁻¹ = y := by rw [hy, one_div]
    have e4 : ((p : ℝ) ^ (3 + 1))⁻¹ = y ^ 2 := by
      rw [hy, div_pow, one_pow, ← pow_mul, one_div]
    rw [e2, e4]
    have h1y : 1 - y ≠ 0 := by linarith
    have h1y2 : 1 - y ^ 2 ≠ 0 := by nlinarith
    field_simp
    ring
  · field_simp
    ring

/-- Replacing `cot(π k / f)` by `f / (π k)` in the diagonal sum. -/
private lemma diagSum_sub_diagSum'_bound (ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q f : ℕ, 3 ≤ q → Odd q → f ∣ q →
      |diagSum q f ℓ - ((f : ℝ) / Real.pi) ^ 4 * diagSum' q f ℓ| ≤
        C * (q : ℝ) ^ (2 + ε) * f := by
  set η := ε / 8 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨C₁, hC₁, hdiv⟩ := card_divisors_le_rpow hη0
  set K : ℝ := 1 + 2 ^ ℓ with hK
  have hK1 : 1 ≤ K := by
    rw [hK]
    linarith [show (0 : ℝ) ≤ 2 ^ ℓ by positivity]
  set C : ℝ := 28 * K * K ^ η * C₁ ^ 5 with hC
  refine ⟨C, by positivity, fun q f hq hodd hfq => ?_⟩
  have hq0 : q ≠ 0 := by omega
  have hfodd : Odd f := hodd.of_dvd_nat hfq
  have hf0 : 0 < f := Nat.pos_of_dvd_of_pos hfq (by omega)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hfR : (0 : ℝ) < f := by exact_mod_cast hf0
  have hfq' : (f : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (by omega) hfq
  have h2f : (2 ^ ℓ).Coprime f := Nat.Coprime.pow_left ℓ (Nat.coprime_two_left.mpr hfodd)
  set h := (f - 1) / 2 with hh
  have hhf : (h : ℝ) ≤ f := by exact_mod_cast (show h ≤ f by omega)
  set T : ℝ := C₁ * (K * (q : ℝ) ^ 2) ^ η with hT
  have hT0 : 0 ≤ T := by positivity
  set Q : ℝ := (q : ℝ) ^ 2 / (f : ℝ) ^ 2 with hQ
  -- the majorant of a term
  let Ψ : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℝ := fun i j k l =>
    if (i.1 * j.1).Coprime f ∧ (k.1 * l.1).Coprime f then
      7 * (f : ℝ) ^ 2 * (if (i.1 * j.1) * (i.2 * j.2) = (2 ^ ℓ * (k.1 * l.1)) * (k.2 * l.2) then
        (i.2 : ℝ) / ((j.2 : ℝ) * k.2 * l.2) + (j.2 : ℝ) / ((i.2 : ℝ) * k.2 * l.2) +
          (k.2 : ℝ) / ((l.2 : ℝ) * i.2 * j.2) + (l.2 : ℝ) / ((k.2 : ℝ) * i.2 * j.2) else 0)
    else 0
  have hterm : ∀ i ∈ idx q f, ∀ j ∈ idx q f, ∀ k ∈ idx q f, ∀ l ∈ idx q f,
      |(if (i.1 * i.2 * (j.1 * j.2)).Coprime f ∧ (k.1 * k.2 * (l.1 * l.2)).Coprime f ∧
          i.1 * i.2 * (j.1 * j.2) = 2 ^ ℓ * (k.1 * k.2 * (l.1 * l.2))
        then wt f i * wt f j * wt f k * wt f l else 0) -
        ((f : ℝ) / Real.pi) ^ 4 *
        (if (i.1 * i.2 * (j.1 * j.2)).Coprime f ∧ (k.1 * k.2 * (l.1 * l.2)).Coprime f ∧
          i.1 * i.2 * (j.1 * j.2) = 2 ^ ℓ * (k.1 * k.2 * (l.1 * l.2))
        then wt' i * wt' j * wt' k * wt' l else 0)| ≤ Ψ i j k l := by
    intro i hi j hj k hk l hl
    have hΨ0 : 0 ≤ Ψ i j k l := by
      simp only [Ψ]
      split_ifs <;> positivity
    split_ifs with hc
    · obtain ⟨hc1, hc2, he⟩ := hc
      have hc1' : (i.1 * j.1).Coprime f :=
        Nat.Coprime.coprime_dvd_left ⟨i.2 * j.2, by ring⟩ hc1
      have hc2' : (k.1 * l.1).Coprime f :=
        Nat.Coprime.coprime_dvd_left ⟨k.2 * l.2, by ring⟩ hc2
      have he' : (i.1 * j.1) * (i.2 * j.2) = (2 ^ ℓ * (k.1 * l.1)) * (k.2 * l.2) := by
        rw [show (i.1 * j.1) * (i.2 * j.2) = i.1 * i.2 * (j.1 * j.2) by ring, he]
        ring
      simp only [Ψ, ite_eq_left (And.intro hc1' hc2'), ite_eq_left he']
      have hki : (0 : ℝ) < i.2 := by
        exact_mod_cast (mem_Icc.mp (mem_product.mp hi).2).1
      have hkj : (0 : ℝ) < j.2 := by
        exact_mod_cast (mem_Icc.mp (mem_product.mp hj).2).1
      have hkk : (0 : ℝ) < k.2 := by
        exact_mod_cast (mem_Icc.mp (mem_product.mp hk).2).1
      have hkl : (0 : ℝ) < l.2 := by
        exact_mod_cast (mem_Icc.mp (mem_product.mp hl).2).1
      have e : ((f : ℝ) / Real.pi) ^ 4 * (wt' i * wt' j * wt' k * wt' l) =
          ((f : ℝ) / Real.pi * wt' i) * ((f : ℝ) / Real.pi * wt' j) *
            ((f : ℝ) / Real.pi * wt' k) * ((f : ℝ) / Real.pi * wt' l) := by ring
      rw [e]
      refine (abs_prod4_sub_le (abs_wt_le hj) (abs_wt_le hk) (abs_wt_le hl) (abs_wt'_le hi)
        (abs_wt'_le hj) (abs_wt'_le hk)).trans ?_
      have b1 := abs_wt_sub_le hi
      have b2 := abs_wt_sub_le hj
      have b3 := abs_wt_sub_le hk
      have b4 := abs_wt_sub_le hl
      calc |wt f i - (f : ℝ) / Real.pi * wt' i| * (f / j.2) * (f / k.2) * (f / l.2) +
            (f / i.2) * |wt f j - (f : ℝ) / Real.pi * wt' j| * (f / k.2) * (f / l.2) +
            (f / i.2) * (f / j.2) * |wt f k - (f : ℝ) / Real.pi * wt' k| * (f / l.2) +
            (f / i.2) * (f / j.2) * (f / k.2) * |wt f l - (f : ℝ) / Real.pi * wt' l|
          ≤ (7 * i.2 / f) * (f / j.2) * (f / k.2) * (f / l.2) +
            (f / i.2) * (7 * j.2 / f) * (f / k.2) * (f / l.2) +
            (f / i.2) * (f / j.2) * (7 * k.2 / f) * (f / l.2) +
            (f / i.2) * (f / j.2) * (f / k.2) * (7 * l.2 / f) := by
            gcongr
        _ = 7 * (f : ℝ) ^ 2 * ((i.2 : ℝ) / ((j.2 : ℝ) * k.2 * l.2) +
            (j.2 : ℝ) / ((i.2 : ℝ) * k.2 * l.2) + (k.2 : ℝ) / ((l.2 : ℝ) * i.2 * j.2) +
              (l.2 : ℝ) / ((k.2 : ℝ) * i.2 * j.2)) := by
            field_simp
    · rw [mul_zero, sub_zero, abs_zero]
      exact hΨ0
  have hsum1 : |diagSum q f ℓ - ((f : ℝ) / Real.pi) ^ 4 * diagSum' q f ℓ| ≤
      ∑ i ∈ idx q f, ∑ j ∈ idx q f, ∑ k ∈ idx q f, ∑ l ∈ idx q f, Ψ i j k l := by
    unfold diagSum diagSum'
    simp only [mul_sum, ← sum_sub_distrib]
    refine (abs_sum4_le _ _).trans ?_
    exact sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum fun k hk =>
      sum_le_sum fun l hl => hterm i hi j hj k hk l hl
  have hsmall : ∀ n ∈ q.divisors, n.Coprime f → (n : ℝ) * f ≤ q := by
    intro n hn hcop
    exact_mod_cast Nat.le_of_dvd (by omega)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop (Nat.dvd_of_mem_divisors hn) hfq)
  have hpair : ∀ n ∈ q.divisors, ∀ n' ∈ q.divisors, (n * n').Coprime f →
      ((n * n' : ℕ) : ℝ) ≤ Q := by
    intro n hn n' hn' hcop
    have h1 := hsmall n hn (Nat.Coprime.coprime_mul_right hcop)
    have h2 := hsmall n' hn' (Nat.Coprime.coprime_mul_left hcop)
    rw [hQ, le_div_iff₀ (by positivity)]
    push_cast
    calc (n : ℝ) * n' * (f : ℝ) ^ 2 = ((n : ℝ) * f) * ((n' : ℝ) * f) := by ring
      _ ≤ (q : ℝ) * q := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (q : ℝ) ^ 2 := by ring
  set M : ℝ := 7 * (f : ℝ) ^ 2 * (4 * h * T * (K * Q)) with hM
  have hM0 : 0 ≤ M := by positivity
  have hsum2 : ∑ i ∈ idx q f, ∑ j ∈ idx q f, ∑ k ∈ idx q f, ∑ l ∈ idx q f, Ψ i j k l ≤
      (q.divisors.card : ℝ) ^ 4 * M := by
    rw [idx, sum_prod4]
    calc _ ≤ ∑ n1 ∈ q.divisors, ∑ n2 ∈ q.divisors, ∑ n3 ∈ q.divisors, ∑ n4 ∈ q.divisors, M := by
          refine sum_le_sum fun n1 hn1 => sum_le_sum fun n2 hn2 => sum_le_sum fun n3 hn3 =>
            sum_le_sum fun n4 hn4 => ?_
          simp only [Ψ]
          split_ifs with hc
          · simp_rw [← mul_sum]
            rw [hM]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have h1 : ∀ n ∈ q.divisors, 1 ≤ n := fun n hn => Nat.pos_of_mem_divisors hn
            have hA : 1 ≤ n1 * n2 := Nat.mul_le_mul (h1 n1 hn1) (h1 n2 hn2)
            have hB : 1 ≤ 2 ^ ℓ * (n3 * n4) :=
              Nat.mul_le_mul (Nat.one_le_two_pow) (Nat.mul_le_mul (h1 n3 hn3) (h1 n4 hn4))
            have hAQ := hpair n1 hn1 n2 hn2 hc.1
            have hBQ : ((2 ^ ℓ * (n3 * n4) : ℕ) : ℝ) ≤ 2 ^ ℓ * Q := by
              have := hpair n3 hn3 n4 hn4 hc.2
              push_cast at this ⊢
              exact mul_le_mul_of_nonneg_left this (by positivity)
            have hABQ : ((n1 * n2 : ℕ) : ℝ) + ((2 ^ ℓ * (n3 * n4) : ℕ) : ℝ) ≤ K * Q := by
              rw [hK]
              linarith
            have hTb : ∀ c ∈ Icc 1 ((n1 * n2 + 2 ^ ℓ * (n3 * n4)) * (h * h)),
                (c.divisors.card : ℝ) ≤ T := by
              intro c hc'
              have hc1 := (mem_Icc.mp hc').1
              have hc2 := (mem_Icc.mp hc').2
              have hcK : (c : ℝ) ≤ K * (q : ℝ) ^ 2 := by
                have : (c : ℝ) ≤ (((n1 * n2 : ℕ) : ℝ) + ((2 ^ ℓ * (n3 * n4) : ℕ) : ℝ)) *
                    ((h : ℝ) * h) := by exact_mod_cast hc2
                calc (c : ℝ) ≤ (((n1 * n2 : ℕ) : ℝ) + ((2 ^ ℓ * (n3 * n4) : ℕ) : ℝ)) *
                      ((h : ℝ) * h) := this
                  _ ≤ (K * Q) * ((f : ℝ) * f) := by gcongr
                  _ = K * (q : ℝ) ^ 2 := by rw [hQ]; field_simp
              calc (c.divisors.card : ℝ) ≤ C₁ * (c : ℝ) ^ η := hdiv c hc1
                _ ≤ C₁ * (K * (q : ℝ) ^ 2) ^ η := by gcongr
                _ = T := rfl
            refine (diag_err_k_bound hA hB hT0 hTb).trans ?_
            have hAR : (1 : ℝ) ≤ ((n1 * n2 : ℕ) : ℝ) := by exact_mod_cast hA
            have hBR : (1 : ℝ) ≤ ((2 ^ ℓ * (n3 * n4) : ℕ) : ℝ) := by exact_mod_cast hB
            have hdiv1 : ((2 ^ ℓ * (n3 * n4) : ℕ) : ℝ) / ((n1 * n2 : ℕ) : ℝ) ≤
                ((2 ^ ℓ * (n3 * n4) : ℕ) : ℝ) := div_le_self (by positivity) hAR
            have hdiv2 : ((n1 * n2 : ℕ) : ℝ) / ((2 ^ ℓ * (n3 * n4) : ℕ) : ℝ) ≤
                ((n1 * n2 : ℕ) : ℝ) := div_le_self (by positivity) hBR
            have hsumAB : ((2 ^ ℓ * (n3 * n4) : ℕ) : ℝ) / ((n1 * n2 : ℕ) : ℝ) +
                ((n1 * n2 : ℕ) : ℝ) / ((2 ^ ℓ * (n3 * n4) : ℕ) : ℝ) ≤ K * Q := by linarith
            exact mul_le_mul_of_nonneg_left hsumAB (by positivity)
          · simp only [sum_const_zero]
            exact hM0
      _ = (q.divisors.card : ℝ) ^ 4 * M := by
          simp only [sum_const, nsmul_eq_mul]
          ring
  have hcard : (q.divisors.card : ℝ) ≤ C₁ * (q : ℝ) ^ η := hdiv q (by omega)
  refine hsum1.trans (hsum2.trans ?_)
  have hTq : T = C₁ * K ^ η * ((q : ℝ) ^ η) ^ 2 := by
    rw [hT, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    push_cast
    ring_nf
  calc (q.divisors.card : ℝ) ^ 4 * M
      ≤ (C₁ * (q : ℝ) ^ η) ^ 4 * (7 * (f : ℝ) ^ 2 * (4 * f * T * (K * Q))) := by
        rw [hM]
        gcongr
    _ = C * (((q : ℝ) ^ η) ^ 6 * (q : ℝ) ^ 2) * f := by
        rw [hTq, hC, hQ]
        field_simp
        ring
    _ ≤ C * (q : ℝ) ^ (2 + ε) * f := by
        have hpow : ((q : ℝ) ^ η) ^ 6 * (q : ℝ) ^ 2 ≤ (q : ℝ) ^ (2 + ε) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_add (by positivity)]
          apply Real.rpow_le_rpow_of_exponent_le hqR
          rw [hη]
          push_cast
          linarith
        gcongr

/-- A Dirichlet convolution as a constrained double sum. -/
private lemma mul_apply_Icc (F G : ArithmeticFunction ℝ) {x : ℕ} (hx : 1 ≤ x) :
    (F * G) x = ∑ a ∈ Icc 1 x, ∑ b ∈ Icc 1 x, if a * b = x then F a * G b else 0 := by
  rw [ArithmeticFunction.mul_apply, ← sum_product', ← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [Nat.mem_divisorsAntidiagonal, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    have ha : p.1 ≠ 0 := left_ne_zero_of_mul (h1 ▸ h2)
    have hb : p.2 ≠ 0 := right_ne_zero_of_mul (h1 ▸ h2)
    refine ⟨⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩, h1⟩
    · rw [← h1]; exact Nat.le_mul_of_pos_right _ (by omega)
    · rw [← h1]; exact Nat.le_mul_of_pos_left _ (by omega)
  · rintro ⟨-, h1⟩
    exact ⟨h1, by omega⟩

/-- Extending the range of a constrained sum. -/
private lemma sum_Icc_extend (Φ : ℕ → ℕ → ℝ) {y x : ℕ} (hyx : y ≤ x) :
    ∑ a ∈ Icc 1 y, ∑ b ∈ Icc 1 y, (if a * b = y then Φ a b else 0) =
      ∑ a ∈ Icc 1 x, ∑ b ∈ Icc 1 x, (if a * b = y then Φ a b else 0) := by
  rw [← sum_product', ← sum_product']
  apply sum_subset
  · intro p hp
    simp only [mem_product, mem_Icc] at hp ⊢
    omega
  · intro p hp hnot
    simp only [mem_product, mem_Icc] at hp hnot
    rw [ite_eq_right]
    intro h
    apply hnot
    have ha : 1 ≤ p.1 := hp.1.1
    have hb : 1 ≤ p.2 := hp.2.1
    refine ⟨⟨ha, ?_⟩, ⟨hb, ?_⟩⟩
    · rw [← h]; exact Nat.le_mul_of_pos_right _ (by omega)
    · rw [← h]; exact Nat.le_mul_of_pos_left _ (by omega)

/-- The fourfold convolution as a constrained fourfold sum. -/
private lemma mul4_apply_Icc (F G H K : ArithmeticFunction ℝ) {x : ℕ} (hx : 1 ≤ x) :
    (F * G * H * K) x = ∑ a ∈ Icc 1 x, ∑ b ∈ Icc 1 x, ∑ c ∈ Icc 1 x, ∑ d ∈ Icc 1 x,
      if a * b * c * d = x then F a * G b * H c * K d else 0 := by
  set I := Icc 1 x with hI
  -- the innermost convolution, extended to `Icc 1 x`
  have h2 : ∀ z ∈ I, (F * G) z = ∑ a ∈ I, ∑ b ∈ I, if a * b = z then F a * G b else 0 := by
    intro z hz
    have hz' := mem_Icc.mp hz
    rw [mul_apply_Icc F G hz'.1, sum_Icc_extend (fun a b => F a * G b) hz'.2]
  have h3 : ∀ y ∈ I, (F * G * H) y = ∑ z ∈ I, ∑ c ∈ I, if z * c = y then
      (∑ a ∈ I, ∑ b ∈ I, if a * b = z then F a * G b else 0) * H c else 0 := by
    intro y hy
    have hy' := mem_Icc.mp hy
    rw [mul_apply_Icc (F * G) H hy'.1, sum_Icc_extend (fun z c => (F * G) z * H c) hy'.2]
    refine sum_congr rfl fun z hz => sum_congr rfl fun c _ => ?_
    split_ifs
    · rw [h2 z hz]
    · rfl
  rw [mul_apply_Icc (F * G * H) K hx]
  have step : ∀ y ∈ I, ∀ d ∈ I, (if y * d = x then (F * G * H) y * K d else 0) =
      ∑ z ∈ I, ∑ c ∈ I, ∑ a ∈ I, ∑ b ∈ I,
        if y * d = x ∧ z * c = y ∧ a * b = z then F a * G b * H c * K d else 0 := by
    intro y hy d hd
    split_ifs with hyd
    · rw [h3 y hy, sum_mul]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun c _ => ?_
      split_ifs with hzc
      · simp only [sum_mul]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        by_cases hab : a * b = z
        · rw [ite_eq_left hab, ite_eq_left ⟨hyd, hzc, hab⟩]
        · rw [ite_eq_right hab, ite_eq_right (fun h => hab h.2.2)]
          ring
      · rw [zero_mul]
        symm
        refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
        rw [ite_eq_right (fun h => hzc h.2.1)]
    · symm
      refine sum_eq_zero fun z _ => sum_eq_zero fun c _ => sum_eq_zero fun a _ =>
        sum_eq_zero fun b _ => ?_
      rw [ite_eq_right (fun h => hyd h.1)]
  rw [sum_congr rfl fun y hy => sum_congr rfl fun d hd => step y hy d hd]
  -- collapse `y = z c` and `z = a b`
  have cy : ∀ d ∈ I, ∀ z ∈ I, ∀ c ∈ I, ∀ a ∈ I, ∀ b ∈ I,
      ∑ y ∈ I, (if y * d = x ∧ z * c = y ∧ a * b = z then F a * G b * H c * K d else 0) =
        if z * c * d = x ∧ a * b = z then F a * G b * H c * K d else 0 := by
    intro d hd z hz c hc a ha b hb
    rw [sum_eq_single (z * c)]
    · simp only [true_and]
    · intro y _ hy
      rw [ite_eq_right (fun h => hy h.2.1.symm)]
    · intro hzc
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      apply hzc
      have hd1 := (mem_Icc.mp hd).1
      rw [mem_Icc]
      constructor
      · have : z * c ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; omega
        omega
      · rw [← h1]; exact Nat.le_mul_of_pos_right _ (by omega)
  have cz : ∀ d ∈ I, ∀ c ∈ I, ∀ a ∈ I, ∀ b ∈ I,
      ∑ z ∈ I, (if z * c * d = x ∧ a * b = z then F a * G b * H c * K d else 0) =
        if a * b * c * d = x then F a * G b * H c * K d else 0 := by
    intro d hd c hc a ha b hb
    rw [sum_eq_single (a * b)]
    · simp only [and_true]
    · intro z _ hz
      rw [ite_eq_right (fun h => hz h.2.symm)]
    · intro hab
      rw [ite_eq_right]
      intro h
      apply hab
      have hd1 := (mem_Icc.mp hd).1
      have hc1 := (mem_Icc.mp hc).1
      rw [mem_Icc]
      constructor
      · have : a * b ≠ 0 := fun h0 => by rw [h0, zero_mul, zero_mul] at h; omega
        omega
      · rw [← h.1]; exact Nat.le_mul_of_pos_right _ (by omega) |>.trans
          (Nat.le_mul_of_pos_right _ (by omega))
  calc ∑ y ∈ I, ∑ d ∈ I, ∑ z ∈ I, ∑ c ∈ I, ∑ a ∈ I, ∑ b ∈ I,
        (if y * d = x ∧ z * c = y ∧ a * b = z then F a * G b * H c * K d else 0)
      = ∑ d ∈ I, ∑ z ∈ I, ∑ c ∈ I, ∑ a ∈ I, ∑ b ∈ I, ∑ y ∈ I,
        (if y * d = x ∧ z * c = y ∧ a * b = z then F a * G b * H c * K d else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun d _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun z _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun c _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
    _ = ∑ d ∈ I, ∑ z ∈ I, ∑ c ∈ I, ∑ a ∈ I, ∑ b ∈ I,
        (if z * c * d = x ∧ a * b = z then F a * G b * H c * K d else 0) :=
        sum_congr rfl fun d hd => sum_congr rfl fun z hz => sum_congr rfl fun c hc =>
          sum_congr rfl fun a ha => sum_congr rfl fun b hb => cy d hd z hz c hc a ha b hb
    _ = ∑ d ∈ I, ∑ c ∈ I, ∑ a ∈ I, ∑ b ∈ I, ∑ z ∈ I,
        (if z * c * d = x ∧ a * b = z then F a * G b * H c * K d else 0) := by
        refine sum_congr rfl fun d _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun c _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
    _ = ∑ d ∈ I, ∑ c ∈ I, ∑ a ∈ I, ∑ b ∈ I,
        (if a * b * c * d = x then F a * G b * H c * K d else 0) :=
        sum_congr rfl fun d hd => sum_congr rfl fun c hc => sum_congr rfl fun a ha =>
          sum_congr rfl fun b hb => cz d hd c hc a ha b hb
    _ = ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, ∑ d ∈ I,
        (if a * b * c * d = x then F a * G b * H c * K d else 0) := by
        rw [sum_comm]
        exact (sum_swap_pairs I (fun a b c d =>
          if a * b * c * d = x then F a * G b * H c * K d else 0)).symm

open Classical in
/-- The explicit coefficients with `k ≤ X`. -/
private noncomputable def coefF (q f X x : ℕ) : ℝ :=
  ∑ i ∈ q.divisors ×ˢ Icc 1 X, ∑ j ∈ q.divisors ×ˢ Icc 1 X,
    if (i.1 * i.2 * (j.1 * j.2)).Coprime f ∧ i.1 * i.2 * (j.1 * j.2) = x
    then wt' i * wt' j else 0

private lemma sum_eq_sum_of_vanish {s t : Finset ℕ} {Φ Ψ : ℕ → ℝ} (h : ∀ c ∈ s, c ∈ t → Φ c = Ψ c)
    (hs : ∀ c ∈ s, c ∉ t → Φ c = 0) (ht : ∀ c ∈ t, c ∉ s → Ψ c = 0) :
    ∑ c ∈ s, Φ c = ∑ c ∈ t, Ψ c := by
  rw [← sum_subset (inter_subset_left (s₁ := s) (s₂ := t)) (fun c hc hn => hs c hc (fun h' =>
    hn (mem_inter.mpr ⟨hc, h'⟩))),
    ← sum_subset (inter_subset_right (s₁ := s) (s₂ := t)) (fun c hc hn => ht c hc (fun h' =>
    hn (mem_inter.mpr ⟨h', hc⟩)))]
  exact sum_congr rfl fun c hc => h c (mem_inter.mp hc).1 (mem_inter.mp hc).2

open Classical in
private lemma coefA_eq_coefF {q f X x : ℕ} (hq : q ≠ 0) (hx : 1 ≤ x) (hxX : x ≤ X) :
    coefA q f x = x * coefF q f X x := by
  rw [coefA, mul4_apply_Icc _ _ _ _ hx, coefF, mul_sum]
  simp only [sum_product, mul_sum]
  set I := Icc 1 x with hI
  set D := q.divisors with hD
  set IX := Icc 1 X with hIX
  -- reorder the right side as `a, b, c, d`
  have hR : ∑ n1 ∈ D, ∑ k1 ∈ IX, ∑ n2 ∈ D, ∑ k2 ∈ IX, (x : ℝ) *
      (if (n1 * k1 * (n2 * k2)).Coprime f ∧ n1 * k1 * (n2 * k2) = x then
        wt' (n1, k1) * wt' (n2, k2) else 0) =
      ∑ a ∈ IX, ∑ b ∈ IX, ∑ c ∈ D, ∑ d ∈ D, (x : ℝ) *
      (if (c * a * (d * b)).Coprime f ∧ c * a * (d * b) = x then
        wt' (c, a) * wt' (d, b) else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    exact (sum_congr rfl fun c _ => sum_comm).trans sum_comm
  rw [hR]
  -- compare termwise, restricting the ranges
  have key : ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ∀ d ∈ I, c ∣ q → d ∣ q →
      (if a * b * c * d = x then gA f a * gA f b * hA q f c * hA q f d else 0) =
        (x : ℝ) * (if (c * a * (d * b)).Coprime f ∧ c * a * (d * b) = x then
          wt' (c, a) * wt' (d, b) else 0) := by
    intro a ha b hb c hc d hd hcq hdq
    have ha1 := (mem_Icc.mp ha).1
    have hb1 := (mem_Icc.mp hb).1
    have hc1 := (mem_Icc.mp hc).1
    have hd1 := (mem_Icc.mp hd).1
    have hprod : c * a * (d * b) = a * b * c * d := by ring
    rw [hprod]
    by_cases hp : a * b * c * d = x
    · rw [ite_eq_left hp]
      simp only [gA, hA, ArithmeticFunction.coe_mk, wt']
      by_cases hcop : (a * b * c * d).Coprime f
      · have h1 : a.Coprime f := Nat.Coprime.coprime_dvd_left ⟨b * c * d, by ring⟩ hcop
        have h2 : b.Coprime f := Nat.Coprime.coprime_dvd_left ⟨a * c * d, by ring⟩ hcop
        have h3 : c.Coprime f := Nat.Coprime.coprime_dvd_left ⟨a * b * d, by ring⟩ hcop
        have h4 : d.Coprime f := Nat.Coprime.coprime_dvd_left ⟨a * b * c, by ring⟩ hcop
        rw [ite_eq_left ⟨by omega, h1⟩, ite_eq_left ⟨by omega, h2⟩, ite_eq_left ⟨by omega, hcq, h3⟩,
          ite_eq_left ⟨by omega, hdq, h4⟩, ite_eq_left ⟨hcop, hp⟩, ← hp]
        have haR : (a : ℝ) ≠ 0 := by positivity
        have hbR : (b : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp
      · rw [ite_eq_right (show ¬((a * b * c * d).Coprime f ∧ a * b * c * d = x) from
          fun h => hcop h.1), mul_zero]
        have hnot : ¬ (a.Coprime f ∧ b.Coprime f ∧ c.Coprime f ∧ d.Coprime f) :=
          fun ⟨h1, h2, h3, h4⟩ => hcop (Nat.Coprime.mul_left (Nat.Coprime.mul_left
            (Nat.Coprime.mul_left h1 h2) h3) h4)
        by_cases h1 : a.Coprime f
        · by_cases h2 : b.Coprime f
          · by_cases h3 : c.Coprime f
            · have h4 : ¬ d.Coprime f := fun h4 => hnot ⟨h1, h2, h3, h4⟩
              rw [ite_eq_right (show ¬(d ≠ 0 ∧ d ∣ q ∧ d.Coprime f) from fun h => h4 h.2.2),
                mul_zero]
            · rw [ite_eq_right (show ¬(c ≠ 0 ∧ c ∣ q ∧ c.Coprime f) from fun h => h3 h.2.2),
                mul_zero, zero_mul]
          · rw [ite_eq_right (show ¬(b ≠ 0 ∧ b.Coprime f) from fun h => h2 h.2)]
            simp only [mul_zero, zero_mul]
        · rw [ite_eq_right (show ¬(a ≠ 0 ∧ a.Coprime f) from fun h => h1 h.2)]
          simp only [zero_mul]
    · rw [ite_eq_right hp, ite_eq_right (fun h => hp h.2), mul_zero]
  have hIX : I ⊆ IX := fun a ha => by
    simp only [hI, hIX, mem_Icc] at ha ⊢
    omega
  -- a product with a factor above `x` is not `x`
  have big : ∀ a b c d : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → (x < a ∨ x < b ∨ x < c ∨ x < d) →
      c * a * (d * b) ≠ x := by
    intro a b c d ha hb hc hd hbig h
    have h1 : a ≤ c * a * (d * b) := by
      nlinarith [Nat.one_le_iff_ne_zero.mpr (show c * (d * b) ≠ 0 by positivity)]
    have h2 : b ≤ c * a * (d * b) := by
      nlinarith [Nat.one_le_iff_ne_zero.mpr (show c * a * d ≠ 0 by positivity)]
    have h3 : c ≤ c * a * (d * b) := by
      nlinarith [Nat.one_le_iff_ne_zero.mpr (show a * (d * b) ≠ 0 by positivity)]
    have h4 : d ≤ c * a * (d * b) := by
      nlinarith [Nat.one_le_iff_ne_zero.mpr (show c * a * b ≠ 0 by positivity)]
    omega
  have hD1 : ∀ c ∈ D, 1 ≤ c := fun c hc => Nat.pos_of_mem_divisors hc
  have hIX1 : ∀ a ∈ IX, 1 ≤ a := fun a ha => (mem_Icc.mp ha).1
  have hI1 : ∀ a ∈ I, 1 ≤ a := fun a ha => (mem_Icc.mp ha).1
  have notI : ∀ a, 1 ≤ a → a ∉ I → x < a := fun a ha hn => by
    simp only [hI, mem_Icc, not_and, not_le] at hn
    exact hn ha
  apply sum_eq_sum_of_vanish
  · intro a ha _
    apply sum_eq_sum_of_vanish
    · intro b hb _
      apply sum_eq_sum_of_vanish
      · intro c hc hcD
        apply sum_eq_sum_of_vanish
        · intro d hd hdD
          exact key a ha b hb c hc d hd (Nat.dvd_of_mem_divisors hcD) (Nat.dvd_of_mem_divisors hdD)
        · intro d hd hdD
          have hnd : ¬ d ∣ q := fun h => hdD (Nat.mem_divisors.mpr ⟨h, hq⟩)
          have h0 : hA q f d = 0 := by
            simp only [hA, ArithmeticFunction.coe_mk]
            rw [ite_eq_right (fun h => hnd h.2.1)]
          rw [h0, mul_zero, ite_self]
        · intro d hdD hdI
          rw [ite_eq_right (fun h => big a b c d (hI1 a ha) (hI1 b hb) (hI1 c hc) (hD1 d hdD)
            (Or.inr (Or.inr (Or.inr (notI d (hD1 d hdD) hdI)))) h.2), mul_zero]
      · intro c hc hcD
        have hnc : ¬ c ∣ q := fun h => hcD (Nat.mem_divisors.mpr ⟨h, hq⟩)
        have h0 : hA q f c = 0 := by
          simp only [hA, ArithmeticFunction.coe_mk]
          rw [ite_eq_right (fun h => hnc h.2.1)]
        refine sum_eq_zero fun d _ => ?_
        rw [h0, mul_zero, zero_mul, ite_self]
      · intro c hcD hcI
        refine sum_eq_zero fun d hd => ?_
        rw [ite_eq_right (fun h => big a b c d (hI1 a ha) (hI1 b hb) (hD1 c hcD) (hD1 d hd)
          (Or.inr (Or.inr (Or.inl (notI c (hD1 c hcD) hcI)))) h.2), mul_zero]
    · intro b hb hbX
      exact absurd (hIX hb) hbX
    · intro b hbX hbI
      refine sum_eq_zero fun c hc => sum_eq_zero fun d hd => ?_
      rw [ite_eq_right (fun h => big a b c d (hI1 a ha) (hIX1 b hbX) (hD1 c hc) (hD1 d hd)
        (Or.inr (Or.inl (notI b (hIX1 b hbX) hbI))) h.2), mul_zero]
  · intro a ha haX
    exact absurd (hIX ha) haX
  · intro a haX haI
    refine sum_eq_zero fun b hb => sum_eq_zero fun c hc => sum_eq_zero fun d hd => ?_
    rw [ite_eq_right (fun h => big a b c d (hIX1 a haX) (hIX1 b hb) (hD1 c hc) (hD1 d hd)
      (Or.inl (notI a (hIX1 a haX) haI)) h.2), mul_zero]

open Classical in
/-- A term of the fourfold sums of index pairs with `z < X`. -/
private noncomputable def diagPartialTerm (f ℓ X : ℕ) (i j k l : ℕ × ℕ) : ℝ :=
  if (i.1 * i.2 * (j.1 * j.2)).Coprime f ∧ (k.1 * k.2 * (l.1 * l.2)).Coprime f ∧
      i.1 * i.2 * (j.1 * j.2) = 2 ^ ℓ * (k.1 * k.2 * (l.1 * l.2)) ∧
      k.1 * k.2 * (l.1 * l.2) < X
  then wt' i * wt' j * wt' k * wt' l else 0

/-- The fourfold sums of index pairs with `k ≤ Y` and `z < X`. -/
private noncomputable def diagPartial (q f ℓ X Y : ℕ) : ℝ :=
  ∑ i ∈ q.divisors ×ˢ Icc 1 Y, ∑ j ∈ q.divisors ×ˢ Icc 1 Y, ∑ k ∈ q.divisors ×ˢ Icc 1 Y,
    ∑ l ∈ q.divisors ×ˢ Icc 1 Y, diagPartialTerm f ℓ X i j k l

open Classical in
/-- A diagonal solution with a variable above `h`, weighted by `1 / (k₁ k₂ k₃ k₄)`. -/
private noncomputable def tailTerm (A B h k1 k2 k3 k4 : ℕ) : ℝ :=
  if A * (k1 * k2) = B * (k3 * k4) ∧ (h < k1 ∨ h < k2 ∨ h < k3 ∨ h < k4) then
    (1 : ℝ) / ((k1 : ℝ) * k2 * k3 * k4) else 0

/-- Diagonal solutions with a variable above `h`. -/
private noncomputable def tailSum (A B h K : ℕ) : ℝ :=
  ∑ k1 ∈ Icc 1 K, ∑ k2 ∈ Icc 1 K, ∑ k3 ∈ Icc 1 K, ∑ k4 ∈ Icc 1 K, tailTerm A B h k1 k2 k3 k4

/-- The partial sums of the diagonal series as fourfold sums of index pairs. -/
private lemma sum_range_diagTerm {q f ℓ X : ℕ} (hq : q ≠ 0) :
    ∑ m ∈ range X, diagTerm q f ℓ m = diagPartial q f ℓ X (2 ^ ℓ * X) := by
  classical
  set Y := 2 ^ ℓ * X with hY
  set J := q.divisors ×ˢ Icc 1 Y with hJ
  have hpos : ∀ i ∈ J, ∀ j ∈ J, 1 ≤ i.1 * i.2 * (j.1 * j.2) := by
    intro i hi j hj
    simp only [hJ, mem_product, mem_Icc] at hi hj
    have h1 := Nat.pos_of_mem_divisors hi.1
    have h2 := Nat.pos_of_mem_divisors hj.1
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 hi.2.1) (Nat.mul_le_mul h2 hj.2.1)
  have hF0 : coefF q f Y 0 = 0 := by
    unfold coefF
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    rw [ite_eq_right]
    rintro ⟨-, h⟩
    have := hpos i hi j hj
    omega
  have hterm : ∀ m ∈ range X, diagTerm q f ℓ m = coefF q f Y (2 ^ ℓ * m) * coefF q f Y m := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rw [hF0, mul_zero]
      simp [diagTerm]
    · have hmX := mem_range.mp hm
      have hmY : m ≤ Y := by
        rw [hY]
        exact (Nat.le_of_lt hmX).trans (Nat.le_mul_of_pos_left _ (by positivity))
      have h2mY : 2 ^ ℓ * m ≤ Y := Nat.mul_le_mul_left _ hmX.le
      have h1 := coefA_eq_coefF (f := f) hq (Nat.mul_le_mul Nat.one_le_two_pow hm0) h2mY
      have h2 := coefA_eq_coefF (f := f) hq hm0 hmY
      unfold diagTerm
      rw [h1, h2]
      have hm0R : (m : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
  rw [sum_congr rfl hterm]
  -- expand the products of the double sums
  have hexp : ∀ m : ℕ, coefF q f Y (2 ^ ℓ * m) * coefF q f Y m =
      ∑ i ∈ J, ∑ j ∈ J, ∑ k ∈ J, ∑ l ∈ J,
        (if (i.1 * i.2 * (j.1 * j.2)).Coprime f ∧ i.1 * i.2 * (j.1 * j.2) = 2 ^ ℓ * m then
          wt' i * wt' j else 0) *
        (if (k.1 * k.2 * (l.1 * l.2)).Coprime f ∧ k.1 * k.2 * (l.1 * l.2) = m then
          wt' k * wt' l else 0) := by
    intro m
    unfold coefF
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
  simp_rw [hexp]
  rw [sum_comm4]
  unfold diagPartial
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => ?_
  unfold diagPartialTerm
  set z := k.1 * k.2 * (l.1 * l.2) with hz
  set x := i.1 * i.2 * (j.1 * j.2) with hx
  by_cases hzX : z < X
  · rw [sum_eq_single z (fun m _ hm => by
      rw [ite_eq_right (show ¬((k.1 * k.2 * (l.1 * l.2)).Coprime f ∧ z = m) from
        fun h => hm h.2.symm), mul_zero]) (fun h => absurd (mem_range.mpr hzX) h)]
    by_cases hP : x.Coprime f
    · by_cases hE : x = 2 ^ ℓ * z
      · by_cases hQ : z.Coprime f
        · rw [ite_eq_left (show x.Coprime f ∧ x = 2 ^ ℓ * z from ⟨hP, hE⟩),
            ite_eq_left (show z.Coprime f ∧ z = z from ⟨hQ, rfl⟩),
            ite_eq_left (show x.Coprime f ∧ z.Coprime f ∧ x = 2 ^ ℓ * z ∧ z < X from
              ⟨hP, hQ, hE, hzX⟩)]
          ring
        · rw [ite_eq_right (show ¬(z.Coprime f ∧ z = z) from fun h => hQ h.1), mul_zero,
            ite_eq_right (show ¬(x.Coprime f ∧ z.Coprime f ∧ x = 2 ^ ℓ * z ∧ z < X) from
              fun h => hQ h.2.1)]
      · rw [ite_eq_right (show ¬(x.Coprime f ∧ x = 2 ^ ℓ * z) from fun h => hE h.2), zero_mul,
          ite_eq_right (show ¬(x.Coprime f ∧ z.Coprime f ∧ x = 2 ^ ℓ * z ∧ z < X) from
            fun h => hE h.2.2.1)]
    · rw [ite_eq_right (show ¬(x.Coprime f ∧ x = 2 ^ ℓ * z) from fun h => hP h.1), zero_mul,
        ite_eq_right (show ¬(x.Coprime f ∧ z.Coprime f ∧ x = 2 ^ ℓ * z ∧ z < X) from
          fun h => hP h.1)]
  · rw [ite_eq_right (show ¬(x.Coprime f ∧ z.Coprime f ∧ x = 2 ^ ℓ * z ∧ z < X) from
      fun h => hzX h.2.2.2)]
    refine sum_eq_zero fun m hm => ?_
    have hmz : m ≠ z := by
      have := mem_range.mp hm
      omega
    rw [ite_eq_right (show ¬(z.Coprime f ∧ z = m) from fun h => hmz h.2.symm), mul_zero]

/-- A sum over a subset as a sum over the whole set. -/
private lemma sum_subset_ite {α : Type*} [DecidableEq α] {s t : Finset α} (hst : s ⊆ t)
    (G : α → ℝ) : ∑ i ∈ t, (if i ∈ s then G i else 0) = ∑ i ∈ s, G i := by
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hst h, h⟩⟩

/-- The truncated diagonal sum differs from the partial sums by the tails. -/
private lemma abs_diagSum'_sub_diagPartial_le {q f ℓ X : ℕ} (hq : q ≠ 0)
    (hX : q * ((f - 1) / 2) * (q * ((f - 1) / 2)) < X) :
    |diagSum' q f ℓ - diagPartial q f ℓ X (2 ^ ℓ * X)| ≤
      ∑ n1 ∈ q.divisors, ∑ n2 ∈ q.divisors, ∑ n3 ∈ q.divisors, ∑ n4 ∈ q.divisors,
        if (n1 * n2).Coprime f ∧ (n3 * n4).Coprime f then
          tailSum (n1 * n2) (2 ^ ℓ * (n3 * n4)) ((f - 1) / 2) (2 ^ ℓ * X) else 0 := by
  classical
  set h := (f - 1) / 2 with hh
  set Y := 2 ^ ℓ * X with hY
  set J := q.divisors ×ˢ Icc 1 Y with hJ
  have hhY : h ≤ Y := by
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq
      have : h ≤ q * h * (q * h) := by
        calc h ≤ q * h := Nat.le_mul_of_pos_left h hq1
          _ ≤ q * h * (q * h) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hq1 hpos)
      have hXY : X ≤ Y := Nat.le_mul_of_pos_left X (Nat.two_pow_pos ℓ)
      omega
  have hsub : idx q f ⊆ J := by
    intro i hi
    simp only [idx, hJ, mem_product, mem_Icc] at hi ⊢
    exact ⟨hi.1, hi.2.1, hi.2.2.trans hhY⟩
  -- the partial-sum term
  set P := diagPartialTerm f ℓ X with hP
  have hz : ∀ k ∈ idx q f, ∀ l ∈ idx q f, k.1 * k.2 * (l.1 * l.2) < X := by
    intro k hk l hl
    simp only [idx, mem_product, mem_Icc] at hk hl
    have h1 : k.1 ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (Nat.dvd_of_mem_divisors hk.1)
    have h2 : l.1 ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (Nat.dvd_of_mem_divisors hl.1)
    calc k.1 * k.2 * (l.1 * l.2) ≤ q * h * (q * h) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 hk.2.2) (Nat.mul_le_mul h2 hl.2.2)
      _ < X := hX
  -- the truncated sum over the larger index set
  have hD : diagSum' q f ℓ = ∑ i ∈ J, ∑ j ∈ J, ∑ k ∈ J, ∑ l ∈ J,
      (if i ∈ idx q f ∧ j ∈ idx q f ∧ k ∈ idx q f ∧ l ∈ idx q f then P i j k l else 0) := by
    unfold diagSum'
    rw [← sum_subset_ite hsub]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ idx q f
    · rw [ite_eq_left hi, ← sum_subset_ite hsub]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ idx q f
      · rw [ite_eq_left hj, ← sum_subset_ite hsub]
        refine sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ idx q f
        · rw [ite_eq_left hk, ← sum_subset_ite hsub]
          refine sum_congr rfl fun l _ => ?_
          by_cases hl : l ∈ idx q f
          · rw [ite_eq_left hl, ite_eq_left (show i ∈ idx q f ∧ j ∈ idx q f ∧ k ∈ idx q f ∧
              l ∈ idx q f from ⟨hi, hj, hk, hl⟩), hP]
            unfold diagPartialTerm
            simp only [hz k hk l hl, and_true]
          · rw [ite_eq_right hl, ite_eq_right (fun h => hl h.2.2.2)]
        · rw [ite_eq_right hk]
          exact (sum_eq_zero fun l _ => ite_eq_right (fun h => hk h.2.2.1)).symm
      · rw [ite_eq_right hj]
        exact (sum_eq_zero fun k _ => sum_eq_zero fun l _ => ite_eq_right (fun h => hj h.2.1)).symm
    · rw [ite_eq_right hi]
      exact (sum_eq_zero fun j _ => sum_eq_zero fun k _ => sum_eq_zero fun l _ =>
        ite_eq_right (fun h => hi h.1)).symm
  -- the majorant of a term of the difference
  let Ψ : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℝ := fun i j k l =>
    if (i.1 * j.1).Coprime f ∧ (k.1 * l.1).Coprime f then
      tailTerm (i.1 * j.1) (2 ^ ℓ * (k.1 * l.1)) h i.2 j.2 k.2 l.2 else 0
  have habswt : ∀ i ∈ J, |wt' i| ≤ 1 / (i.2 : ℝ) := by
    intro i hi
    simp only [hJ, mem_product, mem_Icc] at hi
    have hk : (0 : ℝ) < i.2 := by exact_mod_cast hi.2.1
    rw [wt', abs_div, Nat.abs_cast]
    have hμ : |(ArithmeticFunction.moebius i.1 : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    exact div_le_div_of_nonneg_right hμ hk.le
  have hidx : ∀ i ∈ J, i ∉ idx q f → h < i.2 := by
    intro i hi hni
    simp only [hJ, mem_product, mem_Icc] at hi
    by_contra hle
    push Not at hle
    exact hni (by simp only [idx, mem_product, mem_Icc]; exact ⟨hi.1, hi.2.1, hle⟩)
  have hterm : ∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, ∀ l ∈ J,
      |(if i ∈ idx q f ∧ j ∈ idx q f ∧ k ∈ idx q f ∧ l ∈ idx q f then P i j k l else 0) -
        P i j k l| ≤ Ψ i j k l := by
    intro i hi j hj k hk l hl
    have hΨ0 : 0 ≤ Ψ i j k l := by
      simp only [Ψ, tailTerm]
      split_ifs <;> positivity
    by_cases hall : i ∈ idx q f ∧ j ∈ idx q f ∧ k ∈ idx q f ∧ l ∈ idx q f
    · rw [ite_eq_left hall, sub_self, abs_zero]
      exact hΨ0
    · rw [ite_eq_right hall, zero_sub, abs_neg, hP]
      unfold diagPartialTerm
      split_ifs with hc
      · obtain ⟨hc1, hc2, hE, -⟩ := hc
        have hc1' : (i.1 * j.1).Coprime f :=
          Nat.Coprime.coprime_dvd_left ⟨i.2 * j.2, by ring⟩ hc1
        have hc2' : (k.1 * l.1).Coprime f :=
          Nat.Coprime.coprime_dvd_left ⟨k.2 * l.2, by ring⟩ hc2
        have hE' : (i.1 * j.1) * (i.2 * j.2) = (2 ^ ℓ * (k.1 * l.1)) * (k.2 * l.2) := by
          rw [show (i.1 * j.1) * (i.2 * j.2) = i.1 * i.2 * (j.1 * j.2) by ring, hE]
          ring
        have hbig : h < i.2 ∨ h < j.2 ∨ h < k.2 ∨ h < l.2 := by
          by_contra hn
          push Not at hn
          apply hall
          refine ⟨?_, ?_, ?_, ?_⟩
          · by_contra h'; exact absurd (hidx i hi h') (by omega)
          · by_contra h'; exact absurd (hidx j hj h') (by omega)
          · by_contra h'; exact absurd (hidx k hk h') (by omega)
          · by_contra h'; exact absurd (hidx l hl h') (by omega)
        simp only [Ψ, ite_eq_left (And.intro hc1' hc2'), tailTerm, ite_eq_left (And.intro hE' hbig)]
        rw [abs_mul, abs_mul, abs_mul]
        calc |wt' i| * |wt' j| * |wt' k| * |wt' l|
            ≤ (1 / (i.2 : ℝ)) * (1 / (j.2 : ℝ)) * (1 / (k.2 : ℝ)) * (1 / (l.2 : ℝ)) := by
              gcongr
              · exact habswt i hi
              · exact habswt j hj
              · exact habswt k hk
              · exact habswt l hl
          _ = (1 : ℝ) / ((i.2 : ℝ) * j.2 * k.2 * l.2) := by
              rw [one_div_mul_one_div, one_div_mul_one_div, one_div_mul_one_div]
      · rw [abs_zero]
        exact hΨ0
  have hsum : diagPartial q f ℓ X Y = ∑ i ∈ J, ∑ j ∈ J, ∑ k ∈ J, ∑ l ∈ J, P i j k l := by
    rw [hP]
    rfl
  rw [hD, hsum]
  calc |∑ i ∈ J, ∑ j ∈ J, ∑ k ∈ J, ∑ l ∈ J,
        (if i ∈ idx q f ∧ j ∈ idx q f ∧ k ∈ idx q f ∧ l ∈ idx q f then P i j k l else 0) -
      ∑ i ∈ J, ∑ j ∈ J, ∑ k ∈ J, ∑ l ∈ J, P i j k l|
      = |∑ i ∈ J, ∑ j ∈ J, ∑ k ∈ J, ∑ l ∈ J,
        ((if i ∈ idx q f ∧ j ∈ idx q f ∧ k ∈ idx q f ∧ l ∈ idx q f then P i j k l else 0) -
          P i j k l)| := by
        simp only [← sum_sub_distrib]
    _ ≤ ∑ i ∈ J, ∑ j ∈ J, ∑ k ∈ J, ∑ l ∈ J,
        |(if i ∈ idx q f ∧ j ∈ idx q f ∧ k ∈ idx q f ∧ l ∈ idx q f then P i j k l else 0) -
          P i j k l| := abs_sum4_le _ _
    _ ≤ ∑ i ∈ J, ∑ j ∈ J, ∑ k ∈ J, ∑ l ∈ J, Ψ i j k l :=
        sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum fun k hk =>
          sum_le_sum fun l hl => hterm i hi j hj k hk l hl
    _ = _ := by
        rw [hJ, sum_prod4]
        refine sum_congr rfl fun n1 _ => sum_congr rfl fun n2 _ => sum_congr rfl fun n3 _ =>
          sum_congr rfl fun n4 _ => ?_
        simp only [Ψ]
        by_cases hc : (n1 * n2).Coprime f ∧ (n3 * n4).Coprime f
        · simp only [ite_eq_left hc]
          rfl
        · simp only [ite_eq_right hc, sum_const_zero]

private lemma sum_inv_sq_tail_le (h K : ℕ) :
    ∑ k ∈ Icc 1 K with h < k, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 / (h + 1) := by
  have h1 := sum_Ioo_inv_sq_le (α := ℝ) h (K + 1)
  calc ∑ k ∈ Icc 1 K with h < k, (1 : ℝ) / (k : ℝ) ^ 2
      ≤ ∑ k ∈ Ioo h (K + 1), (1 : ℝ) / (k : ℝ) ^ 2 := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hk
          simp only [mem_filter, mem_Icc] at hk
          simp only [mem_Ioo]
          omega
        · intro k _ _
          positivity
    _ ≤ 2 / ((h : ℝ) + 1) := by simpa [one_div] using h1

/-- Divisor pairs: `∑_{u ∈ S} τ(u) F(u) ≤ ∑_{a, b ≤ K} [a b ∈ S] F(a b)` for `S ⊆ [1, K]`. -/
private lemma sum_tau_mul_le (K : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 K) (F : ℕ → ℝ)
    (hF : ∀ u, 0 ≤ F u) :
    ∑ u ∈ S, (u.divisors.card : ℝ) * F u ≤
      ∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K, if a * b ∈ S then F (a * b) else 0 := by
  have e1 : ∑ u ∈ S, (u.divisors.card : ℝ) * F u = ∑ p ∈ S.sigma (fun u => u.divisors), F p.1 := by
    rw [sum_sigma]
    refine sum_congr rfl fun u _ => ?_
    simp only [sum_const, nsmul_eq_mul]
  rw [e1, ← sum_product', ← sum_filter]
  have himg : (S.sigma (fun u => u.divisors)).image (fun p => (p.2, p.1 / p.2)) ⊆
      (Icc 1 K ×ˢ Icc 1 K).filter (fun x : ℕ × ℕ => x.1 * x.2 ∈ S) := by
    intro x hx
    simp only [mem_image, mem_sigma, Nat.mem_divisors] at hx
    obtain ⟨⟨u, a⟩, ⟨hu, ⟨hau, hu0⟩⟩, rfl⟩ := hx
    dsimp only at hu hau hu0 ⊢
    have huK := mem_Icc.mp (hS hu)
    simp only [mem_filter, mem_product, mem_Icc]
    have ha0 : 0 < a := Nat.pos_of_dvd_of_pos hau (by omega)
    refine ⟨⟨⟨ha0, (Nat.le_of_dvd (by omega) hau).trans huK.2⟩, ⟨Nat.div_pos (Nat.le_of_dvd
      (by omega) hau) ha0, (Nat.div_le_self _ _).trans huK.2⟩⟩, ?_⟩
    rw [Nat.mul_div_cancel' hau]
    exact hu
  calc ∑ p ∈ S.sigma (fun u => u.divisors), F p.1
      = ∑ x ∈ (S.sigma (fun u => u.divisors)).image (fun p => (p.2, p.1 / p.2)),
          F (x.1 * x.2) := by
        rw [sum_image]
        · refine sum_congr rfl fun p hp => ?_
          simp only [mem_sigma, Nat.mem_divisors] at hp
          rw [Nat.mul_div_cancel' hp.2.1]
        · intro p hp p' hp' heq
          simp only [mem_coe, mem_sigma, Nat.mem_divisors] at hp hp'
          simp only [Prod.mk.injEq] at heq
          obtain ⟨h1, h2⟩ := heq
          have hpp : p.1 = p'.1 := by
            calc p.1 = p.2 * (p.1 / p.2) := (Nat.mul_div_cancel' hp.2.1).symm
              _ = p'.2 * (p'.1 / p'.2) := by rw [h2, h1]
              _ = p'.1 := Nat.mul_div_cancel' hp'.2.1
          exact Sigma.ext hpp (heq_of_eq h1)
    _ ≤ ∑ x ∈ (Icc 1 K ×ˢ Icc 1 K).filter (fun x : ℕ × ℕ => x.1 * x.2 ∈ S), F (x.1 * x.2) :=
        sum_le_sum_of_subset_of_nonneg himg (fun x _ _ => hF _)

private lemma sum_tau_sq_le (K : ℕ) :
    ∑ k ∈ Icc 1 K, (k.divisors.card : ℝ) * (1 / (k : ℝ) ^ 2) ≤ 4 := by
  refine (sum_tau_mul_le K (Icc 1 K) subset_rfl (fun u => 1 / (u : ℝ) ^ 2)
    (fun u => by positivity)).trans ?_
  calc ∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K, (if a * b ∈ Icc 1 K then 1 / ((a * b : ℕ) : ℝ) ^ 2 else 0)
      ≤ ∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K, (1 / (a : ℝ) ^ 2) * (1 / (b : ℝ) ^ 2) := by
        refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
        split_ifs
        · push_cast
          rw [mul_pow, one_div_mul_one_div]
        · positivity
    _ = (∑ a ∈ Icc 1 K, 1 / (a : ℝ) ^ 2) * ∑ b ∈ Icc 1 K, 1 / (b : ℝ) ^ 2 := by
        rw [sum_mul_sum]
    _ ≤ 2 * 2 := by
        have h1 := sum_inv_sq_le K
        have h0 : 0 ≤ ∑ a ∈ Icc 1 K, 1 / (a : ℝ) ^ 2 := sum_nonneg fun a _ => by positivity
        nlinarith
    _ = 4 := by norm_num

private lemma sum_tau_sq_tail_le (h K : ℕ) :
    ∑ k ∈ Icc 1 K with h < k, (k.divisors.card : ℝ) * (1 / (k : ℝ) ^ 2) ≤
      (6 + 2 * Real.log ((h : ℝ) + 1)) / ((h : ℝ) + 1) := by
  have hh0 : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  refine (sum_tau_mul_le K ((Icc 1 K).filter (h < ·)) (filter_subset _ _)
    (fun u => 1 / (u : ℝ) ^ 2) (fun u => by positivity)).trans ?_
  -- for each `a`, the sum over `b` with `h < a b`
  have hinner : ∀ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K, (if a * b ∈ (Icc 1 K).filter (h < ·) then
      1 / ((a * b : ℕ) : ℝ) ^ 2 else 0) ≤
      (if a ≤ h then 2 / ((a : ℝ) * ((h : ℝ) + 1)) else 2 / (a : ℝ) ^ 2) := by
    intro a ha
    have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
    have haR : (0 : ℝ) < a := by exact_mod_cast ha1
    calc ∑ b ∈ Icc 1 K, (if a * b ∈ (Icc 1 K).filter (h < ·) then
          1 / ((a * b : ℕ) : ℝ) ^ 2 else 0)
        ≤ ∑ b ∈ Icc 1 K with h / a < b, (1 / (a : ℝ) ^ 2) * (1 / (b : ℝ) ^ 2) := by
          rw [sum_filter]
          refine sum_le_sum fun b hb => ?_
          by_cases hab : a * b ∈ (Icc 1 K).filter (h < ·)
          · rw [ite_eq_left hab, ite_eq_left]
            · push_cast
              rw [mul_pow, one_div_mul_one_div]
            · have := (mem_filter.mp hab).2
              rw [Nat.div_lt_iff_lt_mul ha1]
              linarith [mul_comm a b]
          · rw [ite_eq_right hab]
            split_ifs <;> positivity
      _ = (1 / (a : ℝ) ^ 2) * ∑ b ∈ Icc 1 K with h / a < b, 1 / (b : ℝ) ^ 2 := by
          rw [mul_sum]
      _ ≤ (1 / (a : ℝ) ^ 2) * (2 / ((h / a : ℕ) + 1)) := by
          gcongr
          exact sum_inv_sq_tail_le (h / a) K
      _ ≤ _ := by
          have hlt : h < a * (h / a + 1) := Nat.lt_mul_div_succ h ha1
          split_ifs with hah
          · -- `2 / (h/a + 1) ≤ 2 a / (h + 1)`
            have hle : (h : ℝ) + 1 ≤ (a : ℝ) * (((h / a : ℕ) : ℝ) + 1) := by
              have : h + 1 ≤ a * (h / a + 1) := hlt
              exact_mod_cast this
            have hpos : (0 : ℝ) < ((h / a : ℕ) : ℝ) + 1 := by positivity
            calc 1 / (a : ℝ) ^ 2 * (2 / (((h / a : ℕ) : ℝ) + 1)) =
                  2 / ((a : ℝ) * ((a : ℝ) * (((h / a : ℕ) : ℝ) + 1))) := by
                  field_simp
              _ ≤ 2 / ((a : ℝ) * ((h : ℝ) + 1)) := by
                  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
                  exact mul_le_mul_of_nonneg_left hle haR.le
          · have hpos : (1 : ℝ) ≤ ((h / a : ℕ) : ℝ) + 1 := by
              linarith [Nat.cast_nonneg (α := ℝ) (h / a)]
            calc 1 / (a : ℝ) ^ 2 * (2 / (((h / a : ℕ) : ℝ) + 1)) ≤ 1 / (a : ℝ) ^ 2 * (2 / 1) := by
                  gcongr
              _ = 2 / (a : ℝ) ^ 2 := by ring
  refine (sum_le_sum hinner).trans ?_
  rw [sum_ite]
  have hA : ∑ a ∈ (Icc 1 K).filter (· ≤ h), 2 / ((a : ℝ) * ((h : ℝ) + 1)) ≤
      2 * (1 + Real.log h) / ((h : ℝ) + 1) := by
    calc ∑ a ∈ (Icc 1 K).filter (· ≤ h), 2 / ((a : ℝ) * ((h : ℝ) + 1))
        ≤ ∑ a ∈ Icc 1 h, 2 / ((a : ℝ) * ((h : ℝ) + 1)) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro a ha
            simp only [mem_filter, mem_Icc] at ha ⊢
            omega
          · intro a _ _
            positivity
      _ = 2 / ((h : ℝ) + 1) * (harmonic h : ℝ) := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum]
          refine sum_congr rfl fun a ha => ?_
          have : (0 : ℝ) < a := by exact_mod_cast (mem_Icc.mp ha).1
          push_cast
          field_simp
      _ ≤ 2 / ((h : ℝ) + 1) * (1 + Real.log h) := by
          gcongr
          exact_mod_cast harmonic_le_one_add_log h
      _ = 2 * (1 + Real.log h) / ((h : ℝ) + 1) := by ring
  have hB : ∑ a ∈ (Icc 1 K).filter (fun a => ¬ a ≤ h), 2 / (a : ℝ) ^ 2 ≤ 4 / ((h : ℝ) + 1) := by
    have := sum_inv_sq_tail_le h K
    have e : (Icc 1 K).filter (fun a => ¬ a ≤ h) = (Icc 1 K).filter (h < ·) := by
      ext a
      simp only [mem_filter, not_le]
    rw [e]
    calc ∑ a ∈ (Icc 1 K).filter (h < ·), 2 / (a : ℝ) ^ 2
        = 2 * ∑ a ∈ (Icc 1 K).filter (h < ·), 1 / (a : ℝ) ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl fun a _ => by ring
      _ ≤ 2 * (2 / ((h : ℝ) + 1)) := by gcongr
      _ = 4 / ((h : ℝ) + 1) := by ring
  have hlog : Real.log h ≤ Real.log ((h : ℝ) + 1) := by
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · rw [h0]
      simp
    · exact Real.log_le_log (by exact_mod_cast hpos) (by linarith)
  calc _ ≤ 2 * (1 + Real.log h) / ((h : ℝ) + 1) + 4 / ((h : ℝ) + 1) := add_le_add hA hB
    _ ≤ (6 + 2 * Real.log ((h : ℝ) + 1)) / ((h : ℝ) + 1) := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hh0.le
        linarith

/-- One weighted term of the tail: `k₁ > h`. -/
private lemma tailW_term_bound {A B h K : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ∑ k1 ∈ Icc 1 K, ∑ k2 ∈ Icc 1 K, ∑ k3 ∈ Icc 1 K, ∑ k4 ∈ Icc 1 K,
      (if A * (k1 * k2) = B * (k3 * k4) ∧ h < k1 then
        (1 : ℝ) / ((k1 : ℝ) * k2 * k3 * k4) else 0) ≤
      4 * (A.divisors.card : ℝ) * B / A * ((6 + 2 * Real.log ((h : ℝ) + 1)) / ((h : ℝ) + 1)) := by
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hτA : (0 : ℝ) ≤ (A.divisors.card : ℝ) := Nat.cast_nonneg _
  calc _ = ∑ k1 ∈ Icc 1 K, ∑ k2 ∈ Icc 1 K, (if h < k1 then 1 / ((k1 : ℝ) * k2) else 0) *
        ∑ k3 ∈ Icc 1 K, ∑ k4 ∈ Icc 1 K,
          (if B * (k3 * k4) = A * (k1 * k2) then (1 : ℝ) / ((k3 : ℝ) * k4) else 0) := by
        refine sum_congr rfl fun k1 _ => sum_congr rfl fun k2 _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun k3 _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun k4 _ => ?_
        by_cases hk : h < k1
        · by_cases hc : A * (k1 * k2) = B * (k3 * k4)
          · rw [ite_eq_left ⟨hc, hk⟩, ite_eq_left hk, ite_eq_left hc.symm]
            field_simp
          · rw [ite_eq_right (fun h' => hc h'.1), ite_eq_right (Ne.symm hc), mul_zero]
        · rw [ite_eq_right (fun h' => hk h'.2), ite_eq_right hk, zero_mul]
    _ ≤ ∑ k1 ∈ Icc 1 K, ∑ k2 ∈ Icc 1 K, (if h < k1 then 1 / ((k1 : ℝ) * k2) else 0) *
        ((A.divisors.card : ℝ) * (k1.divisors.card : ℝ) * (k2.divisors.card : ℝ) * B /
          ((A : ℝ) * (k1 * k2))) := by
        refine sum_le_sum fun k1 hk1 => sum_le_sum fun k2 hk2 => ?_
        have h1 := mem_Icc.mp hk1
        have h2 := mem_Icc.mp hk2
        apply mul_le_mul_of_nonneg_left _ (by split_ifs <;> positivity)
        have hc1 : 1 ≤ A * (k1 * k2) := Nat.mul_le_mul hA (Nat.mul_le_mul h1.1 h2.1)
        refine (sum_fiber_inv_le K hB hc1).trans ?_
        have hτ : ((A * (k1 * k2)).divisors.card : ℝ) ≤
            (A.divisors.card : ℝ) * (k1.divisors.card : ℝ) * (k2.divisors.card : ℝ) := by
          have e1 := DirichletPolynomial.card_divisors_mul_le A (k1 * k2)
          have e2 := DirichletPolynomial.card_divisors_mul_le k1 k2
          have : (A * (k1 * k2)).divisors.card ≤ A.divisors.card * (k1.divisors.card *
              k2.divisors.card) := e1.trans (Nat.mul_le_mul_left _ e2)
          rw [mul_assoc]
          exact_mod_cast this
        push_cast
        gcongr
    _ = (A.divisors.card : ℝ) * B / A *
        ((∑ k1 ∈ Icc 1 K, if h < k1 then (k1.divisors.card : ℝ) * (1 / (k1 : ℝ) ^ 2) else 0) *
          ∑ k2 ∈ Icc 1 K, (k2.divisors.card : ℝ) * (1 / (k2 : ℝ) ^ 2)) := by
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl fun k1 hk1 => ?_
        rw [mul_sum]
        refine sum_congr rfl fun k2 hk2 => ?_
        have h1 : (0 : ℝ) < k1 := by exact_mod_cast (mem_Icc.mp hk1).1
        have h2 : (0 : ℝ) < k2 := by exact_mod_cast (mem_Icc.mp hk2).1
        split_ifs
        · field_simp
        · simp
    _ ≤ (A.divisors.card : ℝ) * B / A *
        (((6 + 2 * Real.log ((h : ℝ) + 1)) / ((h : ℝ) + 1)) * 4) := by
        have hS1 : (∑ k1 ∈ Icc 1 K, if h < k1 then (k1.divisors.card : ℝ) * (1 / (k1 : ℝ) ^ 2)
            else 0) ≤ (6 + 2 * Real.log ((h : ℝ) + 1)) / ((h : ℝ) + 1) := by
          rw [← sum_filter]
          exact sum_tau_sq_tail_le h K
        have hS2 := sum_tau_sq_le K
        have h0 : 0 ≤ ∑ k1 ∈ Icc 1 K, if h < k1 then (k1.divisors.card : ℝ) *
            (1 / (k1 : ℝ) ^ 2) else 0 := sum_nonneg fun k1 _ => by split_ifs <;> positivity
        have h0' : 0 ≤ ∑ k2 ∈ Icc 1 K, (k2.divisors.card : ℝ) * (1 / (k2 : ℝ) ^ 2) :=
          sum_nonneg fun k2 _ => by positivity
        have hlog : 0 ≤ Real.log ((h : ℝ) + 1) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) h])
        have hb : 0 ≤ (6 + 2 * Real.log ((h : ℝ) + 1)) / ((h : ℝ) + 1) := by positivity
        gcongr
    _ = 4 * (A.divisors.card : ℝ) * B / A *
        ((6 + 2 * Real.log ((h : ℝ) + 1)) / ((h : ℝ) + 1)) := by ring

/-- Diagonal solutions with a large variable are few, uniformly in the range. -/
private lemma tailSum_le {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (h K : ℕ) :
    tailSum A B h K ≤ 8 * ((A.divisors.card : ℝ) * B / A + (B.divisors.card : ℝ) * A / B) *
      (6 + 2 * Real.log ((h : ℝ) + 1)) / ((h : ℝ) + 1) := by
  set St := (6 + 2 * Real.log ((h : ℝ) + 1)) / ((h : ℝ) + 1) with hSt
  have hle : ∀ k1 k2 k3 k4 : ℕ,
      (if A * (k1 * k2) = B * (k3 * k4) ∧ (h < k1 ∨ h < k2 ∨ h < k3 ∨ h < k4) then
        (1 : ℝ) / ((k1 : ℝ) * k2 * k3 * k4) else 0) ≤
      (if A * (k1 * k2) = B * (k3 * k4) ∧ h < k1 then (1 : ℝ) / ((k1 : ℝ) * k2 * k3 * k4)
        else 0) +
      (if A * (k2 * k1) = B * (k3 * k4) ∧ h < k2 then (1 : ℝ) / ((k2 : ℝ) * k1 * k3 * k4)
        else 0) +
      (if B * (k3 * k4) = A * (k1 * k2) ∧ h < k3 then (1 : ℝ) / ((k3 : ℝ) * k4 * k1 * k2)
        else 0) +
      (if B * (k4 * k3) = A * (k1 * k2) ∧ h < k4 then (1 : ℝ) / ((k4 : ℝ) * k3 * k1 * k2)
        else 0) := by
    intro k1 k2 k3 k4
    have e1 : (1 : ℝ) / ((k2 : ℝ) * k1 * k3 * k4) = 1 / ((k1 : ℝ) * k2 * k3 * k4) := by ring_nf
    have e2 : (1 : ℝ) / ((k3 : ℝ) * k4 * k1 * k2) = 1 / ((k1 : ℝ) * k2 * k3 * k4) := by ring_nf
    have e3 : (1 : ℝ) / ((k4 : ℝ) * k3 * k1 * k2) = 1 / ((k1 : ℝ) * k2 * k3 * k4) := by ring_nf
    rw [e1, e2, e3, mul_comm k2 k1, mul_comm k4 k3]
    have hw : (0 : ℝ) ≤ 1 / ((k1 : ℝ) * k2 * k3 * k4) := by positivity
    by_cases hc : A * (k1 * k2) = B * (k3 * k4)
    · simp only [hc, true_and]
      split_ifs <;> first | linarith | (exfalso; tauto)
    · simp only [hc, Ne.symm hc, false_and, ite_false, add_zero, le_refl]
  unfold tailSum tailTerm
  calc _ ≤ _ := sum_le_sum fun k1 _ => sum_le_sum fun k2 _ => sum_le_sum fun k3 _ =>
          sum_le_sum fun k4 _ => hle k1 k2 k3 k4
    _ = (∑ k1 ∈ Icc 1 K, ∑ k2 ∈ Icc 1 K, ∑ k3 ∈ Icc 1 K, ∑ k4 ∈ Icc 1 K,
          (if A * (k1 * k2) = B * (k3 * k4) ∧ h < k1 then (1 : ℝ) / ((k1 : ℝ) * k2 * k3 * k4)
            else 0)) +
        (∑ k2 ∈ Icc 1 K, ∑ k1 ∈ Icc 1 K, ∑ k3 ∈ Icc 1 K, ∑ k4 ∈ Icc 1 K,
          (if A * (k2 * k1) = B * (k3 * k4) ∧ h < k2 then (1 : ℝ) / ((k2 : ℝ) * k1 * k3 * k4)
            else 0)) +
        (∑ k3 ∈ Icc 1 K, ∑ k4 ∈ Icc 1 K, ∑ k1 ∈ Icc 1 K, ∑ k2 ∈ Icc 1 K,
          (if B * (k3 * k4) = A * (k1 * k2) ∧ h < k3 then (1 : ℝ) / ((k3 : ℝ) * k4 * k1 * k2)
            else 0)) +
        (∑ k4 ∈ Icc 1 K, ∑ k3 ∈ Icc 1 K, ∑ k1 ∈ Icc 1 K, ∑ k2 ∈ Icc 1 K,
          (if B * (k4 * k3) = A * (k1 * k2) ∧ h < k4 then (1 : ℝ) / ((k4 : ℝ) * k3 * k1 * k2)
            else 0)) := by
        simp only [sum_add_distrib]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_) ?_
        · rw [sum_comm]
        · rw [sum_swap_pairs]
        · rw [sum_swap_pairs]
          exact sum_comm
    _ ≤ 4 * (A.divisors.card : ℝ) * B / A * St + 4 * (A.divisors.card : ℝ) * B / A * St +
        4 * (B.divisors.card : ℝ) * A / B * St + 4 * (B.divisors.card : ℝ) * A / B * St := by
        gcongr
        · exact tailW_term_bound hA hB
        · exact tailW_term_bound hA hB
        · exact tailW_term_bound hB hA
        · exact tailW_term_bound hB hA
    _ = 8 * ((A.divisors.card : ℝ) * B / A + (B.divisors.card : ℝ) * A / B) *
        (6 + 2 * Real.log ((h : ℝ) + 1)) / ((h : ℝ) + 1) := by
        rw [hSt]
        ring

/-- The truncated diagonal sum against the diagonal series. -/
private lemma diagSum'_sub_tsum_bound (ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q f : ℕ, 3 ≤ q → Odd q → f ∣ q → ∀ S : ℝ,
      HasSum (diagTerm q f ℓ) S →
        |diagSum' q f ℓ - S| ≤ C * (q : ℝ) ^ (2 + ε) / (f : ℝ) ^ 3 := by
  set η := ε / 8 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨C₁, hC₁, hdiv⟩ := card_divisors_le_rpow hη0
  set K : ℝ := 1 + 2 ^ ℓ with hK
  have hK1 : 1 ≤ K := by
    rw [hK]
    linarith [show (0 : ℝ) ≤ 2 ^ ℓ by positivity]
  set C : ℝ := C₁ ^ 5 * K ^ η * K * 16 * (6 + 2 / η) with hC
  refine ⟨C, by positivity, fun q f hq hodd hfq S hS => ?_⟩
  have hq0 : q ≠ 0 := by omega
  have hfodd : Odd f := hodd.of_dvd_nat hfq
  have hf0 : 0 < f := Nat.pos_of_dvd_of_pos hfq (by omega)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hfR : (0 : ℝ) < f := by exact_mod_cast hf0
  have hfq' : (f : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (by omega) hfq
  set h := (f - 1) / 2 with hh
  set Q : ℝ := (q : ℝ) ^ 2 / (f : ℝ) ^ 2 with hQ
  set T : ℝ := C₁ * (K * (q : ℝ) ^ 2) ^ η with hT
  have hT0 : 0 ≤ T := by positivity
  set E : ℝ := (q.divisors.card : ℝ) ^ 4 *
    (8 * (T * (K * Q)) * (6 + 2 * Real.log (h + 1)) / (h + 1)) with hE
  -- the bound for every large truncation
  have hsmall : ∀ n ∈ q.divisors, n.Coprime f → (n : ℝ) * f ≤ q := by
    intro n hn hcop
    exact_mod_cast Nat.le_of_dvd (by omega)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop (Nat.dvd_of_mem_divisors hn) hfq)
  have hpair : ∀ n ∈ q.divisors, ∀ n' ∈ q.divisors, (n * n').Coprime f →
      ((n * n' : ℕ) : ℝ) ≤ Q := by
    intro n hn n' hn' hcop
    have h1 := hsmall n hn (Nat.Coprime.coprime_mul_right hcop)
    have h2 := hsmall n' hn' (Nat.Coprime.coprime_mul_left hcop)
    rw [hQ, le_div_iff₀ (by positivity)]
    push_cast
    calc (n : ℝ) * n' * (f : ℝ) ^ 2 = ((n : ℝ) * f) * ((n' : ℝ) * f) := by ring
      _ ≤ (q : ℝ) * q := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (q : ℝ) ^ 2 := by ring
  have hQq : Q ≤ (q : ℝ) ^ 2 := by
    rw [hQ]
    apply div_le_self (by positivity)
    have : (1 : ℝ) ≤ f := by exact_mod_cast hf0
    nlinarith
  have hterm : ∀ X : ℕ, ∀ n1 ∈ q.divisors, ∀ n2 ∈ q.divisors, ∀ n3 ∈ q.divisors,
      ∀ n4 ∈ q.divisors, (if (n1 * n2).Coprime f ∧ (n3 * n4).Coprime f then
        tailSum (n1 * n2) (2 ^ ℓ * (n3 * n4)) h (2 ^ ℓ * X) else 0) ≤
        8 * (T * (K * Q)) * (6 + 2 * Real.log (h + 1)) / (h + 1) := by
    intro X n1 hn1 n2 hn2 n3 hn3 n4 hn4
    have hlog : 0 ≤ Real.log ((h : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) h])
    split_ifs with hc
    · have h1 : ∀ n ∈ q.divisors, 1 ≤ n := fun n hn => Nat.pos_of_mem_divisors hn
      have hA : 1 ≤ n1 * n2 := Nat.mul_le_mul (h1 n1 hn1) (h1 n2 hn2)
      have hB : 1 ≤ 2 ^ ℓ * (n3 * n4) :=
        Nat.mul_le_mul (Nat.one_le_two_pow) (Nat.mul_le_mul (h1 n3 hn3) (h1 n4 hn4))
      refine (tailSum_le hA hB h _).trans ?_
      have hAQ := hpair n1 hn1 n2 hn2 hc.1
      have hBQ : ((2 ^ ℓ * (n3 * n4) : ℕ) : ℝ) ≤ 2 ^ ℓ * Q := by
        have := hpair n3 hn3 n4 hn4 hc.2
        push_cast at this ⊢
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have hAR : (1 : ℝ) ≤ ((n1 * n2 : ℕ) : ℝ) := by exact_mod_cast hA
      have hBR : (1 : ℝ) ≤ ((2 ^ ℓ * (n3 * n4) : ℕ) : ℝ) := by exact_mod_cast hB
      have hτA : ((n1 * n2).divisors.card : ℝ) ≤ T := by
        refine (hdiv _ hA).trans ?_
        rw [hT]
        gcongr
        calc ((n1 * n2 : ℕ) : ℝ) ≤ Q := hAQ
          _ ≤ (q : ℝ) ^ 2 := hQq
          _ ≤ K * (q : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) hK1
      have hτB : ((2 ^ ℓ * (n3 * n4)).divisors.card : ℝ) ≤ T := by
        refine (hdiv _ hB).trans ?_
        rw [hT]
        gcongr
        calc ((2 ^ ℓ * (n3 * n4) : ℕ) : ℝ) ≤ 2 ^ ℓ * Q := hBQ
          _ ≤ K * (q : ℝ) ^ 2 := by
            rw [hK]
            have : (0 : ℝ) ≤ 2 ^ ℓ := by positivity
            nlinarith
      have hsum : ((n1 * n2).divisors.card : ℝ) * ((2 ^ ℓ * (n3 * n4) : ℕ) : ℝ) /
            ((n1 * n2 : ℕ) : ℝ) + ((2 ^ ℓ * (n3 * n4)).divisors.card : ℝ) *
            ((n1 * n2 : ℕ) : ℝ) / ((2 ^ ℓ * (n3 * n4) : ℕ) : ℝ) ≤ T * (K * Q) := by
        have e1 : ((n1 * n2).divisors.card : ℝ) * ((2 ^ ℓ * (n3 * n4) : ℕ) : ℝ) /
            ((n1 * n2 : ℕ) : ℝ) ≤ T * (2 ^ ℓ * Q) := by
          rw [div_le_iff₀ (by positivity)]
          calc ((n1 * n2).divisors.card : ℝ) * ((2 ^ ℓ * (n3 * n4) : ℕ) : ℝ)
              ≤ T * (2 ^ ℓ * Q) := mul_le_mul hτA hBQ (by positivity) hT0
            _ ≤ T * (2 ^ ℓ * Q) * ((n1 * n2 : ℕ) : ℝ) :=
                le_mul_of_one_le_right (by positivity) hAR
        have e2 : ((2 ^ ℓ * (n3 * n4)).divisors.card : ℝ) * ((n1 * n2 : ℕ) : ℝ) /
            ((2 ^ ℓ * (n3 * n4) : ℕ) : ℝ) ≤ T * Q := by
          rw [div_le_iff₀ (by positivity)]
          calc ((2 ^ ℓ * (n3 * n4)).divisors.card : ℝ) * ((n1 * n2 : ℕ) : ℝ)
              ≤ T * Q := mul_le_mul hτB hAQ (by positivity) hT0
            _ ≤ T * Q * ((2 ^ ℓ * (n3 * n4) : ℕ) : ℝ) :=
                le_mul_of_one_le_right (by positivity) hBR
        have : T * (K * Q) = T * (2 ^ ℓ * Q) + T * Q := by rw [hK]; ring
        linarith
      have hden : (0 : ℝ) < (h : ℝ) + 1 := by positivity
      have hL0 : (0 : ℝ) ≤ 6 + 2 * Real.log ((h : ℝ) + 1) := by linarith
      apply div_le_div_of_nonneg_right _ hden.le
      apply mul_le_mul_of_nonneg_right _ hL0
      linarith
    · positivity
  have hbound : ∀ X : ℕ, q * h * (q * h) < X →
      |diagSum' q f ℓ - ∑ m ∈ range X, diagTerm q f ℓ m| ≤ E := by
    intro X hX
    rw [sum_range_diagTerm hq0]
    refine (abs_diagSum'_sub_diagPartial_le hq0 hX).trans ?_
    calc _ ≤ ∑ n1 ∈ q.divisors, ∑ n2 ∈ q.divisors, ∑ n3 ∈ q.divisors, ∑ n4 ∈ q.divisors,
          8 * (T * (K * Q)) * (6 + 2 * Real.log (h + 1)) / (h + 1) :=
          sum_le_sum fun n1 hn1 => sum_le_sum fun n2 hn2 => sum_le_sum fun n3 hn3 =>
            sum_le_sum fun n4 hn4 => hterm X n1 hn1 n2 hn2 n3 hn3 n4 hn4
      _ = E := by
          rw [hE]
          simp only [sum_const, nsmul_eq_mul]
          ring
  -- pass to the limit
  have hlim : |diagSum' q f ℓ - S| ≤ E := by
    have ht := hS.tendsto_sum_nat
    have ht' : Filter.Tendsto (fun X => |diagSum' q f ℓ - ∑ m ∈ range X, diagTerm q f ℓ m|)
        Filter.atTop (nhds |diagSum' q f ℓ - S|) :=
      (tendsto_const_nhds.sub ht).abs
    exact le_of_tendsto ht' (Filter.eventually_atTop.mpr ⟨q * h * (q * h) + 1,
      fun X hX => hbound X (by omega)⟩)
  refine hlim.trans ?_
  -- the final arithmetic
  have hcard : (q.divisors.card : ℝ) ≤ C₁ * (q : ℝ) ^ η := hdiv q (by omega)
  have hqη : (1 : ℝ) ≤ (q : ℝ) ^ η := Real.one_le_rpow hqR hη0.le
  have hh1 : (f : ℝ) / 2 ≤ (h : ℝ) + 1 := by
    obtain ⟨m, hm⟩ := hfodd
    have : h = m := by omega
    rw [this, hm]
    push_cast
    linarith
  have hhq : (h : ℝ) + 1 ≤ q := by
    have : h + 1 ≤ f := by omega
    calc (h : ℝ) + 1 = ((h + 1 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ f := by exact_mod_cast this
      _ ≤ q := hfq'
  have hlog : 6 + 2 * Real.log ((h : ℝ) + 1) ≤ (6 + 2 / η) * (q : ℝ) ^ η := by
    have h1 : Real.log ((h : ℝ) + 1) ≤ Real.log q :=
      Real.log_le_log (by positivity) hhq
    have h2 : Real.log q ≤ (q : ℝ) ^ η / η := Real.log_le_rpow_div (by positivity) hη0
    calc 6 + 2 * Real.log ((h : ℝ) + 1) ≤ 6 + 2 * ((q : ℝ) ^ η / η) := by linarith
      _ = 6 + 2 / η * (q : ℝ) ^ η := by ring
      _ ≤ 6 * (q : ℝ) ^ η + 2 / η * (q : ℝ) ^ η := by linarith
      _ = (6 + 2 / η) * (q : ℝ) ^ η := by ring
  have hTq : T = C₁ * K ^ η * ((q : ℝ) ^ η) ^ 2 := by
    rw [hT, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    push_cast
    ring_nf
  have hlog0 : 0 ≤ 6 + 2 * Real.log ((h : ℝ) + 1) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ (h : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) h])
    linarith
  calc E ≤ (C₁ * (q : ℝ) ^ η) ^ 4 * (8 * (T * (K * Q)) * ((6 + 2 / η) * (q : ℝ) ^ η) /
        ((f : ℝ) / 2)) := by
        rw [hE]
        gcongr
    _ = C * (((q : ℝ) ^ η) ^ 7 * (q : ℝ) ^ 2) / (f : ℝ) ^ 3 := by
        rw [hTq, hC, hQ]
        field_simp
        ring
    _ ≤ C * (q : ℝ) ^ (2 + ε) / (f : ℝ) ^ 3 := by
        have hpow : ((q : ℝ) ^ η) ^ 7 * (q : ℝ) ^ 2 ≤ (q : ℝ) ^ (2 + ε) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_add (by positivity)]
          apply Real.rpow_le_rpow_of_exponent_le hqR
          rw [hη]
          push_cast
          linarith
        gcongr

/-- The diagonal series as an Euler product. -/
private lemma hasSum_diagTerm (ℓ : ℕ) {q f : ℕ} (hq : 3 ≤ q) (hodd : Odd q) (hfq : f ∣ q) :
    HasSum (diagTerm q f ℓ) (diagConst q f ℓ) := by
  classical
  have hq0 : q ≠ 0 := by omega
  have h2q := two_not_dvd_of_odd hodd
  have hsum := summable_dnorm (f := f) (ℓ := ℓ) hq0
  have hprod := EulerProduct.eulerProduct_hasProd (f := dnorm q f ℓ) (dnorm_one hodd hfq)
    (fun {m n} h => dnorm_mul hodd hfq h) hsum (by simp [dnorm])
  let s : ℕ → ℝ := fun p => (1 + 1 / (p : ℝ) ^ 2) / (1 - 1 / (p : ℝ) ^ 2) ^ 3
  let Lv : ℕ → ℝ := fun p => if p = 2 then 16 * (3 * ℓ + 5) / (27 * (ℓ + 1)) else
    if p ∣ f then 1 else if p ∣ q then 2 * (p : ℝ) ^ 2 * (3 * p + 1) / ((p : ℝ) + 1) ^ 3 else s p
  have hL : ∀ p : Nat.Primes, ∑' e, dnorm q f ℓ ((p : ℕ) ^ e) = Lv p := by
    intro p
    simp only [Lv]
    by_cases hp2 : (p : ℕ) = 2
    · rw [ite_eq_left hp2, hp2]
      exact (hasSum_dnorm_two hodd hfq).tsum_eq
    rw [ite_eq_right hp2]
    by_cases hpf : (p : ℕ) ∣ f
    · rw [ite_eq_left hpf]
      exact (hasSum_dnorm_dvd_f hodd hfq p.prop hp2 hpf).tsum_eq
    rw [ite_eq_right hpf]
    by_cases hpq : (p : ℕ) ∣ q
    · rw [ite_eq_left hpq]
      exact (hasSum_dnorm_dvd_q hodd hfq p.prop hp2 hpq hpf).tsum_eq
    · rw [ite_eq_right hpq]
      exact (hasSum_dnorm_not_dvd hodd hfq p.prop hp2 hpq).tsum_eq
  have hs0 : ∀ p : ℕ, 2 ≤ p → s p ≠ 0 := by
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
    have hy1 : 1 / (p : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    have : (0 : ℝ) < 1 - 1 / (p : ℝ) ^ 2 := by linarith
    simp only [s]
    positivity
  let ρ : ℕ → ℝ := fun p => Lv p / s p
  have hLsρ : (fun p : Nat.Primes => ∑' e, dnorm q f ℓ ((p : ℕ) ^ e)) =
      fun p : Nat.Primes => s p * ρ p := by
    funext p
    rw [hL p]
    simp only [ρ]
    field_simp [hs0 p p.prop.two_le]
  set P : Finset Nat.Primes := (insert 2 q.primeFactors).preimage (fun p : Nat.Primes => (p : ℕ))
    Subtype.coe_injective.injOn with hP
  have hmemP : ∀ p : Nat.Primes, p ∈ P ↔ (p : ℕ) ∈ insert 2 q.primeFactors :=
    fun p => Finset.mem_preimage
  have hρ1 : ∀ p ∉ P, ρ (p : ℕ) = 1 := by
    intro p hp
    have hp2 : (p : ℕ) ≠ 2 := by
      intro h
      apply hp
      rw [hmemP, Finset.mem_insert]
      exact Or.inl h
    have hpq : ¬ (p : ℕ) ∣ q := by
      intro h
      apply hp
      rw [hmemP, Finset.mem_insert, Nat.mem_primeFactors]
      exact Or.inr ⟨p.prop, h, hq0⟩
    have hpf : ¬ (p : ℕ) ∣ f := fun h => hpq (h.trans hfq)
    simp only [ρ, Lv, ite_eq_right hp2, ite_eq_right hpf, ite_eq_right hpq]
    exact div_self (hs0 p p.prop.two_le)
  have hρP : HasProd (fun p : Nat.Primes => ρ p) (∏ p ∈ P, ρ p) :=
    hasProd_prod_of_ne_finset_one hρ1
  have hmul := hasProd_zeta_ratio.mul hρP
  have hmul' : HasProd (fun p : Nat.Primes => ∑' e, dnorm q f ℓ ((p : ℕ) ^ e))
      (5 * Real.pi ^ 4 / 72 * ∏ p ∈ P, ρ p) := by
    rw [hLsρ]
    exact hmul
  have heq : ∑' n, dnorm q f ℓ n = 5 * Real.pi ^ 4 / 72 * ∏ p ∈ P, ρ p := hprod.unique hmul'
  -- the finitely many local ratios
  have h2pf : 2 ∉ q.primeFactors := fun h => h2q (Nat.dvd_of_mem_primeFactors h)
  have hPprod : ∏ p ∈ P, ρ p = (3 * ℓ + 5) / (5 * (ℓ + 1)) *
      ∏ p ∈ q.primeFactors, localRatio p f := by
    have hpre : ∏ p ∈ P, ρ (p : ℕ) = ∏ x ∈ insert 2 q.primeFactors, ρ x := by
      rw [hP]
      exact Finset.prod_preimage _ _ _ ρ (fun x hx hxr => by
        exfalso
        apply hxr
        have hxp : x.Prime := by
          rcases Finset.mem_insert.mp hx with h | h
          · rw [h]; exact Nat.prime_two
          · exact Nat.prime_of_mem_primeFactors h
        exact ⟨⟨x, hxp⟩, rfl⟩)
    rw [hpre, Finset.prod_insert h2pf]
    congr 1
    · simp only [ρ, Lv, s, ite_true]
      have hl : ((ℓ : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      norm_num
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpq := Nat.dvd_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := fun h => h2pf (h ▸ hp)
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
      have hpR : (p : ℝ) ≠ 0 := by positivity
      have hp1' : (p : ℝ) + 1 ≠ 0 := by positivity
      have hp21 : (p : ℝ) ^ 2 + 1 ≠ 0 := by positivity
      have hpm : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      simp only [ρ, Lv, s, localRatio, ite_eq_right hp2]
      by_cases hpf : p ∣ f
      · rw [ite_eq_left hpf, ite_eq_left hpf]
        field_simp
        ring
      · rw [ite_eq_right hpf, ite_eq_left hpq, ite_eq_right hpf]
        field_simp
        ring
  -- back to the diagonal terms
  have hdt : diagTerm q f ℓ = fun m => ((ℓ : ℝ) + 1) / 2 ^ ℓ * dnorm q f ℓ m := by
    funext m
    unfold diagTerm dnorm
    have hl : ((ℓ : ℝ) + 1) ≠ 0 := by positivity
    by_cases hm : (m : ℝ) = 0
    · simp [hm]
    · field_simp
  rw [hdt]
  convert (hsum.of_norm.hasSum).mul_left (((ℓ : ℝ) + 1) / 2 ^ ℓ) using 1
  rw [heq, hPprod, diagConst]
  have hl : ((ℓ : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- The diagonal sum is close to its Euler product. -/
private lemma diagSum_approx (ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q f : ℕ, 3 ≤ q → Odd q → f ∣ q →
      |diagSum q f ℓ - ((f : ℝ) / Real.pi) ^ 4 * diagConst q f ℓ| ≤
        C * (q : ℝ) ^ (2 + ε) * f := by
  obtain ⟨C₁, hC₁, h1⟩ := diagSum_sub_diagSum'_bound ℓ hε
  obtain ⟨C₂, hC₂, h2⟩ := diagSum'_sub_tsum_bound ℓ hε
  refine ⟨C₁ + C₂, by positivity, fun q f hq hodd hfq => ?_⟩
  have hf0 : 0 < f := Nat.pos_of_dvd_of_pos hfq (by omega)
  have hfR : (0 : ℝ) < f := by exact_mod_cast hf0
  have hpi : 0 < Real.pi := Real.pi_pos
  have hA := h1 q f hq hodd hfq
  have hB := h2 q f hq hodd hfq _ (hasSum_diagTerm ℓ hq hodd hfq)
  have hπ4 : ((f : ℝ) / Real.pi) ^ 4 ≤ (f : ℝ) ^ 4 := by
    rw [div_pow]
    apply div_le_self (by positivity)
    have : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    exact one_le_pow₀ this
  calc |diagSum q f ℓ - ((f : ℝ) / Real.pi) ^ 4 * diagConst q f ℓ|
      = |(diagSum q f ℓ - ((f : ℝ) / Real.pi) ^ 4 * diagSum' q f ℓ) +
          ((f : ℝ) / Real.pi) ^ 4 * (diagSum' q f ℓ - diagConst q f ℓ)| := by ring_nf
    _ ≤ |diagSum q f ℓ - ((f : ℝ) / Real.pi) ^ 4 * diagSum' q f ℓ| +
          ((f : ℝ) / Real.pi) ^ 4 * |diagSum' q f ℓ - diagConst q f ℓ| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ ((f : ℝ) / Real.pi) ^ 4 by positivity)]
    _ ≤ C₁ * (q : ℝ) ^ (2 + ε) * f + (f : ℝ) ^ 4 * (C₂ * (q : ℝ) ^ (2 + ε) / (f : ℝ) ^ 3) := by
        gcongr
    _ = (C₁ + C₂) * (q : ℝ) ^ (2 + ε) * f := by
        field_simp

/-- `|∑_{d ∣ f} φ(d) μ(f/d)| ≤ f`. -/
private lemma abs_primCount_le (f : ℕ) : |primCount f| ≤ f := by
  unfold primCount
  calc |∑ d ∈ f.divisors, (d.totient : ℝ) * (ArithmeticFunction.moebius (f / d) : ℝ)|
      ≤ ∑ d ∈ f.divisors, |(d.totient : ℝ) * (ArithmeticFunction.moebius (f / d) : ℝ)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ f.divisors, (d.totient : ℝ) := by
        refine sum_le_sum fun d _ => ?_
        rw [abs_mul, Nat.abs_cast]
        have h : |(ArithmeticFunction.moebius (f / d) : ℝ)| ≤ 1 := by
          have := ArithmeticFunction.abs_moebius_le_one (n := f / d)
          exact_mod_cast this
        nlinarith [Nat.cast_nonneg (α := ℝ) d.totient, abs_nonneg
          ((ArithmeticFunction.moebius (f / d) : ℝ))]
    _ = f := by exact_mod_cast Nat.sum_totient f

/-- The twisted fourth moment over the primitive odd characters of level `f ∣ q`. -/
private lemma primSum_approx (ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q f : ℕ, 3 ≤ q → Odd q → f ∣ q →
      ‖primSum q f ℓ - (primMain q f ℓ : ℂ)‖ ≤ C * (q : ℝ) ^ (2 + ε) * (f : ℝ) ^ 2 := by
  obtain ⟨C₃, hC₃, hoff⟩ := congSum_offDiag_bound ℓ (half_pos hε)
  obtain ⟨C₄, hC₄, hdiag⟩ := diagSum_approx ℓ (half_pos hε)
  obtain ⟨C₂, hC₂, hdiv⟩ := card_divisors_le_rpow (half_pos hε)
  refine ⟨C₄ / 2 + C₃ * C₂, by positivity, fun q f hq hodd hfq => ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hf0 : 0 < f := Nat.pos_of_dvd_of_pos hfq (by omega)
  have hfR : (0 : ℝ) < f := by exact_mod_cast hf0
  have hfq' : (f : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (by omega) hfq
  set a : ℕ → ℝ := fun d => (d.totient : ℝ) * (ArithmeticFunction.moebius (f / d) : ℝ) with ha
  set Dg := diagSum q f ℓ
  set M := ((f : ℝ) / Real.pi) ^ 4 * diagConst q f ℓ
  have hmain : primMain q f ℓ = 1 / 2 * primCount f * M := by
    simp only [M, primMain, diagConst]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  have hsplit : 1 / 2 * ∑ d ∈ f.divisors, a d * (congSum q f d ℓ 1 - congSum q f d ℓ (-1)) -
      primMain q f ℓ = 1 / 2 * primCount f * (Dg - M) +
        1 / 2 * ∑ d ∈ f.divisors, a d * ((congSum q f d ℓ 1 - Dg) - congSum q f d ℓ (-1)) := by
    rw [hmain]
    have : ∑ d ∈ f.divisors, a d * (congSum q f d ℓ 1 - congSum q f d ℓ (-1)) =
        (∑ d ∈ f.divisors, a d) * Dg +
          ∑ d ∈ f.divisors, a d * ((congSum q f d ℓ 1 - Dg) - congSum q f d ℓ (-1)) := by
      rw [sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun d _ => by ring
    rw [this]
    simp only [primCount, a]
    ring
  rw [primSum_eq_congSum ℓ hq hodd hfq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  change |1 / 2 * ∑ d ∈ f.divisors, a d * (congSum q f d ℓ 1 - congSum q f d ℓ (-1)) -
    primMain q f ℓ| ≤ _
  rw [hsplit]
  have hqε : (q : ℝ) ^ (2 + ε / 2) ≤ (q : ℝ) ^ (2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  -- the diagonal part
  have h1 : |1 / 2 * primCount f * (Dg - M)| ≤ C₄ / 2 * (q : ℝ) ^ (2 + ε) * (f : ℝ) ^ 2 := by
    rw [abs_mul, abs_mul]
    have hd := hdiag q f hq hodd hfq
    have hP := abs_primCount_le f
    calc |1 / 2| * |primCount f| * |Dg - M| ≤ 1 / 2 * f * (C₄ * (q : ℝ) ^ (2 + ε / 2) * f) := by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          gcongr
      _ ≤ 1 / 2 * f * (C₄ * (q : ℝ) ^ (2 + ε) * f) := by gcongr
      _ = C₄ / 2 * (q : ℝ) ^ (2 + ε) * (f : ℝ) ^ 2 := by ring
  -- the off-diagonal part
  have h2 : |1 / 2 * ∑ d ∈ f.divisors, a d * ((congSum q f d ℓ 1 - Dg) - congSum q f d ℓ (-1))| ≤
      C₃ * C₂ * (q : ℝ) ^ (2 + ε) * (f : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hterm : ∀ d ∈ f.divisors, |a d * ((congSum q f d ℓ 1 - Dg) - congSum q f d ℓ (-1))| ≤
        2 * (C₃ * (q : ℝ) ^ (2 + ε / 2) * (f : ℝ) ^ 2) := by
      intro d hd
      have hdf : d ∣ f := Nat.dvd_of_mem_divisors hd
      have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
      obtain ⟨hA, hB⟩ := hoff q f d hq hodd hfq hdf
      have had : |a d| ≤ d := by
        simp only [a]
        rw [abs_mul, Nat.abs_cast]
        have h : |(ArithmeticFunction.moebius (f / d) : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have ht : (d.totient : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
        nlinarith [Nat.cast_nonneg (α := ℝ) d.totient, abs_nonneg
          ((ArithmeticFunction.moebius (f / d) : ℝ))]
      rw [abs_mul]
      calc |a d| * |congSum q f d ℓ 1 - Dg - congSum q f d ℓ (-1)|
          ≤ d * (2 * (C₃ * (q : ℝ) ^ (2 + ε / 2) * (f : ℝ) ^ 2 / d)) := by
            gcongr
            calc |congSum q f d ℓ 1 - Dg - congSum q f d ℓ (-1)|
                ≤ |congSum q f d ℓ 1 - Dg| + |congSum q f d ℓ (-1)| := abs_sub _ _
              _ ≤ _ := by linarith
        _ = 2 * (C₃ * (q : ℝ) ^ (2 + ε / 2) * (f : ℝ) ^ 2) := by field_simp
    calc 1 / 2 * |∑ d ∈ f.divisors, a d * ((congSum q f d ℓ 1 - Dg) - congSum q f d ℓ (-1))|
        ≤ 1 / 2 * ∑ d ∈ f.divisors, 2 * (C₃ * (q : ℝ) ^ (2 + ε / 2) * (f : ℝ) ^ 2) := by
          gcongr
          exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
      _ = (f.divisors.card : ℝ) * (C₃ * (q : ℝ) ^ (2 + ε / 2) * (f : ℝ) ^ 2) := by
          rw [sum_const, nsmul_eq_mul]
          ring
      _ ≤ (C₂ * (q : ℝ) ^ (ε / 2)) * (C₃ * (q : ℝ) ^ (2 + ε / 2) * (f : ℝ) ^ 2) := by
          gcongr
          calc (f.divisors.card : ℝ) ≤ C₂ * (f : ℝ) ^ (ε / 2) := hdiv f hf0
            _ ≤ C₂ * (q : ℝ) ^ (ε / 2) := by gcongr
      _ = C₃ * C₂ * ((q : ℝ) ^ (ε / 2) * (q : ℝ) ^ (2 + ε / 2)) * (f : ℝ) ^ 2 := by ring
      _ = C₃ * C₂ * (q : ℝ) ^ (2 + ε) * (f : ℝ) ^ 2 := by
          rw [← Real.rpow_add (by linarith)]
          ring_nf
  calc |1 / 2 * primCount f * (Dg - M) +
        1 / 2 * ∑ d ∈ f.divisors, a d * ((congSum q f d ℓ 1 - Dg) - congSum q f d ℓ (-1))|
      ≤ |1 / 2 * primCount f * (Dg - M)| +
        |1 / 2 * ∑ d ∈ f.divisors, a d * ((congSum q f d ℓ 1 - Dg) - congSum q f d ℓ (-1))| :=
        abs_add_le _ _
    _ ≤ C₄ / 2 * (q : ℝ) ^ (2 + ε) * (f : ℝ) ^ 2 + C₃ * C₂ * (q : ℝ) ^ (2 + ε) * (f : ℝ) ^ 2 :=
        add_le_add h1 h2
    _ = (C₄ / 2 + C₃ * C₂) * (q : ℝ) ^ (2 + ε) * (f : ℝ) ^ 2 := by ring

/-- Euler's totient as a real arithmetic function. -/
private noncomputable def totientA : ArithmeticFunction ℝ := ⟨fun n => (n.totient : ℝ), by simp⟩

private lemma totientA_isMultiplicative : totientA.IsMultiplicative :=
  ⟨by simp [totientA], fun {m n} h => by simp [totientA, Nat.totient_mul h]⟩

private lemma primCount_eq (f : ℕ) :
    primCount f = (totientA * (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) f := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b =>
      totientA a * (ArithmeticFunction.moebius : ArithmeticFunction ℝ) b)]
  simp [primCount, totientA]

private lemma primCount_mul {m n : ℕ} (h : m.Coprime n) :
    primCount (m * n) = primCount m * primCount n := by
  simp only [primCount_eq]
  exact (totientA_isMultiplicative.mul
    ArithmeticFunction.isMultiplicative_moebius.intCast).map_mul_of_coprime h

private lemma primCount_prime_pow {p : ℕ} (hp : p.Prime) (b : ℕ) :
    primCount (p ^ b) = if b = 0 then 1 else if b = 1 then (p : ℝ) - 2
      else (p : ℝ) ^ (b - 2) * ((p : ℝ) - 1) ^ 2 := by
  rw [primCount_eq, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b =>
      totientA a * (ArithmeticFunction.moebius : ArithmeticFunction ℝ) b),
    Nat.divisors_prime_pow hp, sum_map]
  simp only [Function.Embedding.coeFn_mk, totientA, ArithmeticFunction.coe_mk,
    ArithmeticFunction.intCoe_apply]
  have hμ (j : ℕ) : (ArithmeticFunction.moebius (p ^ j) : ℝ) =
      if j = 0 then 1 else if j = 1 then -1 else 0 := by
    rcases j with _ | j
    · simp
    · rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
      split_ifs <;> simp_all
  have hdiv (i : ℕ) (hi : i ≤ b) : p ^ b / p ^ i = p ^ (b - i) := Nat.pow_div hi hp.pos
  rcases b with _ | _ | c
  · simp
  · rw [sum_range_succ, sum_range_one, hdiv 0 (by omega), hdiv 1 le_rfl, hμ, hμ]
    simp [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le]
    ring
  · rw [sum_range_succ, sum_range_succ]
    have hzero : ∑ i ∈ range (c + 1), ((p ^ i).totient : ℝ) *
        (ArithmeticFunction.moebius (p ^ (c + 2) / p ^ i) : ℝ) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hi' : i ≤ c := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [hdiv i (by omega), hμ]
      have h1 : c + 2 - i ≠ 0 := by omega
      have h2 : c + 2 - i ≠ 1 := by omega
      simp [h1, h2]
    have t1 : ((p ^ (c + 1)).totient : ℝ) = (p : ℝ) ^ c * ((p : ℝ) - 1) := by
      rw [Nat.totient_prime_pow hp (by omega)]
      push_cast [Nat.cast_sub hp.one_lt.le]
      simp
    have t2 : ((p ^ (c + 2)).totient : ℝ) = (p : ℝ) ^ (c + 1) * ((p : ℝ) - 1) := by
      rw [Nat.totient_prime_pow hp (by omega)]
      push_cast [Nat.cast_sub hp.one_lt.le]
      simp
    rw [hzero, hdiv (c + 1) (by omega), hdiv (c + 2) le_rfl, hμ, hμ, t1, t2]
    have e1 : c + 2 - (c + 1) = 1 := by omega
    rw [e1, Nat.sub_self]
    simp only [one_ne_zero, ite_false, ite_true, show c + 1 + 1 ≠ 0 by omega,
      show c + 1 + 1 ≠ 1 by omega, show c + 1 + 1 - 2 = c by omega]
    ring

private lemma sum_divisors_mul_of_coprime {a b : ℕ} (h : a.Coprime b) (F : ℕ → ℝ) :
    ∑ f ∈ (a * b).divisors, F f = ∑ d ∈ a.divisors, ∑ e ∈ b.divisors, F (d * e) := by
  rw [← sum_product']
  symm
  refine Finset.sum_nbij' (fun x => x.1 * x.2) (fun f => (f.gcd a, f.gcd b)) (fun x hx => ?_)
    (fun f hf => ?_) (fun x hx => ?_) (fun f hf => ?_) (fun _ _ => rfl)
  · simp only [mem_product, Nat.mem_divisors] at hx ⊢
    exact ⟨mul_dvd_mul hx.1.1 hx.2.1, mul_ne_zero hx.1.2 hx.2.2⟩
  · simp only [mem_product, Nat.mem_divisors] at hf ⊢
    have hab := hf.2
    exact ⟨⟨Nat.gcd_dvd_right _ _, left_ne_zero_of_mul hab⟩,
      ⟨Nat.gcd_dvd_right _ _, right_ne_zero_of_mul hab⟩⟩
  · simp only [mem_product, Nat.mem_divisors] at hx
    obtain ⟨⟨hd, ha⟩, ⟨he, hb⟩⟩ := hx
    have hea : x.2.Coprime a := (h.symm.coprime_dvd_left he)
    have hdb : x.1.Coprime b := (h.coprime_dvd_left hd)
    ext
    · simp only
      rw [Nat.Coprime.gcd_mul_right_cancel x.1 hea, Nat.gcd_eq_left hd]
    · simp only
      rw [Nat.Coprime.gcd_mul_left_cancel x.2 hdb, Nat.gcd_eq_left he]
  · simp only [Nat.mem_divisors] at hf
    simp only
    rw [← Nat.Coprime.gcd_mul f h, Nat.gcd_eq_left hf.1]

private lemma localRatio_one {p : ℕ} (hp : p.Prime) : localRatio p 1 =
    2 * ((p : ℝ) - 1) ^ 3 * (3 * p + 1) / ((p : ℝ) ^ 2 * ((p : ℝ) ^ 2 + 1)) := by
  simp [localRatio, Nat.dvd_one, hp.ne_one]

private lemma localRatio_pow {p : ℕ} {b : ℕ} (hb : b ≠ 0) : localRatio p (p ^ b) =
    ((p : ℝ) - 1) ^ 3 * ((p : ℝ) + 1) ^ 3 / ((p : ℝ) ^ 4 * ((p : ℝ) ^ 2 + 1)) := by
  simp [localRatio, dvd_pow_self p hb]

private lemma local_identity {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ∑ b ∈ range (a + 2), ((p : ℝ) ^ b) ^ 2 * primCount (p ^ b) * localRatio p (p ^ b) =
      (1 + (2 * (p : ℝ) ^ 3 + (p : ℝ) ^ 2 - 1) / (((p : ℝ) ^ 2 + 1) * ((p : ℝ) ^ 2 + p + 1)) -
        1 / ((p : ℝ) ^ (3 * a) * ((p : ℝ) ^ 2 + p + 1))) *
        ((p : ℝ) ^ a * ((p : ℝ) - 1)) ^ 4 / (p : ℝ) ^ (a + 1) := by
  have hP : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hP0 : (p : ℝ) ≠ 0 := by positivity
  have h1 : (p : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have h2 : (p : ℝ) ^ 2 + p + 1 ≠ 0 := by positivity
  induction a with
  | zero =>
    have hl1 : localRatio p p =
        ((p : ℝ) - 1) ^ 3 * ((p : ℝ) + 1) ^ 3 / ((p : ℝ) ^ 4 * ((p : ℝ) ^ 2 + 1)) := by
      simpa using localRatio_pow (p := p) (b := 1) one_ne_zero
    have hc0 : primCount 1 = 1 := by simpa using primCount_prime_pow hp 0
    have hc1 : primCount p = (p : ℝ) - 2 := by simpa using primCount_prime_pow hp 1
    rw [sum_range_succ, sum_range_one]
    simp only [pow_zero, pow_one]
    rw [localRatio_one hp, hl1, hc0, hc1]
    field_simp
    ring
  | succ a ih =>
    rw [sum_range_succ, ih, localRatio_pow (by omega), primCount_prime_pow hp]
    simp only [show a + 1 + 1 ≠ 0 by omega, show a + 1 + 1 ≠ 1 by omega, ite_false,
      show a + 1 + 1 - 2 = a by omega]
    field_simp
    ring

private lemma not_dvd_of_coprime {a b p : ℕ} (hab : a.Coprime b) (hp : p ∈ a.primeFactors) :
    ¬ p ∣ b :=
  fun h => (Nat.prime_of_mem_primeFactors hp).one_lt.ne'
    (Nat.eq_one_of_dvd_coprimes hab (Nat.dvd_of_mem_primeFactors hp) h)

private lemma xuZhangConstant_mul {a b : ℕ} (hab : a.Coprime b) :
    xuZhangConstant (a * b) = xuZhangConstant a * xuZhangConstant b := by
  unfold xuZhangConstant
  rw [hab.primeFactors_mul, prod_union hab.disjoint_primeFactors]
  congr 1
  · refine prod_congr rfl fun p hp => ?_
    rw [Nat.factorization_mul_apply_of_coprime hab,
      Nat.factorization_eq_zero_of_not_dvd (not_dvd_of_coprime hab hp), add_zero]
  · refine prod_congr rfl fun p hp => ?_
    rw [Nat.factorization_mul_apply_of_coprime hab,
      Nat.factorization_eq_zero_of_not_dvd (not_dvd_of_coprime hab.symm hp), zero_add]

private lemma sum_divisors_main (q : ℕ) (hq : q ≠ 0) :
    ∑ f ∈ q.divisors, (f : ℝ) ^ 2 * primCount f * ∏ p ∈ q.primeFactors, localRatio p f =
      xuZhangConstant q * (q.totient : ℝ) ^ 4 / q := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
    rw [Nat.divisors_prime_pow hp, sum_map, Nat.primeFactors_prime_pow (by omega) hp]
    simp only [prod_singleton, Function.Embedding.coeFn_mk]
    push_cast
    rw [local_identity hp a, xuZhangConstant, Nat.primeFactors_prime_pow (by omega) hp,
      prod_singleton, Nat.factorization_pow_self hp, Nat.totient_prime_pow hp (by omega)]
    have hp1 : 1 ≤ p := hp.one_lt.le
    push_cast [Nat.cast_sub hp1]
    rfl
  | zero => exact absurd rfl hq
  | one => simp [primCount, xuZhangConstant]
  | coprime a b ha hb hab iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    rw [sum_divisors_mul_of_coprime hab, hab.primeFactors_mul]
    simp_rw [prod_union hab.disjoint_primeFactors]
    have key : ∀ d ∈ a.divisors, ∀ e ∈ b.divisors,
        ((d * e : ℕ) : ℝ) ^ 2 * primCount (d * e) *
          ((∏ p ∈ a.primeFactors, localRatio p (d * e)) *
            ∏ p ∈ b.primeFactors, localRatio p (d * e)) =
        ((d : ℝ) ^ 2 * primCount d * ∏ p ∈ a.primeFactors, localRatio p d) *
          ((e : ℝ) ^ 2 * primCount e * ∏ p ∈ b.primeFactors, localRatio p e) := by
      intro d hd e he
      have hda : d ∣ a := Nat.dvd_of_mem_divisors hd
      have heb : e ∣ b := Nat.dvd_of_mem_divisors he
      have hde : d.Coprime e := Nat.Coprime.coprime_dvd_left hda (hab.coprime_dvd_right heb)
      rw [primCount_mul hde]
      have hA : ∀ p ∈ a.primeFactors, localRatio p (d * e) = localRatio p d := by
        intro p hp
        have hpe : ¬ p ∣ e := fun h => not_dvd_of_coprime hab hp (h.trans heb)
        simp only [localRatio, (Nat.prime_of_mem_primeFactors hp).dvd_mul, hpe, or_false]
      have hB : ∀ p ∈ b.primeFactors, localRatio p (d * e) = localRatio p e := by
        intro p hp
        have hpd : ¬ p ∣ d := fun h => not_dvd_of_coprime hab.symm hp (h.trans hda)
        simp only [localRatio, (Nat.prime_of_mem_primeFactors hp).dvd_mul, hpd, false_or]
      rw [prod_congr rfl hA, prod_congr rfl hB]
      push_cast
      ring
    rw [sum_congr rfl (fun d hd => sum_congr rfl (fun e he => key d hd e he))]
    simp_rw [← mul_sum, ← sum_mul]
    rw [iha ha0, ihb hb0, xuZhangConstant_mul hab, Nat.totient_mul hab]
    have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha0
    have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
    push_cast
    field_simp

/-- The main terms add up to the Xu–Zhang main term. -/
private lemma sum_primMain (ℓ : ℕ) {q : ℕ} (hq : 3 ≤ q) :
    ∑ f ∈ q.divisors, ((q : ℝ) / f) ^ 4 * (f : ℝ) ^ 2 * primMain q f ℓ =
      xuZhangConstant q * (3 * ℓ + 5) * (q : ℝ) ^ 3 * (q.totient : ℝ) ^ 4 /
        (72 * 2 ^ (ℓ + 1)) := by
  have hq0 : q ≠ 0 := by omega
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  have h : ∀ f ∈ q.divisors, ((q : ℝ) / f) ^ 4 * (f : ℝ) ^ 2 * primMain q f ℓ =
      (3 * ℓ + 5) / (72 * 2 ^ (ℓ + 1)) * (q : ℝ) ^ 4 *
        ((f : ℝ) ^ 2 * primCount f * ∏ p ∈ q.primeFactors, localRatio p f) := by
    intro f hf
    have hf0 : (f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hf).ne'
    unfold primMain
    field_simp
  rw [sum_congr rfl h, ← mul_sum, sum_divisors_main q hq0]
  field_simp

end Proof

open Classical in
/-- **Xu–Zhang twisted fourth moment of weighted character sums.** Let $\varphi$ be Euler's totient
function and $C_q$ the Xu–Zhang constant of $q$. For every natural number $\ell$ and every real
$\varepsilon > 0$ there is a real constant $C$ such that for every odd natural number $q \ge 3$,

$$\left| \sum_{\chi \bmod q,\ \chi(-1) = -1} \overline{\chi(2^\ell)}
\left| \sum_{a=1}^{q} a \, \chi(a) \right|^4 -
\frac{C_q (3\ell + 5) q^3 \varphi(q)^4}{72 \cdot 2^{\ell + 1}} \right| \le C q^{6 + \varepsilon},$$

where $\chi$ runs over the complex Dirichlet characters modulo $q$ with $\chi(-1) = -1$.

Source: O. Bordellès and L. Tóth, *Mean Values of the Product of an Integer and Its Modular
Inverse*, INTEGERS 24 (2024), Article A33, Lemma 1 (`integers-2024-A33-lem-1`, journal PDF
p. 4), quoting Z. Xu and W. Zhang, *Fourth power mean of character sums*, Acta Arith. 135
(2008), Lemma 9. -/
public theorem odd_character_twisted_weighted_sum_fourth_moment (ℓ : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C : ℝ, ∀ q : ℕ, 3 ≤ q → Odd q →
      ‖∑ χ : DirichletCharacter ℂ q with χ.Odd,
          starRingEnd ℂ (χ (2 ^ ℓ)) * (‖∑ a ∈ Icc 1 q, (a : ℂ) * χ a‖ ^ 4 : ℝ) -
        (xuZhangConstant q * (3 * ℓ + 5) * (q : ℝ) ^ 3 * (q.totient : ℝ) ^ 4 /
          (72 * 2 ^ (ℓ + 1)) : ℝ)‖ ≤ C * (q : ℝ) ^ (6 + ε) := by
  obtain ⟨C₁, hC₁, hprim⟩ := primSum_approx ℓ (half_pos hε)
  obtain ⟨C₂, hC₂, hdiv⟩ := card_divisors_le_rpow (half_pos hε)
  refine ⟨C₁ * C₂, fun q hq hodd => ?_⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [twisted_moment_eq_sum_primSum ℓ hq hodd, ← sum_primMain ℓ hq]
  push_cast
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ f ∈ q.divisors, ‖(((q : ℂ) / f) ^ 4 * (f : ℂ) ^ 2) * primSum q f ℓ -
          ((q : ℂ) / f) ^ 4 * (f : ℂ) ^ 2 * (primMain q f ℓ : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ f ∈ q.divisors, C₁ * (q : ℝ) ^ (6 + ε / 2) := by
      refine sum_le_sum fun f hf => ?_
      have hfq : f ∣ q := Nat.dvd_of_mem_divisors hf
      have hf0 : (0 : ℝ) < f := by
        exact_mod_cast Nat.pos_of_mem_divisors hf
      rw [← mul_sub, norm_mul]
      have hnorm : ‖((q : ℂ) / f) ^ 4 * (f : ℂ) ^ 2‖ = ((q : ℝ) / f) ^ 4 * (f : ℝ) ^ 2 := by
        rw [norm_mul, norm_pow, norm_pow, norm_div, Complex.norm_natCast,
          Complex.norm_natCast]
      rw [hnorm]
      calc
        _ ≤ ((q : ℝ) / f) ^ 4 * (f : ℝ) ^ 2 * (C₁ * (q : ℝ) ^ (2 + ε / 2) * (f : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hprim q f hq hodd hfq) (by positivity)
        _ = C₁ * ((q : ℝ) ^ (4 : ℝ) * (q : ℝ) ^ (2 + ε / 2)) := by
          rw [show (q : ℝ) ^ (4 : ℝ) = (q : ℝ) ^ (4 : ℕ) by norm_num]
          field_simp
        _ = C₁ * (q : ℝ) ^ (6 + ε / 2) := by
          rw [← Real.rpow_add hq0]
          ring_nf
    _ = (q.divisors.card : ℝ) * (C₁ * (q : ℝ) ^ (6 + ε / 2)) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (C₂ * (q : ℝ) ^ (ε / 2)) * (C₁ * (q : ℝ) ^ (6 + ε / 2)) :=
      mul_le_mul_of_nonneg_right (hdiv q (by omega)) (by positivity)
    _ = C₁ * C₂ * (q : ℝ) ^ (6 + ε) := by
      rw [show C₂ * (q : ℝ) ^ (ε / 2) * (C₁ * (q : ℝ) ^ (6 + ε / 2)) =
          C₁ * C₂ * ((q : ℝ) ^ (ε / 2) * (q : ℝ) ^ (6 + ε / 2)) by ring,
        ← Real.rpow_add hq0]
      ring_nf

end

end MetaMathlibExt
