/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FiniteSumsFibLucasAddFibBetaPowEqSumGenLucasCoeff
public import MathlibExt.NumberTheory.EulerLucasBinomialSum
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Multinomial Fibonacci–Lucas expansions

Finite Cauchy products of exponential generating series give the arbitrary-q versions of
the Bernoulli–Fibonacci, Euler–Lucas and corrected Genocchi–Lucas formulas of Bensaci,
Boumahdi and Khaldi, *Finite Sums Involving Fibonacci and Lucas Numbers*, JIS 27 (2024),
Article 24.7.2, Theorems 15, 18 and 20.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FiniteSumsFibLucasWanted

open MetaMathlibExt PowerSeries Finset
open scoped goldenRatio

private noncomputable def fibSeries : PowerSeries ℝ :=
  mk fun j => (Nat.fib (j + 1) : ℝ) / (j + 1 : ℕ) / j.factorial

/-- The exponential generating series of `√5^k B_k`. -/
private noncomputable abbrev bernSeries :=
  rescale (Real.sqrt 5) (bernoulliPowerSeries ℝ)

/-- The exponential series of `a t`. -/
private noncomputable abbrev expSeries (a : ℝ) := rescale a (exp ℝ)

/-- Binet's formula: `√5 t` times the series of `F_(j+1) / (j+1)` is `e^(φ t) - e^(ψ t)`. -/
private theorem fibSeries_mul_scaled_X :
    fibSeries * (C (Real.sqrt 5) * X) = expSeries φ - expSeries ψ := by
  rw [← mul_assoc]
  ext n
  cases n with
  | zero =>
    simp only [coeff_zero_mul_X, map_sub, expSeries, coeff_rescale, pow_zero, one_mul, sub_self]
  | succ n =>
    rw [coeff_succ_mul_X, coeff_mul_C, fibSeries, coeff_mk, Real.coe_fib_eq]
    simp [expSeries, Nat.factorial_succ, field]

private theorem fibSeries_mul_bernSeries : fibSeries * bernSeries = expSeries ψ := by
  have hB : bernSeries * (expSeries (Real.sqrt 5) - 1) = C (Real.sqrt 5) * X := by
    simpa [bernSeries, expSeries] using
      congrArg (rescale (Real.sqrt 5)) (bernoulliPowerSeries_mul_exp_sub_one ℝ)
  have hφ : expSeries (Real.sqrt 5) * expSeries ψ = expSeries φ := by
    rw [expSeries, expSeries, exp_mul_exp_eq_exp_add, ← Real.goldenRatio_sub_goldenConj,
      sub_add_cancel]
  have hne : C (Real.sqrt 5) * (X : PowerSeries ℝ) ≠ 0 :=
    mul_ne_zero (by simp [Real.sqrt_ne_zero'.mpr (by norm_num : 0 < (5 : ℝ))]) X_ne_zero
  apply mul_right_cancel₀ hne
  calc
    _ = (expSeries φ - expSeries ψ) * bernSeries := by rw [← fibSeries_mul_scaled_X]; ring
    _ = expSeries ψ * (bernSeries * (expSeries (Real.sqrt 5) - 1)) := by rw [← hφ]; ring
    _ = _ := by rw [hB]

private theorem sum_pair_coeff (f b : PowerSeries ℝ) (q n : ℕ) :
    (∑ p ∈ (univ : Finset ((Fin q → Fin (n + 1)) × (Fin q → Fin (n + 1)))).filter
        (fun p => (∑ i, (p.1 i).val) + (∑ i, (p.2 i).val) = n),
        (∏ i, coeff (p.1 i).val f) * ∏ i, coeff (p.2 i).val b) =
      coeff n (f ^ q * b ^ q) := by
  classical
  let series : Fin q ⊕ Fin q → PowerSeries ℝ := Sum.elim (fun _ => f) (fun _ => b)
  have hprod : ∏ i, series i = f ^ q * b ^ q := by
    simp [Fintype.prod_sum_type, series]
  rw [← hprod, coeff_prod]
  let degrees (p : (Fin q → Fin (n + 1)) × (Fin q → Fin (n + 1))) :
      (Fin q ⊕ Fin q) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (Sum.elim (fun i => (p.1 i).val) (fun i => (p.2 i).val))
  apply sum_bij (fun p _ => degrees p)
  · intro p hp
    simpa [degrees, Fintype.sum_sum_type] using (mem_filter.mp hp).2
  · intro p hp q hq h
    refine Prod.ext (funext fun i => Fin.ext ?_) (funext fun i => Fin.ext ?_)
    · exact DFunLike.congr_fun h (Sum.inl i)
    · exact DFunLike.congr_fun h (Sum.inr i)
  · intro d hd
    have hsum := (mem_finsuppAntidiag.mp hd).1
    let k (i) : Fin (n + 1) := ⟨d i, Nat.lt_succ_of_le
      (hsum ▸ single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _) (mem_univ i))⟩
    refine ⟨(fun i => k (.inl i), fun i => k (.inr i)), ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, (Fintype.sum_sum_type (fun i => d i)).symm.trans hsum⟩
    · ext (i | i) <;> rfl
  · intro p hp
    simp [degrees, series, Fintype.prod_sum_type]


private theorem expSeries_pow (b : ℝ) (q : ℕ) :
    expSeries b ^ q = expSeries (q * b) := by
  rw [expSeries, ← map_pow, exp_pow_eq_rescale_exp, rescale_rescale]

private theorem series_power_product (f g : PowerSeries ℝ) (a b x : ℝ) (q : ℕ)
    (hfg : f * g = C a * expSeries b) :
    (f ^ q * g ^ q) * expSeries x = C (a ^ q) * expSeries (x + q * b) := by
  rw [← mul_pow, hfg, mul_pow, ← map_pow, expSeries_pow]
  unfold expSeries
  rw [mul_assoc, exp_mul_exp_eq_exp_add, add_comm]

private theorem scaled_coeff_exp (a b : ℝ) (n : ℕ) :
    (n.factorial : ℝ) * coeff n (C a * expSeries b) = a * b ^ n := by
  simp only [coeff_C_mul, expSeries, coeff_rescale, coeff_exp, map_div₀, map_one, map_natCast]
  field_simp

private theorem multinomial_pair_coeff (f g : ℕ → ℝ) (z : ℝ) (q n : ℕ) :
    (∑ p ∈ (univ : Finset ((Fin q → Fin (n + 1)) × (Fin q → Fin (n + 1)))).filter
        (fun p => (∑ i, (p.1 i).val) + (∑ i, (p.2 i).val) = n),
      z ^ (∑ i, (p.2 i).val) * ((n.factorial : ℝ) /
        ((∏ i, ((p.1 i).val.factorial : ℝ)) * ∏ i, ((p.2 i).val.factorial : ℝ))) *
        (∏ i, g (p.2 i).val) * ∏ i, f (p.1 i).val) =
      (n.factorial : ℝ) * coeff n
        ((mk fun j => f j / j.factorial) ^ q *
          (mk fun j => z ^ j * g j / j.factorial) ^ q) := by
  rw [← sum_pair_coeff, mul_sum]
  apply sum_congr rfl
  intro p _
  simp only [coeff_mk, prod_div_distrib, prod_mul_distrib, ← prod_pow_eq_pow_sum]
  field_simp

private theorem coeff_outer_sum (f g : PowerSeries ℝ) (q m : ℕ) (x : ℝ) :
    (m.factorial : ℝ) * coeff m ((f ^ q * g ^ q) * expSeries x) =
      ∑ n ∈ range (m + 1), (m.choose n : ℝ) * x ^ (m - n) *
        ((n.factorial : ℝ) * coeff n (f ^ q * g ^ q)) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  apply sum_congr rfl
  intro n hn
  rw [expSeries, coeff_rescale, coeff_exp, Nat.cast_choose ℝ (mem_range_succ_iff.mp hn)]
  simp only [map_div₀, map_one, map_natCast]
  field_simp



private noncomputable def lucasSeries : PowerSeries ℝ :=
  mk fun j => (lucasNumber j : ℝ) / j.factorial

private noncomputable def scaledEulerSeries : PowerSeries ℝ :=
  mk fun j => (Real.sqrt 5 / 2) ^ j * (eulerSecNumber j : ℝ) / j.factorial

private theorem lucasSeries_mul_scaledEulerSeries :
    lucasSeries * scaledEulerSeries = C 2 * expSeries (1 / 2) := by
  rw [mul_comm lucasSeries scaledEulerSeries]
  ext n
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = (1 / (n.factorial : ℝ)) * ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (Real.sqrt 5 / 2) ^ k * (eulerSecNumber k : ℝ) *
          (lucasNumber (n - k) : ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [Nat.cast_choose ℝ (mem_range_succ_iff.mp hk)]
      simp only [scaledEulerSeries, lucasSeries, coeff_mk]
      field_simp
    _ = _ := by
      rw [sum_choose_eulerSec_lucas]
      simp only [coeff_C_mul, expSeries, coeff_rescale, coeff_exp, map_div₀,
        map_one, map_natCast, div_pow, one_pow]
      ring

private theorem bernoulli_pair_coeff (q n : ℕ) :
    (n.factorial : ℝ) * coeff n (fibSeries ^ q * bernSeries ^ q) =
      ∑ p ∈ (univ : Finset ((Fin q → Fin (n + 1)) × (Fin q → Fin (n + 1)))).filter
        (fun p => (∑ i, (p.1 i).val) + (∑ i, (p.2 i).val) = n),
      (Real.sqrt 5) ^ (∑ i, (p.2 i).val) * ((n.factorial : ℝ) /
        ((∏ i, ((p.1 i).val.factorial : ℝ)) * ∏ i, ((p.2 i).val.factorial : ℝ))) *
        (∏ i, (bernoulli (p.2 i).val : ℝ)) *
        ∏ i, ((Nat.fib ((p.1 i).val + 1) : ℝ) / ((p.1 i).val + 1 : ℕ)) := by
  have he : (mk fun j => Real.sqrt 5 ^ j * (bernoulli j : ℝ) / j.factorial) =
      bernSeries := by
    ext j
    simp [bernSeries, coeff_mk, coeff_rescale, bernoulliPowerSeries, div_eq_mul_inv, mul_assoc]
  simpa only [he, fibSeries] using
    (multinomial_pair_coeff (fun j => (Nat.fib (j + 1) : ℝ) / (j + 1 : ℕ))
      (fun j => (bernoulli j : ℝ)) (Real.sqrt 5) q n).symm

private theorem euler_pair_coeff (q n : ℕ) :
    (n.factorial : ℝ) * coeff n (lucasSeries ^ q * scaledEulerSeries ^ q) =
      ∑ p ∈ (univ : Finset ((Fin q → Fin (n + 1)) × (Fin q → Fin (n + 1)))).filter
        (fun p => (∑ i, (p.1 i).val) + (∑ i, (p.2 i).val) = n),
      (Real.sqrt 5 / 2) ^ (∑ i, (p.2 i).val) * ((n.factorial : ℝ) /
        ((∏ i, ((p.1 i).val.factorial : ℝ)) * ∏ i, ((p.2 i).val.factorial : ℝ))) *
        (∏ i, (eulerSecNumber (p.2 i).val : ℝ)) * ∏ i, (lucasNumber (p.1 i).val : ℝ) := by
  simpa only [lucasSeries, scaledEulerSeries] using
    (multinomial_pair_coeff (fun j => (lucasNumber j : ℝ))
      (fun j => (eulerSecNumber j : ℝ)) (Real.sqrt 5 / 2) q n).symm

/-- **Multinomial Bernoulli–Fibonacci expansion of $(x + q\beta)^m$.** Let
$\beta = (1 - \sqrt{5})/2$, let $B_k$ be the Bernoulli numbers with $B_1 = -1/2$, and let $F_k$ be
the Fibonacci numbers. For all natural numbers $q$ and $m$ and every real
number $x$, the power $(x + q\beta)^m$ equals the sum, over $0 \le n \le m$ and over all pairs of
tuples of natural numbers $(j_1, \dots, j_q)$ and $(\ell_1, \dots, \ell_q)$ with
$j_1 + \dots + j_q + \ell_1 + \dots + \ell_q = n$, of
$$
\sqrt{5}^{\,\ell_1 + \dots + \ell_q} \frac{n!}{j_1! \cdots j_q! \, \ell_1! \cdots \ell_q!}
\binom{m}{n} B_{\ell_1} \cdots B_{\ell_q} \frac{F_{j_1+1}}{j_1+1} \cdots \frac{F_{j_q+1}}{j_q+1}
x^{m-n}.
$$

The coefficient is the full multinomial coefficient: the paper's displayed definition omits the
factors $\ell_i!$, and with them omitted the identity fails, for example at $q = 2$,
$x = \sqrt{5}$, $m = 2$.

Source: Fatima Zohra Bensaci, Rachid Boumahdi, and Laala
Khaldi, "Finite Sums Involving Fibonacci and Lucas Numbers",
Theorem 15. The source states it for $q \ge 1$; the case $q = 0$ is derived here. -/
theorem add_mul_fibBeta_pow_eq_sum (q m : ℕ) (x : ℝ) :
    (x + q * fibBeta) ^ m =
      ∑ n ∈ Finset.range (m + 1),
        ∑ jℓ ∈ (Finset.univ :
            Finset ((Fin q → Fin (n + 1)) ×
              (Fin q → Fin (n + 1)))).filter
            (fun jℓ => (∑ i, (jℓ.1 i).val) +
              (∑ i, (jℓ.2 i).val) = n),
          (Real.sqrt 5) ^ (∑ i, (jℓ.2 i).val) *
            ((n.factorial : ℝ) /
              ((∏ i, ((jℓ.1 i).val.factorial : ℝ)) *
                ∏ i, ((jℓ.2 i).val.factorial : ℝ))) *
            (Nat.choose m n : ℝ) *
            (∏ i, (bernoulli (jℓ.2 i).val : ℝ)) *
            (∏ i, ((Nat.fib ((jℓ.1 i).val + 1) : ℝ) /
              ((jℓ.1 i).val + 1 : ℕ))) *
            x ^ (m - n) := by
  calc
    _ = (m.factorial : ℝ) * coeff m ((fibSeries ^ q * bernSeries ^ q) *
        expSeries x) := by
      rw [series_power_product fibSeries bernSeries 1 ψ x q (by
        simpa using fibSeries_mul_bernSeries), scaled_coeff_exp]
      simp [fibBeta_eq_goldenConj]
    _ = _ := by
      rw [coeff_outer_sum]
      apply sum_congr rfl
      intro n _
      rw [bernoulli_pair_coeff, mul_sum]
      apply sum_congr rfl
      intro p _
      ring

/-- **Euler–Lucas multinomial expansion of $(x + q/2)^m$.** Let $E_k$ be the Euler (secant)
numbers, with exponential generating function $2/(e^t + e^{-t})$, and let $L_k$ be the Lucas
numbers ($L_0 = 2$, $L_1 = 1$, $L_{k+2} = L_{k+1} + L_k$). For all natural numbers $q$ and $m$
and every real number $x$,
$$2^q \left(x + \frac{q}{2}\right)^m = \sum_{n=0}^{m} \binom{m}{n} x^{m-n}
\sum_{j_1 + \dots + j_q + \ell_1 + \dots + \ell_q = n} \left(\frac{\sqrt{5}}{2}\right)^{\ell_1 +
\dots + \ell_q} \frac{n!}{j_1! \cdots j_q! \, \ell_1! \cdots \ell_q!} E_{\ell_1} \cdots
E_{\ell_q} L_{j_1} \cdots L_{j_q},$$
where the inner sum runs over all tuples $(j_1, \dots, j_q, \ell_1, \dots, \ell_q)$ of natural
numbers with sum $n$.

The coefficient is the full multinomial coefficient; the paper's displayed definition omits the
factors $\ell_i!$.

Source: Fatima Zohra Bensaci, Rachid Boumahdi, and Laala
Khaldi, "Finite Sums Involving Fibonacci and Lucas Numbers",
Theorem 18. The source states it for $q \ge 1$; the case $q = 0$ is derived here. -/
theorem two_pow_mul_add_half_pow (q m : ℕ) (x : ℝ) :
    (2 : ℝ) ^ q * (x + (q : ℝ) / 2) ^ m =
      ∑ n ∈ Finset.range (m + 1),
        ∑ jℓ ∈ (Finset.univ :
            Finset ((Fin q → Fin (n + 1)) ×
              (Fin q → Fin (n + 1)))).filter
            (fun jℓ => (∑ i, (jℓ.1 i).val) +
              (∑ i, (jℓ.2 i).val) = n),
          ((Real.sqrt 5) / 2) ^ (∑ i, (jℓ.2 i).val) *
            ((n.factorial : ℝ) /
              ((∏ i, ((jℓ.1 i).val.factorial : ℝ)) *
                ∏ i, ((jℓ.2 i).val.factorial : ℝ))) *
            (Nat.choose m n : ℝ) *
            (∏ i, (eulerSecNumber (jℓ.2 i).val : ℝ)) *
            (∏ i, (lucasNumber (jℓ.1 i).val : ℝ)) *
            x ^ (m - n) := by
  calc
    _ = (m.factorial : ℝ) * coeff m ((lucasSeries ^ q * scaledEulerSeries ^ q) *
        expSeries x) := by
      rw [series_power_product lucasSeries scaledEulerSeries 2 (1 / 2) x q
        lucasSeries_mul_scaledEulerSeries, scaled_coeff_exp]
      congr 2
      ring
    _ = _ := by
      rw [coeff_outer_sum]
      apply sum_congr rfl
      intro n _
      rw [euler_pair_coeff, mul_sum]
      apply sum_congr rfl
      intro p _
      ring

private theorem sum_single_coeff (f : PowerSeries ℝ) (q n : ℕ) :
    (∑ p ∈ (univ : Finset (Fin q → Fin (n + 1))).filter
        (fun p => ∑ i, (p i).val = n), ∏ i, coeff (p i).val f) = coeff n (f ^ q) := by
  classical
  have hp : (∏ _ : Fin q, f) = f ^ q := by simp
  rw [← hp, coeff_prod]
  let degrees (p : Fin q → Fin (n + 1)) : Fin q →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (p i).val)
  apply sum_bij (fun p _ => degrees p)
  · intro p hp
    simpa [degrees] using (mem_filter.mp hp).2
  · intro p hp q hq h
    exact funext fun i => Fin.ext (DFunLike.congr_fun h i)
  · intro d hd
    have hsum := (mem_finsuppAntidiag.mp hd).1
    let p (i) : Fin (n + 1) := ⟨d i, Nat.lt_succ_of_le
      (hsum ▸ single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _) (mem_univ i))⟩
    refine ⟨p, ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, hsum⟩
    · ext i
      rfl
  · intro p hp
    simp [degrees]

private noncomputable def genocchiLucasSeries : PowerSeries ℝ :=
  mk fun j => genLucasCoeff j / j.factorial

private theorem genocchiLucasSeries_eq :
    genocchiLucasSeries = C (2 * Real.sqrt 5) * expSeries fibBeta := by
  ext n
  simp only [genocchiLucasSeries, coeff_mk, genLucasCoeff_eq, coeff_C_mul,
    expSeries, coeff_rescale, coeff_exp, map_div₀, map_one, map_natCast]
  ring

private theorem genocchi_tuple_coeff (q n : ℕ) :
    (n.factorial : ℝ) * coeff n (genocchiLucasSeries ^ q) =
      ∑ p ∈ (univ : Finset (Fin q → Fin (n + 1))).filter
        (fun p => ∑ i, (p i).val = n), ((n.factorial : ℝ) /
          ∏ i, ((p i).val.factorial : ℝ)) * ∏ i, genLucasCoeff (p i).val := by
  rw [← sum_single_coeff, mul_sum]
  apply sum_congr rfl
  intro p _
  simp only [genocchiLucasSeries, coeff_mk, prod_div_distrib]
  ring

/-- **Multinomial Genocchi–Lucas expansion of $(x + q\beta)^m$.** Let
$\beta = (1 - \sqrt{5})/2$, let $G_k$ be the Genocchi numbers and $L_k$ the Lucas numbers, and for
every natural number $n$ let
$$
c_n = \sum_{k=0}^{n} \sqrt{5}^{\,k} \binom{n}{k} G_k \frac{L_{n-k+1}}{n-k+1} +
2 \sqrt{5}^{\,n+1} \frac{G_{n+1}}{n+1}
$$
be the Genocchi–Lucas coefficient. Then for every natural number $q$, every natural number
$m$ and every real number $x$,
$$
(2\sqrt{5})^q (x + q\beta)^m = \sum_{n=0}^{m} \binom{m}{n} x^{m-n}
\sum_{j_1 + \dots + j_q = n} \frac{n!}{j_1! \cdots j_q!} c_{j_1} \cdots c_{j_q},
$$
where the inner sum runs over all $q$-tuples $(j_1, \dots, j_q)$ of natural numbers with
$j_1 + \dots + j_q = n$.

This is the $q$-fold convolution form of the corrected Theorem 11, the Genocchi–Lucas expansion
of $(x + \beta)^m$. As printed, with factors $L_{n-j_i+1}/(n-j_i+1)$, the paper's displayed
multinomial coefficient and no correction terms, the identity fails already at $q = 1$.

Source: Fatima Zohra Bensaci, Rachid Boumahdi, and Laala
Khaldi, "Finite Sums Involving Fibonacci and Lucas Numbers",
Theorem 20. The source states it for $q \ge 1$; the case $q = 0$ is derived here. -/
theorem two_sqrt5_pow_mul_add (q m : ℕ) (x : ℝ) :
    (2 * Real.sqrt 5) ^ q * (x + q * fibBeta) ^ m =
      ∑ n ∈ Finset.range (m + 1), (Nat.choose m n : ℝ) *
        x ^ (m - n) *
        ∑ j ∈ (Finset.univ :
            Finset (Fin q → Fin (n + 1))).filter
            (fun j => ∑ i, (j i).val = n),
          ((n.factorial : ℝ) /
              ∏ i, ((j i).val.factorial : ℝ)) *
            ∏ i, genLucasCoeff (j i).val := by
  calc
    _ = (m.factorial : ℝ) * coeff m ((genocchiLucasSeries ^ q * 1 ^ q) *
        expSeries x) := by
      rw [series_power_product genocchiLucasSeries 1 (2 * Real.sqrt 5) fibBeta x q
        (by simpa using genocchiLucasSeries_eq), scaled_coeff_exp]
    _ = _ := by
      rw [coeff_outer_sum]
      simp only [one_pow, mul_one, genocchi_tuple_coeff]

end MathlibExt.NumberTheory.FiniteSumsFibLucasWanted
