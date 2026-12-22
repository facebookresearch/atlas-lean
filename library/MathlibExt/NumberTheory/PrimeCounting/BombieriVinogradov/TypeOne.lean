/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.Vaughan
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.PolyaVinogradov
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Single character sums in the key estimate of the Bombieri–Vinogradov theorem

Bounds, uniform in the primitive character $\chi$ modulo $q \ge 2$, for the single sums that
Vaughan's identity produces in $\sum_{n \le y} \chi(n) \Lambda(n)$: the initial segment, the
sum against $\mu(b) \log c$ (by partial summation and the Pólya–Vinogradov inequality) and the
range $t \le W$ of the Type I sum, together with Chebyshev-type bounds for $\Lambda$.

## References

* [H. Davenport, *Multiplicative Number Theory* (Chapter 28)][davenport1980multiplicative]
-/

@[expose] public section

namespace MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius

/-- **Monotonicity of the logarithm on natural numbers.** For natural numbers $n \le x$,
$\log n \le \log x$, where $\log 0 = 0$ by Mathlib's convention.

Source: derived here. -/
theorem log_natCast_le_log_natCast {n x : ℕ} (h : n ≤ x) : Real.log n ≤ Real.log x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using Real.log_natCast_nonneg x
  · exact Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast h)

/-- For $b \ge 1$, the terms $c \le y$ with $bc \le y$ are exactly the terms
$c \le \lfloor y/b \rfloor$: $\sum_{0 < c \le y,\ bc \le y} g(c) = \sum_{0 < c \le y/b} g(c)$. -/
private theorem sum_Ioc_ite_mul_le_eq {M : Type*} [AddCommMonoid M] (g : ℕ → M) {b : ℕ} (hb : 1 ≤ b)
    (y : ℕ) :
    ∑ c ∈ Ioc 0 y, (if b * c ≤ y then g c else 0) = ∑ c ∈ Ioc 0 (y / b), g c := by
  rw [← Finset.sum_filter]
  congr 1
  ext c
  simp only [mem_filter, mem_Ioc, Nat.le_div_iff_mul_le (by omega : 0 < b)]
  constructor
  · rintro ⟨⟨h0, -⟩, h⟩
    exact ⟨h0, by rw [Nat.mul_comm]; exact h⟩
  · rintro ⟨h0, h⟩
    exact ⟨⟨h0, by nlinarith⟩, by rw [Nat.mul_comm]; exact h⟩

/-- **Partial summation against $\log$.** If $\chi$ is a primitive character modulo $q \ge 2$,
then for every natural number $z$,
$$\Bigl|\sum_{n \le z} \chi(n) \log n\Bigr| \le \log z \cdot \sqrt{q}\,(1 + \log q).$$

Source: [H. Davenport, *Multiplicative Number Theory*
(Chapter 28)][davenport1980multiplicative]; the explicit bound is derived here by partial
summation and the Pólya–Vinogradov inequality. -/
theorem norm_sum_Ioc_mul_log_le {q : ℕ} (hq : 2 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (z : ℕ) :
    ‖∑ c ∈ Ioc 0 z, χ c * (Real.log c : ℂ)‖ ≤
      Real.log z * (Real.sqrt q * (1 + Real.log q)) := by
  set d : ℕ → ℝ := fun j => Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) with hd
  have hlog : ∀ c : ℕ, Real.log c = ∑ j ∈ range c, d j := by
    intro c
    rw [hd, Finset.sum_range_sub (fun j : ℕ => Real.log (j : ℝ)) c]
    simp
  have hd0 : ∀ j, 0 ≤ d j := by
    intro j
    simp only [hd, sub_nonneg]
    exact log_natCast_le_log_natCast (Nat.le_succ j)
  have hrw : ∑ c ∈ Ioc 0 z, χ c * (Real.log c : ℂ) =
      ∑ j ∈ range z, (d j : ℂ) * ∑ c ∈ Ioc j z, χ c := by
    calc ∑ c ∈ Ioc 0 z, χ c * (Real.log c : ℂ)
        = ∑ c ∈ Ioc 0 z, ∑ j ∈ range c, (d j : ℂ) * χ c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hlog c, Complex.ofReal_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ = ∑ j ∈ range z, ∑ c ∈ Ioc j z, (d j : ℂ) * χ c := by
          refine Finset.sum_comm' fun c j => ?_
          simp only [mem_Ioc, mem_range]
          omega
      _ = _ := by simp_rw [Finset.mul_sum]
  rw [hrw, hlog z, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd0 j)]
  exact mul_le_mul_of_nonneg_left (norm_sum_Ioc_le_of_isPrimitive hq χ hχ _ _) (hd0 j)

/-- **The first sum in Vaughan's identity.** For any Dirichlet character $\chi$ and natural numbers
$W \le x$ and $y$, $\bigl|\sum_{n \le \min(W, y)} \chi(n) \Lambda(n)\bigr| \le W \log x$.

Source: [H. Davenport, *Multiplicative Number Theory*
(Chapter 28)][davenport1980multiplicative]; the explicit bound is derived here. -/
theorem norm_vaughan_first_le (q : ℕ) (χ : DirichletCharacter ℂ q) {W x : ℕ} (hW : W ≤ x)
    (y : ℕ) : ‖∑ n ∈ Ioc 0 (min W y), χ n * (Λ n : ℂ)‖ ≤ W * Real.log x := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Ioc 0 (min W y), ‖χ n * (Λ n : ℂ)‖ ≤ ∑ n ∈ Ioc 0 W, Real.log x := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ioc_subset_Ioc_right (min_le_left _ _)) fun _ _ _ => norm_nonneg _).trans ?_
        refine Finset.sum_le_sum fun n hn => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
        calc ‖χ n‖ * Λ n ≤ 1 * Λ n :=
              mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) vonMangoldt_nonneg
          _ ≤ Real.log x := by
              rw [one_mul]
              exact vonMangoldt_le_log.trans
                (log_natCast_le_log_natCast ((mem_Ioc.mp hn).2.trans hW))
    _ = W * Real.log x := by simp

/-- **The second sum in Vaughan's identity.** If $\chi$ is a primitive character modulo $q \ge 2$
and $y \le x$, then
$$\Bigl|\sum_{b \le W} \sum_{c,\ bc \le y} \mu(b) \chi(b) \chi(c) \log c\Bigr| \le
W \log x \cdot \sqrt{q}\,(1 + \log q).$$

Source: [H. Davenport, *Multiplicative Number Theory*
(Chapter 28)][davenport1980multiplicative]; the explicit bound is derived here. -/
theorem norm_vaughan_second_le {q : ℕ} (hq : 2 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {x y : ℕ} (hy : y ≤ x) (W : ℕ) :
    ‖∑ b ∈ Finset.Ioc 0 W, ∑ c ∈ Finset.Ioc 0 y,
        (if b * c ≤ y then (μ b : ℂ) * χ b * χ c * (Real.log c : ℂ) else 0)‖ ≤
      W * (Real.log x * (Real.sqrt q * (1 + Real.log q))) := by
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ b ∈ Ioc 0 W, Real.log x * (Real.sqrt q * (1 + Real.log q)) := by
        refine Finset.sum_le_sum fun b hb => ?_
        have hb1 : 1 ≤ b := (mem_Ioc.mp hb).1
        rw [sum_Ioc_ite_mul_le_eq (fun c => (μ b : ℂ) * χ b * χ c * (Real.log c : ℂ)) hb1]
        simp_rw [mul_assoc ((μ b : ℂ) * χ b)]
        rw [← Finset.mul_sum, norm_mul, norm_mul]
        have hμ : ‖(μ b : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
        have hPV := norm_sum_Ioc_mul_log_le hq χ hχ (y / b)
        have hlog : Real.log ((y / b : ℕ) : ℝ) ≤ Real.log x :=
          log_natCast_le_log_natCast ((Nat.div_le_self y b).trans hy)
        have hPV0 : 0 ≤ Real.sqrt q * (1 + Real.log q) := by
          have := Real.log_natCast_nonneg q; positivity
        calc ‖(μ b : ℂ)‖ * ‖χ b‖ * ‖∑ c ∈ Ioc 0 (y / b), χ c * (Real.log c : ℂ)‖
            ≤ 1 * 1 * (Real.log ((y / b : ℕ) : ℝ) * (Real.sqrt q * (1 + Real.log q))) := by
              gcongr
              exact DirichletCharacter.norm_le_one χ _
          _ ≤ _ := by rw [one_mul, one_mul]; gcongr
    _ = _ := by simp

/-- **The small part of the third sum in Vaughan's identity.** If $\chi$ is a primitive character
modulo $q \ge 2$ and $W \le x$, then for every $y$
$$\Bigl|\sum_{t \le W} \sum_{r,\ tr \le y} a_W(t) \chi(t) \chi(r)\Bigr| \le
W \log x \cdot \sqrt{q}\,(1 + \log q),$$
where $a_W$ is `vaughanTypeICoeff`.

Source: [H. Davenport, *Multiplicative Number Theory*
(Chapter 28)][davenport1980multiplicative]; the explicit bound is derived here. -/
theorem norm_vaughan_third_small_le {q : ℕ} (hq : 2 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {x W : ℕ} (hW : W ≤ x) (y : ℕ) :
    ‖∑ t ∈ Finset.Ioc 0 W, ∑ r ∈ Finset.Ioc 0 y,
        (if t * r ≤ y then (vaughanTypeICoeff W t : ℂ) * χ t * χ r else 0)‖ ≤
      W * (Real.log x * (Real.sqrt q * (1 + Real.log q))) := by
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ t ∈ Ioc 0 W, Real.log x * (Real.sqrt q * (1 + Real.log q)) := by
        refine Finset.sum_le_sum fun t ht => ?_
        have ht1 : 1 ≤ t := (mem_Ioc.mp ht).1
        rw [sum_Ioc_ite_mul_le_eq (fun r => (vaughanTypeICoeff W t : ℂ) * χ t * χ r) ht1,
          ← Finset.mul_sum, norm_mul, norm_mul]
        have ha : ‖(vaughanTypeICoeff W t : ℂ)‖ ≤ Real.log x := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact (abs_vaughanTypeICoeff_le W t).trans
            (log_natCast_le_log_natCast ((mem_Ioc.mp ht).2.trans hW))
        have hPV0 : 0 ≤ Real.sqrt q * (1 + Real.log q) := by
          have := Real.log_natCast_nonneg q; positivity
        calc ‖(vaughanTypeICoeff W t : ℂ)‖ * ‖χ t‖ * ‖∑ r ∈ Ioc 0 (y / t), χ r‖
            ≤ Real.log x * 1 * (Real.sqrt q * (1 + Real.log q)) := by
              gcongr
              · exact DirichletCharacter.norm_le_one χ _
              · exact norm_sum_Ioc_le_of_isPrimitive hq χ hχ _ _
          _ = _ := by rw [mul_one]
    _ = _ := by simp

/-- **Chebyshev's bound.** For every natural number $P$,
$\psi(P) = \sum_{n \le P} \Lambda(n) \le 6P$.

Source: [T. M. Apostol, *Introduction to Analytic Number Theory*
(Chapter 4)][apostol1976introduction]; the constant $6$ is derived here. -/
theorem sum_vonMangoldt_le (P : ℕ) : ∑ n ∈ Ioc 0 P, Λ n ≤ 6 * P := by
  have h := Chebyshev.psi_le_const_mul_self (x := (P : ℝ)) (Nat.cast_nonneg P)
  simp only [Chebyshev.psi, Nat.floor_natCast] at h
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  nlinarith

/-- For natural numbers $P \le x$, $\sum_{n \le P} \Lambda(n)^2 \le 6 P \log x$.

Source: [H. Davenport, *Multiplicative Number Theory*
(Chapter 28)][davenport1980multiplicative]; the explicit constant is derived here. -/
theorem sum_vonMangoldt_sq_le {P x : ℕ} (hP : P ≤ x) :
    ∑ n ∈ Ioc 0 P, Λ n ^ 2 ≤ 6 * Real.log x * P := by
  calc ∑ n ∈ Ioc 0 P, Λ n ^ 2 ≤ ∑ n ∈ Ioc 0 P, Real.log x * Λ n := by
        refine sum_le_sum fun n hn => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (vonMangoldt_le_log.trans
          (log_natCast_le_log_natCast ((mem_Ioc.mp hn).2.trans hP))) vonMangoldt_nonneg
    _ = Real.log x * ∑ n ∈ Ioc 0 P, Λ n := by rw [mul_sum]
    _ ≤ Real.log x * (6 * P) :=
        mul_le_mul_of_nonneg_left (sum_vonMangoldt_le P) (Real.log_natCast_nonneg x)
    _ = _ := by ring

end MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov
