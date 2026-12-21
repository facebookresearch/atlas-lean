/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import MathlibExt.Algebra.Polynomial.PrimeValueConditions
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimes
public import MathlibExt.NumberTheory.JacobiSymbolDiscriminant
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.ThreePrimeDCarmichael
public import MathlibExt.NumberTheory.ThreePrimeDCarmichaelDivisibility
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesInfinitePrimaryCarmichaelOfPrimeKTuples
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesIsSignatureCarmichaelIff
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesInfinitePrimaryFiveCarmichaelOfPrimeKTuples
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesPrimaryFiveCarmichaelPairsOfPrimeKTuples
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesPrimaryThirteenCarmichaelPairsOfPrimeKTuples
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.Prime

/-!
# Hypothesis H gives numbers that are primary $5$- and $(-11)$-Carmichael

Put $u = 110x + 44$ and consider the three integer polynomials $3u - 1$, $3u + 1$ and
$3u^2 - 1$ in $x$. Their product $n$ satisfies $n - 1 = 3u^2(3u - 2)(3u + 2)$, so at every
simultaneous prime value the numbers $p_1 \pm 1$, $p_2 \pm 1$ and $p_3 + 1$ all divide $n - 1$,
and the base-$p_i$ digits of $n$ give extended digit sums of degree one for both discriminants.
The main result is `infinite_primary_five_negEleven_of_schinzelH`.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Theorem 11 (`integers-2026-A102-thm-11`).
-/

namespace MetaMathlibExt

@[expose] public section

/-! ## Absolute Lucas pseudoprimes -/

section Helpers

open Polynomial

private noncomputable def f₁ : ℤ[X] := C 330 * X + C 131

private noncomputable def f₂ : ℤ[X] := C 330 * X + C 133

private noncomputable def f₃ : ℤ[X] := C 36300 * X ^ 2 + C 29040 * X + C 5807

private def P₁ (x : ℕ) : ℕ := 330 * x + 131

private def P₂ (x : ℕ) : ℕ := 330 * x + 133

private def P₃ (x : ℕ) : ℕ := 36300 * x ^ 2 + 29040 * x + 5807

private def num (x : ℕ) : ℕ := P₁ x * P₂ x * P₃ x

private lemma isUnit_of_dvd_of_gcd {c : ℤ} {m n : ℕ} (hm : c ∣ m) (hn : c ∣ n)
    (h : Nat.gcd m n = 1) : IsUnit c := by
  have hm' : c.natAbs ∣ m := Int.natCast_dvd_natCast.mp (Int.natAbs_dvd.mpr hm)
  have hn' : c.natAbs ∣ n := Int.natCast_dvd_natCast.mp (Int.natAbs_dvd.mpr hn)
  have hg := Nat.dvd_gcd hm' hn'
  rw [h] at hg
  exact Int.isUnit_iff_natAbs_eq.mpr (Nat.dvd_one.mp hg)

/-- An integer polynomial of degree one or two is irreducible when no nonunit constant divides
both its constant and leading coefficients and, in degree two, it has no linear factorization. -/
private lemma irreducible_of_small {f : ℤ[X]} (hpos : 0 < f.natDegree) (hle : f.natDegree ≤ 2)
    (hcst : ∀ c : ℤ, c ∣ f.coeff 0 → c ∣ f.leadingCoeff → IsUnit c)
    (hlin : f.natDegree = 2 → ∀ a b c d : ℤ, f ≠ (C a * X + C b) * (C c * X + C d)) :
    Irreducible f := by
  refine irreducible_iff.mpr ⟨fun hu => ?_, fun g h hgh => ?_⟩
  · rw [natDegree_eq_zero_of_isUnit hu] at hpos
    exact lt_irrefl 0 hpos
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hgh
    rw [hgh, natDegree_zero] at hpos
    exact lt_irrefl 0 hpos
  have hh0 : h ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hgh
    rw [hgh, natDegree_zero] at hpos
    exact lt_irrefl 0 hpos
  have hdeg := natDegree_mul hg0 hh0
  rw [← hgh] at hdeg
  by_cases hg : g.natDegree = 0
  · left
    rw [eq_C_of_natDegree_eq_zero hg]
    refine isUnit_C.mpr (hcst _ ?_ ?_)
    · rw [hgh, mul_coeff_zero]
      exact dvd_mul_right _ _
    · rw [hgh, leadingCoeff_mul, leadingCoeff, hg]
      exact dvd_mul_right _ _
  by_cases hh : h.natDegree = 0
  · right
    rw [eq_C_of_natDegree_eq_zero hh]
    refine isUnit_C.mpr (hcst _ ?_ ?_)
    · rw [hgh, mul_coeff_zero]
      exact dvd_mul_left _ _
    · rw [hgh, leadingCoeff_mul,
        show h.leadingCoeff = h.coeff 0 by rw [Polynomial.leadingCoeff, hh]]
      exact dvd_mul_left _ _
  exfalso
  refine hlin (by omega) (g.coeff 1) (g.coeff 0) (h.coeff 1) (h.coeff 0) ?_
  rw [hgh, ← eq_X_add_C_of_natDegree_le_one (by omega : g.natDegree ≤ 1),
    ← eq_X_add_C_of_natDegree_le_one (by omega : h.natDegree ≤ 1)]

private lemma irreducible_linear {a b : ℕ} (ha : a ≠ 0) (hab : Nat.gcd b a = 1) :
    Irreducible (C (a : ℤ) * X + C (b : ℤ)) := by
  have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha
  have hnd := natDegree_linear (b := (b : ℤ)) ha'
  refine irreducible_of_small (by omega) (by omega) (fun c h0 hl => ?_) (by omega)
  rw [leadingCoeff_linear ha'] at hl
  have h0' : c ∣ (b : ℤ) := by simpa using h0
  exact isUnit_of_dvd_of_gcd h0' hl hab

private lemma irreducible_f₃ : Irreducible f₃ := by
  have hnd : f₃.natDegree = 2 := natDegree_quadratic (by norm_num)
  refine irreducible_of_small (by omega) (by omega) (fun c h0 hl => ?_) (fun _ a b c d he => ?_)
  · rw [f₃, leadingCoeff_quadratic (by norm_num)] at hl
    have h0' : c ∣ ((5807 : ℕ) : ℤ) := by simpa [f₃] using h0
    exact isUnit_of_dvd_of_gcd h0' (by exact_mod_cast hl) (by norm_num)
  · have hprod : (C a * X + C b) * (C c * X + C d) =
        C (a * c) * X ^ 2 + C (a * d + b * c) * X + C (b * d) := by
      simp only [C_mul, C_add]
      ring
    rw [hprod, f₃] at he
    have e0 := congrArg (fun p : ℤ[X] => p.coeff 0) he
    have e1 := congrArg (fun p : ℤ[X] => p.coeff 1) he
    have e2 := congrArg (fun p : ℤ[X] => p.coeff 2) he
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at e0 e1 e2
    norm_num at e0 e1 e2
    have hk : (a * d - b * c) ^ 2 = 145200 := by
      linear_combination (a * d + b * c + 29040) * e1.symm - 4 * (b * d) * e2.symm -
        145200 * e0.symm
    rcases le_or_gt (a * d - b * c) 381 with h | h
    · rcases le_or_gt (-381) (a * d - b * c) with h' | h'
      · nlinarith
      · nlinarith
    · nlinarith

private lemma eval_f₁ (n : ℕ) : f₁.eval (n : ℤ) = (P₁ n : ℤ) := by
  simp [f₁, P₁]

private lemma eval_f₂ (n : ℕ) : f₂.eval (n : ℤ) = (P₂ n : ℤ) := by
  simp [f₂, P₂]

private lemma eval_f₃ (n : ℕ) : f₃.eval (n : ℤ) = (P₃ n : ℤ) := by
  simp [f₃, P₃]

private lemma bunyakovsky :
    ∀ f ∈ ({f₁, f₂, f₃} : Finset ℤ[X]), BunyakovskyCondition f := by
  intro f hf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl
  · refine ⟨?_, ?_, ?_⟩
    · rw [f₁, degree_linear (by norm_num)]
    · have h := irreducible_linear (a := 330) (b := 131) (by norm_num) (by norm_num)
      simpa [f₁] using h
    · rw [f₁, leadingCoeff_linear (by norm_num)]
      norm_num
  · refine ⟨?_, ?_, ?_⟩
    · rw [f₂, degree_linear (by norm_num)]
    · have h := irreducible_linear (a := 330) (b := 133) (by norm_num) (by norm_num)
      simpa [f₂] using h
    · rw [f₂, leadingCoeff_linear (by norm_num)]
      norm_num
  · refine ⟨?_, irreducible_f₃, ?_⟩
    · rw [f₃, degree_quadratic (by norm_num)]
      exact WithBot.coe_le_coe.mpr (by norm_num)
    · rw [f₃, leadingCoeff_quadratic (by norm_num)]
      norm_num

private lemma eval_dvd_num (n : ℕ) :
    ∀ f ∈ ({f₁, f₂, f₃} : Finset ℤ[X]), f.eval (n : ℤ) ∣ (num n : ℤ) := by
  intro f hf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl
  · rw [eval_f₁]
    exact Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  · rw [eval_f₂]
    exact Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  · rw [eval_f₃]
    exact Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)

private lemma schinzel : SchinzelCondition ({f₁, f₂, f₃} : Finset ℤ[X]) := by
  intro ℓ hℓ
  by_contra! h
  have hd (n : ℕ) : ℓ ∣ num n := by
    obtain ⟨f, hf, hdvd⟩ := h n
    exact_mod_cast dvd_trans hdvd (eval_dvd_num n f hf)
  have hg := Nat.dvd_gcd (hd 0) (hd 1)
  have h1 : Nat.gcd (num 0) (num 1) = 1 := by norm_num [num, P₁, P₂, P₃]
  rw [h1] at hg
  exact hℓ.ne_one (Nat.dvd_one.mp hg)

private lemma num_strictMono : StrictMono num := by
  intro x y hxy
  have h1 : P₁ x < P₁ y := by simp only [P₁]; omega
  have h2 : P₂ x < P₂ y := by simp only [P₂]; omega
  have h3 : P₃ x < P₃ y := by
    simp only [P₃]
    have := Nat.pow_lt_pow_left hxy (by norm_num : (2 : ℕ) ≠ 0)
    omega
  exact mul_lt_mul'' (mul_lt_mul'' h1 h2 (Nat.zero_le _) (Nat.zero_le _)) h3
    (Nat.zero_le _) (Nat.zero_le _)

private lemma primeFactorsList_three {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≤ q) (hqr : q ≤ r) : (p * q * r).primeFactorsList = [p, q, r] := by
  have hperm := Nat.primeFactorsList_unique (n := p * q * r) (l := [p, q, r])
    (by simp [mul_assoc]) (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact hp
      · exact hq
      · exact hr)
  have hsort : List.Pairwise (· ≤ ·) [p, q, r] := by
    simp [List.pairwise_cons, hpq, hqr, hpq.trans hqr]
  exact (List.Perm.eq_of_pairwise' hsort (Nat.primeFactorsList_sorted _).pairwise hperm).symm

private lemma toNat_dvd_toNat {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ∣ b) :
    a.toNat ∣ b.toNat := by
  rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]
  exact h

/-- Three primes whose local orders divide the product minus its sign and whose extended digit
sums have degree at most one give a primary $D$-Carmichael number. -/
private lemma isPrimary_three {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (h2p : 2 < p) (hpq : p < q) (hqr : q < r)
    (hjp : jacobiSym D p ≠ 0) (hjq : jacobiSym D q ≠ 0) (hjr : jacobiSym D r ≠ 0)
    (hd : ∀ s ∈ [p, q, r], ((s : ℤ) - jacobiSym D s) ∣
      ((p * q * r : ℕ) : ℤ) - jacobiSym D p * jacobiSym D q * jacobiSym D r)
    (hb : ∀ s ∈ [p, q, r], |lucasDigitSum D s (p * q * r) -
      jacobiSym D p * jacobiSym D q * jacobiSym D r| ≤ s - jacobiSym D s) :
    IsPrimaryDCarmichael D (p * q * r) := by
  have hj : jacobiSym D (p * q * r) = jacobiSym D p * jacobiSym D q * jacobiSym D r := by
    rw [jacobiSym.mul_right' D (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
      jacobiSym.mul_right' D hp.ne_zero hq.ne_zero]
  have cop {s : ℕ} (hs : s.Prime) (h : jacobiSym D s ≠ 0) : IsCoprime D s := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra h'
    exact h (jacobiSym.eq_zero_iff.mpr ⟨hs.ne_zero, h'⟩)
  have cp := cop hp hjp
  have cq := cop hq hjq
  have cr := cop hr hjr
  have cpq := (Nat.coprime_primes hp hq).mpr hpq.ne
  have cqr := (Nat.coprime_primes hq hr).mpr hqr.ne
  have cpr := (Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne
  have hn1 : 1 < p * q * r := by
    have := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
    omega
  have hjn := jacobiSym.trichotomy D (p * q * r)
  have hloc {s : ℕ} (hs : s ∈ [p, q, r]) (hs2 : 2 < s) :
      ((s : ℤ) - jacobiSym D s).toNat ∣ ((↑(p * q * r) : ℤ) - jacobiSym D (p * q * r)).toNat := by
    have hjs := jacobiSym.trichotomy D s
    refine toNat_dvd_toNat (by omega) (by omega) ?_
    rw [hj]
    exact hd s hs
  refine ⟨⟨hD, ((hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega))).mul
    (hr.odd_of_ne_two (by omega)), hn1, ?_, ?_, ?_⟩, ?_⟩
  · simp [Nat.prime_mul_iff, hp.ne_one, hq.ne_one, hr.ne_one]
  · simpa only [Nat.cast_mul] using (cp.mul_right cq).mul_right cr
  · intro params _ hdisc hQ
    simp only [Nat.cast_mul, IsCoprime.mul_right_iff] at hQ
    rw [Nat.cast_mul, Nat.cast_mul]
    apply (cpr.mul_left cqr).isCoprime.mul_dvd
    · apply cpq.isCoprime.mul_dvd
      · exact threeQR_isDCarmichael_iff.dvd_lucas_of_local_order_dvd hp (by omega) cp params
          hdisc hQ.1.1 (hloc (by simp) h2p)
      · exact threeQR_isDCarmichael_iff.dvd_lucas_of_local_order_dvd hq (by omega) cq params
          hdisc hQ.1.2 (hloc (by simp) (by omega))
    · exact threeQR_isDCarmichael_iff.dvd_lucas_of_local_order_dvd hr (by omega) cr params
        hdisc hQ.2 (hloc (by simp) (by omega))
  · intro s hs
    rw [Nat.mem_primeFactors_iff_mem_primeFactorsList,
      primeFactorsList_three hp hq hr hpq.le hqr.le] at hs
    rw [hj]
    exact hb s hs

private lemma digits_eq {b n : ℕ} (L : List ℕ) (hb : 1 < b) (hlt : ∀ l ∈ L, l < b)
    (hlast : ∀ h : L ≠ [], L.getLast h ≠ 0) (hof : Nat.ofDigits b L = n) :
    Nat.digits b n = L := by
  rw [← hof, Nat.digits_ofDigits b hb L hlt hlast]

private lemma lucasDigitSum_four {D : ℤ} {p n a b : ℕ} (h : Nat.digits p n = [0, a, 0, b]) :
    lucasDigitSum D p n = a * jacobiSym D p + b * jacobiSym D p ^ 3 := by
  simp [lucasDigitSum, h, List.mapIdx_cons]

private lemma lucasDigitSum_three {D : ℤ} {p n : ℕ} (h : Nat.digits p n = [0, 2, 3]) :
    lucasDigitSum D p n = 2 * jacobiSym D p + 3 * jacobiSym D p ^ 2 := by
  simp [lucasDigitSum, h, List.mapIdx_cons]

private lemma jacobi_eq {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) {p p' : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) (hp' : p'.Prime) (hp'2 : 2 < p') (hDp : D.gcd p = 1) (k : ℤ)
    (hk : (p' : ℤ) = p + D * k) : jacobiSym D p' = jacobiSym D p :=
  jacobiSym_prime_add_mul_eq hp (by omega) hp' (by omega) hD
    (Int.isCoprime_iff_gcd_eq_one.mpr hDp) hk

private lemma family_mem {x : ℕ} (h1 : (P₁ x).Prime) (h2 : (P₂ x).Prime) (h3 : (P₃ x).Prime) :
    IsPrimaryDCarmichael 5 (num x) ∧
      (num x).primeFactorsList.map (fun p => jacobiSym 5 p) = [1, -1, -1] ∧
      IsPrimaryDCarmichael (-11) (num x) ∧
      (num x).primeFactorsList.map (fun p => jacobiSym (-11) p) = [-1, 1, -1] := by
  have b1 : 2 < P₁ x := by simp only [P₁]; omega
  have b2 : 2 < P₂ x := by simp only [P₂]; omega
  have b3 : 2 < P₃ x := by simp only [P₃]; omega
  have o12 : P₁ x < P₂ x := by simp only [P₁, P₂]; omega
  have o23 : P₂ x < P₃ x := by simp only [P₂, P₃]; nlinarith
  have hpf := primeFactorsList_three h1 h2 h3 o12.le o23.le
  -- Jacobi symbols at the three primes.
  have a1 : jacobiSym 5 (P₁ x) = 1 := by
    rw [jacobi_eq (p := 11) (by norm_num) (by norm_num) (by norm_num) h1 b1 (by norm_num)
      (66 * x + 24) (by simp only [P₁]; push_cast; ring)]
    norm_num
  have a2 : jacobiSym 5 (P₂ x) = -1 := by
    rw [jacobi_eq (p := 3) (by norm_num) (by norm_num) (by norm_num) h2 b2 (by norm_num)
      (66 * x + 26) (by simp only [P₂]; push_cast; ring)]
    norm_num
  have a3 : jacobiSym 5 (P₃ x) = -1 := by
    rw [jacobi_eq (p := 7) (by norm_num) (by norm_num) (by norm_num) h3 b3 (by norm_num)
      (7260 * x ^ 2 + 5808 * x + 1160) (by simp only [P₃]; push_cast; ring)]
    norm_num
  have c1 : jacobiSym (-11) (P₁ x) = -1 := by
    rw [jacobi_eq (p := 43) (by norm_num) (by norm_num) (by norm_num) h1 b1 (by norm_num)
      (-(30 * x + 8)) (by simp only [P₁]; push_cast; ring)]
    norm_num
  have c2 : jacobiSym (-11) (P₂ x) = 1 := by
    rw [jacobi_eq (p := 23) (by norm_num) (by norm_num) (by norm_num) h2 b2 (by norm_num)
      (-(30 * x + 10)) (by simp only [P₂]; push_cast; ring)]
    norm_num
  have c3 : jacobiSym (-11) (P₃ x) = -1 := by
    rw [jacobi_eq (p := 43) (by norm_num) (by norm_num) (by norm_num) h3 b3 (by norm_num)
      (-(3300 * x ^ 2 + 2640 * x + 524)) (by simp only [P₃]; push_cast; ring)]
    norm_num
  -- Base-`pᵢ` digits of the product.
  have d1 : Nat.digits (P₁ x) (P₁ x * P₂ x * P₃ x) = [0, 220 * x + 86, 0, 110 * x + 45] := by
    refine digits_eq _ (by omega) (fun l hl => ?_) (fun _ => ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      simp only [P₁]
      omega
    · change 110 * x + 45 ≠ 0
      omega
    · simp only [Nat.ofDigits, Nat.cast_id, P₁, P₂, P₃]
      ring
  have d2 : Nat.digits (P₂ x) (P₁ x * P₂ x * P₃ x) = [0, 220 * x + 90, 0, 110 * x + 43] := by
    refine digits_eq _ (by omega) (fun l hl => ?_) (fun _ => ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      simp only [P₂]
      omega
    · change 110 * x + 43 ≠ 0
      omega
    · simp only [Nat.ofDigits, Nat.cast_id, P₁, P₂, P₃]
      ring
  have d3 : Nat.digits (P₃ x) (P₁ x * P₂ x * P₃ x) = [0, 2, 3] := by
    refine digits_eq _ (by omega) (fun l hl => ?_) (fun _ => ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      omega
    · change 3 ≠ 0
      omega
    · simp only [Nat.ofDigits, Nat.cast_id, P₁, P₂, P₃]
      ring
  have hx0 : (0 : ℤ) ≤ x := Int.natCast_nonneg x
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine isPrimary_three (by norm_num) h1 h2 h3 b1 o12 o23 (by rw [a1]; norm_num)
      (by rw [a2]; norm_num) (by rw [a3]; norm_num) (fun s hs => ?_) (fun s hs => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rw [a1, a2, a3]
      rcases hs with rfl | rfl | rfl
      · rw [a1]
        exact ⟨(36300 * x ^ 2 + 29040 * x + 5808) * (330 * x + 134),
          by simp only [P₁, P₂, P₃]; push_cast; ring⟩
      · rw [a2]
        exact ⟨(36300 * x ^ 2 + 29040 * x + 5808) * (330 * x + 130),
          by simp only [P₁, P₂, P₃]; push_cast; ring⟩
      · rw [a3]
        exact ⟨(330 * x + 130) * (330 * x + 134), by simp only [P₁, P₂, P₃]; push_cast; ring⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rw [a1, a2, a3]
      rcases hs with rfl | rfl | rfl
      · rw [lucasDigitSum_four d1, a1, abs_le]
        simp only [P₁]
        push_cast
        constructor <;> nlinarith
      · rw [lucasDigitSum_four d2, a2, abs_le]
        simp only [P₂]
        push_cast
        constructor <;> nlinarith
      · rw [lucasDigitSum_three d3, a3, abs_le]
        simp only [P₃]
        push_cast
        constructor <;> nlinarith [sq_nonneg (x : ℤ)]
  · rw [num, hpf]
    simp [a1, a2, a3]
  · refine isPrimary_three (by norm_num) h1 h2 h3 b1 o12 o23 (by rw [c1]; norm_num)
      (by rw [c2]; norm_num) (by rw [c3]; norm_num) (fun s hs => ?_) (fun s hs => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rw [c1, c2, c3]
      rcases hs with rfl | rfl | rfl
      · rw [c1]
        exact ⟨(110 * x + 44) * (330 * x + 130) * (330 * x + 134),
          by simp only [P₁, P₂, P₃]; push_cast; ring⟩
      · rw [c2]
        exact ⟨(110 * x + 44) * (330 * x + 130) * (330 * x + 134),
          by simp only [P₁, P₂, P₃]; push_cast; ring⟩
      · rw [c3]
        exact ⟨(330 * x + 130) * (330 * x + 134), by simp only [P₁, P₂, P₃]; push_cast; ring⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rw [c1, c2, c3]
      rcases hs with rfl | rfl | rfl
      · rw [lucasDigitSum_four d1, c1, abs_le]
        simp only [P₁]
        push_cast
        constructor <;> nlinarith
      · rw [lucasDigitSum_four d2, c2, abs_le]
        simp only [P₂]
        push_cast
        constructor <;> nlinarith
      · rw [lucasDigitSum_three d3, c3, abs_le]
        simp only [P₃]
        push_cast
        constructor <;> nlinarith [sq_nonneg (x : ℤ)]
  · rw [num, hpf]
    simp [c1, c2, c3]

end Helpers

/-! ## Results -/

/-- **Schinzel's Hypothesis H gives numbers that are primary $5$- and $(-11)$-Carmichael.**
Suppose Schinzel's Hypothesis H holds in the following form: for every finite set $F$ of integer
polynomials, each satisfying the Bunyakovsky condition, such that $F$ satisfies the Schinzel
condition, there are infinitely many natural numbers $n$ for which $|f(n)|$ is prime for every
$f \in F$. Then there are infinitely many natural numbers $n$ that are both primary
$5$-Carmichael and primary $(-11)$-Carmichael and have exactly three prime factors
$p_1 \le p_2 \le p_3$ counted with multiplicity, with Jacobi symbols
$\left(\frac{5}{p_1}\right) = 1$, $\left(\frac{5}{p_2}\right) = \left(\frac{5}{p_3}\right) = -1$,
$\left(\frac{-11}{p_1}\right) = \left(\frac{-11}{p_3}\right) = -1$ and
$\left(\frac{-11}{p_2}\right) = 1$.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Theorem 11 (`integers-2026-A102-thm-11`). -/
public theorem infinite_primary_five_negEleven_of_schinzelH
    (hH : ∀ fs : Finset (Polynomial ℤ), (∀ f ∈ fs, Polynomial.BunyakovskyCondition f) →
      Polynomial.SchinzelCondition fs →
      {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}.Infinite) :
    {n : ℕ | IsPrimaryDCarmichael 5 n ∧
      n.primeFactorsList.map (fun p => jacobiSym 5 p) = [1, -1, -1] ∧
      IsPrimaryDCarmichael (-11) n ∧
      n.primeFactorsList.map (fun p => jacobiSym (-11) p) = [-1, 1, -1]}.Infinite
    := by
  have hinf := hH _ bunyakovsky schinzel
  apply (Set.Infinite.image num_strictMono.injective.injOn hinf).mono
  rintro n ⟨x, hx, rfl⟩
  have p1 := hx f₁ (by simp)
  have p2 := hx f₂ (by simp)
  have p3 := hx f₃ (by simp)
  rw [eval_f₁, Int.natAbs_natCast] at p1
  rw [eval_f₂, Int.natAbs_natCast] at p2
  rw [eval_f₃, Int.natAbs_natCast] at p3
  exact family_mem p1 p2 p3

end

end MetaMathlibExt
