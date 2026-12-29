/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.ZMod.Basic
import MathlibExt.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary valuations and residues of Catalan numbers

## References

* E. Deutsch and B. E. Sagan, [*Congruences for Catalan and Motzkin numbers*](https://arxiv.org/abs/math/0407326v1),
  §2, Theorem 2.1, p. 3.
* S.-C. Liu and J. C.-C. Yeh, [*Catalan numbers modulo powers of two*](https://cs.uwaterloo.ca/journals/JIS/VOL13/Liu2/liu6.pdf),
  §4, Theorem 4.1, p. 12.
* C. Pomerance, [*Divisors of the Middle Binomial Coefficient*](https://math.dartmouth.edu/~carlp/amm2015.pdf),
  §3, p. 637.
-/

@[expose] public section

namespace MetaMathlibExt

section

private lemma digits_two_two_mul_sum (n : ℕ) :
    (Nat.digits 2 (2 * n)).sum = (Nat.digits 2 n).sum := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · rw [Nat.digits_base_mul (by norm_num) hpos, List.sum_cons, Nat.zero_add]

private lemma padicValNat_centralBinom_two (n : ℕ) :
    padicValNat 2 n.centralBinom = (Nat.digits 2 n).sum := by
  have _hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.padicValNat_def]
  have hle : n ≤ 2 * n := Nat.le_mul_of_pos_left n (by norm_num)
  have h := sub_one_mul_multiplicity_choose_eq_sub_sum_digits (p := 2) (k := n) (n := 2 * n) hle
  simp only [show (2 : ℕ) - 1 = 1 from rfl, one_mul] at h
  have hsub : 2 * n - n = n := by omega
  rw [hsub] at h
  have h2n : (Nat.digits 2 (2 * n)).sum = (Nat.digits 2 n).sum :=
    digits_two_two_mul_sum n
  omega

/-- **Catalan numbers are nonzero.** At every natural index `n`, the Catalan number `catalan n`
is nonzero, since multiplying it by `n + 1` yields the positive central binomial coefficient. -/
lemma catalan_ne_zero (n : ℕ) : catalan n ≠ 0 := by
  have h := succ_mul_catalan_eq_centralBinom n
  have hpos : 0 < n.centralBinom := Nat.centralBinom_pos n
  intro hz
  rw [hz, mul_zero] at h
  omega

private lemma padicValNat_catalan_add (n : ℕ) :
    padicValNat 2 (n + 1) + padicValNat 2 (catalan n) = (Nat.digits 2 n).sum := by
  have _hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := succ_mul_catalan_eq_centralBinom n
  have h1 : (n : ℕ) + 1 ≠ 0 := by omega
  have h2 : catalan n ≠ 0 := catalan_ne_zero n
  have hmul := Nat.multiplicity_mul (p := 2) (a := n + 1) (b := catalan n) h1 h2
  simp only [← Nat.padicValNat_def] at hmul
  rw [h, padicValNat_centralBinom_two n] at hmul
  exact hmul.symm

private lemma odd_iff_padicValNat_two_eq_zero (m : ℕ) (hm : m ≠ 0) :
    Odd m ↔ padicValNat 2 m = 0 := by
  have _hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro hod
    rw [Nat.padicValNat_def]
    apply multiplicity_eq_zero_of_not_dvd
    intro hdvd
    obtain ⟨k, hk⟩ := hod
    obtain ⟨j, hj⟩ := hdvd
    omega
  · intro h0
    rw [← Nat.not_even_iff_odd]
    intro hev
    rw [even_iff_two_dvd] at hev
    have h1 := one_le_multiplicity_of_dvd hm hev
    rw [Nat.padicValNat_def] at h0
    omega

private lemma digits_two_succ_add (n : ℕ) :
    (Nat.digits 2 n).sum + 1
      = (Nat.digits 2 (n + 1)).sum + padicValNat 2 (n + 1) := by
  have _hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.padicValNat_def]
  have h1 := Nat.prime_two.sub_one_mul_multiplicity_factorial (n := n)
  have h2 := Nat.prime_two.sub_one_mul_multiplicity_factorial (n := n + 1)
  simp only [show (2 : ℕ) - 1 = 1 from rfl, one_mul] at h1 h2
  have hfact : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
  have hne1 : (n : ℕ) + 1 ≠ 0 := by omega
  have hneF : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hmul := Nat.multiplicity_mul (p := 2) (a := n + 1) (b := n.factorial) hne1 hneF
  rw [← hfact] at hmul
  have hs1 := Nat.digit_sum_le 2 n
  have hs2 := Nat.digit_sum_le 2 (n + 1)
  omega

private lemma ofDigits_two_eq_zero_of_sum_eq_zero (L : List ℕ) (hsum : L.sum = 0) :
    Nat.ofDigits 2 L = 0 := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.sum_cons] at hsum
    have hd0 : hd = 0 := by omega
    have htl : tl.sum = 0 := by omega
    rw [Nat.ofDigits_cons, hd0, ih htl, Nat.zero_add, mul_zero]

private lemma ofDigits_two_sum_eq_one_aux (L : List ℕ) :
    (∀ d ∈ L, d < 2) → L.sum = 1 → ∃ k, Nat.ofDigits 2 L = 2 ^ k := by
  induction L with
  | nil => intro _ hsum; simp at hsum
  | cons hd tl ih =>
    intro hall hsum
    simp only [List.sum_cons] at hsum
    have hdlt : hd < 2 := hall hd (by simp)
    have hall_tl : ∀ d ∈ tl, d < 2 := fun d hd' => hall d (List.mem_cons_of_mem hd hd')
    have h01 : hd = 0 ∨ hd = 1 := by omega
    rcases h01 with rfl | rfl
    · have hsum_tl : tl.sum = 1 := by omega
      obtain ⟨k, hk⟩ := ih hall_tl hsum_tl
      exact ⟨k + 1, by rw [Nat.ofDigits_cons, hk]; ring⟩
    · have hsum_tl : tl.sum = 0 := by omega
      have h0 := ofDigits_two_eq_zero_of_sum_eq_zero tl hsum_tl
      exact ⟨0, by rw [Nat.ofDigits_cons, h0]; simp⟩

private lemma digits_two_sum_eq_one_of_pow (a : ℕ) :
    (Nat.digits 2 (2 ^ a)).sum = 1 := by
  have h1 : (1 : ℕ) < 2 := by norm_num
  have h2 : (0 : ℕ) < 1 := by norm_num
  have hdig1 : Nat.digits 2 1 = [1] := Nat.digits_of_lt 2 1 (by norm_num) (by norm_num)
  have hdig : Nat.digits 2 (2 ^ a) = List.replicate a 0 ++ [1] := by
    have hbase := Nat.digits_base_pow_mul (b := 2) (k := a) (m := 1) h1 h2
    simp only [mul_one] at hbase
    rw [hbase, hdig1]
  rw [hdig, List.sum_append]
  simp

private lemma pow_two_of_digits_sum_eq_one (m : ℕ)
    (hsum : (Nat.digits 2 m).sum = 1) : ∃ a, m = 2 ^ a := by
  have hall : ∀ d ∈ Nat.digits 2 m, d < 2 :=
    fun d hd => Nat.digits_lt_base (by norm_num) hd
  obtain ⟨k, hk⟩ := ofDigits_two_sum_eq_one_aux (Nat.digits 2 m) hall hsum
  rw [Nat.ofDigits_digits] at hk
  exact ⟨k, hk⟩

/-- **Parity of Catalan numbers.** For every natural number $n$, the $n$th Catalan number $C_n$
is odd if and only if $n = 2^a - 1$ for some natural number $a$.

Proves `Wanted` entry `catalan_odd_iff`.

Source: Alon Regev, "The Central Component of a Triangulation",
Journal of Integer Sequences 16 (2013), Article 13.4.1, theorem `oddcats`,
lines 132–147 of <https://cs.uwaterloo.ca/journals/JIS/VOL16/Regev/regev4.tex>.
This entry records the displayed theorem statement. Lines 85–88 define `C_n`
with the standard indexing used by Mathlib's `catalan`, so no index shift is
required. The natural subtraction in `2 ^ a - 1` is safe because `2 ^ a` is
positive. No parallel Catalan definition is introduced.
-/
theorem catalan_odd_iff (n : ℕ) :
    Odd (catalan n) ↔ ∃ a : ℕ, n = 2 ^ a - 1 := by
  have _hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hadd := padicValNat_catalan_add n
  have hsucc := digits_two_succ_add n
  have hcat := catalan_ne_zero n
  rw [odd_iff_padicValNat_two_eq_zero _ hcat]
  constructor
  · intro h0
    have hvn : padicValNat 2 (n + 1) = (Nat.digits 2 n).sum := by omega
    have hs1 : (Nat.digits 2 (n + 1)).sum = 1 := by omega
    obtain ⟨a, ha⟩ := pow_two_of_digits_sum_eq_one (n + 1) hs1
    exact ⟨a, by omega⟩
  · rintro ⟨a, rfl⟩
    have hpos : 0 < 2 ^ a := Nat.pow_pos (by norm_num)
    have hsucc_eq : 2 ^ a - 1 + 1 = 2 ^ a := by omega
    have hs1 : (Nat.digits 2 (2 ^ a)).sum = 1 := digits_two_sum_eq_one_of_pow a
    rw [hsucc_eq] at hadd hsucc
    rw [hs1] at hsucc
    omega


/-- **Exact binary valuation of Catalan numbers.** For all $n\ge0$, one plus the exponent of
$2$ in $C_n$ is the number of ones in the binary expansion of $n+1$.

Source: E. Deutsch and B. E. Sagan, [*Congruences for Catalan and Motzkin numbers and related sequences*](https://arxiv.org/abs/math/0407326v1),
§2, Theorem 2.1, p. 3. -/
public theorem catalan_two_valuation (n : ℕ) :
    padicValNat 2 (catalan n) + 1 = (Nat.digits 2 (n + 1)).sum := by
  have := padicValNat_catalan_add n; have := digits_two_succ_add n; omega

private lemma pow_dvd_cbin (k n : ℕ) : 2^k ∣ n.centralBinom ↔ k ≤ (Nat.digits 2 n).sum := by
  rw [Nat.prime_two.pow_dvd_iff_le_factorization n.centralBinom_ne_zero,
    Nat.factorization_def _ Nat.prime_two, ← Nat.padicValNat_def, padicValNat_centralBinom_two]

/-- **Divisibility by four of the central binomial coefficient.** For $n>0$, four fails to
divide $\binom{2n}{n}$ exactly when $n$ is a power of two, including $n=1$.

Source: C. Pomerance, [*Divisors of the Middle Binomial Coefficient*](https://math.dartmouth.edu/~carlp/amm2015.pdf),
§3, p. 637, Kummer’s criterion; the power-of-two formulation is derived here. -/
public theorem four_not_dvd_central_binom_iff {n : ℕ} (hn : 0 < n) :
    ¬ 4 ∣ n.centralBinom ↔ ∃ k : ℕ, n = 2^k := by
  change ¬ 2^2 ∣ n.centralBinom ↔ _
  rw [pow_dvd_cbin]
  have h := (pow_dvd_cbin 1 n).mp (Nat.two_dvd_centralBinom_of_one_le hn)
  exact ⟨fun he ↦ pow_two_of_digits_sum_eq_one n (by omega), fun ⟨k,hk⟩ ↦ by
    rw [hk,digits_two_sum_eq_one_of_pow]; decide⟩

-- P(n) is the product of the first n positive odd numbers.
private def oddProduct (n : ℕ) : ℕ := Nat.doubleFactorial (2*n-1)

private lemma oddProduct_succ (n : ℕ) : oddProduct (n+1) = (2*n+1)*oddProduct n :=
  Nat.doubleFactorial_two_mul_succ_sub_one n

private lemma factorial_split (n : ℕ) :
    (2*n).factorial = 2^n * n.factorial * oddProduct n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, Nat.factorial_succ,Nat.factorial_succ,ih,
      Nat.factorial_succ,oddProduct_succ,pow_succ]; ring

private lemma binom_factor (n : ℕ) : n.centralBinom * n.factorial = 2^n * oddProduct n := by
  apply Nat.mul_right_cancel (Nat.factorial_pos n)
  have h := Nat.choose_mul_factorial_mul_factorial (n := 2*n) (k := n) (by omega)
  rw [show 2*n-n=n by omega,factorial_split] at h
  simpa only [Nat.centralBinom,mul_assoc,mul_comm,mul_left_comm] using h

private lemma double_cross (n : ℕ) :
    (2*n).centralBinom * oddProduct n^2 = n.centralBinom * oddProduct (2*n) := by
  have h₁ := binom_factor (2*n)
  rw [factorial_split,show 2*n=n+n by omega,pow_add] at h₁
  have h₂ := binom_factor n
  have hpos : 0 < 2^n * n.factorial := by positivity
  apply Nat.mul_right_cancel hpos
  calc
    _ = ((2*n).centralBinom*(2^n*n.factorial*oddProduct n))*oddProduct n := by ring
    _ = ((2^n*2^n)*oddProduct (2*n))*oddProduct n := by
      simpa [two_mul] using congrArg (· * oddProduct n) h₁
    _ = (n.centralBinom*n.factorial)*(2^n*oddProduct (2*n)) := by rw [h₂]; ring
    _ = _ := by ring

private lemma odd_cross (n : ℕ) :
    (2*n+1)*catalan (2*n+1)*oddProduct n^2 = (4*n+1)*catalan n*oddProduct (2*n) := by
  apply Nat.mul_right_cancel (show 0 < 2*(n+1) by positivity)
  calc
    _ = ((2*n+1)*((2*n+1+1)*catalan (2*n+1)))*oddProduct n^2 := by ring
    _ = (2*(2*(2*n)+1)*(2*n).centralBinom)*oddProduct n^2 := by
      rw [succ_mul_catalan_eq_centralBinom,Nat.succ_mul_centralBinom_succ]
    _ = (2*(4*n+1))*(n.centralBinom*oddProduct (2*n)) := by rw [← double_cross]; ring
    _ = _ := by rw [← succ_mul_catalan_eq_centralBinom]; ring

private lemma oddProd_sq (n : ℕ) : (oddProduct n : ZMod 8)^2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [oddProduct_succ,Nat.cast_mul,mul_pow,ih,mul_one]; push_cast
    exact (show ∀ x : ZMod 8, (2*x+1)^2=1 by decide) _

private lemma oddProd_double (n : ℕ) : (oddProduct (2*n) : ZMod 8) = 3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,oddProduct_succ,oddProduct_succ]; push_cast
    rw [ih,pow_succ]
    have h := (show ∀ x : ZMod 8, (2*(2*x+1)+1)*(2*(2*x)+1)=3 by decide) (n:ZMod 8)
    linear_combination (3:ZMod 8)^n*h

private lemma double_binom_mod (n : ℕ) : ((2*n).centralBinom : ZMod 8) = 3^n * n.centralBinom := by
  have h := congrArg (Nat.cast : ℕ → ZMod 8) (double_cross n)
  push_cast at h; rw [oddProd_sq,oddProd_double,mul_one] at h; rw [h,mul_comm]

private lemma odd_cat_mod (n : ℕ) : (catalan (2*n+1) : ZMod 8) =
    (2*(n:ZMod 8)+1)*(4*n+1)*3^n*catalan n := by
  have h := congrArg (Nat.cast : ℕ → ZMod 8) (odd_cross n)
  push_cast at h; rw [oddProd_sq,oddProd_double,mul_one] at h
  have he := (show ∀ x y : ZMod 8, (2*x+1)*((2*x+1)*y)=y by decide) n (catalan (2*n+1))
  linear_combination (2*(n:ZMod 8)+1)*h - he

private lemma even_cat_mod (n : ℕ) : (catalan (2*n) : ZMod 8) =
    (2*(n:ZMod 8)+1)*3^n*n.centralBinom := by
  have h := congrArg (Nat.cast : ℕ → ZMod 8) (succ_mul_catalan_eq_centralBinom (2*n))
  push_cast at h; rw [double_binom_mod] at h
  have he := (show ∀ x y : ZMod 8, (2*x+1)*((2*x+1)*y)=y by decide) n (catalan (2*n))
  linear_combination (2*(n:ZMod 8)+1)*h - he

private lemma three_even (j : ℕ) : (3 : ZMod 8)^(2*j) = 1 := by
  rw [pow_mul,show (3 : ZMod 8)^2 = 1 by decide,one_pow]

private lemma odd_step_even {n : ℕ} (h : Even (catalan n)) :
    (catalan (2*n+1) : ZMod 8) = catalan n := by
  obtain ⟨y,hy⟩ := h
  rw [odd_cat_mod,hy]; push_cast
  rcases Nat.even_or_odd n with ⟨t,ht⟩ | ⟨t,ht⟩
  · rw [show n=2*t by omega,three_even]; push_cast
    exact (show ∀ t y : ZMod 8, (2*(2*t)+1)*(4*(2*t)+1)*1*(y+y)=y+y by decide) _ _
  · rw [ht,pow_succ,three_even]; push_cast
    exact (show ∀ t y : ZMod 8, (2*(2*t+1)+1)*(4*(2*t+1)+1)*(1*3)*(y+y)=y+y by decide) _ _

private lemma odd_step_three (j : ℕ) :
    (catalan (2*(4*j+3)+1) : ZMod 8) = catalan (4*j+3) := by
  rw [odd_cat_mod,show 4*j+3 = 2*(2*j+1)+1 by omega,pow_succ,three_even]; push_cast
  exact (show ∀ x y : ZMod 8, (2*(2*(2*x+1)+1)+1)*(4*(2*(2*x+1)+1)+1)*(1*3)*y = y by decide) _ _

private lemma mersenne_mod (a : ℕ) : (catalan (2^a-1) : ZMod 8) = if a ≤ 1 then 1 else 5 := by
  rcases a with _|a
  · norm_num
  rcases a with _|a
  · norm_num
  simp only [show ¬a+1+1 ≤ 1 by omega,ite_false]
  induction a with
  | zero => change (catalan 3 : ZMod 8) = 5; rw [catalan_three]; rfl
  | succ a ih =>
    have hp := Nat.two_pow_pos a
    have eqn : 2^(a+1+1)-1 = 4*(2^a-1)+3 := by simp only [pow_succ]; omega
    have eqn' : 2^(a+1+1+1)-1 = 2*(4*(2^a-1)+3)+1 := by simp only [pow_succ]; omega
    rw [eqn',odd_step_three,← eqn]; exact ih

private lemma binom_pow_mod (a : ℕ) : ((2^(a+1)).centralBinom : ZMod 8) = 6 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ' 2 (a+1),double_binom_mod,ih,pow_succ' 2 a,three_even]; rfl

private lemma even_index_even {b : ℕ} (hb : 0 < b) : Even (catalan (2*b)) := by
  by_contra! H
  obtain ⟨a,ha⟩ := (catalan_odd_iff _).mp H
  cases a with
  | zero => simp at ha; omega
  | succ a => have := Nat.two_pow_pos a; rw [pow_succ] at ha; omega

private lemma lift_even_index {m : ℕ} (hm : Even (catalan m)) (a : ℕ) :
    (catalan (2^a*(m+1)-1) : ZMod 8) = catalan m := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hp : 0 < 2^a*(m+1) := by positivity
    rw [show 2^(a+1)*(m+1)-1 = 2*(2^a*(m+1)-1)+1 by rw [pow_succ',mul_assoc]; omega]
    have hmod := (ZMod.natCast_eq_natCast_iff ..).mp ih
    have hmod₂ := hmod.of_dvd (by decide : 2 ∣ 8)
    have hE : Even (catalan (2^a*(m+1)-1)) := Nat.even_iff.mpr (Eq.trans hmod₂ (Nat.even_iff.mp hm))
    exact (odd_step_even hE).trans ih

private lemma even_index_mod {b : ℕ} (hb : 0 < b) :
    (catalan (2*b) : ZMod 8) = if b=1 then 2 else if (Nat.digits 2 b).sum=1 then 6
      else if (Nat.digits 2 b).sum=2 then 4 else 0 := by
  by_cases h₁ : b = 1
  · subst b; simp [catalan_two]
  rw [ite_eq_right h₁,even_cat_mod]
  by_cases hw : (Nat.digits 2 b).sum = 1
  · rw [ite_eq_left hw]
    obtain ⟨a,ha⟩ := pow_two_of_digits_sum_eq_one b hw
    rcases a with _|a
    · exact (h₁ (by simpa only [pow_zero] using ha)).elim
    rw [ha,binom_pow_mod,pow_succ' 2 a,three_even]; push_cast
    exact (show ∀ x : ZMod 8, (2*(2*x)+1)*1*6=6 by decide) _
  rw [ite_eq_right hw]
  have ha := (pow_dvd_cbin 1 b).mp (Nat.two_dvd_centralBinom_of_one_le hb)
  by_cases hw₂ : (Nat.digits 2 b).sum = 2
  · have h₄ := (pow_dvd_cbin 2 b).mpr (by omega)
    have h₈ : ¬2^3 ∣ b.centralBinom := fun h ↦ (by have := (pow_dvd_cbin 3 b).mp h; omega)
    have hc : (b.centralBinom : ZMod 8) = 4 := (ZMod.natCast_eq_natCast_iff' _ 4 _).mpr (by
      change 4 ∣ b.centralBinom at h₄; change ¬8 ∣ b.centralBinom at h₈; omega)
    rw [ite_eq_left hw₂,hc]
    rcases Nat.even_or_odd b with ⟨t,ht⟩ | ⟨t,ht⟩
    · rw [show b=2*t by omega,three_even]; push_cast
      exact (show ∀ x : ZMod 8, (2*(2*x)+1)*1*4=4 by decide) _
    · rw [ht,pow_succ,three_even]; push_cast
      exact (show ∀ x : ZMod 8, (2*(2*x+1)+1)*(1*3)*4=4 by decide) _
  · have h₈ := (pow_dvd_cbin 3 b).mpr (by omega)
    rw [ite_eq_right hw₂,(ZMod.natCast_eq_zero_iff _ 8).mpr h₈,mul_zero]

/-- **All residues of Catalan numbers modulo eight.** Write $n+1=2^a(2b+1)$, uniquely. If
$b=0$, $C_n$ is $1$ modulo $8$ for $a=0,1$ and $5$ otherwise. If $b=1$ the residue is $2$.
For $b>1$ the residue is $6$ when $b$ has one binary one, $4$ when it has two, and $0$ when
it has more. In particular neither $3$ nor $7$ occurs.

Source: S.-C. Liu and J. C.-C. Yeh, [*Catalan Numbers Modulo Powers of Two*](https://cs.uwaterloo.ca/journals/JIS/VOL13/Liu2/liu6.pdf),
§4, Theorem 4.1, p. 12, restating the classification of Eu, Liu and Yeh. The odd-part
parameterization groups the same cases according to the lowest set bit of $n+1$. -/
public theorem catalan_mod_eight {n a b : ℕ} (h : n + 1 = 2 ^ a * (2 * b + 1)) :
    catalan n % 8 = if b = 0 then (if a ≤ 1 then 1 else 5) else if b = 1 then 2 else
      if (Nat.digits 2 b).sum = 1 then 6 else if (Nat.digits 2 b).sum = 2 then 4 else 0 := by
  by_cases hb : b=0
  · subst b; simp only [mul_zero,zero_add,mul_one] at h
    have hh := mersenne_mod a
    rw [show 2^a-1=n by omega] at hh
    split_ifs at hh ⊢ <;> first | exact (ZMod.natCast_eq_natCast_iff' _ 1 _).mp hh |
      exact (ZMod.natCast_eq_natCast_iff' _ 5 _).mp hh | omega
  · rw [ite_eq_right hb]
    have H := (lift_even_index (even_index_even (Nat.pos_of_ne_zero hb)) a).trans
      (even_index_mod (Nat.pos_of_ne_zero hb))
    rw [show 2^a*(2*b+1)-1=n by omega] at H
    split_ifs at H ⊢ <;> first | exact (ZMod.natCast_eq_natCast_iff' _ 2 _).mp H |
      exact (ZMod.natCast_eq_natCast_iff' _ 4 _).mp H |
      exact (ZMod.natCast_eq_natCast_iff' _ 6 _).mp H |
      exact (ZMod.natCast_eq_natCast_iff' _ 0 _).mp H

/-- **Catalan residues modulo four.** For $n\ge0$, the residue of $C_n$ modulo $4$ is $1$
when $n+1$ has one binary one, $2$ when it has two, and zero otherwise.

Source: S.-C. Liu and J. C.-C. Yeh, [*Catalan Numbers Modulo Powers of Two*](https://cs.uwaterloo.ca/journals/JIS/VOL13/Liu2/liu6.pdf),
§4, Theorems 4.1–4.2, p. 12; these residues are obtained by reduction modulo four. -/
public theorem catalan_mod_four (n : ℕ) : catalan n % 4 =
    if (Nat.digits 2 (n+1)).sum = 1 then 1 else if (Nat.digits 2 (n+1)).sum = 2 then 2 else 0 := by
  obtain ⟨a,u,hu,he⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero n)
  obtain ⟨b,hb⟩ := hu
  rw [hb] at he
  have h₈ := catalan_mod_eight he
  have h₃ : catalan n % 4 ≠ 3 := by split_ifs at h₈ <;> omega
  have hv := catalan_two_valuation n
  have H (k : ℕ) : 2^k ∣ catalan n ↔ k ≤ padicValNat 2 (catalan n) := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (catalan_ne_zero n),
      Nat.factorization_def _ Nat.prime_two, Nat.padicValNat_def]
  have h₂ : 2 ∣ catalan n ↔ 1 ≤ padicValNat 2 (catalan n) := H 1
  have h₄ : 4 ∣ catalan n ↔ 2 ≤ padicValNat 2 (catalan n) := H 2
  split_ifs <;> omega

end

end MetaMathlibExt
