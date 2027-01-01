/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.NumberTheory.Padics.MahlerBasis
public import Mathlib.NumberTheory.Padics.WithVal
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.Binomial
import Mathlib.Tactic

/-!
# Euler exponents of the normalized weight-twelve Eisenstein series through degree 1382
-/
namespace EisensteinEulerDenominators
open Finset
private instance instPrimeEulerDenominator : Fact (Nat.Prime 691) :=
  ⟨by norm_num⟩

private def S (n : ℕ) : ℤ :=
  65520 * ∑ d ∈ n.divisors, (d : ℤ) ^ 11

private noncomputable def pre (c : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n =>
    ∑ i ∈ range (n / (k + 1) + 1),
      pre c k (n - i * (k + 1)) * ((-1 : ℚ) ^ i * Ring.choose (c (k + 1)) i)

private noncomputable def integralAt (p : ℕ) [Fact p.Prime] : Subring ℚ :=
  ((PadicInt.Coe.ringHom (p := p)).range).comap (Rat.castHom ℚ_[p])

private lemma intChoose (p : ℕ) [Fact p.Prime] (x : ℚ) (hx : x ∈ integralAt p) (i : ℕ) :
    Ring.choose x i ∈ integralAt p := by
  obtain ⟨z, hz⟩ := hx
  refine ⟨Ring.choose z i, ?_⟩; rw [Ring.map_choose, hz, Ring.map_choose]

private lemma integralPre (p : ℕ) [Fact p.Prime] (c : ℕ → ℚ) (k n : ℕ)
    (hc : ∀ j, 0 < j → j ≤ k → c j ∈ integralAt p) : pre c k n ∈ integralAt p := by
  induction k generalizing n with
  | zero => simp only [pre]; split <;> simp
  | succ k ih =>
    rw [pre]; apply Subring.sum_mem; intro j hj; apply Subring.mul_mem
    · exact ih _ fun t ht hle => hc t ht (by omega)
    · exact
        (integralAt p).mul_mem
          ((integralAt p).pow_mem ((integralAt p).neg_mem (integralAt p).one_mem) _)
          (intChoose p _ (hc _ (by omega) (by omega)) _)

private lemma away (c : ℕ → ℚ)
    (hp : ∀ n, 0 < n → n ≤ 1382 → c n = pre c (n - 1) n - (S n : ℚ) / 691) (n : ℕ)
    (hn : 0 < n) (hN : n ≤ 1382) (p : ℕ) [Fact p.Prime] (h : p ≠ 691) : ¬p ∣ (c n).den := by
  have integ (m : ℕ) (hm : 0 < m) (hM : m ≤ 1382) : c m ∈ integralAt p := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rw [hp m hm hM]; apply Subring.sub_mem
      · exact integralPre p c _ _ fun j hj le => ih j (by omega) hj (by omega)
      · have nz : ¬p ∣ 691 := by
          intro d
          exact
            h ((Nat.prime_dvd_prime_iff_eq Fact.out instPrimeEulerDenominator.out).mp d)
        have z : ‖((1 / 691 : ℚ) : ℚ_[p])‖ ≤ 1 :=
          Padic.norm_rat_le_one (by simpa using nz)
        rw [div_eq_mul_inv]; apply (integralAt p).mul_mem (intCast_mem (integralAt p) _)
        refine ⟨⟨_, z⟩, ?_⟩; change ((1 / 691 : ℚ) : ℚ_[p]) = ((691 : ℚ)⁻¹ : ℚ)
        rw [one_div]
  obtain ⟨z, eq⟩ := integ n hn hN
  have le : ‖((c n : ℚ) : ℚ_[p])‖ ≤ 1 := by
    change (z : ℚ_[p]) = ↑(c n) at eq; rw [← eq]
    exact z.2
  exact
    (Rat.padicValuation_le_one_iff.mp
      ((Padic.norm_rat_le_one_iff_padicValuation_le_one p).mp le))

private lemma pure (m : ℕ) (hm : m ≠ 0) (h : ∀ q, q.Prime → q ≠ 691 → ¬q ∣ m) :
    m = 691 ^ m.factorization 691 := by
  apply Nat.eq_pow_of_factorization_eq_single hm; ext q; by_cases e : q = 691
  · subst q; simp
  · rw [Finsupp.single_eq_of_ne e]; by_cases hp : q.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (h _ hp e)
    · exact Nat.factorization_eq_zero_of_not_prime _ hp

private lemma den {c : ℚ} {b : ℤ} {n : ℕ} (hn : 0 < n) (eq : (b : ℚ) = n * 691 ^ n * c)
    (unit : ¬(691 : ℤ) ∣ b) (away : ∀ q, q.Prime → q ≠ 691 → ¬q ∣ c.den) :
    c.den = 691 ^ (n + multiplicity 691 n) := by
  have b0 : b ≠ 0 := fun e => unit (e ▸ dvd_zero _)
  have c0 : c ≠ 0 := by intro e; rw [e, mul_zero] at eq; exact b0 (Int.cast_eq_zero.mp eq)
  have v := congrArg (padicValRat 691) eq
  rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd unit,
    padicValRat.mul (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (by positivity)) c0,
    padicValRat.mul (Nat.cast_ne_zero.mpr (by omega)) (by positivity), padicValRat.of_nat,
    padicValRat.pow] at v
  have one : padicValRat 691 (691 : ℚ) = 1 := padicValRat.self (by decide)
  rw [one, mul_one, padicValRat.multiplicity_sub_multiplicity] at v
  have pd : 691 ∣ c.den := by
    by_contra h; rw [multiplicity_eq_zero_of_not_dvd h] at v
    omega
  have nu : ¬(691 : ℤ) ∣ c.num := by
    intro h; have nd : 691 ∣ c.num.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr h
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 691) nd pd) c.reduced
  have val0 : multiplicity (691 : ℤ) c.num = 0 := multiplicity_eq_zero_of_not_dvd nu
  norm_num1 at v; rw [val0] at v
  have deg : multiplicity 691 c.den = n + multiplicity 691 n := by omega
  rw [pure c.den c.den_nz away]; congr 1; rw [← deg]
  exact (Nat.factorization_def c.den instPrimeEulerDenominator.out)

private def ghost (n : ℕ) : ℤ :=
  match n with
  | 0 => -65520
  | k + 1 =>
    -((k + 2 : ℕ) : ℤ) * (S (k + 2)) * 691 ^ (k + 1) - 65520 * ghost k -
      ∑ i : Fin k, S (i.val + 2) * 691 ^ (i.val + 1) * ghost (k - 1 - i.val)
termination_by n
decreasing_by all_goals omega

private def num (n : ℕ) : ℤ :=
  ghost n -
    ∑ i : Fin n, if (i.val + 1) ∣ (n + 1) then 691 ^ (n - i.val) * num i.val else 0
termination_by n
decreasing_by exact i.isLt

private lemma ghostMod (n : ℕ) : (ghost n : ZMod 691) = 125 ^ (n + 1) := by
  induction n with
  | zero => decide +kernel
  | succ k ih =>
    rw [ghost]; push_cast; have z : (691 : ZMod 691) = 0 := by decide +kernel
    rw [z]; simp [ih, pow_succ]; ring_nf; reduce_mod_char!; ring_nf; reduce_mod_char!

private lemma numMod (n : ℕ) : (num n : ZMod 691) = 125 ^ (n + 1) := by
  rw [num, Int.cast_sub, Int.cast_sum, ghostMod]
  have z :
    ∀ i : Fin n,
      ((if (i.val + 1) ∣ (n + 1) then 691 ^ (n - i.val) * num i.val else 0 : ℤ) :
          ZMod 691) =
        0 := by
    intro i; split_ifs <;> push_cast
    · rw [show (691 : ZMod 691) = 0 by decide +kernel, zero_pow (by have := i.isLt; omega),
      zero_mul]
    · rfl
  simp [z]

private lemma normalize (c : ℕ → ℚ)
    (eq :
      ∀ n,
        n < 1382 →
          (n + 1 : ℕ) * c (n + 1) =
            (ghost n : ℚ) / 691 ^ (n + 1) -
              ∑ i : Fin n,
                if (i.val + 1) ∣ (n + 1) then (i.val + 1 : ℕ) * c (i.val + 1) else 0)
    (n : ℕ) (hn : n < 1382) : (num n : ℚ) = (n + 1 : ℕ) * 691 ^ (n + 1) * c (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [num, Int.cast_sub, Int.cast_sum]
    have e := congrArg (fun x : ℚ => 691 ^ (n + 1) * x) (eq n hn)
    have scaled :
      ∀ i : Fin n,
        ((if (i.val + 1) ∣ (n + 1) then 691 ^ (n - i.val) * num i.val else 0 : ℤ) : ℚ) =
          691 ^ (n + 1) *
            (if (i.val + 1) ∣ (n + 1) then (i.val + 1 : ℕ) * c (i.val + 1) else 0) := by
      intro i; split_ifs <;> push_cast
      · rw [ih _ i.isLt (by have := i.isLt; omega)]
        have pw : (691 : ℚ) ^ (n - i.val) * 691 ^ (i.val + 1) = 691 ^ (n + 1) := by
          rw [← pow_add]; congr 1; omega
        push_cast; linear_combination ((i.val : ℚ) + 1) * c (i.val + 1) * pw
      · ring
    simp only [scaled, ← Finset.mul_sum]
    rw [mul_sub, mul_div_cancel₀ _ (by positivity : (691 : ℚ) ^ (n + 1) ≠ 0)] at e
    linear_combination -e

private lemma data (i : Fin 4) :
    let n := (![690, 691, 692, 1382] i : ℕ)
    n + multiplicity 691 n = (![690, 692, 692, 1383] i : ℕ) ∧
      (125 : ZMod 691) ^ n = ![1, 125, 423, 423] i := by
  intro n; rw [← Nat.factorization_def n instPrimeEulerDenominator.out]
  fin_cases i <;> decide +kernel

/-- **Denominators of the Euler exponents of the weight-twelve Eisenstein series.**
Truncate at degree $1382$: write $E(q)=1+(65520/691)\sum_{n=1}^{1382}\sigma_{11}(n)q^n$ and define
$c_n$ by $E(q)=\prod_{n=1}^{1382}(1-q^n)^{c_n}\pmod{q^{1383}}$. Assume both the
product-coefficient and the logarithmic-derivative identities below for $c$. Then for
$1\le n\le1382$ the positive denominator of $c_n$ in lowest terms is exactly $691^{n+v_{691}(n)}$,
and the rational number $n\,691^n c_n$ is an integer congruent to $125^n$ modulo $691$. At degrees
$690,691,692,1382$, the exponents of $691$ in these denominators are $690,692,692,1383$ and the
normalized residues are $1,125,423,423$. The first two Euler exponents are $-65520/691$ and
$-90598009320/477481$.

Two finite coefficient identities are used: comparison of the binomial product
through each degree, and logarithmic differentiation. Put $S_n=65520\sigma_{11}(n)$
and $G_n=-691^n[q^n](qE'/E)$. Multiplying by $E$ gives $G_1=-65520$ and, for
$n\ge2$, $G_n=-nS_n691^{n-1}-\sum_{i=1}^{n-1} S_i691^{i-1}G_{n-i}$.
Only $-S_1G_{n-1}$ survives modulo $691$. The product identity gives
$n c_n=G_n/691^n-\sum_{d\mid n,\ d<n}d c_d$. Every proper divisor contributes a
multiple of $691$ after normalization. At any other prime the Fourier coefficients
are integral. Induction in the finite binomial product then gives local integrality
of every $c_n$ in the stated range. No infinite-product convergence is required.

Source: posed as exercises in A. Folsom, [Exercises: Weak Maass forms, mock modular forms, and q-hypergeometric series](https://swc-math.github.io/aws/2013/2013FolsomProblems.pdf#page=4),
Problems 12–13, p. 4. The exercises give the coefficient identities and ask for the
weight-twelve case. The finite denominator and residue formulas are derived here. -/
public theorem
  exact_denominators_of_the_euler_exponents_of_weight_twelve_eisenstein_series :
    ∃ G : ℕ → ℤ,
      ∃ P : (ℕ → ℚ) → ℕ → ℕ → ℚ,
        G 0 = -65520 ∧
          (∀ n < 1381,
              let S (t : ℕ) : ℤ := 65520 * ∑ d ∈ t.divisors, (d : ℤ) ^ 11
              G (n + 1) =
                -((n + 2 : ℕ) : ℤ) * S (n + 2) * 691 ^ (n + 1) - 65520 * G n -
                  ∑ i : Fin n, S (i.val + 2) * 691 ^ (i.val + 1) * G (n - 1 - i.val)) ∧
            (∀ c n, P c 0 n = if n = 0 then 1 else 0) ∧
              (∀ c k n,
                  P c (k + 1) n =
                    ∑ i ∈ range (n / (k + 1) + 1),
                      P c k (n - i * (k + 1)) *
                        ((-1 : ℚ) ^ i * Ring.choose (c (k + 1)) i)) ∧
                ∀ c : ℕ → ℚ,
                  (∀ n,
                      0 < n →
                        n ≤ 1382 →
                          c n =
                            P c (n - 1) n -
                              ((65520 * ∑ d ∈ n.divisors, (d : ℤ) ^ 11 : ℤ) : ℚ) / 691) →
                    (∀ n,
                        n < 1382 →
                          (n + 1 : ℕ) * c (n + 1) =
                            (G n : ℚ) / 691 ^ (n + 1) -
                              ∑ i : Fin n,
                                if (i.val + 1) ∣ (n + 1) then
                                  (i.val + 1 : ℕ) * c (i.val + 1)
                                else 0) →
                      (∀ n,
                          0 < n →
                            n ≤ 1382 →
                              (c n).den = 691 ^ (n + multiplicity 691 n) ∧
                                ∃ b : ℤ,
                                  (b : ℚ) = n * 691 ^ n * c n ∧
                                    (b : ZMod 691) = 125 ^ n) ∧
                        c 1 = -65520 / 691 ∧
                          c 2 = -90598009320 / 477481 ∧
                            ∀ i : Fin 4,
                              let n := (![690, 691, 692, 1382] i : ℕ)
                              (c n).den = 691 ^ (![690, 692, 692, 1383] i : ℕ) ∧
                                ∃ b : ℤ,
                                  (b : ℚ) = n * 691 ^ n * c n ∧
                                    (b : ZMod 691) = ![1, 125, 423, 423] i := by
  refine
    ⟨ghost, pre, by rw [ghost], fun n _ => by rw [ghost]; rfl, fun _ _ => rfl,
      fun _ _ _ => rfl, ?_⟩
  intro c hp hg
  have all (n : ℕ) (hn : 0 < n) (hN : n ≤ 1382) :
    (c n).den = 691 ^ (n + multiplicity 691 n) ∧
      ∃ b : ℤ, (b : ℚ) = n * 691 ^ n * c n ∧ (b : ZMod 691) = 125 ^ n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have eq := normalize c hg k (by omega)
    refine
      ⟨den hn eq ?_ (fun q qpr h => @away c hp _ hn hN q ⟨qpr⟩ h), num k, eq, numMod k⟩
    intro dvd
    have z : ((num k : ℤ) : ZMod 691) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr dvd
    rw [numMod] at z; exact (pow_ne_zero _ (by decide +kernel : (125 : ZMod 691) ≠ 0)) z
  have g1 := normalize c hg 0 (by decide); have g2 := normalize c hg 1 (by decide)
  rw [show num 0 = -65520 by
  decide +kernel] at g1
  rw [show num 1 = -181196018640 by decide +kernel] at g2
  refine ⟨all, by norm_num at g1 ⊢; linarith, by norm_num at g2 ⊢; linarith, ?_⟩
  intro i n
  obtain ⟨hd, b, e, hb⟩ := all n (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  rw [(data i).1] at hd; exact ⟨hd, b, e, hb.trans (data i).2⟩


end EisensteinEulerDenominators
