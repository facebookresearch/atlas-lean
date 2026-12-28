/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
# Nonnegative Euler coefficients of L(s,χ)L(s,χ₀)/L(2s,χ₀) for a real character

On multiplying by the series supported on squares coprime to the modulus, the coefficient
identity becomes an equality of Dirichlet convolutions. At a prime with χ(p) = 1 each strictly
positive exponent contributes exactly two; at every other prime it contributes zero.

## References

* K. S. Kedlaya, *Dirichlet characters and Dirichlet L-series*, proof of Theorem 7, p. 4,
  <https://kskedlaya.org/18.785/lfunc.pdf>.
-/

namespace MathlibExt.NumberTheory

open Finset ArithmeticFunction DirichletCharacter

private noncomputable def sqF (c : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ if IsSquare n then c n else 0,by simp⟩
private lemma sqMult {c : ArithmeticFunction ℂ} (hc : c.IsMultiplicative) :
    (sqF c).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]; refine ⟨by simp [sqF,hc.map_one],?_⟩
  intro a b _ _ hab
  have h : IsSquare (a*b) ↔ IsSquare a ∧ IsSquare b := by
    refine ⟨fun h ↦ ?_,fun ⟨u,v⟩ ↦ u.mul v⟩
    have hh (p : ℕ) (hp : p.Prime) := Nat.isSquare_iff_even_factorization.mp h p hp
    simp only [Nat.factorization_mul_apply_of_coprime hab] at hh
    constructor <;> apply Nat.isSquare_iff_even_factorization.mpr <;> intro p hp
    · by_cases hd : p ∣ a
      · simpa [Nat.factorization_eq_zero_of_not_dvd
          (fun h ↦ hp.not_dvd_one (hab ▸ Nat.dvd_gcd hd h))] using hh p hp
      · simp [Nat.factorization_eq_zero_of_not_dvd hd]
    · by_cases hd : p ∣ b
      · simpa [Nat.factorization_eq_zero_of_not_dvd
          (fun h ↦ hp.not_dvd_one (hab ▸ Nat.dvd_gcd h hd))] using hh p hp
      · simp [Nat.factorization_eq_zero_of_not_dvd hd]
  simp only [sqF,coe_mk,h,hc.map_mul_of_coprime hab]; split_ifs <;> simp_all
private lemma sqpow {p : ℕ} (hp : p.Prime) (n : ℕ) : IsSquare (p^n) ↔ Even n := by
  constructor
  · intro h; simpa [Nat.factorization_pow,hp.factorization_self] using
      Nat.isSquare_iff_even_factorization.mp h p hp
  · rintro ⟨j,rfl⟩; exact ⟨p^j,pow_add ..⟩
private lemma conv (f g : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (f*g) (p^e) = ∑ j ∈ range (e+1), f (p^j)*g (p^(e-j)) := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun x y ↦ f x*g y),
    Nat.sum_divisors_prime_pow hp]; apply sum_congr rfl; intro j hj
  rw [← Nat.pow_sub_mul_pow p (show j≤e by simpa using hj),Nat.mul_div_cancel _ (pow_pos hp.pos _)]
private noncomputable def profile (u : ℂ) (e : ℕ) : ℂ := if e=0 then 1 else if u=1 then 2 else 0
private lemma localId (u c : ℂ)
    (hc : (u = 0 ∧ c = 0) ∨ (u = 1 ∧ c = 1) ∨ (u = -1 ∧ c = 1)) (e : ℕ) :
    (∑ j ∈ range (e+1), (if Even j then c^j else 0)*profile u (e-j)) =
      ∑ j ∈ range (e+1), c^j*u^(e-j) := by
  have recB (n : ℕ) : profile u (n+1) = u^(n+1)+c*u^n := by
    rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [profile,pow_succ]
  induction e using Nat.twoStepInduction with
  | zero => simp [profile]
  | one => simpa [sum_range_succ,profile] using recB 0
  | more n ih _ =>
    have row (v : ℕ → ℂ) (w : ℕ → ℂ) (hv : ∀ j, v (j+2)=c^2*v j) :
        (∑ j ∈ range (n+2+1), v j*w (n+2-j)) =
          v 0*w (n+2)+v 1*w (n+1)+c^2*(∑ j ∈ range (n+1), v j*w (n-j)) := by
      rw [sum_range_succ', sum_range_succ']; simp only [Nat.add_sub_add_right,Nat.sub_zero]
      simp_rw [hv]; rw [mul_sum]; simp only [show n+2-1=n+1 by omega]; ring_nf
    rw [row (fun j ↦ if Even j then c^j else 0) _ (by
      intro j; simp [Nat.even_add,pow_add,mul_comm]),
      row (fun j ↦ c^j) _ (by intro j; rw [pow_add,mul_comm]),ih]
    simp [recB]

open scoped Classical in
/-- **The Euler coefficients of $L(s,\chi)L(s,\chi_0)/L(2s,\chi_0)$ for a real character.**
Let $\chi$ be a Dirichlet character modulo $q$ with $\chi^2=1$ (a real character, possibly
principal), and $c=\chi_0$ the principal character modulo $q$. There is an arithmetic function $b$
such that, for every $n>0$, $b(n)=2^{\omega(n)}$ if every prime divisor $p$ of $n$ has
$\chi(p)=1$, and $b(n)=0$ otherwise, where $\omega(n)$ counts distinct prime divisors; and
the Dirichlet convolution of $b$ with the indicator of squares coprime to $q$ (the function
equal to $c(n)$ at squares $n$ and to zero elsewhere) equals the Dirichlet convolution of
$c$ and $\chi$.

Source: K. S. Kedlaya, *Dirichlet characters and Dirichlet L-series*, proof of Theorem 7,
p. 4, MIT 18.785, Spring 2007, <https://kskedlaya.org/18.785/lfunc.pdf>. The notes define
$\psi(s)=L(s,\chi)L(s,\chi_0)/L(2s,\chi_0)$, where $\chi_0$ is the principal character,
state its formal Euler product over the primes with $\chi(p)=1$, and state that its
coefficients are nonnegative; the closed form of the coefficients is derived here. -/
public theorem real_character_euler_coefficients {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) :
    let c := (1 : DirichletCharacter ℂ q)
    ∃ b : ArithmeticFunction ℂ,
      (∀ n ≠ 0, b n = if ∀ p ∈ n.primeFactors, χ p = 1 then 2 ^ n.primeFactors.card else 0) ∧
      (let a : ArithmeticFunction ℂ :=
         ⟨fun n ↦ if IsSquare n then toArithmeticFunction (c ·) n else 0,by simp⟩
       a * b) = toArithmeticFunction (c ·) *
          toArithmeticFunction (χ ·) := by
  classical intro c
  let b := prodPrimeFactors (fun p : ℕ ↦ if χ p=1 then (2:ℂ) else 0)
  have hb := IsMultiplicative.prodPrimeFactors (fun p : ℕ ↦ if χ p=1 then (2:ℂ) else 0)
  refine ⟨b,?_,?_⟩
  · intro n hn; rw [show b n = _ from prodPrimeFactors_apply hn]
    by_cases h : ∀ p ∈ n.primeFactors, χ p=1
    · rw [ite_eq_left h]
      calc _ = ∏ _p ∈ n.primeFactors, (2:ℂ) :=
             prod_congr rfl (fun p hp ↦ ite_eq_left (h p hp))
           _ = _ := by simp
    · rw [ite_eq_right h]; push Not at h; obtain ⟨p,hp,h⟩ := h; exact prod_eq_zero hp (by simp [h])
  · let C := toArithmeticFunction (c ·); let U := toArithmeticFunction (χ ·)
    change sqF C * b = C*U
    have hC := isMultiplicative_toArithmeticFunction c
    apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ ((sqMult hC).mul hb) _
      (hC.mul (isMultiplicative_toArithmeticFunction χ))).mpr
    intro p e hp
    have pp (n : ℕ) : b (p^n) = profile (χ p) n := by
      cases n with
      | zero => simp [b,profile]
      | succ j =>
        unfold b; rw [prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero)]
        rw [Nat.primeFactors_pow _ (by omega : j+1 ≠ 0),hp.primeFactors]
        simp [profile]
    have char (ψ : DirichletCharacter ℂ q) (n : ℕ) :
        toArithmeticFunction (ψ ·) (p^n) = ψ p ^ n := by
      rw [← apply_eq_toArithmeticFunction_apply ψ (pow_ne_zero _ hp.ne_zero),Nat.cast_pow,map_pow]
    have hc : (χ p=0 ∧ c p=0) ∨ (χ p=1 ∧ c p=1) ∨ (χ p= -1 ∧ c p=1) := by
      by_cases H : IsUnit (p : ZMod q)
      · have H1 : c p=1 := by simp [c,MulChar.one_apply,H]
        rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h|h|h
        · exact False.elim ((MulChar.apply_ne_zero_iff.mpr H : χ (p:ZMod q) ≠ 0) h)
        · exact Or.inr (Or.inl ⟨h,H1⟩)
        · exact Or.inr (Or.inr ⟨h,H1⟩)
      · exact Or.inl ⟨χ.map_nonunit H,c.map_nonunit H⟩
    change (sqF C * b) (p^e) = (C * U) (p^e)
    rw [conv (sqF C) b hp,conv C U hp]; simp only [sqF,coe_mk,sqpow hp,pp,C,U,char]
    exact localId _ _ hc _

end MathlibExt.NumberTheory
