/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletCharacter.PrimitiveEquiv
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Ring

/-! # Positive levels admitting a primitive character -/

namespace MetaMathlibExt
open DirichletCharacter ArithmeticFunction Finset
private abbrev P (n : ℕ) := {χ : DirichletCharacter ℂ n // χ.IsPrimitive}
private noncomputable abbrev N (n : ℕ) := Nat.card (P n)
private lemma total (n : ℕ) (hn : 0 < n) : ∑ d ∈ n.divisors, N d = n.totient := by
  classical
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ (d : ↥n.divisors) : NeZero d.val := ⟨(Nat.pos_of_mem_divisors d.property).ne'⟩
  let e : PrimitiveInducer ℂ n ≃ Σ d : ↥n.divisors, P d.val :=
    { toFun := fun z ↦ ⟨⟨z.level,Nat.mem_divisors.mpr ⟨z.level_dvd,hn.ne'⟩⟩,
        ⟨z.char,z.isPrimitive⟩⟩
      invFun := fun ⟨d,z⟩ ↦ ⟨d.val,(Nat.mem_divisors.mp d.property).1,z.val,z.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _ : NeZero (Monoid.exponent (ZMod n)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have h := Nat.card_congr ((equivPrimitiveInducer (R:=ℂ) n hn.ne').trans e)
  rw [card_eq_totient_of_hasEnoughRootsOfUnity,Nat.card_sigma] at h
  exact (Finset.sum_attach _ N).symm.trans h.symm
private def phi : ArithmeticFunction ℤ := ⟨fun n ↦ n.totient, by simp⟩
private def A := moebius * phi
private lemma mult : A.IsMultiplicative := by
  apply isMultiplicative_moebius.mul
  exact ⟨by simp [phi],fun h ↦ by simp [phi,Nat.totient_mul h]⟩
private lemma number (n : ℕ) (hn : 0 < n) : A n=N n := by
  apply (sum_eq_iff_sum_mul_moebius_eq (f:=fun k ↦ (N k:ℤ)) (g:=fun k ↦ (k.totient:ℤ))).mp _ n hn
  intro k hk; exact_mod_cast total k hk
private lemma successive (p : ℕ) (hp : p.Prime) (j : ℕ) :
    N (p^(j+1))+(p^j).totient=(p^(j+1)).totient := by
  have B (k : ℕ) := total (p^k) (pow_pos hp.pos k)
  simp_rw [Nat.sum_divisors_prime_pow hp] at B
  have h := B (j+1); rw [sum_range_succ,B j,add_comm] at h; exact h
private lemma localCount (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    N (p^e)=(if e=1 then p-2 else p^(e-2)*(p-1)^2) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'; cases j with
  | zero => have h := successive p hp 0; simp [Nat.totient_prime hp] at h; simp; omega
  | succ k =>
    have h := successive p hp (k+1); rw [Nat.totient_prime_pow_succ hp,
      Nat.totient_prime_pow_succ hp] at h
    have hp1 := hp.one_lt
    change N (p^(k+1+1))=(if k+1+1=1 then _ else _)
    rw [ite_eq_right (by omega)]
    change N (p^(k+1+1))=p^k*(p-1)^2
    have t : p^(k+1)*(p-1)=p^k*(p-1)^2+p^k*(p-1) := by
      rw [pow_succ]; have t1 : p= (p-1)+1 := by omega
      nth_rw 2 [t1]; ring
    omega

/-- **A positive modulus admits a primitive complex character unless it is twice an odd number.**
The count is the Möbius convolution with Euler's totient. Its factors at primes and at higher
prime powers are respectively $p-2$ and $p^{e-2}(p-1)^2$; the empty product at one is one.

Source: K. Conrad, [*Gauss and Jacobi sums*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf),
Examples 3.5–3.7, pp. 5–6. The divisor sum and local counts are derived here. -/
public theorem primitive_dirichlet_characters_exist_except_at_twice_odd_level (m : ℕ) (hm : 0 < m) :
    let n := Nat.card {χ : DirichletCharacter ℂ m // χ.IsPrimitive}
    (n : ℤ) = ∑ x ∈ m.divisorsAntidiagonal, moebius x.1 * (x.2.totient : ℤ) ∧
    n = (∏ p ∈ m.primeFactors, if m.factorization p = 1 then p-2
      else p^(m.factorization p-2)*(p-1)^2) ∧
    ((∃ χ : DirichletCharacter ℂ m, χ.IsPrimitive) ↔ m%4≠2) := by
  classical
  let f (p e : ℕ) := if e=1 then p-2 else p^(e-2)*(p-1)^2
  have prodEq : N m=∏ p ∈ m.primeFactors, f p (m.factorization p) := by
    have h := mult.multiplicative_factorization A hm.ne'
    rw [number m hm] at h; unfold Finsupp.prod at h; rw [Nat.support_factorization] at h
    apply Nat.cast_injective (R:=ℤ); push_cast; rw [h]; apply Finset.prod_congr rfl; intro p hp
    have z := Nat.prime_of_mem_primeFactors hp; have e := z.factorization_pos_of_dvd hm.ne'
      (Nat.dvd_of_mem_primeFactors hp)
    change A (p^(m.factorization p)) = _
    rw [number _ (pow_pos z.pos _),localCount _ _ z e]
  have ne : (∃ χ : DirichletCharacter ℂ m, χ.IsPrimitive) ↔ N m ≠ 0 := by
    let _ : NeZero m := ⟨hm.ne'⟩; rw [← Nat.pos_iff_ne_zero,Nat.card_pos_iff]
    constructor
    · rintro ⟨χ,h⟩; exact ⟨⟨⟨χ,h⟩⟩,inferInstance⟩
    · rintro ⟨⟨⟨χ,h⟩⟩,_⟩; exact ⟨χ,h⟩
  refine ⟨(number m hm).symm,prodEq,?_⟩
  rw [ne,prodEq,Finset.prod_ne_zero_iff]
  have t := Nat.Prime.pow_dvd_iff_le_factorization (k:=2) Nat.prime_two hm.ne'
  norm_num at t
  constructor
  · intro h bad; have d : 2∣m := by omega
    have e := Nat.prime_two.factorization_pos_of_dvd hm.ne' d
    have one : m.factorization 2=1 := by omega
    exact h 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d,hm.ne'⟩) (by simp [f,one])
  · intro h p hp; have prime := Nat.prime_of_mem_primeFactors hp
    have pos := prime.factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors hp)
    have p2 := prime.two_le; by_cases E : m.factorization p=1
    · simp only [f,E,ite_true]; intro z; have : p=2 := by omega
      subst p; have D := Nat.dvd_of_mem_primeFactors hp; omega
    · simp [f,E,prime.ne_zero,show p-1≠0 by omega]

end MetaMathlibExt
