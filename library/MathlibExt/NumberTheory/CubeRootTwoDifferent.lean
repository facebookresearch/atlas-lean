/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# The trace dual and different of the cube-root-of-two field

The integral power basis is the one in the stated presentation. The two cubes below give
the prime generators, and the derivative gives the different. Inverting its generator in
the integral power basis gives the denominators of the trace-dual lattice.
-/

namespace MetaMathlibExt
open Polynomial NumberField Ideal Module
open scoped nonZeroDivisors
noncomputable section

private instance steinSevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩

private lemma cubeIrr : Irreducible (X^3 - C 2 : ℤ[X]) := by
  have H : Irreducible (X^3-C 2 : (ZMod 7)[X]) :=
    irreducible_of_degree_le_three_of_not_isRoot (by
      have d : (X^3-C 2 : (ZMod 7)[X]).natDegree=3 := by compute_degree!
      simp [d]) (by
      intro z; simpa only [IsRoot,eval_sub,eval_pow,eval_X,eval_C] using
        (by decide : ∀ x : ZMod 7, x^3-2 ≠ 0) z)
  apply Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 7)) _ (by monicity!)
  rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]; exact H

set_option maxHeartbeats 1200000 in
-- Elaborating both power-basis presentations in the different formula requires more reductions.
/-- **The cube-root-of-two different has exponents two and three at the primes over two and three.**
Let $a^3=2$, so that $\mathbb Z[a]$ is the ring of integers of $\mathbb Q(a)$. The different is
$(a)^2(1+a)^3$, the primes above $2$ and $3$ being $(a)$ and $(1+a)$. The dual of the unit ideal for
the field trace has coordinates in the basis $1/3,a^2/6,a/6$. The different has positive norm $108$.

Source: William Stein, *Algebraic Number Theory, a Computational Approach* (November 14, 2012),
Example 6.2.9, p. 74, <https://wstein.org/books/ant/ant.pdf#page=74>. The factorization task is
posed as an exercise in Exercise 22, p. 204; §9.2.2 gives the integer ring. The trace-dual
basis and the factorization of the different are derived here from this trace pairing. -/
public theorem cube_root_two_trace_dual_and_different {K : Type*} [Field K] [NumberField K]
    (a : 𝓞 K) (h : a ^ 3 = 2) (gen : Algebra.adjoin ℤ {a} = ⊤)
    (fieldGen : Algebra.adjoin ℚ {(a:K)} = ⊤) :
    let P := span {a}; let Q := span {1+a}
    P.IsPrime ∧ Q.IsPrime ∧ P.absNorm = 2 ∧ Q.absNorm = 3 ∧
    span {(2:𝓞 K)} = P^3 ∧ span {(3:𝓞 K)} = Q^3 ∧
    differentIdeal ℤ (𝓞 K) = P^2*Q^3 ∧ (differentIdeal ℤ (𝓞 K)).absNorm = 108 ∧
    ∀ x : K, x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) ↔
      ∃ i j k : ℤ, x = i/3 + j*(a:K)^2/6 + k*(a:K)/6 := by
  classical
  intro P Q
  have mmon : (X^3-C 2 : ℤ[X]).Monic := by monicity!
  have van : aeval a (X^3-C 2 : ℤ[X])=0 := by rw [map_sub,map_pow,aeval_X,aeval_C,h]; norm_num
  have hm : minpoly ℤ a = X^3-C 2 := by
    have irr := minpoly.irreducible a.isIntegral
    apply eq_of_monic_of_associated (minpoly.monic a.isIntegral) mmon
    exact associated_of_dvd_dvd
      (minpoly.isIntegrallyClosed_dvd a.isIntegral van)
      (irr.dvd_symm cubeIrr (minpoly.isIntegrallyClosed_dvd a.isIntegral van))
  let B := PowerBasis.ofAdjoinEqTop' a.isIntegral gen
  have bg : B.gen=a := PowerBasis.ofAdjoinEqTop'_gen ..
  have dim : B.dim=3 := by rw [←B.natDegree_minpoly,bg,hm]; compute_degree!
  have fr : finrank ℤ (𝓞 K)=3 := by rw [finrank_eq_card_basis B.basis,Fintype.card_fin,dim]
  have pcu : P^3 = span {(2:𝓞 K)} := by rw [span_singleton_pow,h]
  have unit : IsUnit (1+a+a^2) := isUnit_iff_exists_inv.mpr
    ⟨a-1,by linear_combination h⟩
  have qcu : Q^3=span {(3:𝓞 K)} := by
    rw [span_singleton_pow,show (1+a)^3=3*(1+a+a^2) by linear_combination h,
      Ideal.span_singleton_mul_right_unit unit]
  have pn : P.absNorm=2 := by
    have E := congrArg Ideal.absNorm pcu
    rw [map_pow,show (2:𝓞 K)=((2:ℕ):𝓞 K) by rfl,absNorm_span_natCast,fr] at E
    exact (Nat.pow_left_injective (by decide : 3≠0)) E
  have qn : Q.absNorm=3 := by
    have E := congrArg Ideal.absNorm qcu
    rw [map_pow,show (3:𝓞 K)=((3:ℕ):𝓞 K) by rfl,absNorm_span_natCast,fr] at E
    exact (Nat.pow_left_injective (by decide : 3≠0)) E
  have df := conductor_mul_differentIdeal ℤ ℚ K a fieldGen
  rw [conductor_eq_top_of_adjoin_eq_top gen,Ideal.top_mul,hm] at df
  have dgen : differentIdeal ℤ (𝓞 K)=span {3*a^2} := by
    rw [derivative_sub,derivative_X_pow,derivative_C,sub_zero,map_mul,map_natCast,
      map_pow,aeval_X] at df
    change differentIdeal ℤ (𝓞 K) = span {((3:ℕ):𝓞 K) * a^2}
    convert df using 1; congr 2; norm_num; rw [show (3:ℤ[X])=C (3:ℤ) by norm_num,aeval_C]; norm_num
  have fac : differentIdeal ℤ (𝓞 K)=P^2*Q^3 := by
    rw [qcu,Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton, mul_comm,dgen]
  refine ⟨isPrime_of_irreducible_absNorm (by rw [pn]; exact Nat.prime_two),
    isPrime_of_irreducible_absNorm (by rw [qn]; exact Nat.prime_three),pn,qn,pcu.symm,qcu.symm,fac,
    by rw [fac,map_mul,map_pow,map_pow,pn,qn]; decide,?_⟩
  let b := B.basis.reindex (finCongr dim)
  have bp (i : Fin 3) : b i=a^i.val := by simp [b,bg]
  have coord (y : 𝓞 K) : ∃ i j k : ℤ, y=i+j*a+k*a^2 := by
    refine ⟨b.repr y 0,b.repr y 1,b.repr y 2,?_⟩
    simpa only [Fin.sum_univ_three,bp,Fin.val_zero,Fin.val_one,Fin.val_two,pow_zero,pow_one,
      zsmul_eq_mul,mul_one] using (b.sum_repr y).symm
  have ha : (a:K)^3=2 := by exact_mod_cast congrArg Subtype.val h
  have an : (a:K) ≠ 0 := by rintro e; rw [e] at ha; norm_num at ha
  have dual := congrArg Inv.inv (coeIdeal_differentIdeal ℤ ℚ K (𝓞 K))
  rw [inv_inv,dgen,FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.spanSingleton_inv] at dual
  have divEq (i j k : ℤ) :
      ((k:K)+j*(a:K)+i*(a:K)^2) * (3*(a:K)^2)⁻¹ =
        i/3+j*(a:K)^2/6+k*(a:K)/6 := by
    field_simp
    linear_combination (-3*(j:K)*(a:K)-3*(k:K))*ha
  intro x; rw [←dual,FractionalIdeal.mem_spanSingleton]; constructor
  · rintro ⟨y,rfl⟩; obtain ⟨k,j,i,eq⟩ := coord y; refine ⟨i,j,k,?_⟩
    rw [eq,Algebra.smul_def]
    simpa only [map_add,map_mul,map_pow,map_intCast,map_ofNat] using divEq i j k
  · rintro ⟨i,j,k,rfl⟩; refine ⟨(k:𝓞 K)+j*a+i*a^2,?_⟩
    rw [Algebra.smul_def]
    simpa only [map_add,map_mul,map_pow,map_intCast,map_ofNat] using divEq i j k

end
end MetaMathlibExt
