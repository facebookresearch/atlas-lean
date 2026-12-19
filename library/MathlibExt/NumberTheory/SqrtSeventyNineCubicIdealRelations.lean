/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

import Mathlib.Tactic.NormNum.IsSquare

/-!
# Principal products and an order-three class in the field of square root of 79

## References

* F. Lemmermeyer, [*Algebraic Number Theory*, Homework 4 solutions](http://www.fen.bilkent.edu.tr/~franz/ant/hw04a.pdf),
  Fall 2005, problem 2, p. 1.
-/

namespace MetaMathlibExt
open Ideal NumberField Matrix
open scoped NumberField nonZeroDivisors Matrix

private lemma coord_norm {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (m : ℤ) (hm : ¬IsSquare m) (θ : K) (hθ : θ ^ 2 = m) (a b : ℚ) :
    Algebra.norm ℚ ((a:K)+b*θ) = a^2-m*b^2 := by
  classical
  have ind : LinearIndependent ℚ ![(1:K),θ] := by
    apply LinearIndependent.pair_iff.mpr; intro r s h
    simp only [Algebra.smul_def,mul_one,eq_ratCast] at h
    by_cases hs : s=0
    · subst s; simpa using h
    · exfalso; have hs' : (s:K)≠0 := by exact_mod_cast hs
      have he : θ=(((-r/s:ℚ):K)) := by
        push_cast; apply (eq_div_iff hs').mpr; linear_combination h
      have hh : (-r/s)^2=(m:ℚ) := by
        apply Rat.cast_injective (α := K); push_cast at he ⊢; rw [← he]; exact hθ
      exact hm (Rat.isSquare_intCast_iff.mp ⟨_,by simpa [sq] using hh.symm⟩)
  let e := basisOfLinearIndependentOfCardEqFinrank ind (by simp [hK])
  have he : ⇑e = ![(1:K),θ] := coe_basisOfLinearIndependentOfCardEqFinrank ..
  let M : Matrix (Fin 2) (Fin 2) ℚ := !![a,m*b;b,a]
  let z := (a:K)+b*θ
  have H (j : Fin 2) : z*e j=(M 0 j) • e 0 + (M 1 j) • e 1 := by
    simp only [he,Algebra.smul_def]; fin_cases j <;> dsimp [M,z] <;> push_cast
    · change ((a:K)+b*θ)*1=(a:K)*1+(b:K)*θ; ring
    · norm_num [eq_ratCast]; linear_combination (b:K)*hθ
  have hM : Algebra.leftMulMatrix e z=M := by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,H]; fin_cases i <;> simp [Module.Basis.repr_self]
  change Algebra.norm ℚ z=_; rw [Algebra.norm_eq_matrix_det e,hM,det_fin_two]; dsimp [M]; ring

open scoped Pointwise in
private lemma cub {R : Type*} [CommRing R] (t : R) (ht : t ^ 2 = 79) :
    span ({3,1+t} : Set R)^3=span {(17+2*t)} := by
  let P : Ideal R := span ({3,1+t} : Set R)
  have p₀ : (3:R) ∈ P := subset_span (by simp)
  have p₁ : 1+t ∈ P := subset_span (by simp)
  apply le_antisymm
  · rw [pow_succ,sq]; simp only [span_mul_span]; apply span_le.mpr; intro w hw
    obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_mul.mp hw
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp hu
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy hv
    apply mem_span_singleton.mpr
    rcases hx with h|h <;> subst x <;> rcases hy with h|h <;> subst y <;>
      rcases hv with h|h <;> subst v
    · exact ⟨(-17+2*t),by linear_combination (-4)*ht⟩
    · exact ⟨(47-5*t),by linear_combination (10)*ht⟩
    · exact ⟨(47-5*t),by linear_combination (10)*ht⟩
    · exact ⟨(-116+14*t),by linear_combination (-25)*ht⟩
    · exact ⟨(47-5*t),by linear_combination (10)*ht⟩
    · exact ⟨(-116+14*t),by linear_combination (-25)*ht⟩
    · exact ⟨(-116+14*t),by linear_combination (-25)*ht⟩
    · exact ⟨(330-34*t),by linear_combination (71+t)*ht⟩
  · apply (span_singleton_le_iff_mem _).mpr
    change (17+2*t) ∈ P^3
    have h0 := Ideal.pow_mem_pow p₀ 3
    have h1 : (3:R)^2*(1+t) ∈ P^3 := mul_mem_mul (Ideal.pow_mem_pow p₀ 2) p₁
    have h2 : (1+t)^2*3 ∈ P^3 := mul_mem_mul (Ideal.pow_mem_pow p₁ 2) p₀
    have h3 := Ideal.pow_mem_pow p₁ 3
    have A := (P^3).add_mem ((P^3).mul_mem_left (-11) h0) ((P^3).mul_mem_left 8 h1)
    have H := (P^3).sub_mem ((P^3).add_mem A ((P^3).mul_mem_left 2 h2)) h3
    convert H using 1; linear_combination (-3+t)*ht

open scoped Pointwise in
private lemma five {R : Type*} [CommRing R] (t : R) (ht : t ^ 2 = 79) :
    span ({3,1+t} : Set R)*span ({5,(2+t)} : Set R)=span {(8-t)} := by
  let P : Ideal R := span ({3,1+t} : Set R)
  have p₀ : (3:R) ∈ P := subset_span (by simp)
  have p₁ : 1+t ∈ P := subset_span (by simp)
  let Q : Ideal R := span ({5,(2+t)} : Set R)
  have q₀ : (5:R) ∈ Q := subset_span (by simp)
  have q₁ : (2+t) ∈ Q := subset_span (by simp)
  apply le_antisymm
  · rw [span_pair_mul_span_pair,span_le]
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe,mem_span_singleton]
    refine ⟨?_,?_,?_,?_⟩
    · exact ⟨(-8-t),by linear_combination (-1)*ht⟩
    · exact ⟨(-19-2*t),by linear_combination (-2)*ht⟩
    · exact ⟨(-29-3*t),by linear_combination (-3)*ht⟩
    · exact ⟨(-59-7*t),by linear_combination (-6)*ht⟩
  · apply (span_singleton_le_iff_mem _).mpr
    change (8-t) ∈ P*Q
    have h0 := mul_mem_mul p₀ q₀
    have h1 := mul_mem_mul p₀ q₁
    have h2 := mul_mem_mul p₁ q₀
    have H := (P*Q).add_mem ((P*Q).add_mem h0 ((P*Q).mul_mem_left (-2) h1)) h2
    convert H using 1; ring

open scoped Pointwise in
private lemma seven {R : Type*} [CommRing R] (t : R) (ht : t ^ 2 = 79) :
    span ({3,1+t} : Set R)*span ({7,(3+t)} : Set R)=span {(10+t)} := by
  let P : Ideal R := span ({3,1+t} : Set R)
  have p₀ : (3:R) ∈ P := subset_span (by simp)
  have p₁ : 1+t ∈ P := subset_span (by simp)
  let Q : Ideal R := span ({7,(3+t)} : Set R)
  have q₀ : (7:R) ∈ Q := subset_span (by simp)
  have q₁ : (3+t) ∈ Q := subset_span (by simp)
  apply le_antisymm
  · rw [span_pair_mul_span_pair,span_le]
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe,mem_span_singleton]
    refine ⟨?_,?_,?_,?_⟩
    · exact ⟨(10-t),by linear_combination (1)*ht⟩
    · exact ⟨(-7+t),by linear_combination (-1)*ht⟩
    · exact ⟨(-23+3*t),by linear_combination (-3)*ht⟩
    · exact ⟨(24-2*t),by linear_combination (3)*ht⟩
  · apply (span_singleton_le_iff_mem _).mpr
    change (10+t) ∈ P*Q
    have h0 := mul_mem_mul p₀ q₀
    have h1 := mul_mem_mul p₀ q₁
    have h2 := mul_mem_mul p₁ q₀
    have H := (P*Q).add_mem ((P*Q).add_mem h0 ((P*Q).mul_mem_left (-2) h1)) h2
    convert H using 1; ring

private lemma nonnorm (a b : ℤ) : a^2-79*b^2 ≠ 3 ∧ a^2-79*b^2 ≠ -3 := by
  suffices H : ∀ k : ℕ, ∀ x y : ℤ, y.natAbs=k → (x^2-79*y^2=3 ∨ x^2-79*y^2= -3) → False by
    exact ⟨fun h ↦ H _ a b rfl (Or.inl h),fun h ↦ H _ a b rfl (Or.inr h)⟩
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x y hk hx; by_cases h : |y|≤1
    · have hh : y=0 ∨ y=1 ∨ y= -1 := by have := abs_le.mp h; omega
      rcases hh with rfl|rfl|rfl <;> rcases hx with hx|hx <;>
        have H := congrArg (fun z : ℤ ↦ (z:ZMod 16)) hx <;> push_cast at H
      all_goals first
        | exact (show ∀ t : ZMod 16, t^2-79*0^2≠3 by decide) x H
        | exact (show ∀ t : ZMod 16, t^2-79*0^2≠ -3 by decide) x H
        | exact (show ∀ t : ZMod 16, t^2-79*1^2≠3 by decide) x H
        | exact (show ∀ t : ZMod 16, t^2-79*1^2≠ -3 by decide) x H
    let A := |x|; let B := |y|
    have hB : 4≤B^2 := by have := abs_nonneg y; dsimp [B]; nlinarith [sq_nonneg (|y|-2)]
    have hA := sq_abs x; have hb := sq_abs y
    have lo : (79*B)^2<(9*A)^2 := by dsimp [B,A] at *; rcases hx with hx|hx <;> nlinarith
    have hi : (9*A)^2<(81*B)^2 := by dsimp [B,A] at *; rcases hx with hx|hx <;> nlinarith
    have lo' := (sq_lt_sq₀ (by dsimp [B]; positivity) (by dsimp [A]; positivity)).mp lo
    have hi' := (sq_lt_sq₀ (by dsimp [A]; positivity) (by dsimp [B]; positivity)).mp hi
    have hlt : |80*B-9*A|<B := abs_lt.mpr ⟨by omega,by omega⟩
    have H : (80*B-9*A).natAbs<k := by
      rw [← hk]; exact_mod_cast (show ((80*B-9*A).natAbs:ℤ)<(y.natAbs:ℤ) by
        simpa only [Int.natCast_natAbs] using hlt)
    apply ih _ H (80*A-711*B) _ rfl
    have E : (80*A-711*B)^2-79*(80*B-9*A)^2=x^2-79*y^2 := by
      dsimp [A,B]; linear_combination hA-79*hb
    rwa [E]

/-- **Three principal products and an order-three ideal class in the field of square root of 79.**
Write $t=\sqrt{79}$ in the ring of integers of $\mathbb Q(\sqrt{79})$. The ideals
$P=(3,1+t)$, $Q=(5,2+t)$ and $R=(7,3+t)$ are prime. Their products satisfy
$P^3=(17+2t)$, $PQ=(8-t)$ and $PR=(10+t)$, and the ideal class of $P$ has order three.

Source: F. Lemmermeyer, [*Algebraic Number Theory*, Homework 4 solutions](http://www.fen.bilkent.edu.tr/~franz/ant/hw04a.pdf),
problem 2, p. 1, identifies these primes, their principal products and the order of the class. -/
public theorem sqrt_seventy_nine_cubic_ideal_relations {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (θ : K) (hθ : θ ^ 2 = 79) :
    ∃ t : 𝓞 K, (t:K)=θ ∧ let P := span ({3,1+t} : Set (𝓞 K))
      let Q := span ({5,2+t} : Set (𝓞 K)); let R := span ({7,3+t} : Set (𝓞 K))
      P.IsPrime ∧ Q.IsPrime ∧ R.IsPrime ∧ P^3=span {17+2*t} ∧ P*Q=span {8-t} ∧ P*R=span {10+t} ∧
        ∃ hP : P ∈ (Ideal (𝓞 K))⁰, orderOf (ClassGroup.mk0 ⟨P,hP⟩)=3 := by
  have sf : Squarefree (79:ℤ) := Int.squarefree_natAbs.mp (by decide +kernel)
  have coord (x : K) : x ∈ integralClosure ℤ K ↔ ∃ a b : ℤ, x=a+b*θ := by
    simpa using mem_integralClosure_iff_of_sq_eq hK (m:=79) (by simpa using hθ) sf (by decide) x
  let t : 𝓞 K := ⟨θ,(coord θ).mpr ⟨0,1,by simp⟩⟩
  have ht : t^2=79 := by apply RingOfIntegers.ext; exact hθ
  let P : Ideal (𝓞 K) := span {3,1+t}
  let Q : Ideal (𝓞 K) := span {5,2+t}
  let R : Ideal (𝓞 K) := span {7,3+t}
  have Pc : P^3=span {17+2*t} := cub t ht
  have PQ : P*Q=span {8-t} := five t ht
  have PR : P*R=span {10+t} := seven t ht
  have N (u : 𝓞 K) (a b : ℤ) (hu : (u:K)=a+b*θ) : Algebra.norm ℤ u=a^2-79*b^2 := by
    apply Int.cast_injective (α:=ℚ); rw [Algebra.coe_norm_int,hu]; push_cast
    simpa only [Rat.cast_intCast,Int.cast_ofNat] using
      coord_norm hK 79 (by norm_num) θ (by simpa using hθ) a b
  have n3 : Algebra.norm ℤ (17+2*t)= -27 := by
    convert N (17+2*t) 17 2 (by change (17:K)+2*θ=(_ : K)+_*θ; norm_num) using 1; norm_num
  have n5 : Algebra.norm ℤ (8-t)= -15 := by
    convert N (8-t) 8 (-1) (by change (8:K)-θ=(_ : K)+_*θ; norm_num; ring) using 1; norm_num
  have n7 : Algebra.norm ℤ (10+t)=21 := by
    convert N (10+t) 10 1 (by change (10:K)+θ=(_ : K)+_*θ; norm_num) using 1; norm_num
  have hn : absNorm P=3 := by
    apply Nat.pow_left_injective (by decide : 3≠0); change absNorm P^3=27
    rw [← map_pow,Pc,absNorm_span_singleton,n3]; decide
  have hn5 := congrArg absNorm PQ; rw [map_mul,hn,absNorm_span_singleton,n5] at hn5
  have hn7 := congrArg absNorm PR; rw [map_mul,hn,absNorm_span_singleton,n7] at hn7
  have np : ¬ P.IsPrincipal := by
    rintro ⟨u,hu⟩; change P=span {u} at hu; obtain ⟨a,b,h⟩ := (coord _).mp u.property
    rw [hu,absNorm_span_singleton,N u a b h,Int.natAbs_eq_iff] at hn
    have := nonnorm a b; norm_num at hn; tauto
  have hnon : P ∈ (Ideal (𝓞 K))⁰ :=
    mem_nonZeroDivisors_of_ne_zero (fun h ↦ np (h ▸ bot_isPrincipal))
  refine ⟨t,rfl,isPrime_of_irreducible_absNorm ?_,isPrime_of_irreducible_absNorm ?_,
    isPrime_of_irreducible_absNorm ?_,Pc,PQ,PR,hnon,?_⟩
  · change Irreducible (absNorm P); rw [hn]; exact Nat.prime_three.prime.irreducible
  · change Irreducible (absNorm Q); rw [show absNorm Q=5 by omega]
    exact Nat.prime_five.prime.irreducible
  · change Irreducible (absNorm R); rw [show absNorm R=7 by omega]
    exact (by decide : Nat.Prime 7).prime.irreducible
  · apply orderOf_eq_prime _ (fun h ↦ np ((ClassGroup.mk0_eq_one_iff hnon).mp h))
    rw [← map_pow,SubmonoidClass.mk_pow,ClassGroup.mk0_eq_one_iff]; exact ⟨_,Pc⟩

end MetaMathlibExt
