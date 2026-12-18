/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two lifts of one pair of residues in the pure cubic field of two -/

namespace MetaMathlibExt
open NumberField Ideal Polynomial Matrix
open scoped NumberField Matrix

private lemma cubicNorm {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 3)
    (t : K) (ht : t ^ 3 = 2) (b c : ℚ) :
    Algebra.norm ℚ (1 + b * t + c * t ^ 2) = 1 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * b * c := by
  classical
  have ir : Irreducible ((X:ℚ[X])^3-C 2) := by
    apply irreducible_X_pow_sub_C_of_prime Nat.prime_three; intro q H
    have h : IsIntegral ℤ q := IsIntegral.of_pow (n:=3) (by decide) (H ▸ isIntegral_natCast 2)
    obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
    rw [eq_intCast] at ha; rw [←ha] at H; have A : a^3=2 := by exact_mod_cast H
    have N := congrArg (fun z : ℤ ↦ (z:ZMod 7)) A; push_cast at N
    exact (show ∀ z : ZMod 7, z^3≠2 by decide +kernel) a N
  have pol := minpoly.eq_of_irreducible_of_monic ir (x:=t) (by simp [ht])
    (monic_X_pow_sub_C _ (by decide))
  have deg : (minpoly ℚ t).natDegree=3 := by rw [← pol,natDegree_X_pow_sub_C]
  have ind := linearIndependent_pow (K:=ℚ) t; rw [deg] at ind
  let e := basisOfLinearIndependentOfCardEqFinrank ind (by simp [hK])
  have be : ⇑e=(fun i : Fin 3 ↦ t^i.val) := coe_basisOfLinearIndependentOfCardEqFinrank ..
  let D : Matrix (Fin 3) (Fin 3) ℚ := !![1,2*c,2*b; b,1,2*c; c,b,1]
  let z : K := 1+b*t+c*t^2
  have H (j : Fin 3) : z*e j=D 0 j • e 0 + D 1 j • e 1 + D 2 j • e 2 := by
    simp only [be,Algebra.smul_def]; fin_cases j <;> dsimp [D,z] <;> push_cast
    all_goals norm_num only [eq_ratCast,Rat.cast_ofNat,Rat.cast_one] at *
    · ring
    · linear_combination (c:K)*ht
    · linear_combination ((b:K)+c*t)*ht
  have mat : Algebra.leftMulMatrix e z=D := by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,H]; fin_cases i <;>
      simp [Module.Basis.repr_self]
  change Algebra.norm ℚ z=_; rw [Algebra.norm_eq_matrix_det e,mat,det_fin_three]
  change 1*1*1-1*(2*c)*b-(2*c)*b*1+(2*c)*(2*c)*c+(2*b)*b*b-(2*b)*1*c=_; ring

/-- **Two CRT lifts at the primes over three and five in the cube-root-of-two field.**
Let $t^3=2$, $I=(3,t+4)$ and $J=(5,t+7)$ in the ring of integers of $\mathbb Q(t)$.
The residue fields are $\mathbb F_3$ and $\mathbb F_5$ with $t$ mapping to 2 and 3,
respectively. Both $-4$ and $-t^2$ lift the pair consisting of $t$ modulo $I$ and one
modulo $J$.

Source: W. Stein, [*Algebraic Number Theory, a Computational Approach*](https://wstein.org/books/ant/ant.pdf),
§§5.3.2–5.3.3, pp. 66–67, give the two computed lifts. Their comparison and the explicit
evaluation maps are derived here. -/
public theorem pure_cubic_crt_minus_four_and_negative_square {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 3) (θ : K) (hθ : θ ^ 3 = 2) :
    ∃ t : 𝓞 K, (t : K) = θ ∧ let I := span ({3, t + 4} : Set (𝓞 K))
      let J := span ({5, t + 7} : Set (𝓞 K))
      I.IsPrime ∧ J.IsPrime ∧ ∃ (f : (𝓞 K ⧸ I) ≃+* ZMod 3) (g : (𝓞 K ⧸ J) ≃+* ZMod 5),
        f (Ideal.Quotient.mk I t) = 2 ∧ g (Ideal.Quotient.mk J t) = 3 ∧
        ∀ z ∈ ({-4, -t ^ 2} : Set (𝓞 K)), Ideal.Quotient.mk I z = Ideal.Quotient.mk I t ∧
          Ideal.Quotient.mk J z = 1 := by
  classical
  let t : 𝓞 K := ⟨θ,IsIntegral.of_pow (n:=3) (by decide) (hθ ▸ isIntegral_natCast 2)⟩
  have ht : t^3=2 := by apply RingOfIntegers.ext; exact hθ
  let I : Ideal (𝓞 K) := span {3,t+4}; let J : Ideal (𝓞 K) := span {5,t+7}
  have A : (3:𝓞 K)∈I := subset_span (by simp)
  have B : t+4∈I := subset_span (by simp)
  have C : (5:𝓞 K)∈J := subset_span (by simp)
  have D : t+7∈J := subset_span (by simp)
  have E : I=span {1+t} := by
    apply le_antisymm
    · apply span_le.mpr; rintro a (rfl|ha)
      · exact mem_span_singleton.mpr ⟨1-t+t^2,by linear_combination -ht⟩
      · obtain rfl := Set.mem_singleton_iff.mp ha
        exact mem_span_singleton.mpr ⟨2-t+t^2,by linear_combination -ht⟩
    · apply (span_singleton_le_iff_mem _).mpr; convert I.sub_mem B A using 1; ring
  have F : J=span {1+t^2} := by
    apply le_antisymm
    · apply span_le.mpr; rintro a (rfl|ha)
      · exact mem_span_singleton.mpr ⟨1-t^2+2*t,by linear_combination (t-2)*ht⟩
      · obtain rfl := Set.mem_singleton_iff.mp ha
        exact mem_span_singleton.mpr ⟨1+3*t-t^2,by linear_combination (t-3)*ht⟩
    · apply (span_singleton_le_iff_mem _).mpr
      convert J.add_mem (J.mul_mem_left (t-7) D) (J.mul_mem_left 10 C) using 1; ring
  have n1 : Algebra.norm ℤ (1+t)=3 := by
    apply Int.cast_injective (α:=ℚ); rw [Algebra.coe_norm_int]; change Algebra.norm ℚ (1+θ)=3
    have H := cubicNorm hK θ hθ 1 0; norm_num at H; exact H
  have n2 : Algebra.norm ℤ (1+t^2)=5 := by
    apply Int.cast_injective (α:=ℚ); rw [Algebra.coe_norm_int]; change Algebra.norm ℚ (1+θ^2)=5
    have H := cubicNorm hK θ hθ 0 1; norm_num at H; exact H
  have ni : absNorm I=3 := by rw [E,absNorm_span_singleton,n1]; rfl
  have nj : absNorm J=5 := by rw [F,absNorm_span_singleton,n2]; rfl
  have equiv (L : Ideal (𝓞 K)) (p : ℕ) (hp : Nat.Prime p) (n : absNorm L=p) :
      Nonempty ((𝓞 K ⧸ L) ≃+* ZMod p) := by
    have card : Nat.card (𝓞 K ⧸ L)=p := by
      rw [absNorm_apply] at n; exact n
    let := Nat.finite_of_card_ne_zero (card.trans_ne hp.ne_zero)
    let := Fintype.ofFinite (𝓞 K ⧸ L)
    exact ⟨(ZMod.ringEquivOfPrime _ hp (by rwa [← Nat.card_eq_fintype_card])).symm⟩
  obtain ⟨f⟩ := equiv I 3 Nat.prime_three ni; obtain ⟨g⟩ := equiv J 5 Nat.prime_five nj
  have x := congrArg f (Ideal.Quotient.eq_zero_iff_mem.mpr B)
  have y := congrArg g (Ideal.Quotient.eq_zero_iff_mem.mpr D)
  simp only [map_add,map_zero,map_ofNat] at x y
  have U : f (Ideal.Quotient.mk I t)=2 := (show ∀ a : ZMod 3, a+4=0 → a=2 by decide) _ x
  have V : g (Ideal.Quotient.mk J t)=3 := (show ∀ a : ZMod 5, a+7=0 → a=3 by decide) _ y
  have pi : I.IsPrime := isPrime_of_irreducible_absNorm (by
    rw [ni]; exact Nat.prime_three.prime.irreducible)
  have pj : J.IsPrime := isPrime_of_irreducible_absNorm (by
    rw [nj]; exact Nat.prime_five.prime.irreducible)
  refine ⟨t,rfl,pi,pj,f,g,U,V,?_⟩
  intro z hz; change Ideal.Quotient.mk I z = Ideal.Quotient.mk I t ∧ Ideal.Quotient.mk J z=1
  rcases hz with H|hz
  · rw [H]; constructor <;> first | apply f.injective | apply g.injective
    all_goals simp only [map_neg,map_ofNat,map_one,U]; decide +kernel
  · rw [Set.mem_singleton_iff.mp hz]; constructor <;> first | apply f.injective | apply g.injective
    · simp only [map_neg,map_pow,U]; exact (by decide : -(2:ZMod 3)^2=2)
    · simp only [map_neg,map_pow,map_one,V]; exact (by decide : -(3:ZMod 5)^2=1)

end MetaMathlibExt
