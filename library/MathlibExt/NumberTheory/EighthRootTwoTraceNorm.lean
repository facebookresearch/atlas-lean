/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# The eighth root of two in its simple field and its splitting field

## References

* J. S. Milne, *Fields and Galois Theory*, v5.10, Example 5.46(b) and the solution of Exercise 4-3.
-/

namespace IntermediateField
open Polynomial Module
open scoped IntermediateField

private lemma oct_irr : Irreducible (X^8-2 : ℚ[X]) := by
  let f : ℤ[X] := X^8-2
  let I : Ideal ℤ := Ideal.span {2}
  have mon : f.Monic := by dsimp [f]; monicity!
  have degree : f.natDegree=8 := by dsimp [f]; compute_degree!
  have he : f.IsEisensteinAt I := by
    refine ⟨?_,?_,?_⟩
    · rw [mon.leadingCoeff,Ideal.mem_span_singleton]; decide
    · intro i hi; rw [degree] at hi; rw [Ideal.mem_span_singleton]; interval_cases i <;>
        norm_num [f,coeff_X_pow]
    · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]; norm_num [f]
  have H := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).mp
    (he.irreducible ((Ideal.span_singleton_prime (by decide : (2:ℤ)≠0)).mpr
      (Nat.prime_iff_prime_int.mp Nat.prime_two)) mon.isPrimitive (by omega))
  simpa [f] using H

private lemma quadratic_char {F L : Type*} [Field F] [Field L] [Algebra ℚ F] [Algebra F L]
    [Algebra ℚ L] [IsScalarTower ℚ F L] [FiniteDimensional ℚ F] [FiniteDimensional F L]
    [FiniteDimensional ℚ L] (d : finrank F L = 2) (x : F) :
    (Algebra.lmul ℚ L (algebraMap F L x)).charpoly = (Algebra.lmul ℚ F x).charpoly ^ 2 := by
  let e := (finBasisOfFinrankEq F L d).equivFun.trans (LinearEquiv.finTwoArrow F F)
  let e' := e.restrictScalars ℚ
  let f := Algebra.lmul ℚ F x
  have eqn : e'.conj (Algebra.lmul ℚ L (algebraMap F L x)) = f.prodMap f := by
    apply LinearMap.ext; intro y
    change e (algebraMap F L x * e.symm y) = (x*y.1,x*y.2)
    rw [←Algebra.smul_def,map_smul,e.apply_symm_apply]; rfl
  rw [← e'.charpoly_conj,eqn,LinearMap.charpoly_prodMap,pow_two]

/-- **Characteristic polynomial, trace and norm of a real eighth root of two.**
For any real eighth root $r$ of $2$ (Milne states this for the positive eighth root; both real
roots are covered here), let $K=\mathbb Q(r)$ and $L=K(i)$ inside
$\mathbb C$. Their rational degrees are $8$ and $16$, and $L$ splits $X^8-2$ as its
splitting field. Multiplication by $r$ has characteristic polynomial $X^8-2$ on $K$ and
$(X^8-2)^2$ on $L$. Both traces vanish; the respective field norms are $-2$ and $4$.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10 (2022), Example 5.46(b), p. 83, computes the characteristic polynomials, traces and norms. The splitting field and its degree are posed as Exercise 4-3 and proved in the solution on p. 134. -/
public theorem eighth_root_two_trace_norm_comparison {r : ℝ} (hr : r ^ 8 = 2) :
    let K := ℚ⟮(r : ℂ)⟯
    let L := K⟮Complex.I⟯
    let x : K := AdjoinSimple.gen ℚ (r : ℂ)
    let y : L := algebraMap K L x
    let f : ℚ[X] := X ^ 8 - 2
    f.IsSplittingField ℚ L ∧
      (∃ (bk : Basis (Fin 8) ℚ K) (bl : Basis (Fin 16) ℚ L),
        (Algebra.leftMulMatrix bk x).charpoly = f ∧ (Algebra.leftMulMatrix bl y).charpoly = f^2) ∧
      Algebra.trace ℚ K x = 0 ∧ Algebra.trace ℚ L y = 0 ∧
      Algebra.norm ℚ x = -2 ∧ Algebra.norm ℚ y = 4 := by
  intro K L x y f
  have hpow : (r:ℂ)^8=2 := by exact_mod_cast hr
  have hm : f.Monic := by dsimp [f]; monicity!
  have hroot : aeval (r:ℂ) f=0 := by simp [f,map_ofNat,hpow]
  have hi : IsIntegral ℚ (r:ℂ) := ⟨f,hm,hroot⟩
  let pb : PowerBasis ℚ K := adjoin.powerBasis hi
  let := pb.finite
  have mp := minpoly.eq_of_irreducible_of_monic oct_irr hroot hm
  have mpg : minpoly ℚ pb.gen=f := (minpoly_gen ℚ (r:ℂ)).trans mp.symm
  have dk : finrank ℚ K=8 := by rw [adjoin.finrank hi,←mp]; compute_degree!
  have hk : K ≤ Complex.ofRealHom.toRatAlgHom.fieldRange := adjoin_simple_le_iff.mpr ⟨r,rfl⟩
  have nr : Complex.I ∉ K := by
    intro h; obtain ⟨v,hv⟩ := hk h; have H := congrArg Complex.im hv
    change (0:ℝ)=1 at H; norm_num at H
  let q : K[X] := X^2+1
  have qi : IsIntegral K Complex.I := ⟨q,by dsimp [q]; monicity!,by simp [q,Complex.I_sq]⟩
  let := adjoin.finiteDimensional qi
  have dl : finrank K L=2 := by
    have hn : finrank K L ≠ 1 := by
      intro h; obtain ⟨v,hv⟩ := finrank_adjoin_simple_eq_one_iff.mp h; exact nr (hv ▸ v.2)
    have hpos := Module.finrank_pos (R := K) (M := L)
    have le := natDegree_le_of_dvd (minpoly.dvd K Complex.I
      (show aeval Complex.I q=0 by simp [q,Complex.I_sq]))
      (show q ≠ 0 from (show q.Monic by dsimp [q]; monicity!).ne_zero)
    have deg : q.natDegree=2 := by dsimp [q]; compute_degree!
    rw [deg] at le; change finrank K K⟮Complex.I⟯ ≠ 1 at hn
    rw [adjoin.finrank qi] at hn ⊢; change 0 < finrank K K⟮Complex.I⟯ at hpos
    rw [adjoin.finrank qi] at hpos; omega
  let _ : FiniteDimensional ℚ L := Module.Finite.trans K L
  have dt : finrank ℚ L=16 := by rw [← Module.finrank_mul_finrank ℚ K L,dk,dl]
  let j : L := AdjoinSimple.gen K Complex.I
  have hj : j^2= -1 := Subtype.ext Complex.I_sq
  have hy : y^8=2 := Subtype.ext hpow
  have hy0 : y≠0 := by rintro e; rw [e] at hy; norm_num at hy
  let ζ : L := (1+j)/y^4
  have ζ₄ : ζ^4= -1 := by
    dsimp [ζ]; field_simp; linear_combination (norm := ring1)
      (j^2+4*j+5)*hj + (y^8+2)*hy
  have prim : IsPrimitiveRoot ζ 8 := by
    refine ⟨?_,?_⟩
    · rw [show (8:ℕ)=4*2 by decide,pow_mul,ζ₄]; norm_num
    · intro m hm; have dvd : orderOf ζ ∣ 8 := orderOf_dvd_of_pow_eq_one (by
        rw [show (8:ℕ)=4*2 by decide,pow_mul,ζ₄]; norm_num)
      have dn : ¬orderOf ζ ∣ 4 := by
        intro h; have H := orderOf_dvd_iff_pow_eq_one.mp h; rw [ζ₄] at H; norm_num at H
      have d8 : orderOf ζ=8 := by
        obtain ⟨i,hi,eqn⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 3)).mp dvd
        interval_cases i <;> simp_all
      have dvdm := orderOf_dvd_of_pow_eq_one hm; rwa [d8] at dvdm
  have sp : (f.map (algebraMap ℚ L)).Splits := by
    simpa [f, map_ofNat] using X_pow_sub_C_splits_of_isPrimitiveRoot prim hy
  have sf : f.IsSplittingField ℚ L := by
    change f.IsSplittingField ℚ (L.restrictScalars ℚ)
    refine IntermediateField.isSplittingField_iff.mpr ⟨sp,?_⟩
    change L.restrictScalars ℚ = adjoin ℚ (f.rootSet ℂ)
    apply le_antisymm
    · rw [adjoin_simple_adjoin_simple]; apply adjoin_le_iff.mpr; intro t ht
      have mem (u : ℂ) (hu : u^8=2) : u ∈ adjoin ℚ (f.rootSet ℂ) :=
        subset_adjoin ℚ _ ((hm.mem_rootSet).mpr (by simpa [f,map_ofNat] using sub_eq_zero.mpr hu))
      rcases ht with rfl|ht
      · exact mem _ hpow
      · obtain rfl := Set.mem_singleton_iff.mp ht
        have r0 : (r:ℂ)≠0 := by exact_mod_cast (show r ≠ 0 from fun h0 => by norm_num [h0] at hr)
        have hI : Complex.I = (Complex.I*r)/(r:ℂ) := (mul_div_cancel_right₀ _ r0).symm
        rw [hI]; apply (adjoin ℚ (f.rootSet ℂ)).div_mem _ (mem _ hpow)
        apply mem; rw [mul_pow,hpow,show (8:ℕ)=2*4 by decide,pow_mul,Complex.I_sq]; norm_num
    · apply adjoin_le_iff.mpr
      exact (IntermediateField.splits_iff_mem (F := L.restrictScalars ℚ)
        (IsAlgClosed.splits (f.map (algebraMap ℚ ℂ)))).mp sp
  have cf : (Algebra.lmul ℚ K x).charpoly=f := by
    rw [← LinearMap.charpoly_toMatrix _ pb.basis]; exact (charpoly_leftMulMatrix pb).trans mpg
  have cl : (Algebra.lmul ℚ L y).charpoly=f^2 := (quadratic_char dl x).trans (by rw [cf])
  have tr : Algebra.trace ℚ K x=0 := by
    have H := pb.trace_gen_eq_nextCoeff_minpoly
    have nd : f.natDegree = 8 := by dsimp [f]; compute_degree!
    rw [mpg,nextCoeff_of_natDegree_pos (by omega),nd] at H
    change Algebra.trace ℚ K pb.gen=0
    simpa [f,coeff_X_pow,show (2 : ℚ[X]) = C (2:ℚ) by simp only [map_ofNat]] using H
  have nm : Algebra.norm ℚ x= -2 := by
    have H := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
    change Algebra.norm ℚ pb.gen = -2
    rw [mpg,←pb.finrank,dk] at H; norm_num [f] at H; exact H
  refine ⟨sf,⟨finBasisOfFinrankEq ℚ K dk,finBasisOfFinrankEq ℚ L dt,?_,?_⟩,tr,?_,nm,?_⟩
  · rw [Algebra.leftMulMatrix_apply,LinearMap.charpoly_toMatrix,cf]
  · rw [Algebra.leftMulMatrix_apply,LinearMap.charpoly_toMatrix,cl]
  · change Algebra.trace ℚ L (algebraMap K L x)=0
    rw [← Algebra.trace_trace (R := ℚ) (S := K) (T := L),Algebra.trace_algebraMap,dl,
      map_nsmul,tr,nsmul_zero]
  · change Algebra.norm ℚ (algebraMap K L x)=4
    rw [←Algebra.norm_norm (S := K),Algebra.norm_algebraMap,dl,map_pow,nm]; norm_num

end IntermediateField
