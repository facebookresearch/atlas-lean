/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.PowerBasis
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Discriminant
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

/-!
# Class number one for the cubic defined by X³ − 9X − 6

The power-basis discriminant bounds the field discriminant without assuming the power
order is maximal. Norms of explicit algebraic integers account for every prime ideal
allowed by the Minkowski bound.

## References

* Brian Conrad, Math 154, *Norm method to get class group relations*, §2, pp. 1–2,
  <https://math.stanford.edu/~conrad/154Page/handouts/normcalc.pdf>.
-/

namespace MathlibExt.NumberTheory

open Polynomial Module Matrix NumberField NumberField.InfinitePlace Ideal
open scoped nonZeroDivisors Real

private lemma small {K : Type*} [Field K] [NumberField K] (b : Basis (Fin 3) ℚ K)
    (t : 𝓞 K) (bt : ∀ i : Fin 3, b i = (t:K)^(i:ℕ)) (rel : t^3=9*t+6) : classNumber K=1 := by
  classical
  let T : K := t
  have H : T^3=9*T+6 := congrArg Subtype.val rel
  let v (a c d : ℚ) : K := (a:K)+(c:K)*T+(d:K)*T^2
  have coords (a c d : ℚ) (i : Fin 3) : b.repr (v a c d) i = ![a,c,d] i := by
    have E : v a c d = ∑ j : Fin 3, ![a,c,d] j • b j := by
      simp [Fin.sum_univ_three,bt,Algebra.smul_def,v,T]
    rw [E]; fin_cases i <;> simp [Fin.sum_univ_three]
  have m1 (a c d : ℚ) : v a c d*T=v (6*d) (a+9*d) c := by
    dsimp [v]; push_cast; linear_combination (d:K)*H
  have m2 (a c d : ℚ) : v a c d*T^2=v (6*c) (9*c+6*d) (a+9*d) := by
    rw [sq,← mul_assoc,m1,m1]; congr 1; ring
  let D (a c d : ℚ) := !![a,6*d,6*c; c,a+9*d,9*c+6*d; d,c,a+9*d]
  have mat (a c d : ℚ) : Algebra.leftMulMatrix b (v a c d)=D a c d := by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,bt]; fin_cases j
    · simp only [pow_zero,mul_one,coords]; fin_cases i <;> rfl
    · change b.repr (v a c d*T^1) i = _; rw [pow_one,m1,coords]; fin_cases i <;> rfl
    · change b.repr (v a c d*T^2) i = _; rw [m2,coords]; fin_cases i <;> rfl
  let w (a c d : ℤ) : 𝓞 K := a+c*t+d*t^2
  have norm (a c d : ℤ) : ((Algebra.norm ℤ (w a c d) : ℤ):ℚ)=(D a c d).det := by
    rw [Algebra.coe_norm_int,Algebra.norm_eq_matrix_det b]; change (Algebra.leftMulMatrix b _).det=_
    convert congrArg Matrix.det (mat a c d) using 3; dsimp [w,v,T]; push_cast; rfl
  have trace (a c d : ℚ) : Algebra.trace ℚ K (v a c d) = 3*a+18*d := by
    rw [Algebra.trace_eq_matrix_trace b,mat,Matrix.trace,Fin.sum_univ_three]; simp [D]; ring
  let z : Fin 3 → 𝓞 K := fun i ↦ t^(i:ℕ)
  have tracePow (n : ℕ) (hn : n ≤ 4) : Algebra.trace ℤ (𝓞 K) (t^n) =
      ![3,0,18,18,162] ⟨n,by omega⟩ := by
    apply Rat.intCast_injective; rw [Algebra.coe_trace_int]; change Algebra.trace ℚ K (T^n)=_
    have t0 : T^0 = v 1 0 0 := by simp [v]
    have t1 : T^1 = v 0 1 0 := by simp [v]
    have t2 : T^2 = v 0 0 1 := by simp [v]
    have t3 : T^3 = v 6 9 0 := by dsimp [v]; push_cast; linear_combination H
    have t4 : T^4 = v 0 6 9 := by dsimp [v]; push_cast; linear_combination T*H
    interval_cases n <;> simp only [t0,t1,t2,t3,t4,trace] <;> norm_num
  have gram : Algebra.traceMatrix ℤ z = !![3,0,18;0,18,18;18,18,162] := by
    ext i j; rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply]; dsimp [z]; rw [← pow_add]
    rw [tracePow _ (by omega)]; fin_cases i <;> fin_cases j <;> decide
  have fieldRank : finrank ℚ K=3 := by rw [finrank_eq_card_basis b]; rfl
  let c := (RingOfIntegers.basis K).reindex (Fintype.equivFinOfCardEq (by
    rw [← finrank_eq_card_basis (RingOfIntegers.basis K),RingOfIntegers.rank,fieldRank]))
  have dd : (c.toMatrix z).det^2 * NumberField.discr K = 1944 := by
    rw [← NumberField.discr_eq_discr K c,← Algebra.discr_of_matrix_vecMul,c.toMatrix_map_vecMul,
      Algebra.discr_def,gram,det_fin_three]; decide
  have pos : 0 < NumberField.discr K := by
    by_contra! e; nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (c.toMatrix z).det) e]
  have bd : NumberField.discr K ≤ 1944 := Int.le_of_dvd (by decide) ⟨_,dd.symm.trans (mul_comm ..)⟩
  have places := card_add_two_mul_card_eq_rank K; rw [fieldRank] at places
  have zeroC : nrComplexPlaces K=0 := by
    have sign := NumberField.sign_discr K; rw [Int.sign_eq_one_of_pos pos] at sign
    rcases (show nrComplexPlaces K=0 ∨ nrComplexPlaces K=1 by omega) with h|h
    · exact h
    · rw [h] at sign; norm_num at sign
  have mk : (4 / Real.pi) ^ nrComplexPlaces K *
      ((finrank ℚ K).factorial / (finrank ℚ K : ℝ) ^ finrank ℚ K *
        Real.sqrt |(NumberField.discr K : ℝ)|) < 10 := by
    rw [zeroC,fieldRank,abs_of_pos (Int.cast_pos.mpr pos)]; norm_num
    have e : (NumberField.discr K:ℝ) ≤ 1944 := by exact_mod_cast bd
    nlinarith [Real.sq_sqrt ((by exact_mod_cast pos.le : (0:ℝ) ≤ NumberField.discr K)),
      Real.sqrt_nonneg (NumberField.discr K:ℝ)]
  apply classNumber_eq_one_iff.mpr
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hP hn
  let P := I.val; have hp : P.IsPrime := hP
  let : P.IsMaximal := hP.isMaximal (nonZeroDivisors.coe_ne_zero I)
  have bound : P.absNorm < 10 := by exact_mod_cast (lt_of_le_of_lt hn mk)
  have principal (a c d : ℤ) (m : ℕ) (h : (D a c d).det=(m:ℚ) ∨ (D a c d).det= -(m:ℚ))
      (hm : m.Prime) (mem : w a c d ∈ P) : P.IsPrincipal := by
    have H' := norm a c d
    have eq : (Ideal.span {w a c d}).absNorm=m := by
      rw [absNorm_span_singleton]; rcases h with e|e <;> rw [e] at H'
      · exact (show Algebra.norm ℤ (w a c d)=(m:ℤ) by exact_mod_cast H') ▸ Int.natAbs_natCast m
      · rw [show Algebra.norm ℤ (w a c d)= -(m:ℤ) by exact_mod_cast H',Int.natAbs_neg]; rfl
    have prim := isPrime_of_irreducible_absNorm (I := Ideal.span {w a c d}) (eq.symm ▸ hm)
    have max := prim.isMaximal
      (by intro h; rw [h,absNorm_bot] at eq; exact hm.ne_zero eq.symm)
    rw [← max.eq_of_le hp.ne_top ((span_singleton_le_iff_mem _).mpr mem)]; infer_instance
  obtain ⟨p,n,hn',pm,pr,e⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have ple := le_trans (Nat.le_self_pow hn'.ne' p) (e ▸ bound.le)
  have pc : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by interval_cases p <;> norm_num at *
  rcases pc with rfl|rfl|rfl|rfl
  · have fact : w 26 2 (-3)*(w 1 1 0)^2=2 := by
      dsimp [w]; push_cast; linear_combination -(3*t+4)*rel
    change (2:𝓞 K) ∈ P at pm; rw [← fact] at pm; rcases hp.mem_or_mem pm with h|h
    · exact principal 26 2 (-3) 2 (by norm_num [D,det_fin_three]) (by decide) h
    · exact principal 1 1 0 2 (by norm_num [D,det_fin_three]) (by decide) (hp.mem_of_pow_mem 2 h)
  · have tm : t∈P := hp.mem_of_pow_mem 3 (by
      rw [rel]; convert P.add_mem (P.mul_mem_right (3*t) pm) (P.mul_mem_right 2 pm) using 1
      push_cast; ring)
    apply principal 3 5 1 3 (by norm_num [D,det_fin_three]) (by decide)
    simpa [w,mul_assoc] using P.add_mem (P.add_mem pm (P.mul_mem_left 5 tm))
      ((show t^2∈P by rw [sq]; exact P.mul_mem_left t tm))
  all_goals
    have exp : n=1 := by
      by_contra! hn1
      have e2 := Nat.pow_le_pow_right pr.pos (show 2≤n by omega); norm_num at e2; omega
    rw [exp,pow_one] at e
    have card := (Ideal.absNorm_eq_natCard P).symm.trans e
    let _ := Fintype.ofFinite ((𝓞 K) ⧸ P)
    let F := (ZMod.ringEquivOfPrime (R := (𝓞 K) ⧸ P) pr
      (by simpa only [Nat.card_eq_fintype_card] using card)).symm.toRingHom.comp
        (Ideal.Quotient.mk P)
    have E := congrArg F rel; simp only [map_add,map_mul,map_pow,map_ofNat] at E
  · exact False.elim ((by decide : ∀ z : ZMod 5, z^3≠9*z+6) (F t) E)
  · have root7 := (by decide : ∀ z : ZMod 7, z^3=9*z+6 → z=1) (F t) E
    apply principal (-7) (-1) 1 7 (by norm_num [D,det_fin_three]) (by decide)
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    apply (ZMod.ringEquivOfPrime (R := (𝓞 K) ⧸ P) Nat.prime_seven
      (by simpa [Nat.card_eq_fintype_card] using card)).symm.injective
    rw [map_zero]; change F (w (-7) (-1) 1)=0
    have h7 : F 7=0 := map_ofNat F 7
    simp [w,root7,h7]

/-- **The cubic field defined by X³ − 9X − 6 has class number one.**
The ideal class group of the full ring of integers is trivial, not just the class group
of the order generated by the polynomial root.

Source: Brian Conrad, Math 154, *Norm method to get class group relations*, §2, pp. 1–2,
<https://math.stanford.edu/~conrad/154Page/handouts/normcalc.pdf>. -/
public theorem cubic_nine_six_class_number (K : Type*) [Field K] [NumberField K]
    (p : PowerBasis ℚ K) (h : minpoly ℚ p.gen = X ^ 3 - 9 * X - 6) : classNumber K = 1 := by
  have deg : p.dim=3 := by rw [← p.natDegree_minpoly,h]; compute_degree!
  let b := p.basis.reindex (finCongr deg)
  have eq : p.gen^3=9*p.gen+6 := by
    have H := minpoly.aeval ℚ p.gen; rw [h] at H
    simp only [map_sub,map_pow,map_mul,aeval_X,map_ofNat] at H; linear_combination H
  let t : 𝓞 K := ⟨p.gen, X^3-9*X-6,by monicity!,by
    change aeval p.gen (X^3-9*X-6 : ℤ[X])=0
    simp only [map_sub,map_pow,map_mul,aeval_X,map_ofNat]; linear_combination eq⟩
  exact small b t (fun i ↦ by dsimp only [b]; rw [Basis.reindex_apply,p.basis_eq_pow]; rfl)
    (by apply Subtype.ext; exact eq)

end MathlibExt.NumberTheory
