/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

open NumberField IsCyclotomicExtension Polynomial Finset Module
open scoped NumberField

namespace MetaMathlibExt
namespace CyclotomicElevenPrincipal

private instance primeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩
private instance primeTwentyThree : Fact (Nat.Prime 23) := ⟨by decide⟩

private def residues : Fin 10 → ZMod 23 := ![13, 6, 18, 12, 3, 8, 2, 9, 4, 16]

private def factor {R : Type*} [CommRing R] (w : R) (j : Fin 10) :=
  1 - w ^ (j.val + 1) + w ^ (3 * (j.val + 1))

private lemma factor_prod {R : Type*} [CommRing R] [IsDomain R] {w : R}
    (hw : IsPrimitiveRoot w 11) :
    ∏ j : Fin 10, factor w j = 23 := by
  have rel := hw.geom_sum_eq_zero (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero] at rel
  have step1 : 1 * (1 - w ^ 1 + w ^ 3) = 1 - w + w ^ 3 := by
    ring
  have step2 : (1 - w + w ^ 3) * (1 - w ^ 2 + w ^ 6) = 1 - w - w ^ 2 + 2 * w ^ 3 - w ^ 5 + w ^ 6
    - w ^ 7 + w ^ 9 := by
    ring
  have step3 : (1 - w - w ^ 2 + 2 * w ^ 3 - w ^ 5 + w ^ 6 - w ^ 7 + w ^ 9) * (1 - w ^ 3 + w ^ 9)
    = -w ^ 2 + 2 * w ^ 4 - w ^ 5 - w ^ 6 + w ^ 8 + w ^ 9 := by
    linear_combination (1 - 2 * w + w ^ 2 + w ^ 3 - 2 * w ^ 4 + 2 * w ^ 5 - w ^ 6 - w ^ 7 + w ^
      8) * rel
  have step4 : (-w ^ 2 + 2 * w ^ 4 - w ^ 5 - w ^ 6 + w ^ 8 + w ^ 9) * (1 - w ^ 4 + w ^ 12) = -2
    - 3 * w - 4 * w ^ 2 - 3 * w ^ 3 - w ^ 5 - 3 * w ^ 6 - 3 * w ^ 7 - 3 * w ^ 8 + w ^ 9 := by
    linear_combination (2 + w - w ^ 4 - 2 * w ^ 5 + 3 * w ^ 6 - w ^ 8 - w ^ 9 + w ^ 11) * rel
  have step5 : (-2 - 3 * w - 4 * w ^ 2 - 3 * w ^ 3 - w ^ 5 - 3 * w ^ 6 - 3 * w ^ 7 - 3 * w ^ 8 +
    w ^ 9) * (1 - w ^ 5 + w ^ 15) = -w + 2 * w ^ 2 - 2 * w ^ 3 - 2 * w ^ 6 + 2 * w ^ 8 + 2 * w ^
    9 := by
    linear_combination (-2 - 4 * w ^ 2 + 5 * w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6 - w ^ 7 - 3 * w ^ 8 +
      w ^ 9 + 2 * w ^ 10 - 4 * w ^ 13 + w ^ 14) * rel
  have step6 : (-w + 2 * w ^ 2 - 2 * w ^ 3 - 2 * w ^ 6 + 2 * w ^ 8 + 2 * w ^ 9) * (1 - w ^ 6 + w
    ^ 18) = 2 + 3 * w + 2 * w ^ 2 - 2 * w ^ 3 + 2 * w ^ 4 + 4 * w ^ 5 + 3 * w ^ 7 + w ^ 8 + 8 *
    w ^ 9 := by
    linear_combination (-2 - 2 * w + 4 * w ^ 2 - 2 * w ^ 4 - 2 * w ^ 5 + 2 * w ^ 6 + w ^ 8 - 3 *
      w ^ 9 + 4 * w ^ 10 - 2 * w ^ 11 + 2 * w ^ 13 - 2 * w ^ 14 - 2 * w ^ 15 + 2 * w ^ 17) * rel
  have step7 : (2 + 3 * w + 2 * w ^ 2 - 2 * w ^ 3 + 2 * w ^ 4 + 4 * w ^ 5 + 3 * w ^ 7 + w ^ 8 +
    8 * w ^ 9) * (1 - w ^ 7 + w ^ 21) = -1 - 3 * w - 4 * w ^ 2 - 7 * w ^ 3 + w ^ 4 - 8 * w ^ 5 -
    w ^ 6 - 2 * w ^ 7 + 2 * w ^ 8 + 2 * w ^ 9 := by
    linear_combination (3 + 3 * w - w ^ 3 - 4 * w ^ 4 + 11 * w ^ 5 - 11 * w ^ 6 + 2 * w ^ 7 - 7
      * w ^ 8 + 8 * w ^ 9 - 2 * w ^ 10 - w ^ 11 + w ^ 12 + 4 * w ^ 13 - 4 * w ^ 14 - 2 * w ^ 15
      + 4 * w ^ 16 - 3 * w ^ 17 + 2 * w ^ 18 - 7 * w ^ 19 + 8 * w ^ 20) * rel
  have step8 : (-1 - 3 * w - 4 * w ^ 2 - 7 * w ^ 3 + w ^ 4 - 8 * w ^ 5 - w ^ 6 - 2 * w ^ 7 + 2 *
    w ^ 8 + 2 * w ^ 9) * (1 - w ^ 8 + w ^ 24) = 2 - 10 * w - 3 * w ^ 2 - 15 * w ^ 3 - 7 * w ^ 4
    - 23 * w ^ 5 - 8 * w ^ 6 - 16 * w ^ 7 - 4 * w ^ 8 - 3 * w ^ 9 := by
    linear_combination (-3 + 10 * w - 8 * w ^ 2 + 9 * w ^ 3 + 7 * w ^ 5 - 8 * w ^ 6 + 7 * w ^ 7
      - 7 * w ^ 8 + w ^ 9 - 4 * w ^ 10 + 2 * w ^ 12 + w ^ 13 + 2 * w ^ 14 + w ^ 15 + 3 * w ^ 16
      - 8 * w ^ 17 + 9 * w ^ 18 - 7 * w ^ 19 + w ^ 20 - 4 * w ^ 21 + 2 * w ^ 23) * rel
  have step9 : (2 - 10 * w - 3 * w ^ 2 - 15 * w ^ 3 - 7 * w ^ 4 - 23 * w ^ 5 - 8 * w ^ 6 - 16 *
    w ^ 7 - 4 * w ^ 8 - 3 * w ^ 9) * (1 - w ^ 9 + w ^ 27) = 10 + 2 * w + 13 * w ^ 2 + 18 * w ^ 3
    + 14 * w ^ 4 + 8 * w ^ 5 - w ^ 6 - 3 * w ^ 7 - 6 * w ^ 8 + w ^ 9 := by
    linear_combination (-8 - 4 * w - 4 * w ^ 2 - 17 * w ^ 3 + 12 * w ^ 4 - 10 * w ^ 5 + 24 * w ^
      6 - 6 * w ^ 7 + 15 * w ^ 8 - 8 * w ^ 9 + 16 * w ^ 10 - 15 * w ^ 11 + 8 * w ^ 12 - 12 * w ^
      13 - w ^ 14 - 3 * w ^ 15 - 2 * w ^ 16 + 12 * w ^ 17 - 7 * w ^ 18 + 12 * w ^ 19 - 8 * w ^
      20 + 16 * w ^ 21 - 15 * w ^ 22 + 8 * w ^ 23 - 12 * w ^ 24 - w ^ 25 - 3 * w ^ 26) * rel
  have step10 : (10 + 2 * w + 13 * w ^ 2 + 18 * w ^ 3 + 14 * w ^ 4 + 8 * w ^ 5 - w ^ 6 - 3 * w ^
    7 - 6 * w ^ 8 + w ^ 9) * (1 - w ^ 10 + w ^ 30) = 23 := by
    linear_combination (-13 + 15 * w + 11 * w ^ 2 + 5 * w ^ 3 - 4 * w ^ 4 - 6 * w ^ 5 - 9 * w ^
      6 - 2 * w ^ 7 - 3 * w ^ 8 + 7 * w ^ 9 - 11 * w ^ 10 - 5 * w ^ 11 + 4 * w ^ 12 + 6 * w ^ 13
      + 9 * w ^ 14 + 2 * w ^ 15 + 3 * w ^ 16 - 7 * w ^ 17 + w ^ 18 - 10 * w ^ 19 + 8 * w ^ 20 -
      11 * w ^ 21 - 5 * w ^ 22 + 4 * w ^ 23 + 6 * w ^ 24 + 9 * w ^ 25 + 2 * w ^ 26 + 3 * w ^ 27
      - 7 * w ^ 28 + w ^ 29) * rel
  simp only [Fin.prod_univ_succ, factor, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
    Nat.reduceMul, Fintype.prod_empty, mul_one]
  simp only [← mul_assoc]
  simp only [one_mul] at step1
  rw [step1,step2,step3,step4,step5,step6,step7,step8,step9,step10]

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {11} ℚ K]

private noncomputable abbrev ζ := zeta 11 ℚ K
private abbrev hζ := zeta_spec 11 ℚ K
private noncomputable abbrev w : 𝓞 K := (hζ K).toInteger
private noncomputable abbrev G := autEquivPow K (cyclotomic.irreducible_rat (by decide : 0 < 11))

private def unitIndex (i : Fin 10) : (ZMod 11)ˣ := Units.mk0 ((i.val + 1 : ℕ) : ZMod 11)
  ((by decide +kernel : ∀ i : Fin 10, ((i.val + 1 : ℕ) : ZMod 11) ≠ 0) i)

private noncomputable def enum : Fin 10 ≃ (ZMod 11)ˣ :=
  Equiv.ofBijective unitIndex (by decide +kernel)

private lemma images (i : Fin 10) : (G K).symm (enum i) (factor (ζ K) 0) = factor (ζ K) i := by
  simp only [factor,Fin.val_zero,zero_add,pow_one,map_add,map_sub,map_one,map_pow,
    autEquivPow_symm_apply_zeta]
  have h := (by decide +kernel : ∀ i : Fin 10,
    ((unitIndex i : (ZMod 11)ˣ) : ZMod 11).val = i.val + 1) i
  change (1 - ζ K ^ ((unitIndex i : ZMod 11).val) +
    (ζ K ^ ((unitIndex i : ZMod 11).val)) ^ (3*1)) = _
  rw [h,← pow_mul,Nat.mul_comm _ 3]

private lemma norm_first : Algebra.norm ℚ (factor (ζ K) 0) = 23 := by
  let gal : IsGalois ℚ K := IsCyclotomicExtension.isGalois {11} ℚ K
  apply (algebraMap ℚ K).injective
  rw [Algebra.norm_eq_prod_automorphisms,map_ofNat]
  rw [← Equiv.prod_comp (enum.trans (G K).symm.toEquiv)]
  change ∏ i, (G K).symm (enum i) (factor (ζ K) 0) = 23
  simp_rw [images]
  exact factor_prod (hζ K)

private lemma norm_int (j : Fin 10) : Algebra.norm ℤ (factor (w K) j) = 23 := by
  apply (Int.cast_injective (α := ℚ))
  rw [Algebra.coe_norm_int]
  change Algebra.norm ℚ (factor (ζ K) j) = _
  rw [← images K j,Algebra.norm_eq_of_algEquiv,norm_first]; norm_num

private noncomputable abbrev pb := (hζ K).integralPowerBasis

private lemma eval_root (j : Fin 10) : aeval (residues j) (minpoly ℤ (pb K).gen) = 0 := by
  rw [IsPrimitiveRoot.integralPowerBasis_gen,← RingOfIntegers.minpoly_coe]
  change aeval (residues j) (minpoly ℤ (ζ K)) = 0
  rw [← cyclotomic_eq_minpoly (hζ K) (by decide)]
  have e := (by decide +kernel : ∀ j, ∑ k ∈ range 11, residues j ^ k = 0) j
  simpa only [cyclotomic_prime, map_sum, map_pow, aeval_X] using e

private noncomputable def residueMap (j : Fin 10) : 𝓞 K →+* ZMod 23 :=
  ((pb K).lift (residues j) (eval_root K j)).toRingHom

private lemma residue_gen (j : Fin 10) : residueMap K j (w K) = residues j := by
  change (pb K).lift (residues j) _ ((hζ K).toInteger) = _
  rw [← (hζ K).integralPowerBasis_gen]
  exact (pb K).lift_gen _ _

private noncomputable def I (j : Fin 10) : Ideal (𝓞 K) := Ideal.span {factor (w K) j}

private lemma norm_I (j : Fin 10) : (I K j).absNorm = 23 := by
  rw [I,Ideal.absNorm_span_singleton,norm_int]; rfl

private lemma primes (j : Fin 10) : (I K j).IsPrime :=
  Ideal.isPrime_of_irreducible_absNorm (by rw [norm_I]; exact (by decide : Nat.Prime 23))

private lemma same (j : Fin 10) : I K j = RingHom.ker (residueMap K j) := by
  have hz : I K j ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.mp (by rw [norm_I]; decide)
  apply (primes K j).isMaximal hz |>.eq_of_le (RingHom.ker_ne_top _)
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  change residueMap K j (factor (w K) j) = 0
  simp only [factor,map_add,map_sub,map_one,map_pow,residue_gen]
  exact (by decide +kernel : ∀ j : Fin 10, 1 - residues j ^ (j.val+1) +
    residues j ^ (3*(j.val+1)) = 0) j

private lemma distinct : Function.Injective (I K) := by
  intro i j eq
  have h : factor (w K) i ∈ I K j := eq ▸ Ideal.mem_span_singleton_self _
  rw [same] at h
  change residueMap K j (factor (w K) i) = 0 at h
  simp only [factor,map_add,map_sub,map_one,map_pow,residue_gen] at h
  exact (by decide +kernel : ∀ i j : Fin 10, 1-residues j^(i.val+1)+residues j^(3*(i.val+1)) = 0 →
    i=j) i j h

private lemma prod_ideals : ∏ j, I K j = Ideal.span {(23 : 𝓞 K)} := by
  simp only [I,Ideal.prod_span_singleton,factor_prod (hζ K).toInteger_isPrimitiveRoot]

private noncomputable abbrev bound := (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K *
  ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K *
    Real.sqrt |(NumberField.discr K : ℝ)|)

private lemma small : bound K < 59 := by
  unfold bound
  rw [IsCyclotomicExtension.Rat.discr_prime 11 K, IsCyclotomicExtension.Rat.finrank 11 K,
    IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 11,
    Nat.totient_prime (by decide : Nat.Prime 11)]
  have hs : Real.sqrt 2357947691 ≤ 48559 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have hπ : 4 / Real.pi ≤ (4 / 3.1415 : ℝ) := by gcongr; exact Real.pi_gt_d4.le
  calc
    _ = (4 / Real.pi)^5 * ((3628800 : ℝ) / 10^10 * Real.sqrt 2357947691) := by
      norm_num [Nat.factorial]
    _ ≤ (4/3.1415 : ℝ)^5 * (3628800 / 10^10 * 48559) := by
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hπ 5)
        (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 3628800 / 10^10))
        (by positivity) (by positivity)
    _ < _ := by norm_num

private lemma exhaust (P : Ideal (𝓞 K)) (h : P ∈ (Ideal.span {(23 : ℤ)}).primesOver (𝓞 K)) :
    ∃ j, P = I K j := by
  have hp : P.IsPrime := h.1
  have hl : P.LiesOver (Ideal.span {(23 : ℤ)}) := h.2
  have hm : (23 : 𝓞 K) ∈ P := by simpa using (Ideal.liesOver_span_iff hp.ne_top
    (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 23))).mp hl
  rw [← factor_prod (hζ K).toInteger_isPrimitiveRoot] at hm
  obtain ⟨j,_,hj⟩ := Ideal.IsPrime.prod_mem_iff.mp hm
  refine ⟨j,Eq.symm (((primes K j).isMaximal ?_).eq_of_le hp.ne_top ?_)⟩
  · exact Ideal.absNorm_eq_zero_iff.not.mp (by rw [norm_I]; decide)
  · exact (Ideal.span_singleton_le_iff_mem P).mpr hj

open NumberField.RingOfIntegers in
private lemma pid : IsPrincipalIdealRing (𝓞 K) := by
  apply isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc
  intro p h hp P hP hn
  have h₁ : P.IsPrime := hP.1
  have h₂ : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  have fp : Fact p.Prime := ⟨hp⟩
  by_cases h11 : p = 11
  · subst p
    rw [IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver' 11 K (hζ K) P]
    exact ⟨_, rfl⟩
  by_cases h23 : p = 23
  · subst p
    obtain ⟨j,rfl⟩ := exhaust K P hP
    exact ⟨_,rfl⟩
  have hfloor : ⌊bound K⌋₊ < 59 :=
    (Nat.floor_lt (by unfold bound; positivity)).mpr (by exact_mod_cast small K)
  have hp59 : p < 59 := lt_of_le_of_lt (Finset.mem_Icc.mp h).2 hfloor
  have nd : ¬ p ∣ 11 := fun h => h11 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
  rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p K P nd] at hn
  let k := orderOf (p : ZMod 11)
  have hk : p^k < 59 := hn.trans_lt hfloor
  have hk6 : k < 6 := by
    by_contra! h6
    have hh := (Nat.pow_le_pow_left hp.two_le 6).trans (Nat.pow_le_pow_right hp.pos h6)
    omega
  have hunit : IsUnit (p : ZMod 11) := (ZMod.isUnit_iff_coprime ..).2
    (hp.coprime_iff_not_dvd.mpr nd)
  have nz : k ≠ 0 := (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨10, by decide, by
      obtain ⟨v,hv⟩ := hunit
      rw [← hv, ← Units.val_pow_eq_pow_val]
      exact congrArg Units.val ((by decide +kernel : ∀ y : (ZMod 11)ˣ, y^10=1) v)⟩).orderOf_pos.ne'
  have impossible := (by decide +kernel : ∀ (a : Fin 59) (t : Fin 6), a.val.Prime →
    a.val ≠ 11 → a.val ≠ 23 → t.val ≠ 0 → a.val ^ t.val < 59 → (a.val : ZMod 11)^t.val ≠ 1)
    ⟨p,hp59⟩ ⟨k,hk6⟩ hp h11 h23 nz hk
  exact (impossible (pow_orderOf_eq_one _)).elim

end CyclotomicElevenPrincipal

open CyclotomicElevenPrincipal in
/-- **Ten principal generators above 23 in the eleventh cyclotomic field.**
Let ζ be the standard primitive eleventh root in the rational eleventh cyclotomic field. For
exponents a from one to ten, the conjugates 1−ζᵃ+ζ³ᵃ generate the ten distinct prime ideals
above 23, and their product ideal is (23). Each has norm 23. The residue maps send ζ to 13, 6,
18, 12, 3, 8, 2, 9, 4 and 16, respectively, in the field of 23 elements. The Minkowski bound is
less than 59; the only other rational prime supporting an ideal of prime norm-power below that
bound is 11, whose ramified prime is principal. The class group is trivial.

Source: Tom Weston, *Algebraic Number Theory*, [Exercise 4.10, p. 100](https://drive.google.com/file/d/1GxOODZ_D4NoOrEwdINpGNeUvF4BUwGlr/view#page=100)
and [solution, pp. 165–166](https://drive.google.com/file/d/1GxOODZ_D4NoOrEwdINpGNeUvF4BUwGlr/view#page=165).
The exercise reduces principality to norm 23. The element and ten residue identifications complete
that reduction. -/
public theorem principal_generators_above_23_in_the_eleventh_cyclotomic_field
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {11} ℚ K] :
    let z := (zeta_spec 11 ℚ K).toInteger
    let b (j : Fin 10) := 1 - z ^ (j.val + 1) + z ^ (3 * (j.val + 1))
    let P (j : Fin 10) := Ideal.span ({b j} : Set (𝓞 K))
    NumberField.classNumber K = 1 ∧ (∀ j, Algebra.norm ℤ (b j) = 23) ∧ Function.Injective P ∧
      (∀ j, (P j).IsPrime ∧ ∃ φ : 𝓞 K →+* ZMod 23, P j = RingHom.ker φ ∧
        φ z = (![13,6,18,12,3,8,2,9,4,16] : Fin 10 → ZMod 23) j) ∧
      (∏ j, P j) = Ideal.span {(23 : 𝓞 K)} ∧
      ∀ J ∈ (Ideal.span {(23 : ℤ)}).primesOver (𝓞 K), ∃ j, J = P j :=
  ⟨NumberField.classNumber_eq_one_iff.mpr (pid K), norm_int K, distinct K,
    fun j => ⟨primes K j, residueMap K j, same K j, residue_gen K j⟩, prod_ideals K, exhaust K⟩

end MetaMathlibExt
