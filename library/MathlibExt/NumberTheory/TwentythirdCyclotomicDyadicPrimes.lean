/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Cyclotomic.QuadraticSubfield
public import MathlibExt.NumberTheory.NumberField.SmallImaginaryQuadraticClassNumbers
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.FieldTheory.Fixed
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.Tactic

/-!
# The nonprincipal dyadic primes of the twenty-third cyclotomic field

## References

* J. S. Milne, *Algebraic Number Theory*, Chapter VI, class numbers of cyclotomic fields.
-/

namespace NumberField
open Module
private abbrev L := CyclotomicField 23 ℚ
private abbrev twoZ := Ideal.span {(2:ℤ)}
private lemma no_norm_two {K : Type*} [Field K] [NumberField K] (hk : finrank ℚ K = 2)
    {θ : K} (ht : θ ^ 2 = -23) (x : 𝓞 K) : ((Algebra.norm ℤ x).natAbs)≠2 := by
  let w : K := (1+θ)/2
  have qw : w*w=w-6 := by dsimp [w]; linear_combination ht/4
  have nw : w∉Set.range (algebraMap ℚ K) := by
    rintro ⟨q,h⟩; have hq : q*q=q-6 := (algebraMap ℚ K).injective (by
      simpa only [map_mul,map_sub,map_ofNat,h] using qw)
    nlinarith [sq_nonneg (2*q-1)]
  let b : Basis (Fin 2) ℚ K := basisOfLinearIndependentOfCardEqFinrank (b := ![1,w])
    (LinearIndependent.pair_iff.mpr fun s t eq => by
      by_cases h : t=0
      · subst t; simpa using eq
      · refine absurd ⟨-s/t,?_⟩ nw; rw [Algebra.smul_def,Algebra.smul_def,mul_one] at eq
        rw [map_div₀,map_neg,div_eq_iff (by simpa using h)]; linear_combination -eq)
    (by simp [hk])
  have bas : ⇑b = ![1,w] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have sf : Squarefree (-23:ℤ) := by
    rw [←Int.squarefree_natAbs]; exact (by decide : Nat.Prime 23).squarefree
  obtain ⟨a,c,ac⟩ := (mem_integralClosure_iff_of_sq_eq hk (m := -23) (by simpa using ht) sf
    (by decide) x.val).mp x.2
  change x.val = a+c*w at ac
  have e0 : x.val*b 0=(a:ℚ) • b 0+(c:ℚ) • b 1 := by simp [bas,Algebra.smul_def,ac]
  have e1 : x.val*b 1=((-6*c:ℤ):ℚ) • b 0+((a+c:ℤ):ℚ) • b 1 := by
    simp [bas,Algebra.smul_def,ac]; linear_combination (c:K)*qw
  have nv : Algebra.norm ℤ x=a^2+a*c+6*c^2 := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int,Algebra.norm_eq_matrix_det b,Matrix.det_fin_two]
    simp only [Algebra.leftMulMatrix_eq_repr_mul,e0,e1,map_add,map_smul,b.repr_self]; simp; ring
  intro bad; rw [nv] at bad
  have n : a^2+a*c+6*c^2=2 ∨ a^2+a*c+6*c^2= -2 := by omega
  have sq := sq_nonneg (2*a+c); have cq := sq_nonneg c
  have cz : c=0 := by
    by_contra cc; have cs : 0<c^2 := sq_pos_of_ne_zero cc
    rcases n with h|h <;> nlinarith
  subst c; simp only [mul_zero, add_zero] at n
  have small : -2≤a ∧ a≤2 := by
    constructor <;> by_contra! h <;> rcases n with e|e <;> nlinarith
  obtain ⟨lb,ub⟩ := small; interval_cases a <;> norm_num at n
private lemma dyadic_base {K : Type*} [Field K] [NumberField K] (hk : finrank ℚ K = 2)
    {θ : K} (ht : θ ^ 2 = -23) {q : Ideal (𝓞 K)} (hn : q.absNorm = 2)
    (hq : q ∈ nonZeroDivisors (Ideal (𝓞 K))) : orderOf (ClassGroup.mk0 ⟨q,hq⟩)=3 := by
  have co := classNumber_eq_three_of_sq_eq_neg_twentyThree hk ht
  have ord := orderOf_dvd_card (x := ClassGroup.mk0 ⟨q,hq⟩); change _ ∣ classNumber K at ord
  rw [co] at ord; rcases (Nat.dvd_prime Nat.prime_three).mp ord with e|e
  · have principal := (ClassGroup.mk0_eq_one_iff hq).mp (orderOf_eq_one_iff.mp e)
    obtain ⟨z,eq⟩ := principal.principal; change q=Ideal.span {z} at eq
    rw [eq,Ideal.absNorm_span_singleton] at hn; exact (no_norm_two hk ht z hn).elim
  · exact e
private lemma two_mod_twenty_three : (2:ZMod 23) ≠ 1 := by decide +kernel
private lemma degree_above (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver twoZ] : P.inertiaDeg ℤ=11 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : IsCyclotomicExtension {23} ℚ L :=
    CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero 23 ℚ
  let : IsGalois ℚ L := IsCyclotomicExtension.isGalois {23} ℚ L
  letI : MulSemiringAction (L ≃ₐ[ℚ] L) L := AlgEquiv.applyMulSemiringAction
  haveI : FiniteDimensional ℚ L := inferInstance
  letI : Fintype (L ≃ₐ[ℚ] L) := AlgEquiv.fintype ℚ L
  haveI : Finite (L ≃ₐ[ℚ] L) := Finite.of_fintype _
  let : IsGaloisGroup (L ≃ₐ[ℚ] L) ℚ L := IsGaloisGroup.of_isGalois ℚ L
  let : IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ (𝓞 L) := IsGaloisGroup.of_isFractionRing _ ℤ (𝓞 L) ℚ L
  rw [←Ideal.inertiaDegIn_eq_inertiaDeg twoZ P (L ≃ₐ[ℚ] L)]
  have h := IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd (m := 23) 2 L (by decide)
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have order : orderOf (2:ZMod 23)=11 := orderOf_eq_prime (by norm_num; rfl) two_mod_twenty_three
  exact h.trans order
private lemma dyadic_tower (K : IntermediateField ℚ L) (hk : finrank ℚ K = 2)
    (θ : K) (ht : θ ^ 2 = -23) (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver twoZ]
    (hp : P ∈ nonZeroDivisors (Ideal (𝓞 L))) :
    let q := P.under (𝓞 K)
    (Ideal.relNorm (𝓞 K)) P=q^11 ∧ 3 ∣ orderOf (ClassGroup.mk0 ⟨P,hp⟩) := by
  classical
  intro q; let : twoZ.IsMaximal := Int.ideal_span_isMaximal_of_prime 2
  let : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P twoZ
  let : P.LiesOver q := ⟨rfl⟩
  let : q.IsPrime := (inferInstance : P.IsPrime).comap (algebraMap (𝓞 K) (𝓞 L))
  let : q.LiesOver twoZ := Ideal.under_liesOver_of_liesOver _ _ _
  let : q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal q twoZ
  have hq : q ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero
    (Ideal.under_ne_bot (𝓞 K) fun e => (nonZeroDivisors.ne_zero hp) e)
  have tower := Ideal.inertiaDeg_tower (R := ℤ) q P; rw [degree_above] at tower
  have bound : q.inertiaDeg ℤ ≤ 2 := by
    let := Fintype.ofFinite (twoZ.primesOver (𝓞 K))
    let j : twoZ.primesOver (𝓞 K) := ⟨q,‹q.IsPrime›,‹q.LiesOver twoZ›⟩
    have epos : 0<q.ramificationIdx ℤ := Ideal.ramificationIdx_pos ℤ q
    calc
      _ ≤ q.ramificationIdx ℤ * q.inertiaDeg ℤ := Nat.le_mul_of_pos_left _ epos
      _ ≤ ∑ i : twoZ.primesOver (𝓞 K), i.val.ramificationIdx ℤ*i.val.inertiaDeg ℤ :=
        Finset.single_le_sum (f := fun i : twoZ.primesOver (𝓞 K) =>
          i.val.ramificationIdx ℤ*i.val.inertiaDeg ℤ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ = finrank ℤ (𝓞 K) := Ideal.sum_ramification_inertia_eq_finrank ..
      _ = 2 := (IsFractionRing.finrank_eq ℤ ℚ (𝓞 K) K).symm.trans hk
  have dd : q.inertiaDeg ℤ∣11 := ⟨_,tower⟩
  have one : q.inertiaDeg ℤ=1 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp dd with h|h <;> omega
  rw [one,one_mul] at tower
  have normQ : q.absNorm=2 := by rw [←Ideal.natAbs_pow_inertiaDeg (2:ℤ) q,one]; rfl
  have base := dyadic_base hk ht normQ hq
  have rel := Ideal.relNorm_eq_pow_of_isMaximal P q; rw [←tower] at rel
  refine ⟨rel,?_⟩
  let m := orderOf (ClassGroup.mk0 ⟨P,hp⟩)
  have pri := (ClassGroup.mk0_eq_one_iff (pow_mem hp m)).mp
    (show ClassGroup.mk0 (⟨P,hp⟩^m)=1 by rw [map_pow]; exact pow_orderOf_eq_one _)
  obtain ⟨z,eq⟩ := pri.principal; change P^m=Ideal.span {z} at eq
  have rn := congrArg (Ideal.relNorm (𝓞 K)) eq
  rw [map_pow,rel,←pow_mul,Ideal.relNorm_singleton] at rn
  have pb : (q^(11*m)).IsPrincipal := ⟨_,rn⟩
  have e : (ClassGroup.mk0 ⟨q,hq⟩)^(11*m)=1 := by
    rw [←map_pow]; exact (ClassGroup.mk0_eq_one_iff _).mpr pb
  have dvd := orderOf_dvd_iff_pow_eq_one.mpr e; rw [base] at dvd
  exact ((Nat.Prime.dvd_mul Nat.prime_three).mp dvd).resolve_left (by decide)

/-- **Every dyadic prime of the twenty-third cyclotomic field is nonprincipal.**
Let $E = \mathbb Q(\zeta_{23})$. There is a subfield $K$ of $E$ of degree two over $\mathbb Q$
containing a square root of $-23$ such that, for every prime $P$ of the ring of integers of $E$
lying over $2$, the relative ideal norm of $P$ to $K$ is the eleventh power of the contraction
of $P$ to the ring of integers of $K$, three divides the order of the ideal class of $P$, and
$P$ is not principal. Moreover, three divides the class number of $E$.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Chapter VI, worked example under “Class numbers of cyclotomic fields”, p. 101. The
order divisibility upstairs is derived here, not an exact class-number computation. -/
public theorem twentythird_cyclotomic_dyadic_primes_nonprincipal :
    let E := CyclotomicField 23 ℚ
    ∃ K : IntermediateField ℚ E, finrank ℚ K=2 ∧ (∃ t : K, t^2= -23) ∧
      (∀ (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver (Ideal.span {(2:ℤ)})]
        (hp : P ∈ nonZeroDivisors (Ideal (𝓞 E))),
        (Ideal.relNorm (𝓞 K)) P=(P.under (𝓞 K))^11 ∧
          3 ∣ orderOf (ClassGroup.mk0 ⟨P,hp⟩) ∧ ¬P.IsPrincipal) ∧ 3∣classNumber E := by
  classical
  intro E; obtain ⟨x,hx⟩ := CyclotomicField.exists_sq_eq_signed_prime 23 (by decide) (by decide)
  let K := IntermediateField.adjoin ℚ ({x}:Set E)
  have eq := CyclotomicField.adjoin_eq_quadratic_subfield 23 (by decide) (by decide) x hx
  have hk : finrank ℚ K=2 := by
    change finrank ℚ ↥(IntermediateField.adjoin ℚ ({x}:Set E))=2; rw [eq]
    exact CyclotomicField.finrank_intermediateFieldOfFinrank 23 2 _ _
  let θ : K := ⟨x,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  have ht : θ^2= -23 := by apply Subtype.ext; change x^2= -23; norm_num at hx ⊢; exact hx
  have unit (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver twoZ]
      (hp : P ∈ nonZeroDivisors (Ideal (𝓞 E))) :=
    dyadic_tower K hk θ ht P hp
  refine ⟨K,hk,⟨θ,ht⟩,?_,?_⟩
  · intro P i j hp; obtain ⟨r,d⟩ := unit P hp; refine ⟨r,d,fun pri => ?_⟩
    rw [(ClassGroup.mk0_eq_one_iff hp).mpr pri,orderOf_one] at d; contradiction
  · let : twoZ.IsMaximal := Int.ideal_span_isMaximal_of_prime 2
    obtain ⟨P,m,p⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) twoZ
    let := m; let := p; let := m.isPrime
    have hp : P ≠ ⊥ := fun e => by have h := p.over; rw [e] at h; simp [twoZ] at h
    exact (unit P (mem_nonZeroDivisors_of_ne_zero hp)).2.trans orderOf_dvd_card
end NumberField
