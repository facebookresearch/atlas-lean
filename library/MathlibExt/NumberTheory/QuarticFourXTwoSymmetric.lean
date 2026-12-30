/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Tactic

/-!
# The Galois group of $X^4-4X+2$ over $\mathbb{Q}$ is $S_4$

## References

* J. S. Milne, *Fields and Galois Theory*, Example 4.10.
-/

open Polynomial Module
namespace Polynomial
private noncomputable abbrev four (R : Type*) [CommRing R] : R[X] := X^4-4*X+2
private noncomputable abbrev res (R : Type*) [CommRing R] : R[X] := X^3-8*X-16
private lemma irFour : Irreducible (four ℚ) := by
  have hm : (four ℤ).Monic := by dsimp [four]; monicity!
  have deg : (four ℤ).degree=4 := by dsimp [four]; compute_degree!
  have h : Irreducible (four ℤ) := by
    apply irreducible_of_eisenstein_criterion (P := Ideal.span {(2:ℤ)})
      ((Ideal.span_singleton_prime (by norm_num)).mpr (by norm_num)) _ _ _ _ hm.isPrimitive
    · rw [hm.leadingCoeff,Ideal.mem_span_singleton]; decide
    · intro n hn; rw [deg] at hn; have ub : n<4 := by exact_mod_cast hn
      interval_cases n <;> simp [four,coeff_X_pow,coeff_X,Ideal.mem_span_singleton]
    · rw [deg]; decide
    · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]; norm_num [four,coeff_sub,coeff_add]
  simpa [four] using (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp h
private lemma irRes : Irreducible (res ℚ) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hm : (res ℤ).Monic := by dsimp [res]; monicity!
  have i : Irreducible (res (ZMod 5)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [show (res (ZMod 5)).natDegree=3 by dsimp [res]; compute_degree!]; decide
    · intro x; simp only [IsRoot.def,eval_sub,eval_pow,eval_X,eval_mul,eval_ofNat]
      revert x; decide +kernel
  have h := Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 5)) _ hm
    (by simpa [res] using i)
  simpa [res] using (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp h

private lemma splitRes : ((res ℚ).map (algebraMap ℚ (four ℚ).SplittingField)).Splits := by
  classical
  let K := (four ℚ).SplittingField; let f := four K
  have sp : f.Splits := by simpa [f,four] using SplittingField.splits (four ℚ)
  have hm : f.Monic := by dsimp [f,four]; monicity!
  have len : f.roots.card=4 := sp.natDegree_eq_card_roots.symm.trans
    (by dsimp [f,four]; compute_degree!)
  obtain ⟨a,b,c,d,h⟩ := Multiset.card_eq_four.mp len
  have pol := sp.eq_prod_roots_of_monic hm
  change f.roots=a ::ₘ b ::ₘ c ::ₘ {d} at h
  rw [h] at pol
  simp only [Multiset.map_cons,Multiset.map_singleton,Multiset.prod_cons,
    Multiset.prod_singleton] at pol
  let A := a+b+c+d; let B := a*b+a*c+a*d+b*c+b*d+c*d
  let C₃ := a*b*c+a*b*d+a*c*d+b*c*d; let D := a*b*c*d
  have exp : f=X^4-C A*X^3+C B*X^2-C C₃*X+C D := by rw [pol]; simp [A,B,C₃,D]; ring
  have eqs : A=0 ∧ B=0 ∧ C₃=4 ∧ D=2 := by
    have ex (j : ℕ) := congrArg (fun v : K[X] => v.coeff j) exp
    refine ⟨?_,?_,?_,?_⟩
    · simpa [f,four,coeff_sub,coeff_add,coeff_X_pow,coeff_C_mul,coeff_mul_X,coeff_X] using ex 3
    · simpa [f,four,coeff_sub,coeff_add,coeff_X_pow,coeff_C_mul,coeff_mul_X,coeff_X] using
        (ex 2).symm
    · simpa [f,four,coeff_sub,coeff_add,coeff_X_pow,coeff_C_mul,coeff_mul_X,coeff_X] using
        (ex 1).symm
    · simpa [f,four,coeff_sub,coeff_add,coeff_X_pow,coeff_C_mul,coeff_mul_X,coeff_X] using
        (ex 0).symm
  let u := a*b+c*d; let v := a*c+b*d; let w := a*d+b*c
  have e1 : u+v+w=0 := by dsimp [u,v,w]; linear_combination eqs.2.1
  have e2 : u*v+u*w+v*w= -8 := by dsimp [u,v,w]; linear_combination C₃*eqs.1-4*eqs.2.2.2
  have e3 : u*v*w=16 := by dsimp [u,v,w]; linear_combination A*D*eqs.1+(C₃+4)*eqs.2.2.1-4*D*eqs.2.1
  have cert : (res ℚ).map (algebraMap ℚ K)=(X-C u)*(X-C v)*(X-C w) := by
    have h1 := congrArg (C : K →+* K[X]) e1
    have h2 := congrArg (C : K →+* K[X]) e2
    have h3 := congrArg (C : K →+* K[X]) e3
    simp only [map_add,map_zero,map_mul,map_neg,map_ofNat] at h1 h2 h3
    simp [res]; linear_combination X^2*h1-X*h2+h3
  rw [cert]; exact ((Splits.X_sub_C _).mul (.X_sub_C _)).mul (.X_sub_C _)

private lemma twoReal : Fintype.card ((four ℚ).rootSet ℝ)=2 := by
  classical
  let f := four ℚ
  have up := card_rootSet_le_derivative f
  have der : f.derivative=4*X^3-4 := by norm_num [f,four,derivative_sub,derivative_pow,map_ofNat]
  have sub : (f.derivative.rootSet ℝ).Subsingleton := by
    intro x hx y hy
    have hx := aeval_eq_zero_of_mem_rootSet hx; have hy := aeval_eq_zero_of_mem_rootSet hy
    rw [der] at hx hy; simp [map_ofNat] at hx hy
    exact (by decide : Odd 3).pow_injective (by linarith)
  have sm : Subsingleton (f.derivative.rootSet ℝ) := ⟨fun x y => Subtype.ext (sub x.2 y.2)⟩
  have small := Fintype.card_le_one_iff_subsingleton.mpr sm
  let g := fun x : ℝ => x^4-4*x+2
  have c : Continuous g := by fun_prop
  have nz : f≠0 := irFour.ne_zero
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc' (show (0:ℝ)≤1 by norm_num) c.continuousOn
    (show (0:ℝ) ∈ _ from by norm_num [g,Set.mem_Icc])
  obtain ⟨y,hy,j⟩ := intermediate_value_Icc (show (1:ℝ)≤2 by norm_num) c.continuousOn
    (show (0:ℝ) ∈ _ from by norm_num [g,Set.mem_Icc])
  have ne : x≠y := by rintro rfl; have : x=1 := le_antisymm hx.2 hy.1; subst x; norm_num [g] at h
  have xr : x∈f.rootSet ℝ := (mem_rootSet_of_ne nz).mpr (by simpa [f,four,g,map_ofNat] using h)
  have yr : y∈f.rootSet ℝ := (mem_rootSet_of_ne nz).mpr (by simpa [f,four,g,map_ofNat] using j)
  have lower := Fintype.card_le_of_embedding (Set.embeddingOfSubset
    ({x,y}:Set ℝ) (f.rootSet ℝ) (by simp [Set.insert_subset,xr,yr]))
  have low : 2 ≤ Fintype.card (f.rootSet ℝ) := by
    convert lower using 1
    simp [ne]
  change Fintype.card (f.rootSet ℝ)=2; omega

/-- **The quartic $X^4-4X+2$ has the full symmetric Galois group on its four roots.**
The quartic $X^4-4X+2$ and the cubic $X^3-8X-16$ are irreducible over $\mathbb{Q}$, this cubic
splits in the quartic's splitting field, the cubic with coefficients $1, 0, -8, -16$ has
discriminant $-4864$, and the Galois group acts on the four complex roots by every permutation.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf),
v5.10, Example 4.10, p. 51, where $X^3-8X-16$ is the resolvent cubic of the quartic.
The proof realizes the three resolvent roots as sums of paired products and uses complex
conjugation on the two nonreal roots. -/
public theorem quartic_four_x_two_full_symmetric_group :
    let f := (X^4-4*X+2 : ℚ[X]); let r := (X^3-8*X-16 : ℚ[X])
    letI : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := Gal.splits_ℚ_ℂ
    Irreducible f ∧ Irreducible r ∧ (r.map (algebraMap ℚ f.SplittingField)).Splits ∧
      (⟨1,0,-8,-16⟩ : Cubic ℚ).discr= -4864 ∧ Function.Surjective (Gal.galActionHom f ℂ) := by
  classical
  intro f r; let : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := Gal.splits_ℚ_ℂ
  refine ⟨irFour,irRes,splitRes,by norm_num [Cubic.discr],?_⟩
  let act := Gal.galActionHom f ℂ; let H := act.range
  have inj := Gal.galActionHom_injective f ℂ
  have card : Nat.card H=Module.finrank ℚ f.SplittingField :=
    (Nat.card_congr (MonoidHom.ofInjective inj).symm.toEquiv).trans
      (Gal.card_of_separable irFour.separable)
  have d4 := irFour.natDegree_dvd_finrank (SplittingField.splits f)
  have d3 := irRes.natDegree_dvd_finrank splitRes
  have deg : f.natDegree=4 := by dsimp [f]; compute_degree!
  rw [deg,←card] at d4; rw [show (res ℚ).natDegree=3 by dsimp [res]; compute_degree!,←card] at d3
  have twelve : 12∣Nat.card H := (by decide : Nat.Coprime 3 4).mul_dvd_of_dvd_of_dvd d3 d4
  have roots := (card_rootSet_eq_natDegree irFour.separable
    (IsAlgClosed.splits _ : (f.map (algebraMap ℚ ℂ)).Splits)).trans deg
  have ord := H.index_mul_card
  rw [Nat.card_perm,@Nat.card_eq_fintype_card (f.rootSet ℂ) _,roots] at ord
  have idx : H.index=1 ∨ H.index=2 := by
    obtain ⟨n,hn⟩ := twelve
    rw [hn,show Nat.factorial 4=24 by decide] at ord
    have it : H.index ∣ 2 := ⟨n,by nlinarith only [ord]⟩
    have := Nat.mem_divisors.mpr ⟨it,(by decide : 2≠0)⟩
    simpa only [show Nat.divisors 2={1,2} by decide,Finset.mem_insert,Finset.mem_singleton]
      using this
  apply MonoidHom.range_eq_top.mp
  rcases idx with h|h
  · exact H.index_eq_one.mp h
  have alt := Equiv.Perm.eq_alternatingGroup_of_index_eq_two h
  let σ := Gal.restrict f ℂ (Complex.conjAe.restrictScalars ℚ)
  have sw : (act σ).IsSwap := by
    rw [←Equiv.Perm.card_support_eq_two]
    have num := Gal.card_complex_roots_eq_card_real_add_card_not_gal_inv f
    rw [Set.toFinset_card,Set.toFinset_card,roots,twoReal] at num
    change 4=2+(act σ).support.card at num; omega
  have mem : act σ∈H := ⟨σ,rfl⟩; rw [alt,Equiv.Perm.mem_alternatingGroup] at mem
  obtain ⟨x,y,ne,hxy⟩ := sw
  rw [hxy,Equiv.Perm.sign_swap ne] at mem
  exact False.elim ((by decide : (-1:ℤˣ)≠1) mem)

end Polynomial
