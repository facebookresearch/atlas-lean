/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic

/-!
# The ideal classes over two and three in the square-root-ten field

The principal product relations give the equalities of classes, and Minkowski's bound
shows that they exhaust the class group. The fractional multiplier relating the primes
over three is determined on their two generators.
-/

namespace MetaMathlibExt
open NumberField NumberField.InfinitePlace Ideal Module
open scoped nonZeroDivisors Real
noncomputable section

private lemma relations {R : Type*} [CommRing R] (s : R) (sq : s ^ 2 = 10) :
    let P := span ({2,s}:Set R); let Q := span ({3,2+s}:Set R); let U := span ({3,4+s}:Set R)
    P^2=span {2} ∧ P*Q=span {2+s} ∧ Q*U=span {3} ∧ span {1+s}*Q=span {3}*U := by
  intro P Q U
  have p2 : (2:R)∈P := subset_span (by simp)
  have ps : s∈P := subset_span (by simp)
  have q3 : (3:R)∈Q := subset_span (by simp)
  have qs : 2+s∈Q := subset_span (by simp)
  have u3 : (3:R)∈U := subset_span (by simp)
  have us : 4+s∈U := subset_span (by simp)
  constructor
  · rw [pow_two]; apply le_antisymm
    · rw [span_pair_mul_span_pair,span_le]
      rintro _ (rfl|rfl|rfl|rfl) <;> simp only [SetLike.mem_coe,mem_span_singleton]
      exacts [dvd_mul_right ..,dvd_mul_right ..,dvd_mul_left ..,⟨5,by linear_combination sq⟩]
    · rw [span_singleton_le_iff_mem]; have A := Ideal.mul_mem_mul ps ps
      have B := (P*P).mul_mem_left (2:R) (Ideal.mul_mem_mul p2 p2)
      convert (P*P).sub_mem A B using 1; linear_combination -sq
  constructor
  · apply le_antisymm
    · rw [span_pair_mul_span_pair,span_le]
      rintro _ (rfl|rfl|rfl|rfl) <;> simp only [SetLike.mem_coe,mem_span_singleton]
      · exact ⟨s-2,by linear_combination -sq⟩
      · exact dvd_mul_left ..
      · exact ⟨5-s,by linear_combination sq⟩
      · exact dvd_mul_left ..
    · rw [span_singleton_le_iff_mem]
      convert (P*Q).sub_mem ((P*Q).add_mem (Ideal.mul_mem_mul p2 q3) (Ideal.mul_mem_mul ps q3))
        (Ideal.mul_mem_mul p2 qs) using 1; ring
  constructor
  · apply le_antisymm
    · rw [span_pair_mul_span_pair,span_le]
      rintro _ (rfl|rfl|rfl|rfl) <;> simp only [SetLike.mem_coe,mem_span_singleton]
      exacts [dvd_mul_right ..,dvd_mul_right ..,dvd_mul_left ..,⟨6+2*s,by linear_combination sq⟩]
    · rw [span_singleton_le_iff_mem]
      convert (Q*U).sub_mem (Ideal.mul_mem_mul q3 u3) ((Q*U).sub_mem (Ideal.mul_mem_mul q3 us)
        (Ideal.mul_mem_mul qs u3)) using 1; ring
  · change span {1+s}*span {3,2+s}=span {(3:R)}*span {3,4+s}
    simp only [Ideal.span_insert,Ideal.mul_sup,span_singleton_mul_span_singleton]
    rw [←Ideal.span_insert,←Ideal.span_insert, show (1+s)*(2+s)=3*(4+s) by linear_combination sq]
    have shift (a b c : R) (eq : a = b - c) : span {a,b} = span {c,b} := by
      apply le_antisymm <;> rw [span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
      · exact ⟨eq ▸ (span {c,b}).sub_mem (subset_span (Set.mem_insert_of_mem _ rfl))
          (subset_span (Set.mem_insert _ _)),subset_span (Set.mem_insert_of_mem _ rfl)⟩
      · exact ⟨(show c=b-a by rw [eq]; ring) ▸ (span {a,b}).sub_mem
          (subset_span (Set.mem_insert_of_mem _ rfl)) (subset_span (Set.mem_insert _ _)),
          subset_span (Set.mem_insert_of_mem _ rfl)⟩
    apply shift; ring


private lemma normFormula {K : Type*} [Field K] [NumberField K] (rank : finrank ℚ K = 2)
    (s : 𝓞 K) (h : s ^ 2 = 10) : (∀ x : 𝓞 K, ∃ a b : ℤ, x=a+b*s) ∧
      ∀ a b : ℤ, Algebra.norm ℤ ((a:𝓞 K)+b*s) = a^2-10*b^2 := by
  have hk : (s:K)^2=(10:ℤ) := by
    simpa only [map_pow,map_ofNat,Int.cast_ofNat] using congrArg (algebraMap (𝓞 K) K) h
  have sf : Squarefree (10:ℤ) := by
    rw [←Int.squarefree_natAbs]; exact (by decide +kernel : Squarefree (10:ℕ))
  have rep (x : 𝓞 K) : ∃ a b : ℤ, x=a+b*s := by
    obtain ⟨a,b,eq⟩ := (mem_integralClosure_iff_of_sq_eq rank hk sf (by decide) (x:K)).mp x.2
    exact ⟨a,b,RingOfIntegers.ext (by simpa using eq)⟩
  refine ⟨rep,?_⟩; intro a b
  let v : Fin 2 → 𝓞 K := ![1,s]
  have spans : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro x _; obtain ⟨i,j,rfl⟩ := rep x
    have H : i • v 0 + j • v 1 ∈ Submodule.span ℤ (Set.range v) :=
      add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1,rfl⟩))
    simpa [v,zsmul_eq_mul] using H
  let B := basisOfTopLeSpanOfCardEqFinrank v spans (by simp [RingOfIntegers.rank,rank])
  have eq (i) : B i=v i := by simp [B]
  let x : 𝓞 K := a+b*s
  have first : x*B 0=a • B 0+b • B 1 := by simp [x,eq,v,zsmul_eq_mul]
  have second : x*B 1=(10*b) • B 0+a • B 1 := by
    simp [x,eq,v,zsmul_eq_mul]; linear_combination (b:𝓞 K)*h
  change Algebra.norm ℤ x=_
  rw [Algebra.norm_eq_matrix_det B,Matrix.det_fin_two]
  change (Algebra.leftMulMatrix B x) 0 0 * _ - _ = _
  simp only [Algebra.leftMulMatrix_eq_repr_mul,first,second,map_add,map_smul,
    Finsupp.add_apply,Finsupp.smul_apply,Basis.repr_self_apply]; norm_num; ring

/-- **Three prime ideals of norm two or three in the square-root-ten field represent its
nontrivial class.**
For $s^2=10$, the ideals $(2,s)$, $(3,2+s)$ and $(3,4+s)$ are prime, of absolute norms $2$, $3$
and $3$, and the last two are distinct. Multiplication by $(1+s)/3$ sends $(3,2+s)$ to
$(3,4+s)$. All three have the same class, which has order two; every class is the identity or
that class, and the class group has two elements.

Source: William Stein, *Algebraic Number Theory, a Computational Approach*, November 14, 2012,
Example 7.1.4, pp. 78–79, <https://wstein.org/books/ant/ant.pdf#page=78>. -/
public theorem square_root_ten_prime_classes_at_two_and_three {K : Type*} [Field K] [NumberField K]
    (rank : finrank ℚ K = 2) (s : 𝓞 K) (sq : s ^ 2 = 10) :
    let P := span ({2,s}:Set (𝓞 K)); let Q := span ({3,2+s}:Set (𝓞 K))
    let U := span ({3,4+s}:Set (𝓞 K))
    P.IsPrime ∧ Q.IsPrime ∧ U.IsPrime ∧ Q≠U ∧ P.absNorm=2 ∧ Q.absNorm=3 ∧ U.absNorm=3 ∧
    FractionalIdeal.spanSingleton (𝓞 K)⁰ ((1+(s:K))/3) * (Q : FractionalIdeal (𝓞 K)⁰ K) = U ∧
    ∃ (hp : P∈(Ideal (𝓞 K))⁰) (hq : Q∈(Ideal (𝓞 K))⁰) (hu : U∈(Ideal (𝓞 K))⁰),
      let c := ClassGroup.mk0 ⟨P,hp⟩
      orderOf c=2 ∧ ClassGroup.mk0 ⟨Q,hq⟩=c ∧ ClassGroup.mk0 ⟨U,hu⟩=c ∧
        (∀ C : ClassGroup (𝓞 K), C=1 ∨ C=c) ∧ Nat.card (ClassGroup (𝓞 K))=2 := by
  classical
  intro P Q U; obtain ⟨p2,pq,qu,move⟩ := relations s sq
  obtain ⟨coords,norm⟩ := normFormula rank s sq
  have pn : P.absNorm=2 := by
    have H := congrArg absNorm p2
    rw [map_pow,show (2:𝓞 K)=((2:ℕ):𝓞 K) by rfl,absNorm_span_natCast,
      RingOfIntegers.rank,rank] at H
    nlinarith
  have qn : Q.absNorm=3 := by
    have H := congrArg absNorm pq; rw [map_mul,pn,absNorm_span_singleton] at H
    have eq := norm 2 1; norm_num at eq; rw [eq] at H; norm_num at H
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) H
  have un : U.absNorm=3 := by
    have H := congrArg absNorm qu
    rw [map_mul,qn,show (3:𝓞 K)=((3:ℕ):𝓞 K) by rfl,absNorm_span_natCast,
      RingOfIntegers.rank,rank] at H
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<3) H
  have pp : P.IsPrime := isPrime_of_irreducible_absNorm (by rw [pn]; exact Nat.prime_two)
  have qp : Q.IsPrime := isPrime_of_irreducible_absNorm (by rw [qn]; exact Nat.prime_three)
  have up : U.IsPrime := isPrime_of_irreducible_absNorm (by rw [un]; exact Nat.prime_three)
  have qne : Q≠U := by
    intro eq; have a : 2+s∈Q := subset_span (by simp); have b : 4+s∈U := subset_span (by simp)
    have d := U.sub_mem b (eq ▸ a); have three : (3:𝓞 K)∈U := subset_span (by simp)
    apply up.ne_top; apply (Ideal.eq_top_iff_one U).mpr; convert U.sub_mem three d using 1; ring
  refine ⟨pp,qp,up,qne,pn,qn,un,?_,?_⟩
  · have e := congrArg (fun I : Ideal (𝓞 K) ↦ (I : FractionalIdeal (𝓞 K)⁰ K)) move
    rw [FractionalIdeal.coeIdeal_mul,FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.coeIdeal_span_singleton,FractionalIdeal.coeIdeal_span_singleton] at e
    rw [div_eq_mul_inv,map_mul,←FractionalIdeal.spanSingleton_inv]
    apply mul_left_cancel₀ (show FractionalIdeal.spanSingleton (𝓞 K)⁰ (3:K) ≠ 0 by simp)
    simp only [map_ofNat,map_add,map_one] at e
    convert e using 1; field_simp; ring
  · have hp : P∈(Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero (by intro e; simp [e] at pn)
    have hq : Q∈(Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero (by intro e; simp [e] at qn)
    have hu : U∈(Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero (by intro e; simp [e] at un)
    let c := ClassGroup.mk0 ⟨P,hp⟩
    have ne : c≠1 := by
      intro H; obtain ⟨x,hx⟩ := (ClassGroup.mk0_eq_one_iff hp).mp H
      rw [hx,submodule_span_eq,absNorm_span_singleton] at pn
      obtain ⟨a,b,rfl⟩ := coords x; rw [norm] at pn
      have sign := Int.natAbs_eq_iff.mp pn
      rcases sign with h|h <;> have he := congrArg (fun i : ℤ ↦ (i:ZMod 5)) h <;>
        push_cast at he <;>
        first | exact ((by decide : ∀ r t : ZMod 5, r^2-10*t^2 ≠ 2) a b) he
              | exact ((by decide : ∀ r t : ZMod 5, r^2-10*t^2 ≠ -2) a b) he
    have csq : c^2=1 := by
      rw [show c^2=ClassGroup.mk0 (⟨P,hp⟩^2) from (map_pow ..).symm,ClassGroup.mk0_eq_one_iff]
      change (P^2).IsPrincipal; rw [p2]; infer_instance
    have cq : ClassGroup.mk0 ⟨Q,hq⟩=c := by
      have H : c*ClassGroup.mk0 ⟨Q,hq⟩=1 := by
        rw [←map_mul,ClassGroup.mk0_eq_one_iff]
        change (P*Q).IsPrincipal; rw [pq]; infer_instance
      apply mul_left_cancel (a:=c); rw [H,←pow_two,csq]
    have cu : ClassGroup.mk0 ⟨U,hu⟩=c := by
      have H : ClassGroup.mk0 ⟨Q,hq⟩*ClassGroup.mk0 ⟨U,hu⟩=1 := by
        rw [←map_mul,ClassGroup.mk0_eq_one_iff]
        change (Q*U).IsPrincipal; rw [qu]; infer_instance
      rw [cq] at H; apply mul_left_cancel (a:=c); rw [H,←pow_two,csq]
    have exhaust (C : ClassGroup (𝓞 K)) : C=1 ∨ C=c := by
      obtain ⟨J,eq,bd⟩ := exists_ideal_in_class_of_norm_le C
      have hk : (s:K)^2=(10:ℤ) := by
        simpa only [map_pow,map_ofNat,Int.cast_ofNat] using congrArg (algebraMap (𝓞 K) K) sq
      have sf : Squarefree (10:ℤ) := by
        rw [←Int.squarefree_natAbs]; exact (by decide +kernel : Squarefree (10:ℕ))
      have hd : discr K=40 := by simpa using discr_eq_of_sq_eq rank hk sf (by decide)
      have hc := card_add_two_mul_card_eq_rank K; rw [rank] at hc
      have sg := sign_discr K; rw [hd] at sg
      have nr : nrComplexPlaces K=0 := by
        by_contra! hn
        have e : nrComplexPlaces K=1 := by omega
        rw [e] at sg; norm_num at sg
      rw [minkowskiNormBound] at bd
      rw [rank, hd, nr] at bd
      norm_num at bd
      have lt : (J:Ideal (𝓞 K)).absNorm<4 := by
        exact_mod_cast (show ((J:Ideal (𝓞 K)).absNorm:ℝ)<4 by
          nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤40)])
      have pos := absNorm_pos_of_nonZeroDivisors J; rw [←eq]
      rcases (by omega : (J:Ideal (𝓞 K)).absNorm=1 ∨ (J:Ideal (𝓞 K)).absNorm=2 ∨
          (J:Ideal (𝓞 K)).absNorm=3) with h|h|h
      · left; rw [ClassGroup.mk0_eq_one_iff]; exact absNorm_eq_one_iff.mp h ▸ top_isPrincipal
      · right; suffices e : J.val=P by exact congrArg ClassGroup.mk0 (Subtype.ext e)
        have jprime : J.val.IsPrime :=
          isPrime_of_irreducible_absNorm (by rw [h]; exact Nat.prime_two)
        have incl := span_singleton_absNorm_le J.val; rw [h] at incl
        change span {(2:𝓞 K)} ≤ _ at incl
        rw [←p2,pow_two,jprime.mul_le] at incl
        exact ((pp.isMaximal (nonZeroDivisors.coe_ne_zero ⟨P,hp⟩)).eq_of_le
          jprime.ne_top (incl.elim id id)).symm
      · right; have jprime : J.val.IsPrime :=
          isPrime_of_irreducible_absNorm (by rw [h]; exact Nat.prime_three)
        have incl := span_singleton_absNorm_le J.val; rw [h] at incl
        change span {(3:𝓞 K)} ≤ _ at incl
        rw [←qu,jprime.mul_le] at incl
        rcases incl with hj|hj
        · have e := (qp.isMaximal (nonZeroDivisors.coe_ne_zero ⟨Q,hq⟩)).eq_of_le jprime.ne_top hj
          exact (congrArg ClassGroup.mk0 (Subtype.ext e.symm)).trans cq
        · have e := (up.isMaximal (nonZeroDivisors.coe_ne_zero ⟨U,hu⟩)).eq_of_le jprime.ne_top hj
          exact (congrArg ClassGroup.mk0 (Subtype.ext e.symm)).trans cu
    refine ⟨hp,hq,hu,orderOf_eq_prime csq ne,cq,cu,exhaust,?_⟩
    rw [Nat.card_eq_fintype_card,←Finset.card_univ,
      show Finset.univ={1,c} by ext x; simp [exhaust x]]
    exact Finset.card_pair ne.symm

end
end MetaMathlibExt
