/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
/-- The outer generator, whose square is three. -/
local notation "t" => (QuadraticAlgebra.omega : QuadraticAlgebra (QuadraticAlgebra ℤ 2 0) 3 0)
namespace TwoRadicals
open Polynomial QuadraticAlgebra Matrix
noncomputable section
public abbrev A := QuadraticAlgebra (QuadraticAlgebra ℤ 2 0) 3 0
public abbrev K := QuadraticAlgebra (QuadraticAlgebra ℚ 2 0) 3 0
public def elt (a b c d : ℤ) : A := ⟨⟨a,b⟩,⟨c,d⟩⟩
public def s := elt 0 1 0 0
public def w := s+t
public def W : K := ⟨⟨0,1⟩,⟨1,0⟩⟩
public def order := Algebra.adjoin ℤ ({w} : Set A)
private def pw (a b c d : ℤ) := (a:A)+b*w+c*w^2+d*w^3
private lemma powers (a b c d : ℤ) : pw a b c d=elt (a+5*c) (b+11*d) (b+9*d) (2*c) := by
  have z2 : w^2=elt 5 0 0 2 := by decide +kernel
  have z3 : w^3=elt 0 11 9 0 := by decide +kernel
  unfold pw; rw [z2,z3]; ext <;> simp [w,s,elt] <;> ring
private lemma polyOrder (v : A) : v∈order ↔ ∃ a b c d : ℤ,v=pw a b c d := by
  constructor
  · rw [order,Algebra.adjoin_singleton_eq_range_aeval]; rintro ⟨p,rfl⟩
    induction p using Polynomial.induction_on with
    | C a => exact ⟨a,0,0,0,by simp [pw]⟩
    | add p q hp hq =>
      obtain ⟨a,b,c,d,h⟩ := hp; obtain ⟨e,f,g,i,j⟩ := hq
      exact ⟨a+e,b+f,c+g,d+i,by rw [map_add,h,j]; dsimp [pw]; push_cast; ring⟩
    | monomial n a ih =>
      obtain ⟨b,c,d,e,h⟩ := ih; rw [pow_succ,←mul_assoc,map_mul,h]
      rw [show (aeval w).toRingHom X=w from aeval_X w]
      refine ⟨-e,b,c+10*e,d,?_⟩; dsimp [pw]; push_cast
      have rel : w^4-10*w^2+1=0 := by decide +kernel
      linear_combination (e:A)*rel
  · rintro ⟨a,b,c,d,rfl⟩; have hw : w∈order := Algebra.self_mem_adjoin_singleton ℤ w
    have hc (a : ℤ) : (a:A)∈order := order.algebraMap_mem a
    exact order.add_mem (order.add_mem (order.add_mem (hc a) (order.mul_mem (hc b) hw))
      (order.mul_mem (hc c) (order.pow_mem hw 2))) (order.mul_mem (hc d) (order.pow_mem hw 3))
private lemma memOrder (a b c d : ℤ) : elt a b c d∈order ↔ b%2=c%2 ∧ d%2=0 := by
  rw [polyOrder]; constructor
  · rintro ⟨x,y,z,i,e⟩; rw [powers] at e
    have h := congrArg (fun v : A => v.re.im) e; have j := congrArg (fun v : A => v.im.re) e
    have k := congrArg (fun v : A => v.im.im) e; dsimp [elt] at h j k; omega
  · rintro ⟨h,j⟩; refine ⟨a-5*(d/2),b-11*((b-c)/2),d/2,(b-c)/2,?_⟩
    rw [powers]; congr 1 <;> omega
/-- The relative conductor as a subset of the two-radical order. -/
public def conductor (v : A) := ∀ u : A,v*u∈order
private lemma cond (v : A) : conductor v ↔ ∃ u : A,v=2*u := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := v; constructor
  · intro h; have h0 := h 1; rw [mul_one] at h0; have h1 := h s
    have e : elt a b c d*s=elt (2*b) a (2*d) c := by ext <;> simp [elt,s]
    change elt a b c d*s∈order at h1; rw [e,memOrder] at h1; change elt a b c d∈order at h0
    rw [memOrder] at h0
    refine ⟨elt (a/2) (b/2) (c/2) (d/2),?_⟩; ext <;> simp [elt] <;> omega
  · rintro ⟨u,e⟩ v; rw [e,mul_assoc]; obtain ⟨⟨x,y⟩,⟨z,i⟩⟩ := u*v
    have d : 2*elt x y z i=elt (2*x) (2*y) (2*z) (2*i) := by ext <;> simp [elt]
    rw [show (⟨⟨x,y⟩,⟨z,i⟩⟩:A)=elt x y z i from rfl,d,memOrder]; omega
private def par : A →+ ZMod 2×ZMod 2 where
  toFun v := ((v.re.im:ZMod 2)-v.im.re,v.im.im)
  map_zero' := by decide +kernel
  map_add' a b := by ext <;> simp; ring
private lemma ker : par.ker=order.toSubring.toAddSubgroup := by
  ext v; obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := v; change (((b:ZMod 2)-c,(d:ZMod 2))=0) ↔ elt a b c d∈order
  rw [memOrder]; change (((b:ZMod 2)-c,(d:ZMod 2))=(0,0)) ↔ _
  rw [Prod.mk.injEq,sub_eq_zero,ZMod.intCast_eq_intCast_iff_dvd_sub,
    ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
private lemma onto : Function.Surjective par := by
  rintro ⟨a,b⟩; refine ⟨elt 0 a.val 0 b.val,?_⟩
  change ((↑(a.val:ℤ):ZMod 2)-0,(↑(b.val:ℤ):ZMod 2))=(a,b); simp
public def quotient : (A ⧸ order.toSubring.toAddSubgroup) ≃+ (ZMod 2×ZMod 2) := by
  rw [←ker]; exact QuotientAddGroup.quotientKerEquivOfSurjective par onto
public def quartic : ℚ[X] := X^4-10*X^2+1
private lemma indep (a b c d : ℚ) (h : algebraMap ℚ K a + algebraMap ℚ K b * W + algebraMap ℚ K
    c * W ^ 2 + algebraMap ℚ K d * W ^ 3 = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have z2 : W^2=⟨⟨5,0⟩,⟨0,2⟩⟩ := by decide +kernel
  have z3 : W^3=⟨⟨0,11⟩,⟨9,0⟩⟩ := by decide +kernel
  rw [z2,z3] at h
  have co (x : ℚ) : algebraMap ℚ K x=⟨⟨x,0⟩,⟨0,0⟩⟩ := rfl
  simp only [co,W] at h
  have u := congrArg (fun v : K => v.re.re) h; have v := congrArg (fun v : K => v.re.im) h
  have z := congrArg (fun v : K => v.im.re) h; have j := congrArg (fun v : K => v.im.im) h
  simp only [re_add,im_add,re_mul,im_mul,re_zero,im_zero] at u v z j; norm_num at u v z j
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩
private lemma minp : minpoly ℚ W=quartic := by
  symm; apply minpoly.unique' ℚ W
  · unfold quartic; monicity!
  · rw [quartic]; simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,aeval_X]
    decide +kernel
  · intro q hd; by_cases h : q=0
    · exact Or.inl h
    right; intro z
    have dq : quartic.degree=4 := by unfold quartic; compute_degree!
    rw [dq] at hd; have k : q.natDegree<4 := (natDegree_lt_iff_degree_lt h).mpr hd
    have e : ∀ i : ℕ, 4 ≤ i → q.coeff i=0 := fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)
    have u : algebraMap ℚ K (q.coeff 0)+algebraMap ℚ K (q.coeff 1)*W+algebraMap ℚ K
      (q.coeff 2)*W^2+algebraMap ℚ K (q.coeff 3)*W^3=0 := by
      have zs : (∑ i ∈ Finset.range 4,q.coeff i • W^i)=0 := by
        rw [aeval_eq_sum_range] at z; rw [←z]; symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro i _ hi; rw [Finset.mem_range] at hi
        rw [coeff_eq_zero_of_natDegree_lt (by omega),zero_smul]
      simpa [Finset.sum_range_succ,Algebra.smul_def] using zs
    obtain ⟨h0,h1,h2,h3⟩ := indep _ _ _ _ u; apply h; ext i; by_cases b : i<4
    · interval_cases i <;> simp [*]
    · simp [e i (by omega)]
/-- Integral coordinate change from the power basis to the radical basis. -/
public def change : Matrix (Fin 4) (Fin 4) ℤ := !![1,0,5,0;0,1,0,11;0,1,0,9;0,0,2,0]
/-- Gram matrix of the trace in the radical basis. -/
public def gram : Matrix (Fin 4) (Fin 4) ℤ := Matrix.diagonal ![4,8,12,24]
end
end TwoRadicals
open TwoRadicals Matrix

/-- **The conductor of the power order generated by the sum of two square roots.**
In A=ℤ[s,t] with s²=2 and t²=3 (t is the generator `QuadraticAlgebra.omega` of A over ℤ[s]),
let B=ℤ[w] with w=s+t. Then w⁴−10w²+1=0 is its minimal polynomial equation and w(t−s)=1. An
element a+bs+ct+dst lies in B exactly when b≡c modulo two and d is even: indeed w²=5+2st and
w³=11s+9t. Consequently A/B is the direct sum of two cyclic groups of order two. The relative
conductor {v∈A : vA⊆B} is 2A: testing both v and sv forces all four coefficients to be even.
The trace Gram matrix in the radical basis is diagonal with entries 4,8,12,24, since each
independent change of radical signs is a conjugation. The discriminants of A and B are 9216 and
147456, respectively. No maximality of A is required.

Source: Barry Mazur, *Algebraic Numbers*,
[pp. 16–17](https://bpb-us-e1.wpmucdn.com/sites.harvard.edu/dist/a/189/files/2023/01/Algebraic-Numbers.pdf#page=17).
The multiplication example is Mazur’s; the congruences, quotient and relative conductor follow here.
-/
public theorem the_conductor_of_the_power_order_generated_by_the_sum_of_two_square_roots :
    minpoly ℚ W=quartic ∧ w*(t-s)=1 ∧
    (∀ a b c d : ℤ,elt a b c d∈order ↔ b%2=c%2 ∧ d%2=0) ∧
    (∀ v : A,conductor v ↔ ∃ u : A,v=2*u) ∧ Nonempty ((A ⧸ order.toSubring.toAddSubgroup) ≃+
      (ZMod 2×ZMod 2)) ∧
    gram.det=9216 ∧ (change.transpose*gram*change).det=147456 :=
  ⟨minp,by decide +kernel,memOrder,cond,⟨quotient⟩,by decide +kernel,by decide +kernel⟩
end MetaMathlibExt
