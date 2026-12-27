/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # A noninvertible ideal in the cubic order of conductor two -/

namespace MetaMathlibExt
variable {K : Type*} [Field K] [CharZero K]
private abbrev v (t : K) (x y z : ℚ) : K := x+y*t+z*t^2
private def L (t : K) (a b c : ℚ) : Submodule ℤ K where
  carrier := {u | ∃ i j k : ℤ, u=v t (a*i) (b*j) (c*k)}
  zero_mem' := ⟨0,0,0,by simp [v]⟩
  add_mem' := by rintro _ _ ⟨i,j,k,rfl⟩ ⟨u,w,z,rfl⟩; exact ⟨i+u,j+w,k+z,by simp [v]; ring⟩
  smul_mem' := by rintro m _ ⟨i,j,k,rfl⟩; exact ⟨m*i,m*j,m*k,by simp [v,zsmul_eq_mul]; ring⟩
private lemma coords (t : K) (e : Module.Basis (Fin 3) ℚ K) (E : ⇑e = ![1, t, t ^ 2]) (x y z : ℚ) :
    e.equivFun (v t x y z)=![x,y,z] := by
  have H : v t x y z=x • e 0+y • e 1+z • e 2 := by simp [E,v,Algebra.smul_def]
  rw [H]; funext i; simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,
    Module.Basis.equivFun_apply,
    Module.Basis.repr_self]; fin_cases i <;> simp
private lemma expansion (t : K) (e : Module.Basis (Fin 3) ℚ K) (E : ⇑e = ![1, t, t ^ 2]) (a : K) :
    ∃ x y z : ℚ, a=v t x y z := by
  refine ⟨e.repr a 0,e.repr a 1,e.repr a 2,(e.sum_repr a).symm.trans ?_⟩
  rw [Fin.sum_univ_three]; simp [E,v,Algebra.smul_def]
private lemma mulV (t : K) (h : t ^ 3 = 2) (a b c d e f : ℚ) :
    v t a b c*v t d e f=v t (a*d+2*(b*f+c*e)) (a*e+b*d+2*c*f) (a*f+b*e+c*d) := by
  dsimp [v]; push_cast; linear_combination ((b:K)*f+c*e+c*f*t)*h
private abbrev O (t : K) (h : t ^ 3 = 2) : Subring K where
  __ := (L t 1 2 2).toAddSubgroup
  one_mem' := ⟨1,0,0,by simp [v]⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,c,rfl⟩ ⟨d,e,f,rfl⟩; rw [mulV t h]
    exact ⟨a*d+8*(b*f+c*e),a*e+b*d+4*c*f,a*f+2*b*e+c*d,by push_cast; ring_nf⟩
private abbrev B (t : K) (h : t ^ 3 = 2) : Ideal (O t h) where
  carrier := {x | x.val ∈ L t 8 2 2}
  zero_mem' := (L ..).zero_mem
  add_mem' := fun x y ↦ (L ..).add_mem x y
  smul_mem' := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ H; change y∈L t 8 2 2 at H
    change x*y∈L t 8 2 2; obtain ⟨a,b,c,rfl⟩ := hx; obtain ⟨d,e,f,rfl⟩ := H; rw [mulV t h]
    exact ⟨a*d+b*f+c*e,a*e+8*b*d+4*c*f,a*f+2*b*e+8*c*d,by push_cast; ring_nf⟩
private lemma memV (t : K) (e : Module.Basis (Fin 3) ℚ K) (E : ⇑e = ![1, t, t ^ 2])
    (a b c x y z : ℚ) : v t x y z∈L t a b c ↔
      ∃ i j k : ℤ, x=a*i ∧ y=b*j ∧ z=c*k := by
  constructor
  · rintro ⟨i,j,k,H⟩; have H' := congrArg e.equivFun H
    rw [coords t e E,coords t e E] at H'
    exact ⟨i,j,k,congrFun H' 0,congrFun H' 1,congrFun H' 2⟩
  · rintro ⟨i,j,k,rfl,rfl,rfl⟩; exact ⟨i,j,k,rfl⟩
private lemma colons (t : K) (h : t ^ 3 = 2) (e : Module.Basis (Fin 3) ℚ K)
    (E : ⇑e = ![1, t, t ^ 2]) :
    L t 8 2 2/L t 8 2 2=L t 1 2 2 ∧ L t 1 2 2/L t 8 2 2=L t 1 1 (1/2) := by
  have e1 : v t 0 2 0∈L t 8 2 2 := ⟨0,1,0,by norm_num⟩
  have e2 : v t 0 0 2∈L t 8 2 2 := ⟨0,0,1,by norm_num⟩
  constructor <;> ext u <;> obtain ⟨x,y,z,rfl⟩ := expansion t e E u <;>
    rw [Submodule.mem_div_iff_forall_mul_mem] <;> constructor
  · intro H; have A := H _ e1; have D := H _ e2
    rw [mulV t h,memV t e E] at A D
    obtain ⟨i,j,k,I,J,T⟩ := A; obtain ⟨m,n,l,M,N,U⟩ := D
    apply (memV t e E ..).mpr; exact ⟨j,m,i,by linarith,by linarith,by linarith⟩
  · rintro ⟨a,b,c,H⟩ _ ⟨d,e,f,rfl⟩; rw [H,mulV t h]
    exact ⟨a*d+b*f+c*e,a*e+8*b*d+4*c*f,a*f+2*b*e+8*c*d,by push_cast; ring_nf⟩
  · intro H; have A := H _ e1; have D := H _ e2
    rw [mulV t h,memV t e E] at A D
    obtain ⟨i,j,k,I,J,T⟩ := A; obtain ⟨m,n,l,M,N,U⟩ := D
    apply (memV t e E ..).mpr; exact ⟨j,k,n,by linarith,by linarith,by linarith⟩
  · rintro ⟨a,b,c,H⟩ _ ⟨d,e,f,rfl⟩; rw [H,mulV t h]
    exact ⟨8*a*d+4*b*f+2*c*e,a*e+4*b*d+c*f,a*f+b*e+2*c*d,by push_cast; ring_nf⟩
private lemma product (t : K) (h : t ^ 3 = 2) : L t 8 2 2*L t 1 1 (1/2)=L t 2 2 2 := by
  apply le_antisymm (Submodule.mul_le.mpr ?_) ?_
  · rintro _ ⟨d,e,f,rfl⟩ _ ⟨a,b,c,rfl⟩; rw [mulV t h]
    exact ⟨4*a*d+2*b*f+c*e,a*e+4*b*d+c*f,a*f+b*e+2*c*d,by push_cast; ring_nf⟩
  · have M (x y z : ℚ) (H : v t x y z∈L t 8 2 2) (a b c : ℚ) (A : v t a b c∈L t 1 1 (1/2)) :=
      Submodule.mul_mem_mul H A
    have T : v t 0 2 0∈L t 8 2 2 := ⟨0,1,0,by norm_num⟩
    have U : v t 0 0 2∈L t 8 2 2 := ⟨0,0,1,by norm_num⟩
    have D : v t 0 0 (1/2)∈L t 1 1 (1/2) := ⟨0,0,1,by norm_num⟩
    have F : v t 1 0 0∈L t 1 1 (1/2) := ⟨1,0,0,by norm_num⟩
    have c0 := M _ _ _ T _ _ _ D; have c1 := M _ _ _ T _ _ _ F; have c2 := M _ _ _ U _ _ _ F
    rw [mulV t h] at c0 c1 c2; norm_num [v] at c0 c1 c2
    rintro _ ⟨a,b,c,rfl⟩; let V := L t 8 2 2*L t 1 1 (1/2)
    have P := V.add_mem (V.add_mem (V.smul_mem a c0) (V.smul_mem b c1)) (V.smul_mem c c2)
    convert P using 1; dsimp [v]; push_cast; simp only [zsmul_eq_mul]; ring
private noncomputable def constResidue (t : K) (h : t ^ 3 = 2) (e : Module.Basis (Fin 3) ℚ K)
    (E : ⇑e = ![1, t, t ^ 2]) : O t h →+* ZMod 8 := by
  let F (x : K) : ZMod 8 := (e.equivFun x 0).num
  have eval (a b c : ℤ) : F (v t (a:ℚ) (2*b) (2*c))=(a:ZMod 8) := by
    change ((e.equivFun _ 0).num:ZMod 8)=_; rw [coords t e E]; simp
  refine { toFun := fun x ↦ F x.val
           map_one' := ?_
           map_mul' := ?_
           map_zero' := ?_
           map_add' := ?_ }
  · simpa [v] using eval 1 0 0
  · rintro ⟨_,⟨a,b,c,rfl⟩⟩ ⟨_,⟨d,g,j,rfl⟩⟩; change F (_*_)=F _*F _
    simp only [one_mul]; rw [show v t (a:ℚ) (2*b) (2*c)*v t (d:ℚ) (2*g) (2*j)=
        v t ((a*d+8*(b*j+c*g):ℤ):ℚ) (2*(a*g+b*d+4*c*j:ℤ)) (2*(a*j+2*b*g+c*d:ℤ)) by
      rw [mulV t h]; push_cast; ring_nf]
    rw [eval,eval,eval]; push_cast; rw [show (8:ZMod 8)=0 by decide]; ring
  · simpa [v] using eval 0 0 0
  · rintro ⟨_,⟨a,b,c,rfl⟩⟩ ⟨_,⟨d,g,j,rfl⟩⟩; change F (_+_)=F _+F _
    simp only [one_mul]; rw [show v t (a:ℚ) (2*b) (2*c)+v t (d:ℚ) (2*g) (2*j)=
      v t ((a+d:ℤ):ℚ) (2*(b+g:ℤ)) (2*(c+j:ℤ)) by dsimp [v]; push_cast; ring]
    rw [eval,eval,eval]; push_cast; ring
private lemma quotient (t : K) (h : t ^ 3 = 2) (e : Module.Basis (Fin 3) ℚ K)
    (E : ⇑e = ![1, t, t ^ 2]) : Nonempty (O t h ⧸ B t h ≃+* ZMod 8) ∧ ¬(B t h).IsPrime := by
  let f := constResidue t h e E
  have S : Function.Surjective f := by
    intro z; obtain ⟨n,rfl⟩ := ZMod.intCast_surjective z; exact ⟨n,map_intCast ..⟩
  have ker : B t h=RingHom.ker f := by
    ext x; obtain ⟨a,b,c,H⟩ := x.2
    change x.val∈L t 8 2 2 ↔ ((e.equivFun x.val 0).num:ZMod 8)=0
    rw [H,coords t e E,memV t e E]; simp only [one_mul,Matrix.cons_val_zero,Rat.num_intCast,
      ZMod.intCast_zmod_eq_zero_iff_dvd]; constructor
    · rintro ⟨j,_,_,J,_,_⟩; exact ⟨j,by exact_mod_cast J⟩
    · rintro ⟨j,rfl⟩; exact ⟨j,b,c,by push_cast; ring,rfl,rfl⟩
  refine ⟨⟨(Ideal.quotEquivOfEq ker).trans (RingHom.quotientKerEquivOfSurjective S)⟩,?_⟩
  intro pr; rw [ker] at pr
  have N : (2:O t h)*4∈RingHom.ker f := by rw [RingHom.mem_ker,map_mul,map_ofNat,map_ofNat]; decide
  rcases pr.mem_or_mem N with H|H <;> rw [RingHom.mem_ker,map_ofNat] at H
  · exact (by decide : (2:ZMod 8)≠0) H
  · exact (by decide : (4:ZMod 8)≠0) H

/-- **A noninvertible cubic-order ideal can have the order itself as its multiplier ring.**
Let $t^3=2$, $A=\mathbb Z+2\mathbb Zt+2\mathbb Zt^2$ and $I=8\mathbb Z+2\mathbb Zt+2\mathbb Zt^2$,
an ideal of $A$ with $A/I\cong\mathbb Z/8\mathbb Z$. Its multiplier ring $(I:I)$ is $A$, and
$(A:I)=\mathbb Z+\mathbb Zt+\tfrac12\mathbb Zt^2$, but $I\,(A:I)=2\mathbb Z[t]$ is strictly smaller
than $A$, so $I$ is not invertible.

Source: K. Conrad, [*The conductor ideal of an order*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/conductor.pdf),
Example 3.5, p. 5. The multiplier and product are posed for verification there; the explicit
colon basis and coordinate proofs are derived here. -/
public theorem a_noninvertible_cubic_order_ideal_with_unchanged_multiplier_ring
    (t : K) (h : t ^ 3 = 2) (e : Module.Basis (Fin 3) ℚ K) (E : ⇑e = ![1, t, t ^ 2]) :
    ∃ (A : Subring K) (I : Ideal A) (lat : ℚ → ℚ → ℚ → Submodule ℤ K),
      (∀ a b c (u : K), u∈lat a b c ↔ ∃ x y z : ℤ, u=(a:K)*x+b*y*t+c*z*t^2) ∧
      (∀ x : K, x∈A ↔ x∈lat 1 2 2) ∧ (∀ x : A, x∈I ↔ x.val∈lat 8 2 2) ∧
      Nonempty (A ⧸ I ≃+* ZMod 8) ∧ ¬I.IsPrime ∧
      lat 8 2 2/lat 8 2 2=lat 1 2 2 ∧ lat 1 2 2/lat 8 2 2=lat 1 1 (1/2) ∧
      lat 8 2 2*lat 1 1 (1/2)=lat 2 2 2 ∧ lat 2 2 2<lat 1 2 2 ∧
      ∀ J : Submodule ℤ K, lat 8 2 2*J≠lat 1 2 2 := by
  have LT : L t 2 2 2 < L t 1 2 2 := by
    refine lt_of_le_of_ne ?_ ?_
    · rintro _ ⟨a,b,c,rfl⟩; exact ⟨2*a,b,c,by push_cast; ring_nf⟩
    · intro eq; have H : v t 1 0 0∈L t 1 2 2 := ⟨1,0,0,by norm_num⟩
      rw [← eq,memV t e E] at H; obtain ⟨a,b,c,V,_,_⟩ := H
      have : (1:ℤ)=2*a := by exact_mod_cast V
      omega
  obtain ⟨q,np⟩ := quotient t h e E; obtain ⟨m,d⟩ := colons t h e E
  refine ⟨O t h,B t h,L t,?_,fun _ ↦ Iff.rfl,fun _ ↦ Iff.rfl,q,np,m,d,product t h,LT,?_⟩
  · intro a b c u; change (∃ x y z : ℤ, u=v t (a*x) (b*y) (c*z)) ↔ _; simp [v]
  · intro J H; have le : J≤L t 1 2 2/L t 8 2 2 := by
      intro x hx y hy; rw [← H,mul_comm x y]; exact Submodule.mul_mem_mul hy hx
    rw [d] at le; have W := mul_le_mul_right le (L t 8 2 2)
    rw [H,product t h] at W; exact LT.not_ge W

end MetaMathlibExt
