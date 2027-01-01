/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.Rat.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace TwoEighthFields
open QuadraticAlgebra WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
private lemma restrictSq {F : Type*} [Field F] [CharZero F] (d c : F)
    (h : IsSquare (algebraMap F (QuadraticAlgebra F d 0) c)) : IsSquare c ∨ IsSquare (c*d) := by
  obtain ⟨⟨x,y⟩,e⟩ := h; have re := congrArg QuadraticAlgebra.re e
  have im := congrArg QuadraticAlgebra.im e
  change c=x*x+d*y*y at re; change 0=x*y+y*x+0*y*y at im
  have z : x*y=0 := by linear_combination -im/2
  rcases mul_eq_zero.mp z with e|e
  · right; exact ⟨d*y,by rw [re,e]; ring⟩
  · left; exact ⟨x,by rw [re,e]; ring⟩
public abbrev H := QuadraticAlgebra ℚ 10 0
public local instance hField : Fact (∀ t : ℚ,t^2≠10+0*t) := ⟨fun t e => (by decide +kernel :
    ¬IsSquare (10:ℚ)) ⟨t,by simpa [sq] using e.symm⟩⟩
public abbrev L := QuadraticAlgebra H 6 0
public local instance lField : Fact (∀ t : H,t^2≠6+0*t) := ⟨by
  intro t e; have z : IsSquare (algebraMap ℚ H 6) := ⟨t,by simpa [sq] using e.symm⟩
  exact (by decide +kernel : ¬(IsSquare (6:ℚ) ∨ IsSquare ((6:ℚ)*10))) (restrictSq _ _ z)⟩
public abbrev M := QuadraticAlgebra ℚ 5 0
public local instance mField : Fact (∀ t : ℚ,t^2≠5+0*t) := ⟨fun t e => (by decide +kernel :
    ¬IsSquare (5:ℚ)) ⟨t,by simpa [sq] using e.symm⟩⟩
public def W {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve R := ⟨0,-(a+b),0,a*b,0⟩
private def pt {K : Type*} [Field K] (a b x y : K) [(W a b).toAffine.IsElliptic]
    (h : y ^ 2 = x * (x - a) * (x - b)) : (W a b).toAffine.Point :=
      .some x y <| equation_iff_nonsingular.mp ((equation_iff ..).mpr (by
  change y^2+0*x*y+0*y=x^3+(-(a+b))*x^2+(a*b)*x+0; linear_combination h))
private def xy {K : Type*} [Field K] {a b : K} : (W a b).toAffine.Point → Option
    (K×K) | .zero => none | .some x y _ => some (x,y)
private lemma two {K : Type*} [Field K] [CharZero K] [DecidableEq K] {a b : K} (P :
    (W a b).toAffine.Point) (h : 2 • P = 0) : xy P ∈ ({none, some (0, 0), some (a, 0), some (b,
      0)}:Finset (Option (K×K))) := by
  cases P with
  | zero => simp [xy]
  | some x y n =>
    have yy : y=0 := by
      by_contra z; have ny : y≠(W a b).toAffine.negY x y := by
        change y≠ -y-0*x-0; intro e; exact z (by linear_combination e/2)
      rw [two_nsmul,Point.add_self_of_Y_ne ny] at h; exact Point.some_ne_zero _ h
    have zz := (equation_iff ..).mp n.1; change y^2+0*x*y+0*y=x^3+(-(a+b))*x^2+(a*b)*x+0 at zz
    have roots : x*(x-a)*(x-b)=0 := by rw [yy] at zz; linear_combination -zz
    simp only [mul_eq_zero,sub_eq_zero] at roots; rcases roots with (p|p)|p <;> simp [xy,p,yy]
private lemma xyInj {K : Type*} [Field K] {a b : K} : Function.Injective (xy (a:=a) (b:=b)) := by
  rintro (_|⟨x,y,h⟩) (_|⟨u,v,k⟩) e <;> simp_all [xy]
private lemma ofXY {K : Type*} [Field K] {a b x y : K} {P : (W a b).toAffine.Point}
    (h : xy P = some (x, y)) : ∃ n, P = .some x y n := by
  cases P with
  | zero => simp [xy] at h
  | some u v n => simp only [xy,Option.some.injEq,Prod.mk.injEq] at h; obtain ⟨rfl,rfl⟩ := h
                  exact ⟨n,rfl⟩
namespace Plus
public abbrev E := (W (16:L) (25)).toAffine
private local instance smooth : E.IsElliptic := (isElliptic_iff _).mpr
    (isUnit_iff_ne_zero.mpr (by decide +kernel))
public def coords : Fin 4→L×L := ![(⟨⟨40,-6⟩,⟨-10,4⟩⟩,⟨⟨240,-78⟩,⟨-110,32⟩⟩),
    (⟨⟨40,-6⟩,⟨10,-4⟩⟩,⟨⟨240,-78⟩,⟨110,-32⟩⟩),
    (⟨⟨40,6⟩,⟨-10,-4⟩⟩,⟨⟨240,78⟩,⟨-110,-32⟩⟩),
    (⟨⟨40,6⟩,⟨10,4⟩⟩,⟨⟨240,78⟩,⟨110,32⟩⟩)]
private lemma valid : ∀ i, (coords i).2^2=(coords i).1*((coords i).1-(16))*((coords i).1-(25)) := by
  decide +kernel
public def half (i : Fin 4) := pt (16:L) (25) (coords i).1 (coords i).2 (valid i)
public def P := pt (16:L) (25) 40 120 (by decide +kernel)
public def kernel : Fin 4→E.Point := ![0,pt _ _ 0 0 (by decide +kernel),pt _ _ (16) 0
    (by decide +kernel),pt _ _ (25) 0 (by decide +kernel)]
private lemma all (Q : E.Point) : 2 • Q=P ↔ ∃ i,Q=half i := by
  constructor
  · intro h; let U:=Q-half 0
    have z : 2 • U=0 := by dsimp [U]; rw [nsmul_sub,h,show 2 • half 0=P by decide +kernel,sub_self]
    have cu:=two U z; simp only [Finset.mem_insert,Finset.mem_singleton] at cu
    have known : ∃ i,U=kernel i := by
      rcases cu with c|c|c|c
      · exact ⟨0,xyInj c⟩
      · exact ⟨1,xyInj c⟩
      · exact ⟨2,xyInj c⟩
      · exact ⟨3,xyInj c⟩
    obtain ⟨j,hj⟩ := known; obtain ⟨i,hi⟩ := (by decide +kernel : ∀ j,∃ i,kernel j+half 0=half i) j
    refine ⟨i,?_⟩; rw [←hi,←hj,sub_add_cancel]
  · rintro ⟨i,rfl⟩; exact (by decide +kernel : ∀ i,2 • half i=P) i
private def coeffs : Fin 4 → Fin 4 → Fin 4 → ℚ := ![![![1,0,0,0],![-20/3,67/60,-1/30,1/4800],
    ![56/9,-5/4,1/20,-1/2880],![-40/9,-6/5,3/40,-1/1800]],
    ![![1,0,0,0],![-20/3,67/60,-1/30,1/4800],![-56/9,5/4,-1/20,1/2880],![40/9,6/5,-3/40,1/1800]],
    ![![1,0,0,0],![20/3,-67/60,1/30,-1/4800],![56/9,-5/4,1/20,-1/2880],![40/9,6/5,-3/40,1/1800]],
    ![![1,0,0,0],![20/3,-67/60,1/30,-1/4800],![-56/9,5/4,-1/20,1/2880],![-40/9,-6/5,3/40,-1/1800]]]
private def std : Fin 4 → L := ![⟨⟨1,0⟩,⟨0,0⟩⟩,⟨⟨0,1⟩,⟨0,0⟩⟩,⟨⟨0,0⟩,⟨1,0⟩⟩,⟨⟨0,0⟩,⟨0,1⟩⟩]
private lemma idBasis : ∀ i j, ∑ n : Fin 4,(algebraMap ℚ L (coeffs i j n))*(coords
    i).1^n.val=std j := by decide +kernel
private lemma generate (i : Fin 4) : Algebra.adjoin ℚ ({(coords i).1}:Set L)=⊤ := by
  let S:=Algebra.adjoin ℚ ({(coords i).1}:Set L); have hx : (coords i).1∈S :=
    Algebra.subset_adjoin (Set.mem_singleton _)
  have basis (j : Fin 4) : std j∈S := by
    rw [←idBasis i j]
    exact Subalgebra.sum_mem _ (fun n _ => S.mul_mem (S.algebraMap_mem _) (S.pow_mem hx _))
  apply top_unique; intro z _; change z∈S
  let cs : Fin 4→ℚ := ![z.re.re,z.re.im,z.im.re,z.im.im]
  have eq : ∑ j : Fin 4,(algebraMap ℚ L (cs j))*std j=z := by
    ext <;> simp [cs,std,Fin.sum_univ_succ,IsScalarTower.algebraMap_apply ℚ H L]
  rw [←eq]; exact S.sum_mem (fun j _ => S.mul_mem (S.algebraMap_mem _) (basis j))
public def polynomial (x : L) := x^4+(-160)*x^3+(5760)*x^2+(-64000)*x+(160000)
end Plus
namespace Minus
public abbrev E := (W (-16:M) (-25)).toAffine
private local instance smooth : E.IsElliptic := (isElliptic_iff _).mpr
    (isUnit_iff_ne_zero.mpr (by decide +kernel))
public def coords : Fin 4→M×M := ![(⟨-10,-6⟩,⟨-30,6⟩),
    (⟨50,-30⟩,⟨750,-330⟩),
    (⟨-10,6⟩,⟨-30,-6⟩),
    (⟨50,30⟩,⟨750,330⟩)]
private lemma valid : ∀ i, (coords i).2^2=(coords i).1*((coords i).1-(-16))*((coords
    i).1-(-25)) := by
  decide +kernel
public def half (i : Fin 4) := pt (-16:M) (-25) (coords i).1 (coords i).2 (valid i)
public def P := pt (-16:M) (-25) 20 180 (by decide +kernel)
public def kernel : Fin 4→E.Point := ![0,pt _ _ 0 0 (by decide +kernel),pt _ _ (-16) 0
    (by decide +kernel),pt _ _ (-25) 0 (by decide +kernel)]
private lemma all (Q : E.Point) : 2 • Q=P ↔ ∃ i,Q=half i := by
  constructor
  · intro h; let U:=Q-half 0
    have z : 2 • U=0 := by dsimp [U]; rw [nsmul_sub,h,show 2 • half 0=P by decide +kernel,sub_self]
    have cu:=two U z; simp only [Finset.mem_insert,Finset.mem_singleton] at cu
    have known : ∃ i,U=kernel i := by
      rcases cu with c|c|c|c
      · exact ⟨0,xyInj c⟩
      · exact ⟨1,xyInj c⟩
      · exact ⟨2,xyInj c⟩
      · exact ⟨3,xyInj c⟩
    obtain ⟨j,hj⟩ := known; obtain ⟨i,hi⟩ := (by decide +kernel : ∀ j,∃ i,kernel j+half 0=half i) j
    refine ⟨i,?_⟩; rw [←hi,←hj,sub_add_cancel]
  · rintro ⟨i,rfl⟩; exact (by decide +kernel : ∀ i,2 • half i=P) i
private def coeffs : Fin 4 → Fin 2 → Fin 2 → ℚ := ![![![1,0],![-5/3,-1/6]],
    ![![1,0],![5/3,-1/30]],
    ![![1,0],![5/3,1/6]],
    ![![1,0],![-5/3,1/30]]]
private def std : Fin 2 → M := ![⟨1,0⟩,⟨0,1⟩]
private lemma idBasis : ∀ i j, ∑ n : Fin 2,(algebraMap ℚ M (coeffs i j n))*(coords
    i).1^n.val=std j := by decide +kernel
private lemma generate (i : Fin 4) : Algebra.adjoin ℚ ({(coords i).1}:Set M)=⊤ := by
  let S:=Algebra.adjoin ℚ ({(coords i).1}:Set M); have hx : (coords i).1∈S :=
    Algebra.subset_adjoin (Set.mem_singleton _)
  have basis (j : Fin 2) : std j∈S := by
    rw [←idBasis i j]
    exact Subalgebra.sum_mem _ (fun n _ => S.mul_mem (S.algebraMap_mem _) (S.pow_mem hx _))
  apply top_unique; intro z _; change z∈S
  let cs : Fin 2→ℚ := ![z.re,z.im]
  have eq : ∑ j : Fin 2,(algebraMap ℚ M (cs j))*std j=z := by
    ext <;> simp [cs,std,Fin.sum_univ_succ]
  rw [←eq]; exact S.sum_mem (fun j _ => S.mul_mem (S.algebraMap_mem _) (basis j))
public def polynomial (x : M) := x^4+(-80)*x^3+(-4080)*x^2+(-32000)*x+(160000)
end Minus
end
end TwoEighthFields
open TwoEighthFields
attribute [local instance] TwoEighthFields.hField TwoEighthFields.lField TwoEighthFields.mField

/-- **Two distinct halving fields for fourth-torsion points on a pair of twists.**
At b=2 the squared Legendre parameter ((b²+1)/(2b))² gives E₊: y²=x(x−16)(x−25) and
its negative twist E₋: y²=x(x+16)(x+25). On E₊, P=(40,120) doubles to (25,0). Its four
halves are conjugate under the two independent changes of sign on √10 and √6. One is
(40−6√10−10√6+8√15,240−78√10−110√6+64√15). Their abscissas satisfy
x⁴−160x³+5760x²−64000x+160000=0 and each generates the full degree-four field ℚ(√10,√6).
On E₋, Q=(20,180) doubles to (0,0). Its halves are (−10±6√5,−30∓6√5) and
(50±30√5,750±330√5), two conjugate pairs in ℚ(√5). Their abscissas have equation
(x²+20x−80)(x²−100x−2000)=0 and each generates the quadratic field. All eight signed
points have exact order eight. The four halves on each curve differ by its full two-torsion.

Source: A. Silverberg, *The distribution of ranks in families of quadratic twists of elliptic
  curves*,
[p. 4, the squared Legendre parameter](https://webapps.math.uci.edu/~asilverb/bibliography/rkdist.pdf#page=4). -/
public theorem two_distinct_halving_fields_for_fourth_torsion_points_on_a_pair_of_twists :
    (∀ Q : Plus.E.Point,2 • Q=Plus.P ↔ ∃ i,Q=Plus.half i) ∧
    (∀ Q : Minus.E.Point,2 • Q=Minus.P ↔ ∃ i,Q=Minus.half i) ∧
    (∃ n,2 • Plus.P=.some 25 0 n) ∧ (∃ n,2 • Minus.P=.some 0 0 n) ∧
    (∀ i,8 • Plus.half i=0 ∧ 4 • Plus.half i≠0 ∧ 8 • Minus.half i=0 ∧ 4 • Minus.half i≠0) ∧
    (∀ i,Plus.polynomial (Plus.coords i).1=0 ∧ Minus.polynomial (Minus.coords i).1=0) ∧
    (∀ i,Algebra.adjoin ℚ ({(Plus.coords i).1}:Set L)=⊤) ∧
    (∀ i,Algebra.adjoin ℚ ({(Minus.coords i).1}:Set M)=⊤) ∧
    Module.finrank ℚ L=4 ∧ Module.finrank ℚ M=2 := by
  exact ⟨Plus.all,Minus.all,ofXY (by decide +kernel),ofXY (by decide +kernel),by decide +kernel,
    by decide +kernel,Plus.generate,Minus.generate,by rw [←Module.finrank_mul_finrank ℚ H L,
      QuadraticAlgebra.finrank_eq_two,QuadraticAlgebra.finrank_eq_two],
        QuadraticAlgebra.finrank_eq_two ..⟩
end MetaMathlibExt
