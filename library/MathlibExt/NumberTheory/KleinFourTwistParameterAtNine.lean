/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace NineParameter
open Polynomial
noncomputable section
public def A {K : Type*} [CommRing K] (x y : K) := -2119936*y^4 -995904*x*y^3 -175688*x^2*y^2
    -13680*x^3*y -400*x^4
public def B {K : Type*} [CommRing K] (x y : K) := 397488*y^4 -10920*x^2*y^2 +75*x^4
public abbrev V (K : Type*) := K×K
public def cross {K : Type*} [CommRing K] (a b : V K) := a.1*b.2-a.2*b.1
public def param {K : Type*} [CommRing K] (z : V K) := (A z.1 z.2,B z.1 z.2)
public def images {K : Type*} [CommRing K] (z : V K) : Fin 4→V K :=
  ![z,(364*z.2,5*z.1),(-40*z.1-364*z.2,5*z.1+40*z.2),(-91*z.1-728*z.2,10*z.1+91*z.2)]
private lemma sameFiber {K : Type*} [Field K] [CharZero K] (v w : V K) :
    cross (param v) (param w)=0 ↔ ∃ i : Fin 4,cross w (images v i)=0 := by
  have e : (1)*cross (param v) (param w)=(-4104)*cross w (images v 0)*cross w
    (images v 1)*cross w (images v 2)*cross w (images v 3) := by
    cases v; cases w; dsimp [param,cross,images,A,B]; ring
  rw [one_mul] at e; rw [e]
  norm_num [Fin.exists_fin_succ,mul_eq_zero,or_assoc]
private lemma xorTable : ∀ i j : Fin 4, Fin.xor i j=(![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,
    0]]:Fin 4→Fin 4→Fin 4) i j := by decide
private lemma comp {K : Type*} [CommRing K] (v : V K) (i j : Fin 4) :
    cross (images (images v i) j) (images v (Fin.xor i j))=0 := by
  rw [xorTable]
  rcases v with ⟨x,y⟩; fin_cases i <;> fin_cases j <;> dsimp [images,cross] <;> ring
public def G (T : ℚ[X]) := A T 1*(A T 1-B T 1)*(11*A T 1+8*B T 1)
private def f0 (x : ℚ[X]) := -2119936 -995904*x -175688*x^2 -13680*x^3 -400*x^4
private def d0 (x : ℚ[X]) := -995904 -351376*x -41040*x^2 -1600*x^3
private lemma der0 : derivative (f0 X)=d0 X := by
  unfold f0 d0
  simp only [derivative_sub,derivative_mul,derivative_neg,derivative_ofNat,derivative_X_pow,
    derivative_X,Nat.reduceSub,Nat.cast_ofNat,C_ofNat]; ring
private def f1 (x : ℚ[X]) := -2517424 -995904*x -164768*x^2 -13680*x^3 -475*x^4
private def d1 (x : ℚ[X]) := -995904 -329536*x -41040*x^2 -1900*x^3
private lemma der1 : derivative (f1 X)=d1 X := by
  unfold f1 d1
  simp only [derivative_sub,derivative_mul,derivative_neg,derivative_ofNat,derivative_X_pow,
    derivative_X,Nat.reduceSub,Nat.cast_ofNat,C_ofNat]; ring
private def f2 (x : ℚ[X]) := -20139392 -10954944*x -2019928*x^2 -150480*x^3 -3800*x^4
private def d2 (x : ℚ[X]) := -10954944 -4039856*x -451440*x^2 -15200*x^3
private lemma der2 : derivative (f2 X)=d2 X := by
  unfold f2 d2
  simp only [derivative_sub,derivative_mul,derivative_neg,derivative_ofNat,derivative_X_pow,
    derivative_X,Nat.reduceSub,Nat.cast_ofNat,C_ofNat]; ring
private def us0 (x : ℚ[X]) := 5643342 +804430*x +34200*x^2
private def vs0 (x : ℚ[X]) := -11968684 -3132891*x -274210*x^2 -8550*x^3
private lemma s0 : IsCoprime (f0 X) (d0 X) := by
  let r:=(-43863595776:ℚ); have n : r≠0 := by decide +kernel
  have e : us0 X*f0 X+vs0 X*d0 X=C r := by
    unfold us0 vs0 f0 d0; dsimp [r]; norm_num [map_ofNat]; ring
  refine ⟨C r⁻¹*us0 X,C r⁻¹*vs0 X,?_⟩
  rw [mul_assoc,mul_assoc,←mul_add,e,←map_mul,inv_mul_cancel₀ n,map_one]
private def us1 (x : ℚ[X]) := 3071554416 +683793040*x +54860400*x^2
private def vs1 (x : ℚ[X]) := -7723202032 -2244490668*x -269696980*x^2 -13715100*x^3
private lemma s1 : IsCoprime (f1 X) (d1 X) := by
  let r:=(-40837007667456:ℚ); have n : r≠0 := by decide +kernel
  have e : us1 X*f1 X+vs1 X*d1 X=C r := by
    unfold us1 vs1 f1 d1; dsimp [r]; norm_num [map_ofNat]; ring
  refine ⟨C r⁻¹*us1 X,C r⁻¹*vs1 X,?_⟩
  rw [mul_assoc,mul_assoc,←mul_add,e,←map_mul,inv_mul_cancel₀ n,map_one]
private def us2 (x : ℚ[X]) := -8657889424098750 -1925227060918750*x -87993573187500*x^2
private def vs2 (x : ℚ[X]) := 15969951786197500 +6307954721161875*x +699090858868750*x^2
    +21998393296875*x^3
private lemma s2 : IsCoprime (f2 X) (d2 X) := by
  let r:=(-585298495914612480000:ℚ); have n : r≠0 := by decide +kernel
  have e : us2 X*f2 X+vs2 X*d2 X=C r := by
    unfold us2 vs2 f2 d2; dsimp [r]; norm_num [map_ofNat]; ring
  refine ⟨C r⁻¹*us2 X,C r⁻¹*vs2 X,?_⟩
  rw [mul_assoc,mul_assoc,←mul_add,e,←map_mul,inv_mul_cancel₀ n,map_one]
private def uc01 (x : ℚ[X]) := 70968861366048 +17951284670840*x +2003388346575*x^2 +86726768250*x^3
private def vc01 (x : ℚ[X]) := -59604185654568 -19612786967840*x -2081442438000*x^2 -73033068000*x^3
private lemma c01 : IsCoprime (f0 X) (f1 X) := by
  let r:=(-400436621629140096:ℚ); have n : r≠0 := by decide +kernel
  have e : uc01 X*f0 X+vc01 X*f1 X=C r := by
    unfold uc01 vc01 f0 f1; dsimp [r]; norm_num [map_ofNat]; ring
  refine ⟨C r⁻¹*uc01 X,C r⁻¹*vc01 X,?_⟩
  rw [mul_assoc,mul_assoc,←mul_add,e,←map_mul,inv_mul_cancel₀ n,map_one]
private def uc02 (x : ℚ[X]) := -70591079563551 -28629084377780*x -2940037443675*x^2 -86726768250*x^3
private def vc02 (x : ℚ[X]) := 7450523206821 +2451598370980*x +260180304750*x^2 +9129133500*x^3
private lemma c02 : IsCoprime (f0 X) (f2 X) := by
  let r:=(-400436621629140096:ℚ); have n : r≠0 := by decide +kernel
  have e : uc02 X*f0 X+vc02 X*f2 X=C r := by
    unfold uc02 vc02 f0 f2; dsimp [r]; norm_num [map_ofNat]; ring
  refine ⟨C r⁻¹*uc02 X,C r⁻¹*vc02 X,?_⟩
  rw [mul_assoc,mul_assoc,←mul_add,e,←map_mul,inv_mul_cancel₀ n,map_one]
private def uc12 (x : ℚ[X]) := -29722559816232 -12054351316960*x -1237910502600*x^2 -36516534000*x^3
private def vc12 (x : ℚ[X]) := 3735203229792 +944804456360*x +105441491925*x^2 +4564566750*x^3
private lemma c12 : IsCoprime (f1 X) (f2 X) := by
  let r:=(-400436621629140096:ℚ); have n : r≠0 := by decide +kernel
  have e : uc12 X*f1 X+vc12 X*f2 X=C r := by
    unfold uc12 vc12 f1 f2; dsimp [r]; norm_num [map_ofNat]; ring
  refine ⟨C r⁻¹*uc12 X,C r⁻¹*vc12 X,?_⟩
  rw [mul_assoc,mul_assoc,←mul_add,e,←map_mul,inv_mul_cancel₀ n,map_one]
private lemma sep : Squarefree (G X) := by
  have eq : G X=f0 X*f1 X*f2 X := by unfold G A B f0 f1 f2; ring
  rw [eq]; apply Separable.squarefree
  exact (((separable_def _).mpr (der0 ▸ s0)).mul ((separable_def _).mpr (der1 ▸ s1)) c01).mul
    ((separable_def _).mpr (der2 ▸ s2)) (c02.mul_left c12)
private lemma ds : (G X).natDegree=12 := by unfold G A B; compute_degree!
end
end NineParameter
open NineParameter Polynomial

/-- **Four symmetries and three branch fibers of a quadratic-twist parameter.**
Take a=3, η=9 and k=364/5. The twist parameter is t=A/B, where
A=−400u⁴−13680u³−175688u²−995904u−2119936 and B=75(u²−k)². Two projective points have
the same parameter precisely when one is the image of the other under the identity, k/u,
or (ru−k)/(u−r) with r=−8 or −91/10. The transformations form a Klein four group.
This exhausts the symmetries: the same fiber identity holds at an indeterminate over ℚ.

The three branch values are ∞, 11/30 and −88/273. Each has two double preimages:
A−11B/30=−855(u²+16u+k)²/2 and A+88B/273=−34200(u²+91u/5+k)²/91.
The six fixed points of the three involutions account for the ramification. Over
−3305608/386643 the four rational points are 1, 364/5, −404/45 and −819/101.
For f(t)=t(t−1)(t+8/11) the polynomial A(A−B)(11A+8B) is squarefree of degree twelve:
the smooth projective double cover given by y²=f(A(u,1)/B(u,1)) over an algebraic closure of ℚ has
twelve distinct branch points and genus five by the hyperelliptic genus formula.

Source: K. Rubin and A. Silverberg, *Twists of elliptic curves of rank at least four*,
[Theorems 3.2 and 3.5, pp. 5–8](https://webapps.math.uci.edu/~asilverb/bibliography/rankfour.pdf#page=5). -/
public theorem four_symmetries_and_three_branch_fibers_of_a_quadratic_twist_parameter :
    (∀ (K : Type) [Field K] [CharZero K] (v w : V K), cross (param v) (param w)=0 ↔ ∃ i,
      cross w (images v i)=0) ∧
    (∀ (K : Type) [CommRing K] (v : V K) (i j : Fin 4), cross (images (images v i) j)
      (images v (Fin.xor i j))=0) ∧
    (∀ z : ℚ,B z 1=75*(z^2-364/5)^2 ∧ A z 1-11/30*B z 1= -855/2*(z^2+16*z+364/5)^2 ∧
      A z 1+88/273*B z 1= -34200/91*(z^2+91*z/5+364/5)^2) ∧
    (∀ z : ℚ,A z 1=(-3305608/386643)*B z 1 ↔ z=1 ∨ z=364/5 ∨ z= -404/45 ∨ z= -819/101) ∧
    (G X).natDegree=12 ∧ Squarefree (G X) := by
  refine ⟨fun _ _ _ => sameFiber,fun _ _ => comp,?_,?_,ds,sep⟩
  · intro z; unfold A B; refine ⟨?_,?_,?_⟩ <;> ring
  · intro z
    have e : A z 1-(-3305608/386643)*B z
      1=(-400+3305608/386643*75)*(z-1)*(z-364/5)*(z+404/45)*(z+819/101) := by unfold A B; ring
    rw [←sub_eq_zero,e]; norm_num [mul_eq_zero,sub_eq_zero,or_assoc,add_eq_zero_iff_eq_neg]
end MetaMathlibExt
