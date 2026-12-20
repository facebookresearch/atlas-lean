/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.Data.Fin.VecNotation
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.Tactic

/-! # Power orders of the root-of-unity twists in the splitting field of the cube root of three -/

namespace MetaMathlibExt
open Polynomial NumberField Matrix Module
open scoped NumberField

set_option maxRecDepth 4000
private lemma matrixOfColumns {K : Type*} [Field K]
    (e : Basis (Fin 6) ℤ (𝓞 K)) (z : Fin 6 → 𝓞 K) (M : Matrix (Fin 6) (Fin 6) ℤ)
    (h : ∀ j : Fin 6, z j = ∑ i, (M i j : 𝓞 K) * e i) : e.toMatrix z=M := by
  ext i j; rw [Basis.toMatrix_apply,h]; simp only [← zsmul_eq_mul,map_sum,map_smul,Basis.repr_self]
  simp [Finsupp.single_apply]
private lemma profile {K : Type*} [Field K] [NumberField K] (e : Basis (Fin 6) ℤ (𝓞 K))
    (u : 𝓞 K) (f : ℤ[X]) (mon : f.Monic) (deg : f.natDegree = 6) (ann : aeval u f = 0)
    (M : Matrix (Fin 6) (Fin 6) ℤ) (ne : M.det ≠ 0)
    (eq : ∀ j : Fin 6, u^j.val=∑ i, (M i j:𝓞 K)*e i) :
    minpoly ℚ (u:K)=f.map (algebraMap ℤ ℚ) ∧
    (Algebra.adjoin ℤ {u}).toSubring.toAddSubgroup.index=M.det.natAbs ∧
    Algebra.discr ℤ (fun j : Fin 6 ↦ u^j.val)=M.det^2*NumberField.discr K := by
  let b := e.localizationLocalization ℚ (nonZeroDivisors ℤ) K
  let z (j : Fin 6) := (u:K)^j.val
  have m := matrixOfColumns e _ M eq
  have detm : b.toMatrix z=(algebraMap ℤ ℚ).mapMatrix M := by
    ext i j; rw [Basis.toMatrix_apply]; dsimp only [z,b]
    rw [show (u:K)^j.val=algebraMap (𝓞 K) K (u^j.val) by simp [RingOfIntegers.coe_eq_algebraMap],
      Basis.localizationLocalization_repr_algebraMap]
    exact congrArg (algebraMap ℤ ℚ) (congrFun (congrFun m i) j)
  have U : IsUnit (b.det z) := by
    rw [Basis.det_apply,detm,← RingHom.map_det]
    apply isUnit_iff_ne_zero.mpr; change (M.det:ℚ) ≠ 0; exact_mod_cast ne
  obtain ⟨I,S⟩ := b.is_basis_iff_det.mpr U
  let pb : PowerBasis ℚ K := ⟨(u:K),6,Basis.mk I S.ge,fun i ↦ Basis.mk_apply ..⟩
  have nd : (minpoly ℚ (u:K)).natDegree=6 := pb.natDegree_minpoly
  have Q := (minpoly.unique_of_degree_le_degree_minpoly ℚ (u:K) (mon.map (algebraMap ℤ ℚ)) (by
    rw [aeval_map_algebraMap]; change aeval ((IsScalarTower.toAlgHom ℤ (𝓞 K) K) u) f=0
    rw [aeval_algHom_apply,ann,map_zero]) (by
    rw [degree_eq_natDegree (mon.map _).ne_zero,degree_eq_natDegree (minpoly.ne_zero
      (Algebra.IsIntegral.isIntegral _)),
      mon.natDegree_map,deg,nd])).symm
  have J := minpoly.isIntegrallyClosed_eq_field_fractions ℚ K u.isIntegral
  have Z : minpoly ℤ u=f := Polynomial.map_injective _ (Int.cast_injective (α:=ℚ)) (J.symm.trans Q)
  let pp := Algebra.adjoin.powerBasis' u.isIntegral
  have dim : pp.dim=6 := (Algebra.adjoin.powerBasis'_dim u.isIntegral).trans (Z ▸ deg)
  let c := pp.basis.reindex (finCongr dim)
  have V (i : Fin 6) : (c i:𝓞 K)=u^i.val := by
    rw [Basis.reindex_apply,PowerBasis.basis_eq_pow,show pp.gen=⟨u,Algebra.subset_adjoin
      (Set.mem_singleton _)⟩ from
      Algebra.adjoin.powerBasis'_gen u.isIntegral]; rfl
  refine ⟨Q,?_,?_⟩
  · rw [AddSubgroup.index_eq_natAbs_det e _ c,Basis.det_apply]; congr 2; exact (congrArg
    e.toMatrix (funext V)).trans m
  · have D := Algebra.discr_of_matrix_vecMul (A:=ℤ) (B:=𝓞 K) e (e.toMatrix (fun i : Fin 6 ↦
    u^i.val))
    rwa [e.toMatrix_map_vecMul,m,NumberField.discr_eq_discr] at D
private lemma baseDiscr {K : Type*} [Field K] [NumberField K] (x y : 𝓞 K)
    (A : x ^ 3 = 3) (B : y ^ 2 + x ^ 2 * y + x = 0) (e : Basis (Fin 6) ℤ (𝓞 K))
    (E : ⇑e = ![1, x, x ^ 2, y, x * y, x ^ 2 * y]) : NumberField.discr K= -3^11 := by
  let mx : Matrix (Fin 6) (Fin 6) ℤ := !![0,0,3,0,0,0;
      1,0,0,0,0,0;
      0,1,0,0,0,0;
      0,0,0,0,0,3;
      0,0,0,1,0,0;
      0,0,0,0,1,0]
  have xM : Algebra.leftMulMatrix e x=mx := by
    have V (j : Fin 6) : x*e j=∑ i, (mx i j:𝓞 K)*e i := by
      rw [E]; fin_cases j <;> norm_num [mx,Fin.sum_univ_succ] <;>
        first | linear_combination A | linear_combination y*A | ring
    ext i j; exact (Algebra.leftMulMatrix_eq_repr_mul e x i j).trans
      (congrFun (congrFun (matrixOfColumns e (fun j ↦ x*e j) mx V) i) j)
  let my : Matrix (Fin 6) (Fin 6) ℤ := !![0,0,0,0,0,-3;
      0,0,0,-1,0,0;
      0,0,0,0,-1,0;
      1,0,0,0,-3,0;
      0,1,0,0,0,-3;
      0,0,1,-1,0,0]
  have yM : Algebra.leftMulMatrix e y=my := by
    have V (j : Fin 6) : y*e j=∑ i, (my i j:𝓞 K)*e i := by
      rw [E]; fin_cases j <;> norm_num [my,Fin.sum_univ_succ] <;>
        first | linear_combination B | linear_combination -y*A+x*B
              | linear_combination (-1-x*y)*A+x^2*B | ring
    ext i j; exact (Algebra.leftMulMatrix_eq_repr_mul e y i j).trans
      (congrFun (congrFun (matrixOfColumns e (fun j ↦ y*e j) my V) i) j)
  let m : Fin 6 → Matrix (Fin 6) (Fin 6) ℤ := ![1,mx,mx^2,my,mx*my,mx^2*my]
  have L (i : Fin 6) : Algebra.leftMulMatrix e (e i)=m i := by
    rw [E]; fin_cases i <;> simp [m,xM,yM]
  have H : Algebra.traceMatrix ℤ e=Matrix.of (fun i j ↦ (m i*m j).trace) := by
    ext i j; rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,Algebra.trace_eq_matrix_trace e,
      map_mul,L,L]; rfl
  let g : Matrix (Fin 6) (Fin 6) ℤ := !![6,0,0,0,-9,0;
      0,0,18,-9,0,0;
      0,18,0,0,0,-27;
      0,-9,0,0,0,9;
      -9,0,0,0,9,0;
      0,0,-27,9,0,0]
  have J : Matrix.of (fun i j ↦ (m i*m j).trace)=g := by
    ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  rw [← NumberField.discr_eq_discr K e,Algebra.discr_def,H,J]; decide +kernel
private abbrev first {R : Type*} [Ring R] (t : R) := 1 + 3*t + 15*t^2 + 10*t^3 + 15*t^4 + 3*t^5
  + t^6
private lemma firstData {R : Type*} [CommRing R] (x y : R)
    (A : x ^ 3 = 3) (B : y ^ 2 + x ^ 2 * y + x = 0) :
    let u := 1 + x + x^2 + 2*y + x*y + x^2*y; let v : Fin 6 → R := ![1,x,x^2,y,x*y,x^2*y]
    let M : Matrix (Fin 6) (Fin 6) ℤ := !![1,1,-8,1,97,-242;
      0,1,-5,0,67,-167;
      0,1,-4,0,47,-116;
      0,2,-5,-12,86,-59;
      0,1,-3,-8,59,-41;
      0,1,-2,-6,41,-28]
    first u=0 ∧ (∀ j : Fin 6, u^j.val=∑ i, (M i j:R)*v i) ∧ M.det.natAbs=256 := by
  let u := 1 + x + x^2 + 2*y + x*y + x^2*y; let M : Matrix (Fin 6) (Fin 6) ℤ := !![1,1,-8,1,97,-242;
      0,1,-5,0,67,-167;
      0,1,-4,0,47,-116;
      0,2,-5,-12,86,-59;
      0,1,-3,-8,59,-41;
      0,1,-2,-6,41,-28]
  have h1 : u^1=1 + x + x^2 + 2*y + x*y + x^2*y := by
    exact pow_one u
  have h2 : u^2=- 8 - 5*x - 4*x^2 - 5*y - 3*x*y - 2*x^2*y := by
    rw [pow_succ u 1,h1]; dsimp only [u]
    linear_combination (- 3 - x - x^2 - 3*y - 3*x*y - 2*x^2*y - x^3*y)*A+(4 + 4*x + 5*x^2 +
      2*x^3 + x^4)*B
  have h3 : u^3=1 - 12*y - 8*x*y - 6*x^2*y := by
    rw [pow_succ u 2,h2]; dsimp only [u]
    linear_combination (3 + x + 2*x^2 + 3*y + 6*x*y + 5*x^2*y + 2*x^3*y)*A+(- 10 - 11*x - 12*x^2
      - 5*x^3 - 2*x^4)*B
  have h4 : u^4=97 + 67*x + 47*x^2 + 86*y + 59*x*y + 41*x^2*y := by
    rw [pow_succ u 3,h3]; dsimp only [u]
    linear_combination (32 + 14*x + 6*x^2 + 32*y + 26*x*y + 14*x^2*y + 6*x^3*y)*A+(- 24 - 28*x -
      32*x^2 - 14*x^3 - 6*x^4)*B
  have h5 : u^5=- 242 - 167*x - 116*x^2 - 59*y - 41*x*y - 28*x^2*y := by
    rw [pow_succ u 4,h4]; dsimp only [u]
    linear_combination (- 113 - 53*x - 41*x^2 - 113*y - 139*x*y - 100*x^2*y - 41*x^3*y)*A+(172 +
      204*x + 227*x^2 + 100*x^3 + 41*x^4)*B
  have h6 : u^6=- 623 - 432*x - 300*x^2 - 924*y - 640*x*y - 444*x^2*y := by
    rw [pow_succ u 5,h5]; dsimp only [u]
    linear_combination (- 127 - 47*x + 28*x^2 - 127*y + 12*x*y + 69*x^2*y + 28*x^3*y)*A+(- 118 -
      141*x - 156*x^2 - 69*x^3 - 28*x^4)*B
  refine ⟨?_,?_,?_⟩
  · dsimp only [first]; change 1 + 3*u + 15*u^2 + 10*u^3 + 15*u^4 + 3*u^5 + u^6=0; rw
    [h6,h5,h4,h3,h2]; dsimp [u]; ring
  · intro j; fin_cases j
    · change u^0=_; norm_num [M,Fin.sum_univ_succ]
    · change u^1=_; rw [h1]; norm_num [M,Fin.sum_univ_succ]; ring
    · change u^2=_; rw [h2]; norm_num [M,Fin.sum_univ_succ]; ring
    · change u^3=_; rw [h3]; norm_num [M,Fin.sum_univ_succ]; ring
    · change u^4=_; rw [h4]; norm_num [M,Fin.sum_univ_succ]; ring
    · change u^5=_; rw [h5]; norm_num [M,Fin.sum_univ_succ]; ring
  · decide +kernel
private abbrev middle {R : Type*} [Ring R] (t : R) := 1 + 3*t + 6*t^2 - 17*t^3 + 6*t^4 + 3*t^5 + t^6
private lemma middleData {R : Type*} [CommRing R] (x y : R)
    (A : x ^ 3 = 3) (B : y ^ 2 + x ^ 2 * y + x = 0) :
    let u := - 2 - 2*x - x^2 - y - x*y - x^2*y; let v : Fin 6 → R := ![1,x,x^2,y,x*y,x^2*y]
    let M : Matrix (Fin 6) (Fin 6) ℤ := !![1,-2,7,1,-80,361;
      0,-2,4,0,-56,250;
      0,-1,3,0,-39,173;
      0,-1,7,-12,-31,289;
      0,-1,5,-8,-21,201;
      0,-1,3,-6,-15,139]
    middle u=0 ∧ (∀ j : Fin 6, u^j.val=∑ i, (M i j:R)*v i) ∧ M.det.natAbs=320 := by
  let u := - 2 - 2*x - x^2 - y - x*y - x^2*y; let M : Matrix (Fin 6) (Fin 6) ℤ :=
    !![1,-2,7,1,-80,361;
      0,-2,4,0,-56,250;
      0,-1,3,0,-39,173;
      0,-1,7,-12,-31,289;
      0,-1,5,-8,-21,201;
      0,-1,3,-6,-15,139]
  have h1 : u^1=- 2 - 2*x - x^2 - y - x*y - x^2*y := by
    exact pow_one u
  have h2 : u^2=7 + 4*x + 3*x^2 + 7*y + 5*x*y + 3*x^2*y := by
    rw [pow_succ u 1,h1]; dsimp only [u]
    linear_combination (1 - x - x^2 + y - x*y - 2*x^2*y - x^3*y)*A+(1 + 2*x + 3*x^2 + 2*x^3 + x^4)*B
  have h3 : u^3=1 - 12*y - 8*x*y - 6*x^2*y := by
    rw [pow_succ u 2,h2]; dsimp only [u]
    linear_combination (5 + 5*x + 3*x^2 + 3*y + 9*x*y + 8*x^2*y + 3*x^3*y)*A+(- 7 - 12*x -
      15*x^2 - 8*x^3 - 3*x^4)*B
  have h4 : u^4=- 80 - 56*x - 39*x^2 - 31*y - 21*x*y - 15*x^2*y := by
    rw [pow_succ u 3,h3]; dsimp only [u]
    linear_combination (- 26 - 14*x - 6*x^2 - 18*y - 20*x*y - 14*x^2*y - 6*x^3*y)*A+(12 + 20*x +
      26*x^2 + 14*x^3 + 6*x^4)*B
  have h5 : u^5=361 + 250*x + 173*x^2 + 289*y + 201*x*y + 139*x^2*y := by
    rw [pow_succ u 4,h4]; dsimp only [u]
    linear_combination (67 + 3*x - 15*x^2 + 49*y - 13*x*y - 36*x^2*y - 15*x^3*y)*A+(31 + 52*x +
      67*x^2 + 36*x^3 + 15*x^4)*B
  have h6 : u^6=- 623 - 432*x - 300*x^2 - 924*y - 640*x*y - 444*x^2*y := by
    rw [pow_succ u 5,h5]; dsimp only [u]
    linear_combination (33 + 167*x + 139*x^2 + 5*y + 317*x*y + 340*x^2*y + 139*x^3*y)*A+(- 289 -
      490*x - 629*x^2 - 340*x^3 - 139*x^4)*B
  refine ⟨?_,?_,?_⟩
  · dsimp only [middle]; change 1 + 3*u + 6*u^2 - 17*u^3 + 6*u^4 + 3*u^5 + u^6=0; rw
    [h6,h5,h4,h3,h2]; dsimp [u]; ring
  · intro j; fin_cases j
    · change u^0=_; norm_num [M,Fin.sum_univ_succ]
    · change u^1=_; rw [h1]; norm_num [M,Fin.sum_univ_succ]; ring
    · change u^2=_; rw [h2]; norm_num [M,Fin.sum_univ_succ]; ring
    · change u^3=_; rw [h3]; norm_num [M,Fin.sum_univ_succ]; ring
    · change u^4=_; rw [h4]; norm_num [M,Fin.sum_univ_succ]; ring
    · change u^5=_; rw [h5]; norm_num [M,Fin.sum_univ_succ]; ring
  · decide +kernel
private abbrev last {R : Type*} [Ring R] (t : R) := 1 - 6*t + 6*t^2 + 10*t^3 + 6*t^4 - 6*t^5 + t^6
private lemma lastData {R : Type*} [CommRing R] (x y : R)
    (A : x ^ 3 = 3) (B : y ^ 2 + x ^ 2 * y + x = 0) :
    let u := 1 + x - y; let v : Fin 6 → R := ![1,x,x^2,y,x*y,x^2*y]
    let M : Matrix (Fin 6) (Fin 6) ℤ := !![1,1,1,1,-17,-119;
      0,1,1,0,-11,-83;
      0,0,1,0,-8,-57;
      0,-1,-2,-12,-55,-230;
      0,0,-2,-8,-38,-160;
      0,0,-1,-6,-26,-111]
    last u=0 ∧ (∀ j : Fin 6, u^j.val=∑ i, (M i j:R)*v i) ∧ M.det.natAbs=32 := by
  let u := 1 + x - y; let M : Matrix (Fin 6) (Fin 6) ℤ := !![1,1,1,1,-17,-119;
      0,1,1,0,-11,-83;
      0,0,1,0,-8,-57;
      0,-1,-2,-12,-55,-230;
      0,0,-2,-8,-38,-160;
      0,0,-1,-6,-26,-111]
  have h1 : u^1=1 + x - y := by
    exact pow_one u
  have h2 : u^2=1 + x + x^2 - 2*y - 2*x*y - x^2*y := by
    rw [pow_succ u 1,h1]; dsimp only [u]
    linear_combination (1)*B
  have h3 : u^3=1 - 12*y - 8*x*y - 6*x^2*y := by
    rw [pow_succ u 2,h2]; dsimp only [u]
    linear_combination (- 3*y - x*y)*A+(2 + 2*x + x^2)*B
  have h4 : u^4=- 17 - 11*x - 8*x^2 - 55*y - 38*x*y - 26*x^2*y := by
    rw [pow_succ u 3,h3]; dsimp only [u]
    linear_combination (- 6 - 14*y - 6*x*y)*A+(12 + 8*x + 6*x^2)*B
  have h5 : u^5=- 119 - 83*x - 57*x^2 - 230*y - 160*x*y - 111*x^2*y := by
    rw [pow_succ u 4,h4]; dsimp only [u]
    linear_combination (- 34 - 64*y - 26*x*y)*A+(55 + 38*x + 26*x^2)*B
  have h6 : u^6=- 623 - 432*x - 300*x^2 - 924*y - 640*x*y - 444*x^2*y := by
    rw [pow_succ u 5,h5]; dsimp only [u]
    linear_combination (- 168 - 271*y - 111*x*y)*A+(230 + 160*x + 111*x^2)*B
  refine ⟨?_,?_,?_⟩
  · dsimp only [last]; change 1 - 6*u + 6*u^2 + 10*u^3 + 6*u^4 - 6*u^5 + u^6=0; rw
    [h6,h5,h4,h3,h2]; dsimp [u]; ring
  · intro j; fin_cases j
    · change u^0=_; norm_num [M,Fin.sum_univ_succ]
    · change u^1=_; rw [h1]; norm_num [M,Fin.sum_univ_succ]; ring
    · change u^2=_; rw [h2]; norm_num [M,Fin.sum_univ_succ]; ring
    · change u^3=_; rw [h3]; norm_num [M,Fin.sum_univ_succ]; ring
    · change u^4=_; rw [h4]; norm_num [M,Fin.sum_univ_succ]; ring
    · change u^5=_; rw [h5]; norm_num [M,Fin.sum_univ_succ]; ring
  · decide +kernel

/-- **Twisting the marked sextic unit gives power orders of indices 256, 320 and 32.**
Let $K$ be a number field and let $t,\omega,\theta$ be algebraic integers of $K$ with $t^3=3$,
$\omega^2+\omega+1=0$ and $t\theta=\omega-1$. Assume that $1,t,t^2,\theta,t\theta,t^2\theta$ is a
$\mathbb{Z}$-basis of the ring of integers of $K$. Let $\varepsilon=1+t+t^2+(2+t+t^2)\theta$. Then
for $v=\varepsilon$, $\omega\varepsilon$, $\omega^2\varepsilon$ respectively:
$v$ is a unit; its minimal polynomial over $\mathbb{Q}$ is the monic sextic with coefficients
(from degree $0$ to degree $6$) $(1,3,15,10,15,3,1)$, $(1,3,6,-17,6,3,1)$, $(1,-6,6,10,6,-6,1)$;
the subring $\mathbb{Z}[v]$ has additive index $256$, $320$, $32$ in the ring of integers; the
discriminant over $\mathbb{Z}$ of $1,v,\dots,v^5$ is $-2^{16}3^{11}$, $-2^{12}3^{11}5^2$,
$-2^{10}3^{11}$; and $\mathbb{Z}[-v]=\mathbb{Z}[v]$.

Source: K. Conrad, [*The splitting field of X³−3 over ℚ*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Qw3.pdf),
pp. 3–4, Theorem 2. The exact indices and their invariance under negation are derived here. -/
public theorem
  the_three_root_of_unity_twists_of_a_sextic_unit_in_the_splitting_field_of_x_cubed_minus_three
    {K : Type*} [Field K] [NumberField K] (x w y : 𝓞 K) (A : x ^ 3 = 3)
    (W : w ^ 2 + w + 1 = 0) (Y : x * y = w - 1) (e : Basis (Fin 6) ℤ (𝓞 K))
    (E : ⇑e = ![1, x, x ^ 2, y, x * y, x ^ 2 * y]) :
    let u := 1+x+x^2+(2+x+x^2)*y; let v : Fin 3 → 𝓞 K := ![u,w*u,w^2*u]
    let f : Fin 3 → ℚ[X] :=
      ![1 + 3*X + 15*X^2 + 10*X^3 + 15*X^4 + 3*X^5 + X^6,
        1 + 3*X + 6*X^2 - 17*X^3 + 6*X^4 + 3*X^5 + X^6,
        1 - 6*X + 6*X^2 + 10*X^3 + 6*X^4 - 6*X^5 + X^6]
    ∀ i, IsUnit (v i) ∧ minpoly ℚ (v i:K)=f i ∧
      (Algebra.adjoin ℤ {v i}).toSubring.toAddSubgroup.index=(![256,320,32]:Fin 3 → ℕ) i ∧
      Algebra.discr ℤ (fun j : Fin 6 ↦ (v i)^j.val)=(![-2^16*3^11,-2^12*3^11*5^2,-2^10*3^11]:Fin
        3 → ℤ) i ∧
      Algebra.adjoin ℤ {-(v i)}=Algebra.adjoin ℤ {v i} := by
  let u := 1+x+x^2+(2+x+x^2)*y
  have ne : x≠0 := by intro h; rw [h] at A; norm_num at A
  have B : y^2+x^2*y+x=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 ne)
    linear_combination (x*y+w+2)*Y+W+(x*y+1)*A
  have D := baseDiscr x y A B e E
  have neg (z : 𝓞 K) : Algebra.adjoin ℤ {-z}=Algebra.adjoin ℤ {z} := by
    apply le_antisymm (Algebra.adjoin_singleton_le ((Algebra.adjoin ℤ {z}).neg_mem
      (Algebra.self_mem_adjoin_singleton ℤ z)))
    apply Algebra.adjoin_singleton_le; simpa only [neg_neg] using (Algebra.adjoin ℤ
      {-z}).neg_mem (Algebra.self_mem_adjoin_singleton ℤ (-z))
  dsimp only; intro i; fin_cases i
  · let z := u; have Z : z=1 + x + x^2 + 2*y + x*y + x^2*y := by
      dsimp only [z,u]; ring
    obtain ⟨ann,cols,dv⟩ := firstData x y A B
    rw [← Z] at ann cols; have H := profile e z (first X) (by dsimp [first]; monicity!)
      (by dsimp [first]; compute_degree!) (by simpa [first,map_ofNat] using ann) _
      (fun h ↦ (by decide : (256:ℕ)≠0) (dv.symm.trans (congrArg Int.natAbs h))) (E ▸ cols)
    change IsUnit z ∧ minpoly ℚ (z:K)=first X ∧
      (Algebra.adjoin ℤ {z}).toSubring.toAddSubgroup.index=256 ∧
      Algebra.discr ℤ (fun j : Fin 6 ↦ z^j.val)=-2^16*3^11 ∧ _
    refine ⟨IsUnit.of_mul_eq_one (- 3 - 15*z - 10*z^2 - 15*z^3 - 3*z^4 - z^5) ?_,?_,H.2.1.trans
      dv,?_,neg z⟩
    · change z*_=1; dsimp only [first] at ann; linear_combination -ann
    · simpa only [first,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_one,
        Polynomial.map_ofNat,Polynomial.map_X] using H.1
    · rw [H.2.2,D]; have sq := congrArg (fun n : ℕ ↦ (n:ℤ)^2) dv
      simp only [Int.natCast_natAbs,sq_abs] at sq; rw [sq]; decide
  · let z := w*u; have Z : z=- 2 - 2*x - x^2 - y - x*y - x^2*y := by
      dsimp only [z,u]; rw [show w=1+x*y by linear_combination -Y]; linear_combination (- 1 - x
        - y - x*y - x^2*y)*A+(2*x + x^2 + x^3)*B
    obtain ⟨ann,cols,dv⟩ := middleData x y A B
    rw [← Z] at ann cols; have H := profile e z (middle X) (by dsimp [middle]; monicity!)
      (by dsimp [middle]; compute_degree!) (by simpa [middle,map_ofNat] using ann) _
      (fun h ↦ (by decide : (320:ℕ)≠0) (dv.symm.trans (congrArg Int.natAbs h))) (E ▸ cols)
    change IsUnit z ∧ minpoly ℚ (z:K)=middle X ∧
      (Algebra.adjoin ℤ {z}).toSubring.toAddSubgroup.index=320 ∧
      Algebra.discr ℤ (fun j : Fin 6 ↦ z^j.val)=-2^12*3^11*5^2 ∧ _
    refine ⟨IsUnit.of_mul_eq_one (- 3 - 6*z + 17*z^2 - 6*z^3 - 3*z^4 - z^5) ?_,?_,H.2.1.trans
      dv,?_,neg z⟩
    · change z*_=1; dsimp only [middle] at ann; linear_combination -ann
    · simpa only [middle,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
        Polynomial.map_pow,
        Polynomial.map_one,Polynomial.map_ofNat,Polynomial.map_X] using H.1
    · rw [H.2.2,D]; have sq := congrArg (fun n : ℕ ↦ (n:ℤ)^2) dv
      simp only [Int.natCast_natAbs,sq_abs] at sq; rw [sq]; decide
  · let z := w^2*u; have Z : z=1 + x - y := by
      dsimp only [z,u]; rw [show w=1+x*y by linear_combination -Y]; linear_combination (x^2 +
        x^3 + x^4 - y - x*y - x^2*y + x^3*y + x^4*y + x^5*y)*A+(4*x + 3*x^2 + 3*x^3 - x^4 - x^5 -
        x^6 + 2*x^2*y + x^3*y + x^4*y)*B
    obtain ⟨ann,cols,dv⟩ := lastData x y A B
    rw [← Z] at ann cols; have H := profile e z (last X) (by dsimp [last]; monicity!)
      (by dsimp [last]; compute_degree!) (by simpa [last,map_ofNat] using ann) _
      (fun h ↦ (by decide : (32:ℕ)≠0) (dv.symm.trans (congrArg Int.natAbs h))) (E ▸ cols)
    change IsUnit z ∧ minpoly ℚ (z:K)=last X ∧
      (Algebra.adjoin ℤ {z}).toSubring.toAddSubgroup.index=32 ∧
      Algebra.discr ℤ (fun j : Fin 6 ↦ z^j.val)=-2^10*3^11 ∧ _
    refine ⟨IsUnit.of_mul_eq_one (6 - 6*z - 10*z^2 - 6*z^3 + 6*z^4 - z^5) ?_,?_,H.2.1.trans
      dv,?_,neg z⟩
    · change z*_=1; dsimp only [last] at ann; linear_combination -ann
    · simpa only [last,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
        Polynomial.map_pow,
        Polynomial.map_one,Polynomial.map_ofNat,Polynomial.map_X] using H.1
    · rw [H.2.2,D]; have sq := congrArg (fun n : ℕ ↦ (n:ℤ)^2) dv
      simp only [Int.natCast_natAbs,sq_abs] at sq; rw [sq]; decide

end MetaMathlibExt
