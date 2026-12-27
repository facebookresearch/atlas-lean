/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# An explicit sextic unit generating $\mathbb Q(\sqrt[3]2,\omega)$

## References

* Keith Conrad, *The splitting field of X³−2 over ℚ*, pp. 10–12, 15.
-/

open Polynomial
open scoped IntermediateField
namespace IntermediateField

private lemma rank3 {x : ℂ} (h : x ^ 3 = 2) : Module.finrank ℚ ℚ⟮x⟯=3 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f : ℚ[X] := X^3-C 2
  have ir : Irreducible f := irreducible_X_pow_sub_C_of_prime Nat.prime_three (fun q e => by
    have H := congrArg (padicValRat 2) e
    have nz : q≠0 := by rintro rfl; norm_num at e
    rw [padicValRat.pow] at H
    change (3:ℤ)*padicValRat 2 q=padicValRat 2 (2:ℚ) at H
    have val : padicValRat 2 (2:ℚ)=1 := padicValRat.self (by decide : 1<2)
    rw [val] at H; omega)
  have hm : f.Monic := monic_X_pow_sub_C _ (by decide)
  have he : aeval x f=0 := by simp [f,h]
  rw [adjoin.finrank (show IsIntegral ℚ x from ⟨f,hm,he⟩),
    ←minpoly.eq_of_irreducible_of_monic ir he hm]
  exact natDegree_X_pow_sub_C _

/-- **A sextic integral unit generating $\mathbb Q(\sqrt[3]2,\omega)$.**
Let $x=\sqrt[3]{2}$ be the real cube root of two, let $y$ be a primitive cube root of unity
(either of the two), and write $u=1+x+x^2$. Then $e=(y-u)/(1+x)$ satisfies $e^2+ue+u=0$ and
$e^3=-u+(u+1)y$, its minimal polynomial over $\mathbb Q$ is $T^6+3T^5-5T^3+3T+1$, it generates
$\mathbb Q(x,y)$ over $\mathbb Q$, and both $e$ and $e^{-1}$ are algebraic integers. The source
calls $\mathbb Q(x,y)$ the splitting field of $X^3-2$ over $\mathbb Q$.

Source: Keith Conrad, [*The splitting field of X³−2 over ℚ*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Qw2.pdf), equations (10)–(14), pp. 10–12, and Theorem 9, p. 15. Only this one unit is treated here, not a complete system of units. -/
public theorem pure_cubic_two_sextic_unit (r : ℝ) (hr : r ^ 3 = 2)
    (y : ℂ) (hy : IsPrimitiveRoot y 3) :
    let x : ℂ := r; let u := 1+x+x^2; let e := (y-u)/(1+x)
    let f : ℚ[X] := X^6+C 3*X^5-C 5*X^3+C 3*X+1
    e^2+u*e+u=0 ∧ e^3= -u+(u+1)*y ∧ minpoly ℚ e=f ∧ ℚ⟮e⟯=adjoin ℚ {x,y} ∧
      IsIntegral ℤ e ∧ IsIntegral ℤ e⁻¹ := by
  intro x u e f
  have hx : x^3=2 := by dsimp [x]; exact_mod_cast hr
  have hy2 : y^2+y+1=0 := by
    have H : (y-1)*(y^2+y+1)=0 := by linear_combination hy.pow_eq_one
    exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr (hy.ne_one (by decide)))
  have nz : 1+x≠0 := by
    intro h; have e : x= -1 := by linear_combination h
    rw [e] at hx; norm_num at hx
  have eqe : e*(1+x)=y-u := div_mul_cancel₀ _ nz
  have square : e^2+u*e+u=0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 nz); rw [zero_mul]
    calc
      _ = (y-u)^2+u*(y-u)*(1+x)+u*(1+x)^2 := by rw [←eqe]; ring
      _ = 0 := by dsimp [u]; linear_combination (1)*hy2 + (-x^2-x+y)*hx
  have cube : e^3= -u+(u+1)*y := by
    apply mul_right_cancel₀ (pow_ne_zero 3 nz)
    calc
      _ = (y-u)^3 := by rw [←eqe]; ring
      _ = _  := by
        dsimp [u]; linear_combination (-3*x^2-3*x+y-4)*hy2 + (-x^3-x^2*y-2*x^2-x*y-2*x-2*y-2)*hx
  have eu : u^3-3*u^2-3*u-1=0 := by dsimp [u]; linear_combination (x^3+3*x^2+3*x+3)*hx
  have eval : e^6+3*e^5-5*e^3+3*e+1=0 := by
    linear_combination (u^4-u^3*e-6*u^3+u^2*e^2+5*u^2*e+7*u^2-u*e^3
      -4*u*e^2-3*u*e+5*u+e^4+3*e^3-5*e)*square + (-u^2*e-u^2+4*u*e+3*u-3*e-1)*eu
  have hm : f.Monic := by dsimp [f]; monicity!
  have he : aeval e f=0 := by simpa [f] using eval
  have hi : IsIntegral ℚ e := ⟨f,hm,he⟩
  let L := ℚ⟮e⟯; let K := adjoin ℚ {x,y}
  have em : e ∈ L := mem_adjoin_simple_self ℚ e
  have e1 : e+1≠0 := by
    intro h; have E : e= -1 := by linear_combination h
    rw [E] at square; ring_nf at square; exact one_ne_zero square
  have um : u ∈ L := (show u= -e^2/(e+1) by apply (eq_div_iff e1).mpr; linear_combination square) ▸
    L.div_mem (L.neg_mem (L.toSubalgebra.pow_mem em 2)) (L.add_mem em L.one_mem)
  have xu : (x-1)*u=1 := by dsimp [u]; linear_combination hx
  have xm : x ∈ L := (show x=u⁻¹+1 by rw [←eq_inv_of_mul_eq_one_left xu]; ring) ▸
    L.add_mem (L.inv_mem um) L.one_mem
  have ym : y ∈ L := (show y=e*(1+x)+u by linear_combination -eqe) ▸
    L.add_mem (L.mul_mem em (L.add_mem L.one_mem xm)) um
  have field : L=K := by
    apply le_antisymm
    · apply adjoin_simple_le_iff.mpr
      have xx := mem_adjoin_pair_left ℚ x y; have yy := mem_adjoin_pair_right ℚ x y
      exact K.div_mem (K.sub_mem yy (K.add_mem (K.add_mem K.one_mem xx)
        (K.toSubalgebra.pow_mem xx 2))) (K.add_mem K.one_mem xx)
    · apply adjoin_le_iff.mpr; rintro _ (rfl|rfl); exacts [xm,ym]
  have d3 := finrank_dvd_of_le_right (adjoin_simple_le_iff.mpr xm)
  have d2 := finrank_dvd_of_le_right (adjoin_simple_le_iff.mpr ym)
  rw [rank3 hx,adjoin.finrank hi] at d3
  have cy : minpoly ℚ y=cyclotomic 3 ℚ :=
    (hy.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat (by decide : 0<3))).symm
  have iy : IsIntegral ℚ y := ⟨X^3-1,monic_X_pow_sub_C 1 (by decide : 3≠0),by simp [hy.pow_eq_one]⟩
  rw [adjoin.finrank iy,cy,natDegree_cyclotomic,adjoin.finrank hi] at d2
  have dv := minpoly.dvd ℚ e he
  have nd : f.natDegree=6 := by dsimp [f]; compute_degree!
  have pos := minpoly.natDegree_pos hi
  have le := natDegree_le_of_dvd dv hm.ne_zero
  have m : minpoly ℚ e=f := (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hm dv (by
    have dv2 : 2 ∣ (minpoly ℚ e).natDegree := by
      convert d2 using 1; decide
    have dv6 : 6 ∣ (minpoly ℚ e).natDegree :=
      (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd dv2 d3
    exact nd.le.trans (Nat.le_of_dvd pos dv6))).symm
  let F : ℤ[X] := X^6+C 3*X^5-C 5*X^3+C 3*X+1
  have FC : F.Monic := by dsimp [F]; monicity!
  have ii : IsIntegral ℤ e := ⟨F,FC,by simpa [F] using eval⟩
  have inv : e⁻¹= -(e^5+3*e^4-5*e^2+3) := by
    apply inv_eq_of_mul_eq_one_right; linear_combination -eval
  have r3 : IsIntegral ℤ (3:ℂ) := isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (3:ℤ))
  have r5 : IsIntegral ℤ (5:ℂ) := isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (5:ℤ))
  exact ⟨square,cube,m,field,ii,
    inv ▸ (((ii.pow 5).add (r3.mul (ii.pow 4))).sub (r5.mul (ii.pow 2)) |>.add r3 |>.neg)⟩

end IntermediateField
