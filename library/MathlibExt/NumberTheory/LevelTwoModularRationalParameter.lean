/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-!
# A rational parameter for the modular equation of level two

## References

* J. S. Milne, *Modular Functions and Modular Forms*, v1.31, Example 6.2.
-/

open IntermediateField
open scoped IntermediateField Polynomial
namespace RatFunc

attribute [local instance 1100] RatFunc.instAlgebraOfPolynomial

private lemma proj_degree (c : ℚ) (hc : c ≠ 0) (d : ℕ) (h : d ≤ 3) :
    let t := (X : RatFunc ℚ); let u := (t+C c)^3/t^d
    Module.finrank ℚ⟮u⟯ (RatFunc ℚ)=3 := by
  classical
  intro t u
  let : DecidableEq ℚ := Classical.decEq ℚ
  let P : ℚ[X] := (Polynomial.X+Polynomial.C c)^3
  let Q : ℚ[X] := Polynomial.X^d
  have cp : IsCoprime (Polynomial.X+Polynomial.C c) (Polynomial.X:ℚ[X]) := by
    refine ⟨Polynomial.C c⁻¹,-Polynomial.C c⁻¹,?_⟩
    rw [mul_add,neg_mul,←Polynomial.C_mul,inv_mul_cancel₀ hc]; simp
  have gcd1 : gcd P Q=1 := by
    rw [←normalize_gcd]; exact normalize_eq_one.mpr ((cp.pow (m := 3) (n := d)).isUnit_of_dvd'
      (gcd_dvd_left P Q) (gcd_dvd_right P Q))
  have hu : u=algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) Q := by simp [P,Q,u,t]
  have mon : Q.Monic := Polynomial.monic_X_pow d
  have D : P.natDegree=3 := by dsimp [P]; rw [Polynomial.natDegree_pow,Polynomial.natDegree_X_add_C]
  refine u.finrank_eq_max_natDegree.trans ?_
  rw [hu,num_div,denom_div _ mon.ne_zero,gcd1]; simp [D,Q,h]

/-- **A rational parameter for the level-two modular equation and its two projections.**
In $\mathbb Q(t)$ put $x=(t+256)^3/t^2$ and $y=(t+16)^3/t$. These functions satisfy
the explicit level-two modular equation, generate the whole rational function field, and
each generates a subfield of index three. This is a statement about rational functions,
not a choice of an analytic uniformizing function on the upper half-plane.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), v1.31, §6, Example 6.2, p. 90, gives the integral plane equation; §7, pp. 95–96 identifies its coordinates. The rational parameter, generation and degrees are derived here. -/
public theorem level_two_modular_equation_rational_parameter :
    let t := (X : RatFunc ℚ); let x := (t+256)^3/t^2; let y := (t+16)^3/t
    x^3+y^3-x^2*y^2+1488*x*y*(x+y)-162000*(x^2+y^2)+40773375*x*y+
      8748000000*(x+y)-157464000000000=0 ∧ ℚ⟮x,y⟯=⊤ ∧
        Module.finrank ℚ⟮x⟯ (RatFunc ℚ)=3 ∧ Module.finrank ℚ⟮y⟯ (RatFunc ℚ)=3 := by
  intro t x y
  have nt : t≠0 := X_ne_zero
  refine ⟨by dsimp [x,y]; field_simp; ring,?_,?_,?_⟩
  · let A := 720-x; let B := 195840+y; let C₀ : RatFunc ℚ := 16773120
    let D := B^2-A*C₀-48*A*B+(768-y)*A^2
    let H := B*C₀-48*A*C₀+4096*A^2
    have eqn : D*t+H=0 := by dsimp [D,H,A,B,C₀,x,y]; field_simp; ring
    have nz : D≠0 := by
      let T : ℚ[X] := Polynomial.X
      let U := 720*T^2-(T+256)^3; let V := 195840*T+(T+16)^3
      let P := V^2*T^3-U*16773120*T^3-48*U*V*T^2+(768*T-(T+16)^3)*U^2
      have ev : algebraMap ℚ[X] (RatFunc ℚ) P=D*t^5 := by
        dsimp only [P,U,V,T,D,A,B,C₀,x,y,t]
        simp only [map_add,map_pow,map_mul,map_sub,map_ofNat,algebraMap_X]
        field_simp [X_ne_zero]
      intro zero; rw [zero,zero_mul] at ev
      have hP : P=0 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective (K := ℚ))).mp ev
      have z := congrArg (Polynomial.eval 1) hP; norm_num [P,U,V,T] at z
    let S := ℚ⟮x,y⟯
    have xm : x ∈ S := mem_adjoin_pair_left _ _ _
    have ym : y ∈ S := mem_adjoin_pair_right _ _ _
    have am : A ∈ S := S.sub_mem (S.natCast_mem _) xm
    have bm : B ∈ S := S.add_mem (S.natCast_mem _) ym
    have cm : C₀ ∈ S := S.natCast_mem _
    have dm : D ∈ S := S.add_mem (S.sub_mem (S.sub_mem
      (S.pow_mem bm 2) (S.mul_mem am cm)) (S.mul_mem (S.mul_mem (S.natCast_mem _) am) bm))
      (S.mul_mem (S.sub_mem (S.natCast_mem _) ym) (S.pow_mem am 2))
    have hm : H ∈ S := S.add_mem (S.sub_mem (S.mul_mem bm cm)
      (S.mul_mem (S.mul_mem (S.natCast_mem _) am) cm))
      (S.mul_mem (S.natCast_mem _) (S.pow_mem am 2))
    apply top_unique; apply (RatFunc.adjoin_X (K := ℚ)).ge.trans
    apply adjoin_simple_le_iff.mpr
    change t ∈ S; rw [show t= -H/D from (eq_div_iff nz).mpr (by linear_combination eqn)]
    exact S.div_mem (S.neg_mem hm) dm
  · have E := proj_degree 256 (by norm_num) 2 (by decide)
    change Module.finrank ℚ⟮(t+C (256:ℚ))^3/t^2⟯ (RatFunc ℚ)=3 at E
    exact (congrArg (fun z : RatFunc ℚ => Module.finrank ℚ⟮z⟯ (RatFunc ℚ))
      (show x=(t+C (256:ℚ))^3/t^2 by simp [x,map_ofNat])).trans E
  · have E := proj_degree 16 (by norm_num) 1 (by decide)
    change Module.finrank ℚ⟮(t+C (16:ℚ))^3/t^1⟯ (RatFunc ℚ)=3 at E
    exact (congrArg (fun z : RatFunc ℚ => Module.finrank ℚ⟮z⟯ (RatFunc ℚ))
      (show y=(t+C (16:ℚ))^3/t^1 by simp [y,map_ofNat])).trans E

end RatFunc
