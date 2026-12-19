/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic

/-!
# A removable fraction on the cubic with a rational point of order two

At the origin the coordinate $y$ vanishes. In the coordinate ring the equation factors as
$y^2=x(1+x^2)$, and the remaining denominator $1+x^2$ has residue one. This gives an
actual representative in the localization at the point.
-/

namespace MathlibExt.NumberTheory
open Polynomial WeierstrassCurve.Affine
noncomputable section
/-- For a commutative ring $R$, a prime ideal $I$ and elements $x,y\in R$,
`CubicFractionValueThree I x y` is the condition that the image of $1+x^2$ in the localization
$R_I$ is a unit and some $r\in R_I$ satisfies $r(1+x^2)=3$ and $ry^2=3x$ in $R_I$ and has
residue $3$ in the residue field of $R_I$. -/
@[expose] public def CubicFractionValueThree {R : Type*} [CommRing R] (I : Ideal R) [I.IsPrime]
    (x y : R) : Prop :=
  let L := Localization.AtPrime I
  let ι := algebraMap R L
  IsUnit (ι (1+x^2)) ∧ ∃ r : L, r * ι (1+x^2) = 3 ∧ r*(ι y)^2 = 3*ι x ∧
    IsLocalRing.residue L r = 3

/-- **The fraction 3x/y² is regular at the origin on y²=x³+x and has value three there.**
Let $K$ be any field, $R$ the coordinate ring of the curve $y^2=x^3+x$ over $K$, and $x,y\in R$
the classes of the coordinates. There is a ring map $\mathrm{ev}\colon R\to K$, evaluation at
the origin, with $\mathrm{ev}(x)=\mathrm{ev}(y)=0$ and $\mathrm{ev}(1+x^2)=1$. In the fraction
field of $R$, $3x/y^2=3/(1+x^2)$. The kernel $I$ of $\mathrm{ev}$ is a prime ideal, the image
of $1+x^2$ in the localization $R_I$ is a unit, and some $r\in R_I$ satisfies $r(1+x^2)=3$
and $ry^2=3x$ and has residue $3$ in the residue field of $R_I$.

Source: [A. V. Sutherland, *Elliptic Curves*, MIT 18.783 lecture notes, Spring 2017 (Lecture 5,
Example 5.3, p. 2)][sutherland2017mit18783lec5]. -/
public theorem regular_value_three_at_cubic_two_torsion (K : Type*) [Field K] :
    let W : WeierstrassCurve.Affine K := ⟨0,0,0,1,0⟩
    let R := W.CoordinateRing
    let x := CoordinateRing.XClass W 0
    let y := CoordinateRing.YClass W (C 0)
    ∃ ev : R →+* K, ev x = 0 ∧ ev y = 0 ∧ ev (1+x^2) = 1 ∧
      (let j := algebraMap R (FractionRing R)
       3*j x/(j y)^2 = 3/(1+(j x)^2)) ∧
      ∃ h : (RingHom.ker ev).IsPrime, @CubicFractionValueThree R _ (RingHom.ker ev) h x y := by
  classical
  intro W R x y
  have eq : W.Equation 0 0 := by rw [equation_iff']; simp [W]
  let ev : R →+* K := AdjoinRoot.evalEval eq
  have ex : ev x=0 := by
    change AdjoinRoot.evalEval eq (AdjoinRoot.mk _ _) = 0
    rw [AdjoinRoot.evalEval_mk eq]; simp [Polynomial.evalEval]
  have ey : ev y=0 := by
    change AdjoinRoot.evalEval eq (AdjoinRoot.mk _ _) = 0
    rw [AdjoinRoot.evalEval_mk eq]; simp [Polynomial.evalEval]
  have ed : ev (1+x^2)=1 := by simp [ex]
  have hxy : y^2=x*(1+x^2) := by
    have pol : (X : K[X][X])^2-C X*(1+(C X)^2)=W.polynomial := by
      simp [W,WeierstrassCurve.Affine.polynomial]; ring
    have h : AdjoinRoot.mk W.polynomial ((X : K[X][X])^2-C X*(1+(C X)^2)) = 0 :=
      pol ▸ AdjoinRoot.mk_self
    simp only [map_sub,map_pow,map_mul,map_add,map_one,sub_eq_zero] at h
    simpa only [x,y,CoordinateRing.XClass,CoordinateRing.YClass,map_zero,sub_zero] using h
  have dx : 1+x^2 ≠ 0 := fun h ↦ (one_ne_zero : (1:K) ≠ 0) (ed.symm.trans (h ▸ ev.map_zero))
  have yn := CoordinateRing.YClass_ne_zero (W' := W) (C 0)
  have xn := CoordinateRing.XClass_ne_zero (W' := W) 0
  refine ⟨ev,ex,ey,ed,?_,?_⟩
  · intro j
    have J := IsFractionRing.injective R (FractionRing R)
    have Y : j y≠0 := (map_ne_zero_iff j J).mpr yn
    have D : 1+(j x)^2≠0 := by simpa [j] using (map_ne_zero_iff j J).mpr dx
    have H := congrArg j hxy; simp only [map_pow,map_mul,map_add,map_one] at H
    field_simp [Y,D]; linear_combination -3*H
  · let I := RingHom.ker ev
    let prime : I.IsPrime := RingHom.ker_isPrime ev
    refine ⟨prime,?_⟩
    unfold CubicFractionValueThree; intro L ι
    have hd : 1+x^2 ∉ I := by change ev (1+x^2)≠0; rw [ed]; exact one_ne_zero
    have hu : IsUnit (ι (1+x^2)) := IsLocalization.map_units L (⟨_,hd⟩ : I.primeCompl)
    let r : L := 3 * (hu.unit⁻¹ : Lˣ)
    have rd : r * ι (1+x^2)=3 := by
      change 3 * (hu.unit⁻¹ : Lˣ).val * ι (1+x^2) = 3
      calc _ = 3 * ((hu.unit⁻¹ : Lˣ).val * hu.unit.val) := by rw [hu.unit_spec,mul_assoc]
           _ = 3 := by simp
    refine ⟨hu,r,rd,?_,?_⟩
    · rw [← map_pow,hxy,map_mul]; linear_combination (ι x)*rd
    · have hx : ι x ∈ IsLocalRing.maximalIdeal L := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ ex
      have z := congrArg (IsLocalRing.residue L) rd
      simp only [map_mul,map_add,map_one,map_pow,(IsLocalRing.residue_eq_zero_iff _).mpr hx,
        zero_pow (by decide : 2≠0),add_zero,mul_one,map_ofNat] at z
      exact z

end
end MathlibExt.NumberTheory
