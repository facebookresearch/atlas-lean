/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-!
# The last coefficient descent for Selmer's diagonal cubic

## References

* Keith Conrad, *Selmer's example*, equations (3.7) and (3.8).
-/

open Polynomial
namespace AdjoinRoot

private def form (a b c : ℤ) := a^3+6*b^3+36*c^3+36*a*b*c-
  9*(a^2*b+6*a*c^2+6*b^2*c)+6*(a*b^2+a^2*c+6*b*c^2)

private lemma vanish (a b c : ℤ) (h : form a b c = 0) : a=0 ∧ b=0 ∧ c=0 := by
  have cert : ∀ a b c : ZMod 27,
      a^3+6*b^3+36*c^3+36*a*b*c-9*(a^2*b+6*a*c^2+6*b^2*c)+6*(a*b^2+a^2*c+6*b*c^2)=0 →
      a.val%3=0 ∧ b.val%3=0 ∧ c.val%3=0 := by decide +kernel
  have T := congrArg (Int.castRingHom (ZMod 27)) h
  simp only [form,map_add,map_mul,map_sub,map_pow,map_zero,map_ofNat,Int.coe_castRingHom] at T
  obtain ⟨ha,hb,hc⟩ := cert _ _ _ T
  have lift (k : ℤ) (e : (k:ZMod 27).val%3=0) : (3:ℤ) ∣ k := by
    have t := ZMod.val_intCast (n := 27) k; omega
  obtain ⟨u,au⟩ := lift a ha; obtain ⟨v,bv⟩ := lift b hb; obtain ⟨w,cw⟩ := lift c hc
  by_cases Z : a=0 ∧ b=0 ∧ c=0
  · exact Z
  · have smaller : form u v w=0 := by rw [au,bv,cw] at h; dsimp [form] at h ⊢; nlinarith only [h]
    obtain ⟨hu,hv,hw⟩ := vanish u v w smaller
    simp [au,bv,cw,hu,hv,hw]
termination_by a.natAbs+b.natAbs+c.natAbs
decreasing_by rw [au,bv,cw]; simp only [Int.natAbs_mul]; norm_num at *; omega

/-- **The twisted cube in Selmer's descent cannot lose its quadratic coefficient.**
In the order with $t^3=6$, the $t^2$-coefficient of $(t-2)(t-1)(a+bt+ct^2)^3$
is the cubic form $a^3+6b^3+36c^3+36abc-9(a^2b+6ac^2+6b^2c)+6(ab^2+a^2c+6bc^2)$.
It vanishes only at the zero triple. This is the coefficient obstruction, not the whole Hasse
example.

Source: Keith Conrad, [*Selmer's example*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/selmerexample.pdf), equations (3.7)–(3.8), pp. 4–5. -/
public theorem selmer_twisted_cube_coefficient_descent (a b c : ℤ) :
    let f : ℤ[X] := X^3-C 6; let t := root f
    let z := (t-2)*(t-1)*((a:AdjoinRoot f)+b*t+c*t^2)^3
    let k := (modByMonicHom (show f.Monic by dsimp [f]; monicity!) z).coeff 2
    k=a^3+6*b^3+36*c^3+36*a*b*c-9*(a^2*b+6*a*c^2+6*b^2*c)+6*(a*b^2+a^2*c+6*b*c^2) ∧
      (k=0 ↔ a=0 ∧ b=0 ∧ c=0) := by
  intro f t z k
  let P : ℤ[X] := C ((2)*a^3+(12)*b^3+(72)*a*b*c+(-54)*a*b^2+(-54)*a^2*c+(18)*a^2*b+(72)*c^3
        +(-324)*b*c^2+(108)*b^2*c+(108)*a*c^2)+C ((6)*a^2*b+(-3)*a^3+(36)*b^2*c+(-18)*b^3
        +(36)*a*c^2+(-108)*a*b*c+(18)*a*b^2+(18)*a^2*c+(-108)*c^3+(108)*b*c^2)*X+C (form a b c)*X^2
  have hm : f.Monic := by dsimp [f]; monicity!
  have ht : t^3=6 := by
    have H := mk_self (f := f); change mk f (X^3-C 6)=0 at H
    simpa only [map_sub,map_pow,mk_X,mk_C,sub_eq_zero,map_ofNat] using H
  have e : z=mk f P := by
    simp only [z,P,map_add,map_mul,map_pow,mk_C,mk_X,form,map_sub,map_neg,map_ofNat,
      show ∀ j : ℤ, of f j=(j : AdjoinRoot f) from fun j => (map_intCast (of f) j)]
    linear_combination (((2)*b^3+(12)*a*b*c+(-9)*a*b^2+(-9)*a^2*c+(3)*a^2*b+(12)*c^3
        +(-54)*b*c^2+(18)*b^2*c+(18)*a*c^2)+((6)*b^2*c+(-3)*b^3+(6)*a*c^2+(-18)*a*b*c
        +(3)*a*b^2+(3)*a^2*c+(-18)*c^3+(18)*b*c^2)*t^1+((6)*b*c^2+(-9)*b^2*c+b^3+(-9)*a*c^2
        +(6)*a*b*c+(6)*c^3)*t^2+((2)*c^3+(-9)*b*c^2+(3)*b^2*c+(3)*a*c^2)*t^3+((-3)*c^3
        +(3)*b*c^2)*t^4+(c^3)*t^5)*(ht)
  have kd : k=form a b c := by
    have hf : f.degree=3 := by dsimp [f]; rw [degree_X_pow_sub_C (by decide : 0<3)]; rfl
    change (modByMonicHom hm z).coeff 2=_
    rw [e,modByMonicHom_mk,(modByMonic_eq_self_iff hm).mpr (by rw [hf]; dsimp [P]; compute_degree!)]
    simp only [P,coeff_add,coeff_C,coeff_C_mul_X,coeff_C_mul_X_pow]; norm_num
  refine ⟨kd,?_⟩; rw [kd]; exact ⟨vanish a b c,by rintro ⟨rfl,rfl,rfl⟩; rfl⟩

end AdjoinRoot
