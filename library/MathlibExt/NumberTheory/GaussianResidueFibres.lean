/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Algebra.DualNumber
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.QuadraticAlgebra.Discriminant
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The three types of Gaussian residue fibre

## References

* A. Sutherland, [MIT 18.785, Lecture 5](https://math.mit.edu/classes/18.785/2021fa/LectureNotes5.pdf),
  Fall 2021, Examples 5.31 and 5.34, pp. 9–10.
-/

namespace MetaMathlibExt
private abbrev Q (n : ℕ) := QuadraticAlgebra (ZMod n) (-1) 0
private abbrev J (n : ℕ) := Ideal.span {(n:GaussianInt)}

private def red (n : ℕ) : GaussianInt →+* Q n where
  toFun z := ⟨z.re,z.im⟩
  map_one' := by
    ext <;> change ((_ : ℤ) : ZMod n) = _ <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_zero' := by ext <;> simp
  map_add' u v := by ext <;> simp
  map_mul' u v := by ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul]

private lemma red_surj (n : ℕ) [NeZero n] : Function.Surjective (red n) := by
  rintro ⟨u,v⟩; refine ⟨⟨u.val,v.val⟩,?_⟩; ext <;> simp [red]

private lemma red_ker (n : ℕ) : RingHom.ker (red n) = J n := by
  ext z; rw [RingHom.mem_ker,Ideal.mem_span_singleton]; constructor
  · intro h; have hr := congrArg QuadraticAlgebra.re h; have hi := congrArg QuadraticAlgebra.im h
    change (z.re : ZMod n) = 0 at hr; change (z.im : ZMod n) = 0 at hi
    obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hr
    obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi
    refine ⟨⟨a,b⟩,?_⟩; ext <;> simp [ha,hb]
  · rintro ⟨w,rfl⟩; rw [map_mul,map_natCast]; have hn : (n:Q n)=0 := by
      ext <;> simp
    rw [hn,zero_mul]

private noncomputable def coord (n : ℕ) [NeZero n] : (GaussianInt ⧸ J n) ≃+* Q n :=
  (Ideal.quotEquivOfEq (red_ker n).symm).trans ((red n).quotientKerEquivOfSurjective (red_surj n))

private lemma coord_mk (n : ℕ) [NeZero n] (z : GaussianInt) :
    coord n (Ideal.Quotient.mk _ z) = red n z := rfl

private def splitHom : Q 5 →+* ZMod 5 × ZMod 5 :=
  let e (r : ZMod 5) (hr : r*r = -1) : Q 5 →+* ZMod 5 :=
    (QuadraticAlgebra.lift ⟨r,by simpa using hr⟩).toRingHom
  (e 2 (by decide)).prod (e (-2) (by decide))

private lemma split_form (x : Q 5) : splitHom x = (x.re+x.im*2,x.re+x.im*(-2)) := by
  ext <;> simp [splitHom,QuadraticAlgebra.lift_apply_apply]

private lemma split_bij : Function.Bijective splitHom := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ h; rw [split_form,split_form] at h
    have h₁ := congrArg Prod.fst h; have h₂ := congrArg Prod.snd h
    change a+b*2 = c+d*2 at h₁; change a+b*(-2) = c+d*(-2) at h₂
    have h : b=d := by
      have t : ∀ a b c d : ZMod 5, a+b*2=c+d*2 → a+b*(-2)=c+d*(-2) → b=d := by decide
      exact t _ _ _ _ h₁ h₂
    subst d; congr 1; exact add_right_cancel h₁
  · rintro ⟨u,v⟩; refine ⟨⟨3*(u+v),4*(u-v)⟩,?_⟩
    rw [split_form]; ext <;> dsimp <;> ring_nf <;> rw [show (11:ZMod 5) = 1 by decide,
      show (5:ZMod 5) = 0 by decide] <;> simp

/-- **Split Gaussian fibre over five.** Evaluating $i$ at $2$ and $-2$ gives a ring isomorphism
from $\mathbb Z[i]/(5)$ onto $\mathbb F_5\times\mathbb F_5$.

Source: A. Sutherland, [MIT 18.785, Lecture 5](https://math.mit.edu/classes/18.785/2021fa/LectureNotes5.pdf),
Fall 2021, Example 5.31, p. 9. The product presentation is derived here from the two roots. -/
public theorem gaussian_fibre_five_split :
    ∃ e : (GaussianInt ⧸ Ideal.span {(5:GaussianInt)}) ≃+* ZMod 5 × ZMod 5,
      ∀ z : GaussianInt, e (Ideal.Quotient.mk _ z) =
        ((z.re:ZMod 5)+z.im*2,(z.re:ZMod 5)-z.im*2) := by
  refine ⟨(coord 5).trans (RingEquiv.ofBijective splitHom split_bij),fun z ↦ ?_⟩
  change splitHom (red 5 z) = _; rw [split_form]; simp [red,sub_eq_add_neg]

/-- **Inert Gaussian fibre over seven.** The quotient $\mathbb Z[i]/(7)$ is isomorphic as a
ring to the field $\mathbb F_{49}$. The identification with a chosen finite field is noncanonical.

Source: A. Sutherland, [MIT 18.785, Lecture 5](https://math.mit.edu/classes/18.785/2021fa/LectureNotes5.pdf),
Fall 2021, Example 5.31, p. 9. -/
public theorem gaussian_fibre_seven_field :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    Nonempty ((GaussianInt ⧸ Ideal.span {(7:GaussianInt)}) ≃+* GaloisField 7 2) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hns : ¬ IsSquare (QuadraticAlgebra.discr (-1:ZMod 7) 0) := by
    rintro ⟨a,ha⟩
    rw [QuadraticAlgebra.discr_def] at ha
    exact (show ∀ x : ZMod 7, (0:ZMod 7)^2+4*(-1) ≠ x*x by decide) a ha
  let : NeZero (2 : ZMod 7) := ⟨by decide⟩
  let : Field (Q 7) := (QuadraticAlgebra.isField_iff_not_isSquare_discr.mpr hns).toField
  let : Fintype (Q 7) := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd _ _).symm
  let : Fintype (GaloisField 7 2) := Fintype.ofFinite _
  refine ⟨(coord 7).trans
    (FiniteField.ringEquivOfCardEq (K := Q 7) (K' := GaloisField 7 2) ?_)⟩
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd _ _),Fintype.card_prod,ZMod.card,
    ← Nat.card_eq_fintype_card,GaloisField.card 7 2 (by decide)]
  decide

private def dualHom : Q 2 →+* DualNumber (ZMod 2) :=
  (QuadraticAlgebra.lift (A := DualNumber (ZMod 2)) (a := (-1:ZMod 2)) (b := 0)
    ⟨(⟨1,1⟩ : DualNumber (ZMod 2)),by ext <;> decide +kernel⟩).toRingHom

private lemma dual_form (a b : ZMod 2) : dualHom ⟨a,b⟩ = ⟨a+b,b⟩ := by
  fin_cases a <;> fin_cases b <;> ext <;> decide +kernel

private lemma dual_bij : Function.Bijective dualHom := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ h; rw [dual_form,dual_form] at h
    have hb : b=d := congrArg TrivSqZeroExt.snd h; subst d
    have ha : a+b=c+b := congrArg TrivSqZeroExt.fst h
    rw [add_right_cancel ha]
  · rintro ⟨a,b⟩; refine ⟨⟨a-b,b⟩,?_⟩; rw [dual_form,sub_add_cancel]

/-- **Ramified Gaussian fibre over two.** There is a ring isomorphism from
$\mathbb Z[i]/(2)$ to the dual numbers over $\mathbb F_2$ carrying the class of $1+i$ to
$\varepsilon$, a nonzero element with square zero.

Source: A. Sutherland, [MIT 18.785, Lecture 5](https://math.mit.edu/classes/18.785/2021fa/LectureNotes5.pdf),
Fall 2021, Example 5.34, p. 10. -/
public theorem gaussian_fibre_two_dual_numbers :
    ∃ e : (GaussianInt ⧸ Ideal.span {(2:GaussianInt)}) ≃+* DualNumber (ZMod 2),
      let z := Ideal.Quotient.mk (Ideal.span {(2:GaussianInt)}) (⟨1,1⟩ : GaussianInt)
      e z = DualNumber.eps ∧ z ≠ 0 ∧ z^2 = 0 := by
  let e := (coord 2).trans (RingEquiv.ofBijective dualHom dual_bij)
  let z := Ideal.Quotient.mk (J 2) (⟨1,1⟩ : GaussianInt)
  have he : e z = DualNumber.eps := by
    change dualHom ⟨(1:ZMod 2),1⟩ = _; rw [dual_form]; ext <;> decide +kernel
  refine ⟨e,he,?_,?_⟩
  · intro h; change z=0 at h; rw [h,map_zero] at he; have hbad := congrArg TrivSqZeroExt.snd he
    exact (by decide : (0:ZMod 2) ≠ 1) hbad
  · apply e.injective; change e (z^2)=e 0; rw [map_pow,map_zero,he]; ext <;> decide +kernel

end MetaMathlibExt
