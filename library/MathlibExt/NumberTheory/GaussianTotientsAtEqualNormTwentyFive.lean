/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.LinearCombination

/-! # Unit counts for two Gaussian quotients of norm twenty-five -/

namespace MetaMathlibExt

private def ev {n : ℕ} (r : ZMod n) (h : r * r = ((-1 : ℤ) : ZMod n)) : GaussianInt →+* ZMod n :=
  Zsqrtd.lift ⟨r,h⟩

private lemma ev_mk {n : ℕ} {r : ZMod n} (h : r * r = ((-1 : ℤ) : ZMod n)) (a b : ℤ) :
    ev r h (⟨a,b⟩:GaussianInt)=a+b*r := by rfl

private def f := ev (18:ZMod 25) (by decide)
private def g := (ev (2:ZMod 5) (by decide)).prod (ev (3:ZMod 5) (by decide))

private lemma fk : Ideal.span {(⟨3,4⟩:GaussianInt)}=RingHom.ker f := by
  apply le_antisymm
  · apply (Ideal.span_singleton_le_iff_mem _).mpr; change f ⟨3,4⟩=0; decide +kernel
  · rintro ⟨a,b⟩ H; change ((a:ZMod 25)+b*18)=0 at H
    have S : (((a+18*b:ℤ):ZMod 25))=0 := by push_cast; simpa [mul_comm] using H
    obtain ⟨k,K⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp S
    norm_num only [Nat.cast_ofNat] at K
    apply Ideal.mem_span_singleton.mpr
    refine ⟨⟨3*k-2*b,3*b-4*k⟩,?_⟩; apply Zsqrtd.ext
    · change a=3*(3*k-2*b)+(-1)*4*(3*b-4*k); omega
    · change b=3*(3*b-4*k)+4*(3*k-2*b); ring

private lemma gk : Ideal.span {(5:GaussianInt)}=RingHom.ker g := by
  apply le_antisymm
  · apply (Ideal.span_singleton_le_iff_mem _).mpr; change g 5=0; decide +kernel
  · rintro ⟨a,b⟩ H
    change ((a:ZMod 5)+b*2,(a:ZMod 5)+b*3)=(0,0) at H
    have A := congrArg Prod.fst H; have B := congrArg Prod.snd H
    dsimp only at A B
    have bv : (b:ZMod 5)=0 := by linear_combination B-A
    have av : (a:ZMod 5)=0 := by linear_combination 3*A-2*B
    obtain ⟨u,U⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp av
    obtain ⟨v,V⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp bv
    apply Ideal.mem_span_singleton.mpr; refine ⟨⟨u,v⟩,?_⟩
    apply Zsqrtd.ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul,U,V]

/-- **Equal Gaussian norms need not give equal Gaussian totients.**
The moduli $3+4i=(2+i)^2$ and $5=(1+2i)(1-2i)$ both have norm $25$. Their quotient
rings have twenty and sixteen units, respectively.

Source: K. Conrad, [*The Gaussian integers*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/Zinotes.pdf),
Definition 7.18 and Examples 7.21–7.22, p. 23. -/
public theorem gaussian_totients_at_equal_norm_twenty_five :
    (⟨3, 4⟩ : GaussianInt) = (⟨2, 1⟩ : GaussianInt) ^ 2 ∧
    (5 : GaussianInt) = (⟨1, 2⟩ : GaussianInt) * ⟨1, -2⟩ ∧
    (⟨3, 4⟩ : GaussianInt).norm = 25 ∧ (5 : GaussianInt).norm = 25 ∧
    Nat.card (GaussianInt ⧸ Ideal.span {(⟨3, 4⟩ : GaussianInt)})ˣ = 20 ∧
    Nat.card (GaussianInt ⧸ Ideal.span {(5 : GaussianInt)})ˣ = 16 := by
  have F : Function.Surjective f := fun a ↦ ⟨⟨a.val,0⟩,by simp [f,ev_mk]⟩
  have G : Function.Surjective g := by
    rintro ⟨u,v⟩; refine ⟨⟨(3*u-2*v).val,(v-u).val⟩,?_⟩
    apply Prod.ext <;> change ((↑(_ : ZMod 5).val:ZMod 5)+↑(_ : ZMod 5).val*_) = _
    all_goals simp only [ZMod.natCast_zmod_val]; ring
  let e := (Ideal.quotEquivOfEq fk).trans (RingHom.quotientKerEquivOfSurjective F)
  let e' := (Ideal.quotEquivOfEq gk).trans (RingHom.quotientKerEquivOfSurjective G)
  refine ⟨by decide,by decide,by decide,by decide,?_,?_⟩
  · rw [Nat.card_congr (Units.mapEquiv e.toMulEquiv).toEquiv,Nat.card_eq_fintype_card]
    decide +kernel
  · rw [Nat.card_congr (Units.mapEquiv e'.toMulEquiv).toEquiv,
      Nat.card_congr MulEquiv.prodUnits.toEquiv,Nat.card_prod,Nat.card_eq_fintype_card]
    decide +kernel

end MetaMathlibExt
