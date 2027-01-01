/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A slope on principal ideals of a quadratic order

Let p be prime and R a Dedekind domain. In coordinates for ℤ[√(-p)], the
coefficient of √(-p) divided by the constant term modulo p is additive
on products with norm coprime to p. Units have zero slope, so a
principal ideal has a well-defined slope. An ideal class and a slope relative to a
fixed inverse class representative suffice to substitute factors in principal products.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.SquarefullSums

open scoped nonZeroDivisors

variable (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [IsDedekindDomain R]

/-- In a Dedekind domain R, the submonoid of ideals whose absolute norm is
nonzero modulo the prime p. -/
def away : Submonoid (Ideal R) where
  carrier := {I | (Ideal.absNorm I : ZMod p) ≠ 0}
  one_mem' := by simp
  mul_mem' {I J} hi hj := by
    change (Ideal.absNorm (I * J) : ZMod p) ≠ 0
    rw [map_mul, Nat.cast_mul]
    exact mul_ne_zero hi hj

/-- For prime p and a Dedekind domain R, restrict `ClassGroup.mk0` to ideals
of norm coprime to p. -/
def idealClass : away p R →* ClassGroup R :=
  ClassGroup.mk0.comp (Submonoid.inclusion (show away p R ≤ (Ideal R)⁰ from by
    intro I hI
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    rintro rfl
    exact (show (Ideal.absNorm (0 : Ideal R) : ZMod p) ≠ 0 from hI) (by simp)))

variable {p R}

/-- For prime p and ideals of norm coprime to p in a Dedekind domain,
`ClassGroup.mk0_eq_one_iff` identifies those of trivial class with the
principal ideals. -/
theorem idealClass_eq_one (I : away p R) :
    idealClass p R I = 1 ↔ Submodule.IsPrincipal (I : Ideal R) :=
  ClassGroup.mk0_eq_one_iff _

variable (e : R ≃+* Zsqrtd (-(p : ℤ)))

omit [IsDedekindDomain R] in
/-- Reduce `Zsqrtd.re_mul` modulo p for the radicand −p. -/
private theorem re_mul (x y : R) :
    ((e (x * y)).re : ZMod p) = (e x).re * ((e y).re : ZMod p) := by
  simp [Zsqrtd.re_mul]

private theorem re_ne_zero {I : away p R} {x : R}
    (hx : (I : Ideal R) = Ideal.span {x}) : ((e x).re : ZMod p) ≠ 0 := by
  have hm := Ideal.absNorm_mem (I : Ideal R)
  have hm' : (Ideal.absNorm (I : Ideal R) : R) ∈ Ideal.span {x} := by rwa [← hx]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hm'
  have hn : (Ideal.absNorm (I : Ideal R) : ZMod p) ≠ 0 := I.property
  have he := re_mul e x y
  rw [← hy] at he
  simp only [map_natCast, Zsqrtd.re_natCast, Int.cast_natCast] at he
  exact left_ne_zero_of_mul (he ▸ hn)

omit [IsDedekindDomain R] in
/-- In coordinates for ℤ[√(-p)] with p prime, a unit has imaginary coordinate
zero by `Zsqrtd.norm_eq_one_iff'`. -/
theorem unit_im (u : Rˣ) : (e u).im = 0 := by
  have hu := (Zsqrtd.norm_eq_one_iff' (by simp : -(p : ℤ) ≤ 0) (e u)).mpr
    (u.isUnit.map e)
  have hp : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  by_contra h
  have hsq : 1 ≤ (e u).im * (e u).im := by
    have := mul_self_pos.mpr h
    omega
  rw [Zsqrtd.norm_def] at hu
  nlinarith [mul_self_nonneg (e u).re]

/-- For a prime p and coordinates `e` in ℤ[√(-p)], the slope of a principal ideal
of norm prime to p is the residue y/x of a generator x + y√(-p). Its value on
nonprincipal ideals is set to zero. -/
def slope (I : away p R) : ZMod p := by
  classical
  exact if h : Submodule.IsPrincipal (I : Ideal R) then
    let z := e (Submodule.IsPrincipal.generator (I : Ideal R))
    (z.im : ZMod p) / z.re
  else 0

/-- For a prime p, any generator of an ideal of norm prime to p gives its slope
in the coordinates `e` of ℤ[√(-p)]. -/
theorem slope_eq {I : away p R} {x : R} (hx : (I : Ideal R) = Ideal.span {x}) :
    slope e I = ((e x).im : ZMod p) / (e x).re := by
  classical
  have h : Submodule.IsPrincipal (I : Ideal R) := hx.symm ▸ inferInstanceAs
    (Submodule.IsPrincipal (Ideal.span {x}))
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp
    (hx.symm.trans (Ideal.span_singleton_generator (I : Ideal R)).symm)
  let y := Submodule.IsPrincipal.generator (I : Ideal R)
  have hn : ((e y).re : ZMod p) ≠ 0 :=
    re_ne_zero e (Ideal.span_singleton_generator (I : Ideal R)).symm
  have hy : y = x * ↑u := hu.symm
  rw [hy, re_mul] at hn
  unfold slope
  rw [dite_eq_left h]
  change ((e y).im : ZMod p) / (e y).re = _
  rw [hy, re_mul, map_mul, Zsqrtd.im_mul, unit_im e]
  simp only [mul_zero, zero_add, Int.cast_mul]
  exact mul_div_mul_right _ _ (right_ne_zero_of_mul hn)

/-- For prime p and coordinates `e` in ℤ[√(-p)], slopes add when multiplying
two principal ideals of norm coprime to p. -/
theorem slope_mul {I J : away p R} (hi : idealClass p R I = 1)
    (hj : idealClass p R J = 1) : slope e (I * J) = slope e I + slope e J := by
  have := (idealClass_eq_one I).mp hi
  have := (idealClass_eq_one J).mp hj
  let x := Submodule.IsPrincipal.generator (I : Ideal R)
  let y := Submodule.IsPrincipal.generator (J : Ideal R)
  have hx : (I : Ideal R) = Ideal.span {x} := (Ideal.span_singleton_generator _).symm
  have hy : (J : Ideal R) = Ideal.span {y} := (Ideal.span_singleton_generator _).symm
  have hxy : ((I * J : away p R) : Ideal R) = Ideal.span {x * y} := by
    rw [Submonoid.coe_mul, hx, hy, Ideal.span_singleton_mul_span_singleton]
  rw [slope_eq e hxy, slope_eq e hx, slope_eq e hy, re_mul, map_mul, Zsqrtd.im_mul]
  push_cast
  have h₁ := re_ne_zero e hx
  have h₂ := re_ne_zero e hy
  field_simp
  ring

/-- For prime p, `slope_eq` gives slope zero in the coordinates `e` of ℤ[√(-p)]
for an ideal of norm coprime to p generated by a natural number. -/
theorem slope_natCast {I : away p R} {n : ℕ} (h : (I : Ideal R) = Ideal.span {(n : R)}) :
    slope e I = 0 := by
  simp [slope_eq e h]

/-- For prime p, the label of an ideal of norm coprime to p records its class and the
slope obtained after multiplication by a fixed representative of the inverse
class, when one exists among such ideals. This label takes finitely many
values if the class group is finite. -/
def label (I : away p R) : ClassGroup R × ZMod p :=
  (idealClass p R I, slope e (I * Function.invFun (idealClass p R) (idealClass p R I)⁻¹))

/-- For prime p, in a principal product of ideals of norm coprime to p, replacing one factor by
another with the same label preserves principality and the slope in `e` coordinates. -/
theorem replace_factor {J P Q : away p R} (h : label e P = label e Q)
    (hp : idealClass p R (J * P) = 1) :
    idealClass p R (J * Q) = 1 ∧ slope e (J * Q) = slope e (J * P) := by
  have hc : idealClass p R P = idealClass p R Q := congrArg Prod.fst h
  have hq : idealClass p R (J * Q) = 1 := by
    rw [map_mul, ← hc, ← map_mul, hp]
  refine ⟨hq, ?_⟩
  let D := Function.invFun (idealClass p R) (idealClass p R P)⁻¹
  have hd : idealClass p R D = (idealClass p R P)⁻¹ :=
    Function.invFun_eq ⟨J, eq_inv_iff_mul_eq_one.mpr ((map_mul _ J P).symm.trans hp)⟩
  have hpd : idealClass p R (P * D) = 1 := by rw [map_mul, hd, mul_inv_cancel]
  have hqd : idealClass p R (Q * D) = 1 := by rw [map_mul, ← hc, ← map_mul, hpd]
  have hs : slope e (P * D) = slope e (Q * D) := by
    have h₂ := congrArg Prod.snd h
    simp only [label, ← hc] at h₂
    exact h₂
  have he : J * Q * (P * D) = J * P * (Q * D) := by ac_rfl
  have he' := congrArg (slope e) he
  rw [slope_mul e hq hpd, slope_mul e hp hqd, hs] at he'
  exact add_right_cancel he'

/-- For prime p, by `ClassGroup.mk0_eq_one_iff`, an ideal of norm coprime to p generated by a
natural number has trivial class. -/
theorem idealClass_natCast {I : away p R} {n : ℕ}
    (h : (I : Ideal R) = Ideal.span {(n : R)}) : idealClass p R I = 1 := by
  rw [idealClass_eq_one, h]
  infer_instance

/-- For prime p, suppose `J * A` and its block `A` are principal and `A * B` is generated by a
natural number. For ideals of norm prime to p, replacing `A` by `B` gives a
principal product and subtracts twice the slope of `A` in `e` coordinates. -/
theorem flip_block {J A B : away p R} {n : ℕ} (h : idealClass p R (J * A) = 1)
    (ha : idealClass p R A = 1) (hab : ((A * B : away p R) : Ideal R) = Ideal.span {(n : R)}) :
    idealClass p R (J * B) = 1 ∧ slope e (J * B) = slope e (J * A) - 2 * slope e A := by
  have hb := idealClass_natCast hab
  rw [map_mul, ha, one_mul] at hb
  rw [map_mul, ha, mul_one] at h
  have hs := slope_natCast e hab
  rw [slope_mul e ha hb] at hs
  rw [map_mul, h, hb, one_mul, slope_mul e h hb, slope_mul e h ha]
  exact ⟨rfl, by linear_combination hs⟩

end MathlibExt.NumberTheory.SquarefullSums
