/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Trace two in the indefinite rational quaternion algebra of discriminant six

A sum of two squares vanishes modulo three only when both entries vanish. Descent then
makes the quaternion norm anisotropic over the rationals, although the algebra has a real
matrix representation. In particular the norm-one subgroup of any order has no nonscalar
parabolics in this representation.

## References

* A. V. Sutherland, MIT 18.786, Spring 2024, Lecture 4, §4.3.1, p. 3,
  <https://math.mit.edu/classes/18.786/2024/LectureNotes4.pdf>.
-/

namespace QuaternionAlgebra

open scoped Quaternion nonZeroDivisors
open Matrix

private lemma div3 (x y : ℤ) (h : 3 ∣ x ^ 2 + y ^ 2) : 3 ∣ x ∧ 3 ∣ y := by
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h
  have H := (by decide +kernel : ∀ a b : ZMod 3, a^2+b^2=0 → a=0 ∧ b=0) x y (by simpa using he)
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp H.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp H.2⟩
private lemma int_zero (a b c d : ℤ) (h : a ^ 2 + b ^ 2 = 3 * (c ^ 2 + d ^ 2)) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  obtain ⟨⟨a',ha⟩,b',hb⟩ := div3 a b ⟨_,h⟩
  have H : c^2+d^2 = 3*(a'^2+b'^2) := by rw [ha,hb] at h; linarith only [h]
  obtain ⟨⟨c',hc⟩,d',hd⟩ := div3 c d ⟨_,H⟩
  by_cases hz : a'=0 ∧ b'=0 ∧ c'=0 ∧ d'=0
  · simp_all
  · have hh := int_zero a' b' c' d' (by rw [hc,hd] at H; linarith only [H])
    exact (hz hh).elim
termination_by a.natAbs+b.natAbs+c.natAbs+d.natAbs
decreasing_by simp only [ha,hb,hc,hd,Int.natAbs_mul,show (3:ℤ).natAbs=3 from rfl]; omega

private abbrev B := ℍ[ℚ,-1,3]
private noncomputable def n (x : B) := x.re^2+x.imI^2-3*x.imJ^2-3*x.imK^2
private lemma anis (x : B) (h : n x = 0) : x = 0 := by
  obtain ⟨a,b,c,d⟩ := x; change a^2+b^2-3*c^2-3*d^2=0 at h
  obtain ⟨m,hm⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (![a,b,c,d] : Fin 4 → ℚ)
  obtain ⟨A,hA⟩ := hm 0; obtain ⟨B,hB⟩ := hm 1; obtain ⟨C,hC⟩ := hm 2; obtain ⟨D,hD⟩ := hm 3
  change (A:ℚ) = (m.val:ℚ)*a at hA; change (B:ℚ) = (m.val:ℚ)*b at hB
  change (C:ℚ) = (m.val:ℚ)*c at hC; change (D:ℚ) = (m.val:ℚ)*d at hD
  have eq : (A:ℚ)^2+B^2=3*(C^2+D^2) := by rw [hA,hB,hC,hD]; linear_combination (m.val:ℚ)^2*h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := int_zero A B C D (by exact_mod_cast eq)
  have hn : (m.val:ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero m.property
  ext <;> simp_all

private noncomputable def rep : B →+* Matrix (Fin 2) (Fin 2) ℝ where
  toFun x := !![x.re+x.imJ*Real.sqrt 3,-x.imI+x.imK*Real.sqrt 3;
    x.imI+x.imK*Real.sqrt 3,x.re-x.imJ*Real.sqrt 3]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> norm_num
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_mul' x y := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_succ,re_mul,imI_mul,imJ_mul,imK_mul] <;>
      ring_nf <;> norm_num

/-- **No nonscalar parabolics in the discriminant-six quaternion algebra.**
In the rational quaternion algebra with $i^2=-1$, $j^2=3$ and $ij=-ji$, write
$x=t+ui+vj+wij$. Its reduced norm $t^2+u^2-3v^2-3w^2$ vanishes only at zero. There is
an injective real matrix representation taking reduced norm to determinant and reduced
trace $2t$ to trace. Every norm-one element of trace $2$ or $-2$ is scalar, so this also
holds for the norm-one group of every order in this algebra.

Source: A. V. Sutherland, MIT 18.786, Spring 2024, Lecture 4, §4.3.1, p. 3,
<https://math.mit.edu/classes/18.786/2024/LectureNotes4.pdf>. The descent is derived here. -/
public theorem discriminant_six_no_parabolics :
    ∃ ρ : ℍ[ℚ,-1,3] →+* Matrix (Fin 2) (Fin 2) ℝ, Function.Injective ρ ∧
      ∀ x : ℍ[ℚ,-1,3], let N : ℚ := x.re^2+x.imI^2-3*x.imJ^2-3*x.imK^2
           ρ x = !![x.re+x.imJ*Real.sqrt 3,-x.imI+x.imK*Real.sqrt 3;
             x.imI+x.imK*Real.sqrt 3,x.re-x.imJ*Real.sqrt 3] ∧
           (N=0 ↔ x=0) ∧ (ρ x).det = (N:ℝ) ∧ (ρ x).trace = (2*x.re:ℚ) ∧
           (N=1 → (2*x.re=2 ∨ 2*x.re= -2) → x=1 ∨ x= -1) := by
  have detrep (x : B) : (rep x).det = (n x : ℝ) := by
    simp [rep,det_fin_two,n]; ring_nf; norm_num; ring
  refine ⟨rep,?_,?_⟩
  · apply (injective_iff_map_eq_zero _).2; intro x hx
    have H := detrep x; rw [hx,det_zero] at H
    exact anis x (by exact_mod_cast H.symm)
  · intro x N
    refine ⟨rfl,⟨anis x,by rintro rfl; norm_num [N]⟩,detrep x,?_,?_⟩
    · simp [rep,trace,Fin.sum_univ_succ]; ring
    · intro h ht; change n x = 1 at h; unfold n at h
      rcases ht with ht|ht
      · left; apply sub_eq_zero.mp; apply anis; simp [n]; nlinarith
      · right; apply eq_neg_of_add_eq_zero_left; apply anis; simp [n]; nlinarith

end QuaternionAlgebra
