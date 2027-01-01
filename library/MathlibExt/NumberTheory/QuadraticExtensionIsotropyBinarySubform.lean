/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Isotropy after adjoining a square root

## References
* P. L. Clark, [*Quadratic Forms over Global Fields*](https://web.archive.org/web/20210107203231id_/http://math.uga.edu/~pete/qforms-global.pdf),
  Theorem 21, p. 12.
-/

namespace MetaMathlibExt
open QuadraticAlgebra
variable {K ι : Type*} [Field K] [Fintype ι]
private def dot (w x y : ι → K) := ∑ i, w i * x i * y i
private lemma dot_comm (w x y : ι → K) : dot w x y = dot w y x := by
  apply Finset.sum_congr rfl; intro i _; ring
private lemma dot_combo (w x y z : ι → K) (s t : K) :
    dot w z (s • x + t • y) = s * dot w z x + t * dot w z y := by
  simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl
  intro i _; change _ * (s * x i + t * y i) = _; ring
private lemma coords (w : ι → K) (a : K) (x y : ι → K) :
    (∑ i, algebraMap K (QuadraticAlgebra K a 0) (w i) * (⟨x i,y i⟩ : QuadraticAlgebra K a 0)^2) =
      ⟨dot w x x + a * dot w y y, 2 * dot w x y⟩ := by
  apply QuadraticAlgebra.ext
  · change reₗ a 0 (∑ _, _) = _; rw [map_sum]
    simp only [dot,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; simp [sq,re_mul]; ring
  · change imₗ a 0 (∑ _, _) = _; rw [map_sum]; simp only [dot,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; simp [sq,im_mul]; ring

/-- **A quadratic extension detects binary subforms of a prescribed discriminant.**
Let $q$ be an anisotropic diagonal form with nonzero coefficients over a field $K$ of
characteristic different from two, and let $a$ be a nonsquare. Then $q$ has a nontrivial
zero over $K(\sqrt a)$ iff it contains a binary subform of determinant square class $-a$: in
an orthogonal basis of that subform, the product of its two diagonal coefficients is $-a$
times a nonzero square.
The nonvanishing of the coefficients is the source's standing nondegeneracy convention; it
Clark states `w i ≠ 0` explicitly; omitting that hypothesis is derived here.

Source: P. L. Clark, [*Quadratic Forms over Global Fields*](https://web.archive.org/web/20210107203231id_/http://math.uga.edu/~pete/qforms-global.pdf),
Theorem 21, p. 12. -/
public theorem quadratic_extension_isotropy_binary_subform (a : K) (ha : ¬IsSquare a)
    (h2 : (2 : K) ≠ 0) (w : ι → K)
    (han : ∀ x : ι → K, (∑ i, w i * x i ^ 2) = 0 → x = 0) :
    (∃ z : ι → QuadraticAlgebra K a 0, z ≠ 0 ∧
      (∑ i, algebraMap K (QuadraticAlgebra K a 0) (w i) * z i ^ 2) = 0) ↔
    ∃ x y : ι → K, LinearIndependent K ![x,y] ∧ (∑ i, w i * x i * y i) = 0 ∧
      ∃ s : K, s ≠ 0 ∧ (∑ i, w i * x i ^ 2) * (∑ i, w i * y i ^ 2) = -a * s ^ 2 := by
  classical
  have an : a ≠ 0 := fun h ↦ ha (h ▸ ⟨0, (zero_mul _).symm⟩)
  have val (x : ι → K) : (∑ i, w i * x i ^ 2) = dot w x x := by simp [dot,sq,mul_assoc]
  simp_rw [val]; change _ ↔ ∃ x y, LinearIndependent K ![x,y] ∧ dot w x y = 0 ∧ _
  have nz {x : ι → K} (e : dot w x x = 0) := han x ((val x).trans e)
  constructor
  · rintro ⟨z,hn,hz⟩
    let x i := (z i).re; let y i := (z i).im
    rw [show (∑ i, algebraMap K (QuadraticAlgebra K a 0) (w i) * z i ^ 2) = _ from
      coords w a x y, QuadraticAlgebra.ext_iff] at hz
    obtain ⟨h1,h2'⟩ := hz
    change dot w x x + a * dot w y y = 0 at h1; change 2 * dot w x y = 0 at h2'
    have xy := (mul_eq_zero.mp h2').resolve_left h2
    have yy : dot w y y ≠ 0 := by
      intro e; rw [e,mul_zero,add_zero] at h1; apply hn; funext i
      exact QuadraticAlgebra.ext (congrFun (nz h1) i) (congrFun (nz e) i)
    have xx : dot w x x ≠ 0 := by intro e; rw [e,zero_add] at h1; exact mul_ne_zero an yy h1
    refine ⟨x,y,LinearIndependent.pair_iff.mpr ?_,xy,dot w y y,yy,?_⟩
    · intro s t he
      have hx := dot_combo w x y x s t; have hy := dot_combo w x y y s t
      rw [he,xy,mul_zero,add_zero] at hx; rw [he,dot_comm w y x,xy,mul_zero,zero_add] at hy
      have zero (v : ι → K) : dot w v 0 = 0 := by simp [dot]
      rw [zero] at hx hy; exact ⟨(mul_eq_zero.mp hx.symm).resolve_right xx,
        (mul_eq_zero.mp hy.symm).resolve_right yy⟩
    · linear_combination dot w y y * h1
  · rintro ⟨x,y,li,xy,s,sn,hs⟩
    let c := dot w y y
    have cn : c ≠ 0 := by
      intro e; change _ * c = _ at hs; rw [e,mul_zero] at hs
      exact (mul_ne_zero (neg_ne_zero.mpr an) (pow_ne_zero _ sn)) hs.symm
    let z (i : ι) : QuadraticAlgebra K a 0 := ⟨c*x i,s*y i⟩
    refine ⟨z,?_,?_⟩
    · intro e
      have ey : y = 0 := by
        funext i
        exact (mul_eq_zero.mp (congrArg QuadraticAlgebra.im (congrFun e i))).resolve_left sn
      exact cn (by simp [c,ey,dot])
    · rw [show (∑ i, algebraMap K (QuadraticAlgebra K a 0) (w i) * z i ^ 2) = _ from
        coords w a (fun i ↦ c*x i) (fun i ↦ s*y i), QuadraticAlgebra.ext_iff]
      have sc (i j : K) (v v' : ι → K) : dot w (fun k ↦ i*v k) (fun k ↦ j*v' k) =
          i*j*dot w v v' := by
        simp only [dot,Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      simp only [sc,xy,mul_zero,re_zero,im_zero]; refine ⟨?_,trivial⟩
      change dot w x x * c = _ at hs; change c*c*dot w x x+a*(s*s*c)=0
      linear_combination c * hs

end MetaMathlibExt
