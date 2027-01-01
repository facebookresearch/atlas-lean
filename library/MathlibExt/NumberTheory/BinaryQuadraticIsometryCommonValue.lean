/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Isometry of binary quadratic forms with a common represented value

## References
* P. L. Clark, [*Quadratic Forms Chapter I: Witt's Theory*](https://web.archive.org/web/20210107203631id_/http://math.uga.edu/~pete/quadraticforms.pdf),
  Corollary 5.3, pp. 12–13.
-/

namespace MetaMathlibExt
open Matrix
variable {K : Type*} [Field K]
private abbrev M (K : Type*) := Matrix (Fin 2) (Fin 2) K
private def mat (a b c : K) : M K := !![a,b;b,c]
private def q (a b c x y : K) := a*x^2+2*b*x*y+c*y^2
private def disc (a b c : K) := a*c-b^2
private def cong (A B : M K) := ∃ P : (M K)ˣ, P.val.transpose * A * P.val = B
private lemma chain {A B C : M K} (h : cong A B) (g : cong B C) : cong A C := by
  obtain ⟨P,rfl⟩ := h; obtain ⟨Q,rfl⟩ := g; refine ⟨P*Q,?_⟩
  simp only [Units.val_mul,transpose_mul,mul_assoc]
private lemma rev {A B : M K} (h : cong A B) : cong B A := by
  obtain ⟨P,rfl⟩ := h; refine ⟨P⁻¹,?_⟩
  have H : P.val * (↑P⁻¹ : M K) = 1 := P.val_inv
  simp only [mul_assoc, H, mul_one]; rw [← mul_assoc,← transpose_mul,H,transpose_one,one_mul]
private lemma std {a b c x y v : K} (he : q a b c x y = v) (hn : v ≠ 0) :
    cong (mat a b c) (mat v 0 (v*disc a b c)) := by
  let U : M K := !![x,-(b*x+c*y);y,a*x+b*y]
  have det : U.det=v := by rw [←he]; simp [U,det_fin_two,q]; ring
  refine ⟨GeneralLinearGroup.mkOfDetNeZero U (det ▸ hn),?_⟩
  change U.transpose * mat a b c * U = _; rw [←he]; ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,U,disc,q,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
private lemma some_value (a b c : K) (hd : disc a b c ≠ 0) (h2 : (2 : K) ≠ 0) :
    ∃ x y, q a b c x y ≠ 0 := by
  by_cases ha : a=0
  · subst a; by_cases hc : c=0
    · subst c; refine ⟨1,1,?_⟩; simp [disc] at hd; simpa [q] using mul_ne_zero h2 hd
    · exact ⟨0,1,by simpa [q] using hc⟩
  · exact ⟨1,0,by simpa [q] using ha⟩

/-- **A common nonzero value and the discriminant classify regular binary quadratic forms.**
Over a field of characteristic different from two, write a binary form as
$ax^2+2bxy+cy^2$, with determinant $ac-b^2$. Two such forms of nonzero determinant are
isometric if and only if their determinants have the same square class and the forms
represent at least one common nonzero scalar. The nonzero determinant of the first form is
the source's hypothesis; the proof does not need it, since under either side of the equivalence
Clark assumes both forms are nondegenerate; omitting nondegeneracy of the first form is derived
here.

Source: P. L. Clark, [*Quadratic Forms Chapter I: Witt's Theory*](https://web.archive.org/web/20210107203631id_/http://math.uga.edu/~pete/quadraticforms.pdf),
Corollary 5.3, pp. 12–13; the discriminant used here is the determinant modulo squares. -/
public theorem binary_quadratic_isometry_common_value (h2 : (2 : K) ≠ 0) (a b c A B C : K)
    (hD : A * C - B ^ 2 ≠ 0) :
    (∃ P : (Matrix (Fin 2) (Fin 2) K)ˣ, P.val.transpose * !![a,b;b,c] * P.val = !![A,B;B,C]) ↔
      (∃ s : K, s ≠ 0 ∧ A*C-B^2 = (a*c-b^2)*s^2) ∧
      ∃ v : K, v ≠ 0 ∧ (∃ x y : K, a*x^2+2*b*x*y+c*y^2=v) ∧
        ∃ x y : K, A*x^2+2*B*x*y+C*y^2=v := by
  change cong (mat a b c) (mat A B C) ↔ (∃ s : K, s ≠ 0 ∧ disc A B C = disc a b c*s^2) ∧
    ∃ v : K, v ≠ 0 ∧ (∃ x y, q a b c x y = v) ∧ ∃ x y, q A B C x y = v
  constructor
  · rintro ⟨P,hP⟩
    have det := congrArg Matrix.det hP; rw [det_mul,det_mul,det_transpose] at det
    have detMat (i j k : K) : (mat i j k).det=disc i j k := by simp [mat,disc,det_fin_two,sq]
    rw [detMat,detMat] at det
    obtain ⟨x,y,hn⟩ := some_value A B C hD h2
    refine ⟨⟨P.val.det,GeneralLinearGroup.det_ne_zero P,by linear_combination -det⟩,
      q A B C x y,hn,⟨P.val 0 0*x+P.val 0 1*y,P.val 1 0*x+P.val 1 1*y,?_⟩,⟨x,y,rfl⟩⟩
    have h (i j : Fin 2) := congrArg (fun m : M K ↦ m i j) hP
    have e := h 0 0; have f := h 0 1; have g := h 1 1
    simp [mat,Matrix.mul_apply,Fin.sum_univ_two] at e f g; dsimp [q]
    linear_combination x^2*e + (2*x*y)*f + y^2*g
  · rintro ⟨⟨s,sn,hs⟩,v,vn,⟨x,y,he⟩,⟨z,t,hf⟩⟩
    apply chain (std he vn); apply fun h ↦ chain h (rev (std hf vn))
    let U : M K := !![1,0;0,s]
    refine ⟨GeneralLinearGroup.mkOfDetNeZero U (by simpa [U,det_fin_two] using sn),?_⟩
    change U.transpose * _ * U = _; rw [hs]; ext i j
    fin_cases i <;> fin_cases j <;> simp [mat,U,Matrix.mul_apply,Fin.sum_univ_two]; ring

end MetaMathlibExt
