/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Ternary anisotropy implies quaternary anisotropy

For a ternary diagonal form, the additional coefficient can be chosen as the product of
the three old ones. Diagonalizing an arbitrary ternary form in characteristic different
from two then gives the dimension jump without computing a Witt ring.

## References

* P. L. Clark, *Quadratic forms over fields II: Structure of the Witt ring*, Theorem 9, p. 4,
  <https://web.archive.org/web/20210313122055id_/http://alpha.math.uga.edu/~pete/quadraticforms2.pdf>.
-/

namespace QuadraticForm

open _root_.QuadraticMap

/-- **The determinant extension of a diagonal ternary form.**
Over any field, $\langle a,b,c\rangle$ is anisotropic if and only if
$\langle a,b,c,abc\rangle$ is anisotropic.

Source: P. L. Clark, *Quadratic forms over fields II: Structure of the Witt ring*, Theorem 9,
p. 4, <https://web.archive.org/web/20210313122055id_/http://alpha.math.uga.edu/~pete/quadraticforms2.pdf>. The coordinate equivalence
and its extension to diagonal forms in characteristic two are derived here. -/
public theorem ternary_anisotropy_extend_det {K : Type*} [Field K] (a b c : K) :
    (∀ x y z : K, a*x^2+b*y^2+c*z^2 = 0 → x = 0 ∧ y = 0 ∧ z = 0) ↔
    (∀ x y z w : K, a*x^2+b*y^2+c*z^2+a*b*c*w^2 = 0 → x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0) := by
  constructor
  · intro H x y z w h
    have hb : b ≠ 0 := fun hb ↦ one_ne_zero ((H 0 1 0 (by simp [hb])).2.1)
    let D := z^2 + a*b*w^2
    have hD : D = 0 := (H (x*z-b*y*w) (y*z+a*x*w) D (by
      dsimp only [D]; linear_combination (z^2+a*b*w^2)*h)).2.2
    have h' := H (b*w) z 0 (by dsimp only [D] at hD; linear_combination b*hD)
    have hw := (mul_eq_zero.mp h'.1).resolve_left hb
    have hz := h'.2.1
    obtain ⟨hx, hy, _⟩ := H x y z (by simpa [hw] using h)
    exact ⟨hx,hy,hz,hw⟩
  · intro H x y z h
    obtain ⟨hx,hy,hz,_⟩ := H x y z 0 (by simpa using h)
    exact ⟨hx,hy,hz⟩

/-- **No field of characteristic different from two has u-invariant three.**
If there is an anisotropic ternary quadratic form over the field, there is an anisotropic
quaternary quadratic form over it as well.

Source: P. L. Clark, *Quadratic forms over fields II: Structure of the Witt ring*, Theorem 9,
p. 4, <https://web.archive.org/web/20210313122055id_/http://alpha.math.uga.edu/~pete/quadraticforms2.pdf>. -/
public theorem exists_anisotropic_four_of_three {K : Type*} [Field K] [Invertible (2 : K)]
    (Q : QuadraticForm K (Fin 3 → K)) (hQ : Q.Anisotropic) :
    ∃ Q' : QuadraticForm K (Fin 4 → K), Q'.Anisotropic := by
  obtain ⟨w,⟨e⟩⟩ := Q.equivalent_weightedSumSquares
  have h : (weightedSumSquares K w).Anisotropic := by
    intro x hx
    have hz := hQ (e.symm x) (by rw [e.symm.map_app]; exact hx)
    exact e.symm.injective (hz.trans (map_zero e.symm).symm)
  have he : ∃ w : Fin 3 → K, (weightedSumSquares K w).Anisotropic := by
    have H : ∃ w : Fin (Module.finrank K (Fin 3 → K)) → K,
        (weightedSumSquares K w).Anisotropic := ⟨w,h⟩
    let P (n : ℕ) := ∃ w : Fin n → K, (weightedSumSquares K w).Anisotropic
    exact (congrArg P (Module.finrank_fin_fun (R := K) (n := 3))).mp H
  obtain ⟨v,hv⟩ := he
  have H (x y z : K) (ht : v 0*x^2+v 1*y^2+v 2*z^2 = 0) : x=0 ∧ y=0 ∧ z=0 := by
    have hz := hv ![x,y,z] (by simpa [weightedSumSquares_apply, Fin.sum_univ_succ,
      smul_eq_mul,pow_two,add_assoc] using ht)
    exact ⟨congrFun hz 0, congrFun hz 1, congrFun hz 2⟩
  let w' : Fin 4 → K := ![v 0, v 1, v 2, v 0*v 1*v 2]
  refine ⟨weightedSumSquares K w', ?_⟩
  intro x hx
  have H' := (ternary_anisotropy_extend_det (v 0) (v 1) (v 2)).mp H (x 0) (x 1) (x 2) (x 3)
  have hz := H' (by simpa [w',weightedSumSquares_apply, Fin.sum_univ_succ,smul_eq_mul,pow_two,
    add_assoc] using hx)
  funext i; fin_cases i
  · exact hz.1
  · exact hz.2.1
  · exact hz.2.2.1
  · exact hz.2.2.2

end QuadraticForm
