/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # A second presentation of the rational Hamilton quaternions -/

namespace MetaMathlibExt
open QuaternionAlgebra
private abbrev H := Quaternion ℚ
private abbrev A := QuaternionAlgebra ℚ (-5) 0 (-6)
private def U : H := ⟨0,1,2,0⟩
private def V : H := ⟨0,2,-1,1⟩
private def W : H := ⟨0,2,-1,-5⟩
private def basis : QuaternionAlgebra.Basis H (-5:ℚ) 0 (-6) :=
  ⟨U,V,W,by apply QuaternionAlgebra.ext <;> decide +kernel,
    by apply QuaternionAlgebra.ext <;> decide +kernel,
    by apply QuaternionAlgebra.ext <;> decide +kernel,
    by apply QuaternionAlgebra.ext <;> decide +kernel⟩

/-- **Hamilton quaternions over the rationals have a minus-five, minus-six presentation.**
In the Hamilton basis take $U=i+2j$, $V=2i-j+k$. They anticommute and have squares $-5$
and $-6$. The coordinates of $U,V,UV$ have determinant $30$, giving an algebra equivalence.

Source: K. Conrad, [*History of class field theory*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/cfthistory.pdf),
Example 7.12, p. 22. The generator coordinates and determinant certificate are derived here. -/
public theorem hamilton_rationals_as_minus_five_minus_six :
    ∃ e : QuaternionAlgebra ℚ (-5) 0 (-6) ≃ₐ[ℚ] Quaternion ℚ,
      e ⟨0,1,0,0⟩ = ⟨0,1,2,0⟩ ∧ e ⟨0,0,1,0⟩ = ⟨0,2,-1,1⟩ ∧ e ⟨0,0,0,1⟩ = ⟨0,2,-1,-5⟩ ∧
      (!![1,2,2; 2,-1,-1; 0,1,-5] : Matrix (Fin 3) (Fin 3) ℚ).det = 30 := by
  let f : A →ₐ[ℚ] H := basis.liftHom
  have coord (r a b c : ℚ) : f ⟨r,a,b,c⟩=⟨r,a+2*b+2*c,2*a-b-c,b-5*c⟩ := by
    apply QuaternionAlgebra.ext <;>
      simp [f,Basis.liftHom,Basis.lift,basis,U,V,W] <;> ring
  have inj : Function.Injective f := by
    rintro ⟨r,a,b,c⟩ ⟨s,d,g,h⟩ E; rw [coord,coord] at E
    injection E with E₀ E₁ E₂ E₃; apply QuaternionAlgebra.ext <;> dsimp <;> linarith
  have sur : Function.Surjective f := by
    rintro ⟨r,a,b,c⟩
    refine ⟨⟨r,(a+2*b)/5,(2*a-b+c)/6,(2*a-b-5*c)/30⟩,?_⟩
    rw [coord]; apply QuaternionAlgebra.ext <;> dsimp <;> ring
  refine ⟨AlgEquiv.ofBijective f ⟨inj,sur⟩,?_,?_,?_,?_⟩
  · change f ⟨0,1,0,0⟩=_; rw [coord]; norm_num
  · change f ⟨0,0,1,0⟩=_; rw [coord]; norm_num
  · change f ⟨0,0,0,1⟩=_; rw [coord]; norm_num
  rw [Matrix.det_fin_three]; decide +kernel

end MetaMathlibExt
