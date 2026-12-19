/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-! # An invertible Gaussian residue and a contrasting common divisor -/

namespace MetaMathlibExt

-- The proof of noninvertibility uses that the common factor `-1 + 2i` is not a unit; this fact
-- is not one of the stated conclusions.
/-- **An explicit Gaussian modular inverse and a common-factor obstruction.**
For a Gaussian integer $m$, write $\bar z$ for the image of $z$ in $\mathbb Z[i]/(m)$. In
$\mathbb Z[i]$, $(7+3i)(57-46i) + (10+91i)(1+6i) = 1$. Modulo $m = 10+91i$, the residues
satisfy $\overline{7+3i}\cdot\overline{57-46i} = 1$, and $\overline{7+3i}$ is a unit. In
contrast, $-1+2i$ divides both $1+8i$ and $11+3i$, and modulo $m = 11+3i$ the residue
$\overline{1+8i}$ is not a unit.

Source: K. Conrad, [*The Gaussian integers*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/Zinotes.pdf),
Examples 7.7–7.8, pp. 19–20, and the Bézout identity (5.2). -/
public theorem gaussian_linear_congruences_invertible_and_obstructed :
    let q (m : GaussianInt) := Ideal.Quotient.mk (Ideal.span {m})
    (⟨7, 3⟩ : GaussianInt) * ⟨57, -46⟩ + (⟨10, 91⟩ : GaussianInt) * ⟨1, 6⟩ = 1 ∧
    q ⟨10, 91⟩ ⟨7, 3⟩ * q ⟨10, 91⟩ ⟨57, -46⟩ = 1 ∧ IsUnit (q ⟨10, 91⟩ ⟨7, 3⟩) ∧
    (⟨-1, 2⟩ : GaussianInt) ∣ ⟨1, 8⟩ ∧ (⟨-1, 2⟩ : GaussianInt) ∣ ⟨11, 3⟩ ∧
    ¬IsUnit (q ⟨11, 3⟩ ⟨1, 8⟩) := by
  let α : GaussianInt := ⟨7,3⟩; let β : GaussianInt := ⟨10,91⟩
  let γ : GaussianInt := ⟨57,-46⟩; let δ : GaussianInt := ⟨1,6⟩
  let m : GaussianInt := ⟨11,3⟩; let x : GaussianInt := ⟨1,8⟩; let t : GaussianInt := ⟨-1,2⟩
  let q (b : GaussianInt) := Ideal.Quotient.mk (Ideal.span {b})
  have z (b : GaussianInt) : q b b=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have E : α*γ+β*δ=1 := by decide +kernel
  have H := congrArg (q β) E; rw [map_add,map_mul,map_mul,z,zero_mul,add_zero,map_one] at H
  have A : t∣x := ⟨⟨3,-2⟩,by decide⟩
  have B : t∣m := ⟨⟨-1,-5⟩,by decide⟩
  have U : ¬IsUnit t := by
    rw [Zsqrtd.isUnit_iff_norm_isUnit,Int.isUnit_iff]; decide +kernel
  refine ⟨E,H,IsUnit.of_mul_eq_one _ H,A,B,?_⟩
  intro unit
  obtain ⟨u,hu⟩ := unit
  obtain ⟨s,S⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : GaussianInt ⧸ Ideal.span {m})
  have V : q m (x*s)=q m 1 := by rw [map_mul,map_one,← hu,S]; exact u.mul_inv
  have D := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp V)
  exact U (isUnit_of_dvd_one (by simpa using dvd_sub (dvd_mul_of_dvd_left A s) (B.trans D)))

end MetaMathlibExt
