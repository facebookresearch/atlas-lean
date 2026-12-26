/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Tactic

/-!
# Rotations in the disk coordinates at the two modular elliptic points

## References

* A. Sutherland, *18.783 Elliptic Curves*, Fall 2025, Lecture 18, Lemmas 18.7–18.8.
-/

namespace UpperHalfPlane
open UpperHalfPlane (I)
open scoped UpperHalfPlane MatrixGroups ComplexConjugate

private lemma den_ne (z u : ℍ) : (z : ℂ) - conj (u : ℂ) ≠ 0 := by
  intro h; have e := congrArg Complex.im (sub_eq_zero.mp h)
  simp only [Complex.conj_im] at e; change z.im = -u.im at e; linarith [z.im_pos,u.im_pos]

/-- **Rotations of the disk charts at the modular elliptic points.**
Let $z$ be in the complex upper half-plane and let $D_u(z)=(z-u)/(z-\bar u)$ there.
Put $i=\sqrt{-1}$ and $\rho=(-1+i\sqrt3)/2$. The modular generators $S:z\mapsto-1/z$
and $ST:z\mapsto-1/(z+1)$ multiply $D_i$ and $D_\rho$ by $-1$ and $\rho^2$, respectively.
Thus $D_i^2$ is invariant under $S$ and $D_\rho^3$ is invariant under $ST$.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 18](https://math.mit.edu/classes/18.783/2025/LectureNotes18.pdf), Fall 2025, Lemmas 18.7–18.8 and the chart diagram, pp. 5–6, identify the stabilizers and rotations in these disk coordinates. The particular multipliers for the displayed generators are computed here. -/
public theorem modular_elliptic_point_disk_rotations (z : ℍ) :
    let D := fun u w : ℍ => ((w : ℂ) - u) / ((w : ℂ) - conj (u : ℂ))
    let S := ModularGroup.S
    let U := ModularGroup.S * ModularGroup.T
    D I (S • z) = -D I z ∧ D ρ (U • z) = (ρ : ℂ) ^ 2 * D ρ z ∧
      (D I (S • z)) ^ 2 = (D I z) ^ 2 ∧ (D ρ (U • z)) ^ 3 = (D ρ z) ^ 3 := by
  intro D S U
  have hI : D I (S • z) = -D I z := by
    dsimp only [D]; rw [div_eq_iff (den_ne _ _),neg_div',div_mul_eq_mul_div,eq_div_iff (den_ne _ _)]
    rw [show (S • z : ℍ) = _ from modular_S_smul z]
    change ((-(z : ℂ))⁻¹-Complex.I)*((z:ℂ)-conj Complex.I)=
      -((z:ℂ)-Complex.I)*((-(z:ℂ))⁻¹-conj Complex.I)
    simp only [Complex.conj_I,sub_neg_eq_add]
    field_simp [z.ne_zero]; ring_nf; simp [Complex.I_sq]
  have rho_conj : conj (ρ : ℂ) = -(ρ : ℂ)-1 := by
    apply Complex.ext <;> norm_num [ρ]
  have rho_cube : (ρ : ℂ)^3=1 := by linear_combination ((ρ:ℂ)-1)*ρ_sq
  have hR : D ρ (U • z) = (ρ : ℂ)^2*D ρ z := by
    dsimp only [D]; rw [div_eq_iff (den_ne _ _),mul_div_assoc',div_mul_eq_mul_div,
      eq_div_iff (den_ne _ _)]
    have hz : (1 : ℂ)+(z:ℂ) ≠ 0 := by
      intro h; exact z.im_pos.ne' (by simpa using congrArg Complex.im h)
    simp only [U,mul_smul,modular_S_smul,modular_T_smul,coe_mk,coe_vadd,Complex.ofReal_one,
      rho_conj]
    have rho_four : (ρ : ℂ)^4 = ρ := by rw [show (4 : ℕ)=3+1 by decide,pow_succ,rho_cube,one_mul]
    field_simp [hz]; ring_nf; simp only [rho_cube,ρ_sq,rho_four]; ring
  refine ⟨hI,hR,by rw [hI,neg_sq],?_⟩
  rw [hR,mul_pow,←pow_mul,show 2*3=3*2 by decide,pow_mul,rho_cube,one_pow,one_mul]

end UpperHalfPlane
