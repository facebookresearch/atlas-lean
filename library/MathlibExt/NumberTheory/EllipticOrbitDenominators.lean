/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.UniqueReducedFormInClass
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Tactic

/-!
# Arithmetic descriptions of the elliptic modular orbits

The two discriminants $-4$ and $-3$ have only one reduced positive form each. This
allows a congruence solution to be recovered as a modular translate, not just as a
point fixed by some elliptic matrix.
-/

namespace MathlibExt.NumberTheory
open Matrix UpperHalfPlane BinaryQuadraticForm
open scoped MatrixGroups

private lemma smallReduced {A B C e : ℤ} (he : e = 0 ∨ e = 1) (hr : IsGaussReduced A B C)
    (hD : discrim A B C = e ^ 2 - 4) : (A,B,C)=(1,e,1) := by
  have ha := hr.pos; have hc := hr.le; obtain ⟨lo,hi⟩ := hr.loose_bounds
  change B^2-4*A*C=e^2-4 at hD
  have bound : A≤1 := by
    nlinarith [mul_nonneg (by omega : 0≤A-B) (by omega : 0≤A+B),
    mul_nonneg ha.le (sub_nonneg.mpr hc),sq_nonneg e]
  have a : A=1 := by omega
  subst A; have bnd := hr.boundary
  rcases he with rfl|rfl <;> interval_cases B <;> norm_num at hD ⊢ <;> omega

private lemma orbitCriterion (e : ℤ) (he : e = 0 ∨ e = 1) (w z : ℍ)
    (root : (w : ℂ) ^ 2 + e * w + 1 = 0) :
    (∃ g : SL(2, ℤ), z=g • w) ↔
      ∃ a c : ℤ, 0<c ∧ c∣a^2-e*a+1 ∧ (z:ℂ)=(a+w)/c := by
  let f : ℤ × ℤ × ℤ := (1,e,1)
  have hf : Int.gcd (Int.gcd f.1 f.2.1 : ℤ) f.2.2=1 := by simp [f]
  have neg : discrim f.1 f.2.1 f.2.2<0 := by rcases he with rfl|rfl <;> decide
  have fw : (f.1:ℂ)*(w:ℂ)^2+f.2.1*w+f.2.2=0 := by simpa [f] using root
  constructor
  · rintro ⟨g,rfl⟩
    let A := g 0 0; let B := g 0 1; let C := g 1 0; let D := g 1 1
    have det : A*D-B*C=1 := (det_fin_two _).symm.trans g.prop
    let c := C^2-e*C*D+D^2; let a := B*D-e*B*C+A*C
    have pos : 0<c := by
      have rows : C≠0 ∨ D≠0 := by by_contra! h; simp [h.1,h.2] at det
      rcases rows with r|r <;> rcases he with rfl|rfl <;> dsimp [c] <;>
        nlinarith [sq_pos_of_ne_zero r,sq_nonneg (C-D),sq_nonneg D,sq_nonneg C]
    refine ⟨a,c,pos,⟨A^2-e*A*B+B^2,?_⟩,?_⟩
    · dsimp [a,c]; linear_combination (e*(B*D-e*B*C+A*C)-A*D+B*C-1)*det
    · have nz : (C:ℂ)*w+D≠0 := int_mul_add_ne_zero w.im_ne_zero (by
        by_contra! h; simp [h.1,h.2] at det)
      have det' : (A:ℂ)*D-B*C=1 := by exact_mod_cast det
      rw [coe_specialLinearGroup_apply]; change ((A:ℂ)*w+B)/((C:ℂ)*w+D)=(a+w)/c
      apply (div_eq_div_iff nz (by exact_mod_cast pos.ne')).mpr
      dsimp [a,c]; push_cast
      linear_combination -(C:ℂ)*root + (((D:ℂ)-(e:ℂ)*C)*w-(C:ℂ))*det'
  · rintro ⟨a,c,pos,⟨d,hd⟩,zv⟩
    let F : ℤ × ℤ × ℤ := (c,e-2*a,d)
    have disc : discrim F.1 F.2.1 F.2.2=e^2-4 := by dsimp [F,discrim]; linear_combination 4*hd
    have dn : discrim F.1 F.2.1 F.2.2<0 := by rw [disc]; rcases he with rfl|rfl <;> decide
    obtain ⟨⟨A,B,C⟩,⟨eq,red⟩,_⟩ :=
      MetaMathlibExt.existsUnique_gaussReduced_properlyEquivalent F pos dn
    have eg := smallReduced he red (eq.discrim_eq.trans disc)
    rw [eg] at eq
    obtain ⟨g,hg⟩ := eq.symm
    have R := (substitute_root hf (show 0<f.1 by norm_num [f]) neg fw g).2.2.2.2
    change F=substitute f g at hg; rw [← hg] at R
    refine ⟨g⁻¹,root_unique (a := c) (b := e-2*a) (c := d) pos.ne' ?_ R⟩
    rw [zv]; push_cast; field_simp [show (c:ℂ)≠0 by exact_mod_cast pos.ne']
    have hdc : (a:ℂ)^2-e*a+1=c*d := by exact_mod_cast hd
    linear_combination root-hdc

/-- **Divisibility characterizes both elliptic orbits of the integral modular group.**
A point $z$ of the upper half-plane lies in the $\mathrm{SL}_2(\mathbb Z)$-orbit of $i$ if and
only if $z=(a+i)/c$ for some integers $a$ and $c$ with $c>0$ and $c\mid a^2+1$. With
$\rho=(-1+i\sqrt3)/2$, it lies in the orbit of $\rho$ if and only if $z=(a+\rho)/c$ for some
integers $a$ and $c$ with $c>0$ and $c\mid a^2-a+1$.

Source: Keith Conrad, *SL₂(ℤ)*, Theorem A.4, p. 16,
<https://kconrad.math.uconn.edu/blurbs/grouptheory/SL(2,Z).pdf>, which proves both directions.
The proof of the converse via reduced binary quadratic forms is derived here. -/
public theorem elliptic_orbit_denominators (z : ℍ) :
    ((∃ g : SL(2, ℤ), z = g • UpperHalfPlane.I) ↔
      ∃ a c : ℤ, 0<c ∧ c∣a^2+1 ∧ (z:ℂ)=(a+UpperHalfPlane.I)/c) ∧
    ((∃ g : SL(2, ℤ), z = g • ρ) ↔ ∃ a c : ℤ, 0<c ∧ c∣a^2-a+1 ∧ (z:ℂ)=(a+ρ)/c) := by
  constructor
  · simpa using orbitCriterion 0 (Or.inl rfl) UpperHalfPlane.I z (by simp [coe_I])
  · simpa using orbitCriterion 1 (Or.inr rfl) ρ z (by rw [ρ_sq]; push_cast; ring)

end MathlibExt.NumberTheory
