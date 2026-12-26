/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Tangency of the horizontal axis to the parabola -/

namespace MetaMathlibExt
open Polynomial

/-- **The tangent intersection algebra of the parabola is two-dimensional.**
Write $x$ for the inner and $y$ for the outer polynomial variable. The coordinate ring over
$\mathbb C$ of the intersection $y=x^2$, $y=0$ is isomorphic as an algebra to
$\mathbb C[x]/(x^2)$, and its complex dimension is two.

Source: P. L. Clark, [*Supplementary Lecture Notes on Elliptic Curves*](https://web.archive.org/web/20210107203142id_/http://math.uga.edu/~pete/8430Elliptic_Curves.pdf),
§3.4, tangent-parabola example, p. 23. -/
public theorem tangent_parabola_intersection_algebra :
    let I := Ideal.span ({X - C (X ^ 2), X} : Set ℂ[X][X])
    Nonempty ((ℂ[X][X] ⧸ I) ≃ₐ[ℂ] (ℂ[X] ⧸ Ideal.span ({X ^ 2} : Set ℂ[X]))) ∧
      Module.finrank ℂ (ℂ[X][X] ⧸ I) = 2 := by
  let I := Ideal.span ({X - C (X ^ 2), X} : Set ℂ[X][X])
  let U := AdjoinRoot (X^2 : ℂ[X])
  let ev : ℂ[X][X] →ₐ[ℂ] ℂ[X] := (aeval (R := ℂ[X]) (0 : ℂ[X])).restrictScalars ℂ
  let f : ℂ[X][X] →ₐ[ℂ] U := (AdjoinRoot.mkₐ (X^2 : ℂ[X])).comp ev
  have ef (p : ℂ[X][X]) : f p = AdjoinRoot.mk _ (p.eval 0) := by simp [f,ev]
  have sx : X ∈ I := Ideal.subset_span (by simp)
  have diff : X - C (X^2 : ℂ[X]) ∈ I := Ideal.subset_span (by simp)
  have cx : C (X^2 : ℂ[X]) ∈ I := by simpa using I.sub_mem sx diff
  have ker : I = RingHom.ker f.toRingHom := by
    apply le_antisymm
    · apply Ideal.span_le.mpr; rintro z (rfl | hz)
      · change f _ = 0; rw [ef]; simp [AdjoinRoot.mk_self]
      · rcases hz with rfl; change f X = 0; rw [ef]; simp
    · intro p hp
      change f p = 0 at hp
      have z : AdjoinRoot.mk (X^2 : ℂ[X]) (p.eval 0) = 0 := (ef p) ▸ hp
      obtain ⟨q,hq⟩ := (AdjoinRoot.mk_eq_zero.mp z)
      have ce : C (p.eval 0) ∈ I := by rw [hq,map_mul]; exact I.mul_mem_right _ cx
      have dv : X ∣ p - C (p.eval 0) := by simpa using (X_sub_C_dvd_sub_C_eval (p := p) (a := 0))
      have H := I.add_mem (I.mem_of_dvd dv sx) ce
      simpa using H
  have sur : Function.Surjective f := by
    intro y; obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective y; exact ⟨C p,by simp [ef]⟩
  let e₁ : (ℂ[X][X] ⧸ I) ≃ₐ[ℂ] (ℂ[X][X] ⧸ RingHom.ker f.toRingHom) :=
    Ideal.quotientEquivAlgOfEq ℂ ker
  let e₂ : (ℂ[X][X] ⧸ RingHom.ker f.toRingHom) ≃ₐ[ℂ] U :=
    Ideal.quotientKerAlgEquivOfSurjective (f := f) sur
  let e := e₁.trans e₂
  have hdim : Module.finrank ℂ U = 2 := by
    let pb : PowerBasis ℂ U := AdjoinRoot.powerBasis (pow_ne_zero 2 (X_ne_zero (R := ℂ)))
    exact pb.finrank.trans ((AdjoinRoot.powerBasis_dim _).trans (natDegree_X_pow 2))
  exact ⟨⟨e⟩, e.toLinearEquiv.finrank_eq.trans hdim⟩

end MetaMathlibExt
