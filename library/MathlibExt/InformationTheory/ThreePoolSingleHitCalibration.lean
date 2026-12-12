/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Real

/-- **Three pool sizes calibrate a detector that responds only to a single positive.**
Items are independently positive with probability $0<q<1$. A detector reports positive
with probability $b$ unless its pool contains exactly one positive, in which case its chance
increases by $g>0$, with $b\ge0$ and $b+g\le1$. Record its response rates $x,y,z$ for pools
of sizes one, two and three. Put $d=y-x$, $e=z-x$ and $a=3d-2e+\sqrt{(3d-2e)^2+3d^2}$.
The readings recover $q$ as $(1-d/a)/2$, the baseline as $x-a$ and the gain as $a/q$.
Conversely these inferred parameters characterize feasible triples without a division by
$y-x$, so a flat first pair of readings is allowed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.7, p. 662, poses squared-loss estimation for repeated coin
flips. Proved here: exact calibration and feasibility for a single-positive pool detector.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem three_pool_single_hit_calibration (x y z : ℝ) :
    let d := y-x; let e := z-x; let c := 3*d-2*e; let A := c+sqrt (c^2+3*d^2)
    let Q := (1-d/A)/2; let B := x-A; let G := A/Q
    let fit := fun b g q : ℝ => b+g*q=x ∧ b+2*g*q*(1-q)=y ∧ b+3*g*q*(1-q)^2=z
    let legal := fun b g q : ℝ => 0≤b ∧ b+g≤1 ∧ 0<g ∧ 0<q ∧ q<1
    (∀ b g q,legal b g q ∧ fit b g q ↔ legal B G Q ∧ 0<A ∧ b=B ∧ g=G ∧ q=Q) ∧
      ((∃ b g q,legal b g q ∧ fit b g q) ↔ 0<A ∧ legal B G Q) ∧
      (0<A → (x=y ↔ Q=1/2)) := by
  intro d e c A Q B G fit legal
  have rad : 0≤c^2+3*d^2 := by positivity
  have sq : A^2-2*c*A=3*d^2 := by dsimp only [A]; nlinarith only [sq_sqrt rad]
  have inverse b g q (lg : legal b g q) (ff : fit b g q) : b=B ∧ g=G ∧ q=Q ∧ 0<A := by
    obtain ⟨_,_,gp,qp,qu⟩ := lg; obtain ⟨f₁,f₂,f₃⟩ := ff
    let a := g*q; have ap : 0<a := mul_pos gp qp
    have d₀ : d=a*(1-2*q) := by dsimp only [d,a]; linarith only [f₁,f₂]
    have e₀ : e=a*(3*(1-q)^2-1) := by dsimp only [e,a]; linarith only [f₁,f₃]
    have eq : a^2-2*c*a=3*d^2 := by dsimp only [c]; rw [d₀,e₀]; ring
    have ac : 0≤a-c := by
      have prod : 0≤a*(a-c) := by nlinarith only [eq,sq_nonneg a,sq_nonneg d]
      exact nonneg_of_mul_nonneg_right prod ap
    have root : sqrt (c^2+3*d^2)=a-c := (sqrt_eq_iff_eq_sq rad ac).mpr (by linarith only [eq])
    have aa : A=a := by dsimp only [A]; rw [root]; ring
    have qq : Q=q := by dsimp only [Q]; rw [aa,d₀]; field_simp; ring
    exact ⟨by dsimp only [B]; rw [aa]; dsimp only [a]; linarith only [f₁],
      by dsimp only [G]; rw [aa,qq]; dsimp only [a]; field_simp,qq.symm,aa ▸ ap⟩
  have fitBack (ap : 0<A) (qp : 0<Q) : fit B G Q := by
    have gq : G*Q=A := div_mul_cancel₀ _ qp.ne'
    have dd : d=A*(1-2*Q) := by dsimp only [Q]; field_simp; ring
    have ee : e=A*(3*(1-Q)^2-1) := by
      apply (mul_right_cancel₀ ap.ne'); dsimp only [Q,c] at sq ⊢; field_simp [ap.ne']
      nlinarith only [sq,congrArg (fun v : ℝ => v*A) sq]
    dsimp only [fit,B]; rw [gq]; constructor
    · ring
    · constructor
      · rw [mul_assoc 2 G Q,gq]; dsimp only [d] at dd; linarith only [dd]
      · rw [mul_assoc 3 G Q,gq]; dsimp only [e] at ee; linarith only [ee]
  have one b g q : legal b g q ∧ fit b g q ↔ legal B G Q ∧ 0<A ∧ b=B ∧ g=G ∧ q=Q := by
    constructor
    · rintro ⟨lg,ff⟩; obtain ⟨eb,eg,eq,ap⟩ := inverse _ _ _ lg ff
      exact ⟨eb ▸ eg ▸ eq ▸ lg,ap,eb,eg,eq⟩
    · rintro ⟨lg,ap,rfl,rfl,rfl⟩; exact ⟨lg,fitBack ap lg.2.2.2.1⟩
  refine ⟨one,⟨?_,?_⟩,?_⟩
  · rintro ⟨b,g,q,h⟩; exact ⟨((one _ _ _).mp h).2.1,((one _ _ _).mp h).1⟩
  · rintro ⟨ap,lg⟩; exact ⟨B,G,Q,lg,fitBack ap lg.2.2.2.1⟩
  · intro ap; dsimp only [Q,d]; constructor <;> intro h
    · rw [h,sub_self,zero_div]; ring
    · field_simp [ap.ne'] at h; linarith only [h]

end InformationTheory
