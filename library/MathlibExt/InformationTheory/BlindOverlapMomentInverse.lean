/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real Set MeasureTheory

/-- **Three overlap readings reconstruct two circular duty windows despite detector dropout.**
Two windows have widths $0<a\le b$ with $a+b\le1$ on a circle of circumference one.
Rotate one uniformly. Along a half revolution the overlap stays at $a$ for $(b-a)/2$, then
ramps to zero over length $a$. The detector is independently on with probability $0<p\le1$
and otherwise reports zero. The chance of positive overlap and the first two raw overlap moments
recover
the ordered widths and detector activity. Equal widths are allowed and are recognized by
the identity $CV/M^2=4/3$, with positive-overlap chance $C$, mean $M$ and raw second
moment $V$. The measurement need not distinguish the atom at maximum overlap.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334, poses a tail question for sums of uniform draws.
Here a uniform draw specifies the rotation, not a sum.
Proved here: the moment inverse for randomly aligned windows with independent zero dropout.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem blind_overlap_moment_inverse (a b p : ℝ) (ap : 0 < a) (ab : a ≤ b) (pp : 0 < p) :
    let J := fun (j : ℕ) => 2*p*((∫ _ in (0:ℝ)..(b-a)/2,a^j)+(∫ x in (0:ℝ)..a,x^j))
    let C := J 0; let M := J 1; let V := J 2; let D := C*V/M^2
    let r := 1-sqrt (4-3*D); let A := M*(1+r)/C; let B := A/r; let P := C/(A+B)
    C=p*(a+b) ∧ M=p*a*b ∧ V=p*a^2*(b-a/3) ∧ 1<D ∧ D≤4/3 ∧ (D=4/3 ↔ a=b) ∧
      r=a/b ∧ A=a ∧ B=b ∧ P=p ∧ ((a+b≤1 ∧ p≤1) ↔ A+B≤1 ∧ P≤1) := by
  intro J C M V D r A B P
  have bp := ap.trans_le ab; have sp := add_pos ap bp
  have eval (j : ℕ) : J j=2*p*(((b-a)/2)*a^j+a^(j+1)/(j+1)) := by
    dsimp only [J]; rw [intervalIntegral.integral_const,integral_pow]; simp
  have c : C=p*(a+b) := by change J 0=_; rw [eval]; norm_num; ring
  have m : M=p*a*b := by change J 1=_; rw [eval]; norm_num; ring
  have v : V=p*a^2*(b-a/3) := by change J 2=_; rw [eval]; norm_num; ring
  have frac : a/b≤1 := (div_le_one bp).mpr ab
  have q : 4-3*D=(1-a/b)^2 := by dsimp only [D]; rw [c,m,v]; field_simp; ring
  have raw : D-1=a*(2*b-a)/(3*b^2) := by dsimp only [D]; rw [c,m,v]; field_simp; ring
  have pos := div_pos (mul_pos ap (by linarith only [bp,ab] : 0<2*b-a)) (show 0<3*b^2 by positivity)
  have r₁ : r=a/b := by dsimp only [r]; rw [q,sqrt_sq (sub_nonneg.mpr frac)]; ring
  have a₁ : A=a := by dsimp only [A]; rw [m,c,r₁]; field_simp; ring
  have b₁ : B=b := by dsimp only [B]; rw [a₁,r₁]; field_simp
  have p₁ : P=p := by dsimp only [P]; rw [a₁,b₁,c]; field_simp
  refine ⟨c,m,v,sub_pos.mp (raw ▸ pos),by linarith only [q,sq_nonneg (1-a/b)],?_,r₁,a₁,b₁,p₁,?_⟩
  · constructor
    · intro e; have z : (1-a/b)^2=0 := by linarith only [q,e]
      have eq := sub_eq_zero.mp (sq_eq_zero_iff.mp z); exact (div_eq_one_iff_eq bp.ne').mp eq.symm
    · rintro rfl; rw [div_self ap.ne',sub_self,zero_pow (by decide : 2≠0)] at q; linarith only [q]
  · rw [a₁,b₁,p₁]

end InformationTheory
