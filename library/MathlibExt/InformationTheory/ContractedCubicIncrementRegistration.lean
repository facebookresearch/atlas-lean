/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Unknown affine key contraction in successive cubic increments

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses polynomial evaluation words. The real affine key warp
and its independently calibrated increment records are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ContractedCubicIncrementRegistration

/-- **A centered cubic increment recorded with two independent calibrations.**
Let $P$ be a real polynomial of degree three and $Tx=sx+t$ with $0<s<1$. The first increment
$P(Tx)-P(x)$ then has a nonzero cubic coefficient. Before calibration it is a constant plus that
coefficient, the nonzero amplitude, times $D(x)=(x-c)^3+l(x-c)$. The next increment is the
same function at $Tx$. The unknown constant and the independent instrument gains
are absorbed into the two amplitudes and two offsets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan evaluates a polynomial to encode symbols. The centered
two-register increment model with affine key contraction is defined here. -/
def record (c l s t g f h b x : ℝ) :=
  let D := fun v : ℝ ↦ (v-c)^3+l*(v-c)
  (f+g*D x,b+h*D (s*x+t))

private theorem coeff (a b c d : ℝ)
    (zero : ∀ x ∈ [(0 : ℝ), 1, -1, 2], a * x ^ 3 + b * x ^ 2 + c * x + d = 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  have u := zero 0 (by simp); have v := zero 1 (by simp); have w := zero (-1) (by simp)
  have h := zero 2 (by simp); norm_num at u v w h; exact ⟨by linarith,by linarith,by linarith,u⟩

private theorem fit (c l g f C L G F : ℝ) (nz : g ≠ 0)
    (obs : ∀ x ∈ [(0 : ℝ), 1, -1, 2],
      f + g * ((x - c) ^ 3 + l * (x - c)) = F + G * ((x - C) ^ 3 + L * (x - C))) :
    g=G ∧ c=C ∧ l=L ∧ f=F := by
  have z := coeff (g-G) (-3*g*c+3*G*C) (g*(3*c^2+l)-G*(3*C^2+L))
    (f-g*(c^3+l*c)-F+G*(C^3+L*C)) (by intro x hx; linear_combination obs x hx)
  obtain rfl := sub_eq_zero.mp z.1
  have e : c=C := by apply mul_left_cancel₀ nz; linear_combination -z.2.1/3
  subst C; have k : l=L := by apply mul_left_cancel₀ nz; linear_combination z.2.2.1
  subst L; exact ⟨rfl,rfl,rfl,by linear_combination z.2.2.2⟩

/-- **Four keys recover a hidden contraction unless the centered linear term vanishes.**
Compare both increments at $0,1,-1,2$, with nonzero first-model amplitudes and
positive contraction slopes strictly below one. For $l\ne0$ the observations fix
the warp, the centered cubic shape and both calibrations. For a pure cube, each
slope in $(0,1)$ can produce exactly the same observations at every key, even if
the first register and its centered cubic are fixed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan's polynomial words use finite fields. This real
registration result for successive affine-warp increments and its pure-cube obstruction are
derived here. -/
theorem identify (c l s t g f h b C L S T G F H B : ℝ)
    (scale : s ∈ Set.Ioo (0 : ℝ) 1 ∧ S ∈ Set.Ioo (0 : ℝ) 1)
    (gain : g ≠ 0 ∧ h ≠ 0) (live : l ≠ 0) :
    ((∀ x∈[(0:ℝ),1,-1,2],record c l s t g f h b x=record C L S T G F H B x) ↔
      c=C ∧ l=L ∧ s=S ∧ t=T ∧ g=G ∧ f=F ∧ h=H ∧ b=B) ∧
      ∀ r∈Set.Ioo (0:ℝ) 1,∀ x,record 0 0 r 0 1 0 (1/r^3) 0 x=(x^3,x^3) := by
  have ns := scale.1.1.ne'; have nS := scale.2.1.ne'
  constructor
  · constructor
    · intro obs; obtain ⟨rfl,rfl,rfl,rfl⟩ := fit c l g f C L G F gain.1
        (fun x hx ↦ congrArg Prod.fst (obs x hx))
      have rewriteArm (v w k x : ℝ) (nv : v≠0) :
          k*((v*x+w-c)^3+l*(v*x+w-c))=
            (k*v^3)*((x-(c-w)/v)^3+(l/v^2)*(x-(c-w)/v)) := by field_simp; ring
      have second x hx := congrArg Prod.snd (obs x hx)
      dsimp only [record] at second
      have z := fit ((c-t)/s) (l/s^2) (h*s^3) b ((c-T)/S) (l/S^2) (H*S^3) B
        (mul_ne_zero gain.2 (pow_ne_zero _ ns)) (by
          intro x hx
          rw [←rewriteArm _ _ _ _ ns, ←rewriteArm _ _ _ _ nS]
          exact second x hx)
      have sq := z.2.2.1; field_simp at sq
      have ss : s=S := (pow_left_inj₀ scale.1.1.le scale.2.1.le (by decide : 2≠0)).mp
        (by linear_combination -sq)
      subst S; have dif := (div_left_inj₀ ns).mp z.2.1
      exact ⟨rfl,rfl,rfl,by linarith only [dif],rfl,rfl,
        mul_right_cancel₀ (pow_ne_zero _ ns) z.1,z.2.2.2⟩
    · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ _ _; rfl
  · intro r hr x; have nz := hr.1.ne'; apply Prod.ext <;> dsimp [record] <;> field_simp <;> ring

end MathlibExt.InformationTheory.ContractedCubicIncrementRegistration
