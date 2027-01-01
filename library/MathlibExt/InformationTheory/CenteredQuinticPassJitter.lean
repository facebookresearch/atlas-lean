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
# Repeated centered address jitter for quintic words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan constructs evaluation codes from polynomials. The two-jump
real address model, unknown offsets and finite-read calibration are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CenteredQuinticPassJitter

/-- **One mean read after a centered left/right address jump.** Positive magnitudes
$a,b$ move the key by $-a$ or $b$, with the unique probabilities giving mean jump
zero. Iterating this operator uses independent draws, not a repeated common jump.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan describes code symbols given by polynomial evaluation.
The centered two-point address randomizer is defined here. -/
noncomputable def step (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) := (b*f (x-a)+a*f (x+b))/(a+b)

/-- **A quintic word in ascending coefficient order.** The three observed rows are
this polynomial, its one-step mean and its two-step mean, with one common site bias.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes polynomial messages by their evaluation words.
The real quintic address model for this calibration problem is defined here. -/
def word (p : Fin 6 → ℝ) (x : ℝ) := p 0+p 1*x+p 2*x^2+p 3*x^3+p 4*x^4+p 5*x^5

/-- **Repeated mean reads calibrate skew centered jitter and the nonlinear quintic terms.**
Read the same four named keys at zero, one and two independent passes. Each model
has positive jump sizes, arbitrary fixed offsets at the keys and a quintic message;
the reference leading coefficient is nonzero. Equal data force both jump sizes and
all coefficients from degree two on to agree. Exactly the affine difference can be
absorbed in the four offsets; nothing is required of offsets elsewhere.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan constructs words by field-polynomial evaluations. The
four-site real quintic calibration from centered independent passes is derived here. -/
theorem identify (p q : Fin 6 → ℝ) (a b A B : ℝ) (f g : ℝ → ℝ) (live : p 5 ≠ 0)
    (rates : 0 < a ∧ 0 < b ∧ 0 < A ∧ 0 < B) :
    let keys := [(0:ℝ),1,-1,2]
    let rows := fun p a b f x ↦ let s := step a b; let z := word p
      (z x+f x,s z x+f x,s (s z) x+f x)
    (∀ x∈keys,rows p a b f x=rows q A B g x) ↔
      a=A ∧ b=B ∧ (∀ i : Fin 6,2 ≤ i.val → p i=q i) ∧
      ∀ x∈keys,p 0+p 1*x+f x=q 0+q 1*x+g x := by
  intro keys rows; obtain ⟨pa,pb,pA,pB⟩ := rates
  let u := fun (p : Fin 6 → ℝ) (h : ℝ) ↦ 10*h*p 5
  let v := fun (p : Fin 6 → ℝ) h t ↦ h*(6*p 4+10*t*p 5)
  let w := fun (p : Fin 6 → ℝ) h t ↦ h*(3*p 3+4*t*p 4+5*(t^2+h)*p 5)
  let z := fun (p : Fin 6 → ℝ) h t ↦ h*(p 2+t*p 3+(t^2+h)*p 4+t*(t^2+2*h)*p 5)
  let D := fun p h t (x : ℝ) ↦ u p h*x^3+v p h t*x^2+w p h t*x+z p h t
  let E := fun p h t (x : ℝ) ↦ h*(u p h*(3*x+t)+v p h t)
  have one p a b x (den : a+b≠0) : step a b (word p) x=word p x+D p (a*b) (b-a) x := by
    dsimp [step,word,D,u,v,w,z]; field_simp; ring
  have two p a b x (den : a+b≠0) : step a b (step a b (word p)) x=
      step a b (word p) x+D p (a*b) (b-a) x+E p (a*b) (b-a) x := by
    change (b*step a b (word p) (x-a)+a*step a b (word p) (x+b))/(a+b)=_
    rw [one p a b (x-a) den,one p a b (x+b) den]; dsimp only [step]
    dsimp only [D,E]; field_simp; ring
  have da : a+b≠0 := (add_pos pa pb).ne'; have dA : A+B≠0 := (add_pos pA pB).ne'
  constructor
  · intro obs; have base x hx := congrArg Prod.fst (obs x hx)
    have eqD x (hx : x∈keys) : D p (a*b) (b-a) x=D q (A*B) (B-A) x := by
      have e := congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.1) (obs x hx); dsimp only [rows] at e base
      rw [one _ _ _ _ da,one _ _ _ _ dA] at e; linarith only [e,base x hx]
    have eqE x (hx : x∈keys) : E p (a*b) (b-a) x=E q (A*B) (B-A) x := by
      have e := obs x hx; simp only [rows,Prod.mk.injEq] at e; obtain ⟨_,h,k⟩ := e
      rw [two _ _ _ _ da,two _ _ _ _ dA] at k; linarith only [k,h,eqD x hx]
    have c0 := eqD 0 (by simp [keys]); have c1 := eqD 1 (by simp [keys])
    have cm := eqD (-1) (by simp [keys]); have c2 := eqD 2 (by simp [keys])
    dsimp only [D] at c0 c1 cm c2
    have U : u p (a*b)=u q (A*B) := by linear_combination (c2-3*c1+3*c0-cm)/6
    have V : v p (a*b) (b-a)=v q (A*B) (B-A) := by linear_combination (c1+cm-2*c0)/2
    have W : w p (a*b) (b-a)=w q (A*B) (B-A) := by linear_combination (c1-cm)/2-U
    have Z : z p (a*b) (b-a)=z q (A*B) (B-A) := by linear_combination c0
    have e := eqE 0 (by simp [keys]); have k := eqE 1 (by simp [keys]); dsimp only [E] at e k
    rw [←U,←V] at e k
    have nz : u p (a*b)≠0 := mul_ne_zero (by positivity) live
    have prod : a*b=A*B := by apply mul_right_cancel₀ nz; linear_combination (k-e)/3
    have skew : b-a=B-A := by
      rw [←prod] at e; apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero pa.ne' pb.ne') nz)
      linear_combination e
    have left : a=A := by
      apply mul_right_cancel₀ (add_pos pa pB).ne'; linear_combination prod-a*skew
    subst A; have right : b=B := by linarith only [skew]
    subst B
    have ph : 0<a*b := mul_pos pa pb
    have h5 : p 5=q 5 := mul_left_cancel₀ (by positivity : 10*(a*b)≠0) U
    dsimp only [v,w,z] at V W Z; rw [h5] at V W Z
    have h4 : p 4=q 4 := by apply mul_left_cancel₀ ph.ne'; linear_combination V/6
    rw [h4] at W Z; have h3 : p 3=q 3 := by apply mul_left_cancel₀ ph.ne'; linear_combination W/3
    rw [h3] at Z; have h2 : p 2=q 2 := by apply mul_left_cancel₀ ph.ne'; linear_combination Z
    refine ⟨rfl,rfl,?_,?_⟩
    · intro i hi; fin_cases i <;> first | exact h2 | exact h3 | exact h4 | exact h5 | contradiction
    · intro x hx; have h := base x hx; dsimp only [rows,word] at h; rw [h2,h3,h4,h5] at h; linarith
  · rintro ⟨rfl,rfl,h,offset⟩ x hx
    have l2 := h 2 (by decide); have l3 := h 3 (by decide)
    have l4 := h 4 (by decide); have l5 := h 5 (by decide)
    simp only [rows,Prod.mk.injEq,two _ _ _ _ da,one _ _ _ _ da]
    dsimp only [word,D,E,u,v,w,z]; rw [l2,l3,l4,l5]; have k := offset x hx
    constructor <;> first | linarith only [k] | constructor <;> linarith only [k]

end MathlibExt.InformationTheory.CenteredQuinticPassJitter
