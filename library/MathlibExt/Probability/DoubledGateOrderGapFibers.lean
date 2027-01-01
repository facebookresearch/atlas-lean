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
# Order-gap calibration of binary update gates

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition probabilities, p. 36. Vadhan represents finite walks by transition matrices.
The two order experiments with a doubled gate and separate row calibrations are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.DoubledGateOrderGapFibers

/-- **Squared order comparisons at one and two applications of the row gate.**
The raw gate is affine and sends $z$ to $rz+(1-r)p$; for the binary-probability
interpretation require $(1-r)p$ and $r+(1-r)p$ in $[0,1]$ for each gate. Compare the two
orders of this gate and the gate with parameters $t,q$, starting at zero. Then
replace the row gate by two successive copies before comparing orders again.
A positive row multiplier $g$ acts on both squared differences.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition probabilities, p. 36. Vadhan describes finite walk transition operators. This
repeated-gate order audit is defined here. -/
def scans (r p t q g : ℝ) :=
  let a := fun z : ℝ ↦ r*z+(1-r)*p
  let b := fun z : ℝ ↦ t*z+(1-t)*q
  (g*(a (b 0)-b (a 0))^2,g*(a (a (b 0))-b (a (a 0)))^2)

private theorem normal (r p t q g : ℝ) : scans r p t q g=
    (g*((1-r)*(1-t)*(p-q))^2,(1+r)^2*(g*((1-r)*(1-t)*(p-q))^2)) := by
  apply Prod.ext <;> dsimp [scans] <;> ring

/-- **Varying equilibria fix every contraction and leave exactly one similarity.**
Assume all contraction factors lie strictly between minus one and one, every row
multiplier is positive, and two reference equilibria differ. Equality of both
ordered-pair readings at all named gates forces identical contractions. The
second equilibrium vector differs by one common nonzero slope and translation;
its row multipliers compensate the square of that slope. These conditions also
suffice, so reflection cannot be excluded from unsigned data alone.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition probabilities, p. 36. Vadhan studies walks via their transition matrices. The
classification under unequal row calibrations and a doubled operation is derived here. -/
theorem fibers {I : Type*} (r p g R P G : I → ℝ) (a b : I) (sep : p a ≠ p b)
    (rate : ∀ i, r i ∈ Set.Ioo (-1 : ℝ) 1 ∧ R i ∈ Set.Ioo (-1 : ℝ) 1)
    (gain : ∀ i, 0 < g i ∧ 0 < G i) :
    (∀ i j,scans (r i) (p i) (r j) (p j) (g i)=scans (R i) (P i) (R j) (P j) (G i)) ↔
      r=R ∧ ∃ s : ℝ,s≠0 ∧ ∃ c : ℝ,∀ i,P i=s*p i+c ∧ G i*s^2=g i := by
  constructor
  · intro obs
    let v := fun (r p g : I → ℝ) i j ↦ g i*((1-r i)*(1-r j)*(p i-p j))^2
    have one i j : v r p g i j=v R P G i j := by
      simpa only [normal,v] using congrArg Prod.fst (obs i j)
    have two i j : (1+r i)^2*v r p g i j=(1+R i)^2*v R P G i j := by
      simpa only [normal,v] using congrArg Prod.snd (obs i j)
    have er : r=R := by
      funext i; obtain ⟨j,ne⟩ : ∃ j,p i≠p j := by
        by_cases h : p i=p a
        · exact ⟨b,h ▸ sep⟩
        · exact ⟨a,h⟩
      have nz : v r p g i j≠0 := mul_ne_zero (gain i).1.ne' (pow_ne_zero _ (mul_ne_zero
        (mul_ne_zero (sub_ne_zero.mpr (rate i).1.2.ne') (sub_ne_zero.mpr (rate j).1.2.ne'))
        (sub_ne_zero.mpr ne)))
      have h := two i j; rw [←one i j] at h; have k := mul_right_cancel₀ nz h
      have z := (pow_left_inj₀ (by linarith [(rate i).1.1]) (by linarith [(rate i).2.1])
        (by decide : 2≠0)).mp k
      linarith only [z]
    subst R; have d i j : g i*(p i-p j)^2=G i*(P i-P j)^2 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero (sub_ne_zero.mpr (rate i).1.2.ne')
        (sub_ne_zero.mpr (rate j).1.2.ne')))
      have h := one i j; dsimp only [v] at h; linear_combination h
    let u := fun i ↦ g i/G i
    have rel i j : u i*(p i-p j)^2=(P i-P j)^2 := by
      dsimp only [u]; field_simp [(gain i).2.ne']; linear_combination d i j
    have edge i j (ne : p i≠p j) : u i=u j := by
      apply mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr ne))
      linear_combination rel i j-rel j i
    have common i : u i=u a := by
      by_cases h : p i=p a
      · exact (edge i b (h ▸ sep)).trans (edge a b sep).symm
      · exact edge i a h
    let s := (P b-P a)/(p b-p a); have square : s^2=u a := by
      dsimp only [s]; field_simp [sub_ne_zero.mpr sep.symm]; linear_combination -(rel a b)
    have nz : s≠0 := fun h ↦ by
      have z := div_pos (gain a).1 (gain a).2; change 0<u a at z
      rw [←square,h] at z; norm_num at z
    have eq i j := rel i j; simp only [common,←square] at eq
    have axis : s*(p b-p a)=P b-P a := div_mul_cancel₀ _ (sub_ne_zero.mpr sep.symm)
    refine ⟨rfl,s,nz,P a-s*p a,?_⟩; intro i; constructor
    · apply mul_left_cancel₀ (mul_ne_zero nz (sub_ne_zero.mpr sep.symm))
      linear_combination (eq i b-eq i a-eq a b)/2+(P i-P a)*axis
    · have h := (eq_div_iff (gain i).2.ne').mp (square.trans (common i).symm); linear_combination h
  · rintro ⟨rfl,s,_,c,h⟩ i j; simp only [normal,(h i).1,(h j).1]
    apply Prod.ext <;> dsimp only
    · linear_combination -((1-r i)*(1-r j)*(p i-p j))^2*(h i).2
    · linear_combination -(1+r i)^2*((1-r i)*(1-r j)*(p i-p j))^2*(h i).2

end MathlibExt.Probability.DoubledGateOrderGapFibers
