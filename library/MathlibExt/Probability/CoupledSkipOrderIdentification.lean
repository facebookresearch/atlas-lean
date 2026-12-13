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
# Binary walks under coupled skip orders

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan models finite walks by transitions. The two skip
orders, common hidden clock and exclusion of the opposite-sign alias are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.CoupledSkipOrderIdentification

/-- **Mean endpoints in the double- and triple-skip arms.** A binary transition acts
on the sign mean by $F(x)=b+rx$. Each arm normally applies the transition once. In
either arm a coin independent of the starting sign and transition randomness chooses
the longer path with probability $p$ (two steps in the first arm, three in the second).
The observer does not see which path length was used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes finite walks using transition matrices.
The two unlabelled experiments with one shared skip probability are defined here. -/
def arms (b r p x : ℝ) :=
  let F := fun z ↦ b+r*z
  ((1-p)*F x+p*F (F x),(1-p)*F x+p*F (F (F x)))

/-- **Double and triple skips separate both persistence signs from a shared unknown clock.**
Compare two affine binary transitions at each of the starting signs minus and plus one.
Both slopes are nonzero, strictly between minus and plus one, and the skip chances
are strictly interior. The four conditional mean readings identify slope, intercept
and skip chance; the two roots of the slope elimination equation cannot both fit
admissible probabilities. The algebra allows unrestricted real intercepts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan treats walks as successive transitions. The
two-arm inversion for a randomly skipped binary update is established here. -/
theorem identify (b r p B R P : ℝ) (hr : -1 < r ∧ r < 1 ∧ r ≠ 0)
    (hR : -1 < R ∧ R < 1 ∧ R ≠ 0) (prob : 0 < p ∧ p < 1 ∧ 0 < P ∧ P < 1) :
    (arms b r p (-1)=arms B R P (-1) ∧ arms b r p 1=arms B R P 1) ↔ b=B ∧ r=R ∧ p=P := by
  obtain ⟨lr,ur,nr⟩ := hr; obtain ⟨lR,uR,nR⟩ := hR; obtain ⟨pp,lp,pP,lP⟩ := prob
  let f := fun r p : ℝ ↦ r+p*r*(r-1)
  let g := fun r p : ℝ ↦ r+p*r*(r^2-1)
  have curve r p : g r p=(1+r)*f r p-r^2 := by dsimp [g,f]; ring
  have impossible (x y t u : ℝ) (px : 0<x) (lx : x<1) (pt : 0<t ∧ t<1) (pu : 0<u ∧ u<1)
      (a : y=t*x*(x-1)) (b : x=u*y*(y-1)) : False := by
    have neg : y<0 := a.trans_lt (mul_neg_of_pos_of_neg (mul_pos pt.1 px) (sub_neg.mpr lx))
    have a1 := mul_pos (sub_pos.mpr pt.2) (mul_pos px (sub_pos.mpr lx))
    have b1 := mul_pos (sub_pos.mpr pu.2) (mul_pos_of_neg_of_neg neg (by linarith : y-1<0))
    have near : -y<x := by nlinarith only [a,a1,sq_nonneg x]
    nlinarith only [a,b,a1,b1,mul_pos (sub_pos.mpr near) (show 0<x-y by linarith)]
  constructor
  · rintro ⟨lo,hi⟩; simp only [arms,Prod.mk.injEq] at lo hi
    have e : f r p=f R P := by dsimp [f]; linear_combination (hi.1-lo.1)/2
    have z : g r p=g R P := by dsimp [g]; linear_combination (hi.2-lo.2)/2
    rw [curve,curve,←e] at z
    have root : (r-R)*(f r p-r-R)=0 := by linear_combination z
    have same : r=R := by
      rcases mul_eq_zero.mp root with h|h
      · exact sub_eq_zero.mp h
      · have a : R=p*r*(r-1) := by dsimp [f] at h; linarith only [h]
        have b : r=P*R*(R-1) := by rw [e] at h; dsimp [f] at h; linarith only [h]
        rcases lt_or_gt_of_ne nr with n|n
        · have pos : 0<R := a.trans_gt
            (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg pp n) (by linarith))
          exact (impossible R r P p pos uR ⟨pP,lP⟩ ⟨pp,lp⟩ b a).elim
        · exact (impossible r R p P n ur ⟨pp,lp⟩ ⟨pP,lP⟩ a b).elim
    subst R; have clock : p=P := by
      apply mul_right_cancel₀ (mul_ne_zero nr (sub_ne_zero.mpr ur.ne)); dsimp [f] at e
      linear_combination e
    subst P; have factor : 0<1+p*r := by nlinarith only [mul_pos pp (show 0<r+1 by linarith),lp]
    refine ⟨mul_right_cancel₀ factor.ne' ?_,rfl,rfl⟩; linear_combination (hi.1+lo.1)/2
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl⟩

end MathlibExt.Probability.CoupledSkipOrderIdentification
