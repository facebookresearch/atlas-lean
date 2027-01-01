/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Detection efficiencies for missed two-stage laps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan uses transition probabilities to describe finite
walks. The missed-lap recurrence and exact efficiency interval are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.MissedLapEfficiencyInterval

/-- **First recorded lap masses indexed by excess duration beyond two ticks.** The
walker must advance through two independent geometric stages with probabilities
$x,y$, with fresh independent waits on every lap.
On completion record independently with probability $p$; otherwise restart from stage
one. The two transient-state updates give the order-two recurrence below, with initial
mass $pxy$ and one-hold multiplier $2-x-y$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes walks through transitions. The
missed-completion return model and this duration readout are defined here. -/
def mass (x y p : ℝ) : ℕ → ℝ
  | 0 => p*x*y
  | 1 => (2-x-y)*(p*x*y)
  | n+2 => (2-x-y)*mass x y p (n+1)+(x+y-1-p*x*y)*mass x y p n

/-- **The complete efficiency interval of an intermittently recorded two-stage lap.**
The reference advances and its detector are strictly interior. Competing stages are
also strictly interior. Within the open unit interval a proposed efficiency $q$ is
possible precisely when $4u\le qs^2$ and $q(s-1)<u$, where $s=x+y$ and $u=pxy$.
The quadratic-discriminant bound is closed (equal stages are allowed); the other
bound is strict because neither stage may advance with certainty. Using only the
first two nonzero masses gives exactly the same set as using every duration.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan uses state transitions for finite walks. The
sharp missed-lap efficiency interval and finite sufficiency criterion are derived here. -/
theorem feasible (x y p q : ℝ) (rates : 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1)
    (detector : 0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1) :
    let s := x+y; let u := p*x*y
    let good := fun X Y : ℝ ↦ 0<X ∧ X<1 ∧ 0<Y ∧ Y<1
    let fits := fun X Y n ↦ mass x y p n=mass X Y q n
    ((∃ X Y,good X Y ∧ ∀ n,fits X Y n) ↔ 4*u≤q*s^2 ∧ q*(s-1)<u) ∧
      ((∃ X Y,good X Y ∧ fits X Y 0 ∧ fits X Y 1) ↔ ∃ X Y,good X Y ∧ ∀ n,fits X Y n) := by
  intro s u good fits; obtain ⟨px,lx,py,ly⟩ := rates; obtain ⟨pp,_,pq,_⟩ := detector
  have pu : 0<u := mul_pos (mul_pos pp px) py
  have decode X Y (z : fits X Y 0) (w : fits X Y 1) : X+Y=s ∧ q*X*Y=u := by
    change u=q*X*Y at z; change (2-x-y)*u=(2-X-Y)*(q*X*Y) at w; rw [←z] at w
    have d := mul_right_cancel₀ pu.ne' w; exact ⟨by dsimp [s]; linarith,z.symm⟩
  have extend X Y (sum : X+Y=s) (prod : q*X*Y=u) n : fits X Y n := by
    have e : 2-x-y=2-X-Y := by dsimp [s] at sum; linarith
    induction n using Nat.twoStepInduction with
    | zero => exact prod.symm
    | one => change (2-x-y)*u=(2-X-Y)*(q*X*Y); rw [e,prod]
    | more n ih jh => change _*mass x y p (n+1)+_*mass x y p n=_*mass X Y q (n+1)+_*mass X Y q n
                      change mass x y p n=_ at ih; change mass x y p (n+1)=_ at jh
                      rw [ih,jh]; change (2-x-y)*_+(s-1-u)*_=(2-X-Y)*_+(X+Y-1-q*X*Y)*_
                      rw [e,sum,prod]
  constructor
  · constructor
    · rintro ⟨X,Y,⟨pX,lX,pY,lY⟩,all⟩; obtain ⟨sum,prod⟩ := decode X Y (all 0) (all 1)
      rw [←sum,←prod]; constructor
      · nlinarith only [mul_nonneg pq.le (sq_nonneg (X-Y))]
      · nlinarith only [mul_pos pq (mul_pos (sub_pos.mpr lX) (sub_pos.mpr lY))]
    · rintro ⟨low,high⟩; let z := Real.sqrt (s^2-4*u/q)
      have ps : 0<s := add_pos px py; have ls : s<2 := by dsimp [s]; linarith
      have disc : 0≤s^2-4*u/q := sub_nonneg.mpr ((div_le_iff₀ pq).mpr (by linarith))
      have zz := Real.sq_sqrt disc; change z^2=_ at zz; have pz : 0≤z := Real.sqrt_nonneg _
      have sq : z^2=s^2-4*(u/q) := by rw [zz]; ring
      have us : 0<u/q := div_pos pu pq
      have hs : s-1<u/q := (lt_div_iff₀ pq).mpr (by linarith)
      have z1 : z<s := by
        by_contra! k; have bad := mul_self_le_mul_self ps.le k; nlinarith only [bad,sq,us]
      have z2 : z<2-s := by
        by_contra! k; have bad := mul_self_le_mul_self (sub_nonneg.mpr ls.le) k
        nlinarith only [bad,sq,hs]
      let X := (s-z)/2; let Y := (s+z)/2
      have sum : X+Y=s := by dsimp [X,Y]; ring
      have prod : q*X*Y=u := by dsimp [X,Y]; field_simp at zz; linear_combination -zz/4
      refine ⟨X,Y,?_,extend X Y sum prod⟩; dsimp only [good,X,Y]
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · constructor
    · rintro ⟨X,Y,ok,z,w⟩; obtain ⟨s,p⟩ := decode X Y z w; exact ⟨X,Y,ok,extend X Y s p⟩
    · rintro ⟨X,Y,ok,h⟩; exact ⟨X,Y,ok,h 0,h 1⟩

end MathlibExt.Probability.MissedLapEfficiencyInterval
