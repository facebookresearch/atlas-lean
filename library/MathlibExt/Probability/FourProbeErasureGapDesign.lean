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
# Four interior probes with an unreported reading

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan poses uniform oracle averaging. The erased-probe
spacing problem for the continuous tent-area envelope is solved here.
-/

@[expose] public section
namespace MathlibExt.Probability.FourProbeErasureGapDesign

/-- **Four tent-area bounds after one of four interior probes is erased.** The five
gaps have lengths $a,b,c,d,e$. A lost reading joins its two incident gaps. With zero
residual at both interval endpoints and all retained probes, a unit Lipschitz residual can
cover at most the area of the isosceles tent on each gap, and the positive tents can be
joined. The factor
of four in this score converts those areas into squared gap lengths.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan poses mean estimation by oracle sampling. This
single-failure tent-area score on a continuous interval is defined here. -/
def bounds (a b c d e : ℝ) :=
  ((a+b)^2+c^2+d^2+e^2,a^2+(b+c)^2+d^2+e^2,a^2+b^2+(c+d)^2+e^2,a^2+b^2+c^2+(d+e)^2)

/-- **One lost interior probe gives a unique alternating five-gap design.**
Split the unit interval by four probes. Take the largest of the four area bounds,
including the factor one quarter. Its least possible value is $5/72$. Equality
requires the five gaps to alternate $2/9,1/6,2/9,1/6,2/9$ in that order; all four
losses then have exactly the same area. The lower bound allows even zero gaps.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan studies oracle averaging. The sharp
single-erasure four-probe design for a tent envelope is proved here. -/
theorem minimax (a b c d e : ℝ) (length : a + b + c + d + e = 1) :
    let f := bounds a b c d e
    let r := max (max f.1 f.2.1) (max f.2.2.1 f.2.2.2)/4
    5/72≤r ∧ (r=5/72 ↔ a=2/9 ∧ b=1/6 ∧ c=2/9 ∧ d=1/6 ∧ e=2/9) ∧
      bounds (2/9) (1/6) (2/9) (1/6) (2/9)=(5/18,5/18,5/18,5/18) := by
  intro f r
  let x := a-2/9; let y := b-1/6; let z := c-2/9; let u := d-1/6; let v := e-2/9
  let h := bounds x y z u v
  have iden : 2*f.1+f.2.1+f.2.2.1+2*f.2.2.2-6*(5/18)=
      2*h.1+h.2.1+h.2.2.1+2*h.2.2.2 := by
    dsimp [h,f,x,y,z,u,v,bounds]; linear_combination (10/3)*length
  have upper : 2*f.1+f.2.1+f.2.2.1+2*f.2.2.2≤24*r := by
    dsimp only [r]; have p := le_max_left f.1 f.2.1; have q := le_max_right f.1 f.2.1
    have s := le_max_left f.2.2.1 f.2.2.2; have t := le_max_right f.2.2.1 f.2.2.2
    have left := le_max_left (max f.1 f.2.1) (max f.2.2.1 f.2.2.2)
    have right := le_max_right (max f.1 f.2.1) (max f.2.2.1 f.2.2.2); linarith
  have non : 0≤h.1 ∧ 0≤h.2.1 ∧ 0≤h.2.2.1 ∧ 0≤h.2.2.2 := by
    dsimp [h,bounds]; exact ⟨by positivity,by positivity,by positivity,by positivity⟩
  constructor
  · linarith
  constructor
  · constructor
    · intro eq; have bound : h.1≤0 ∧ h.2.2.2≤0 := by constructor <;> linarith
      dsimp only [h,bounds] at bound
      have values : x=0 ∧ y=0 ∧ z=0 ∧ u=0 ∧ v=0 := by
        rcases bound with ⟨p,q⟩
        have s : x^2=0 ∧ y^2=0 ∧ z^2=0 ∧ u^2=0 ∧ v^2=0 := by
          have h₁ := sq_nonneg x; have h₂ := sq_nonneg y; have h₃ := sq_nonneg z
          have h₄ := sq_nonneg u; have h₅ := sq_nonneg v; have h₆ := sq_nonneg (x+y)
          have h₇ := sq_nonneg (d-1/6+(e-2/9)); change 0≤(u+v)^2 at h₇
          exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
        simpa using s
      dsimp only [x,y,z,u,v] at values
      exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
    · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩; norm_num [r,f,bounds]
  · norm_num [bounds]

end MathlibExt.Probability.FourProbeErasureGapDesign
