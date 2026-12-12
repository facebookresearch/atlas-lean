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
# Payment traces from opposite checkpoint orders

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes transitions of a walk. The comparison of
two ordered checkpoint payouts is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.ReversedCheckpointPaymentBins

/-- **Expected reward at a tick in a two-checkpoint route.** The first stage stays
with chance $r$ and pays $f$ on advancing; the second stays with chance $s$ and pays
$g$ on exit. Index zero denotes the first tick. The first component tracks the chance
that the first stage remains before the tick, and the second the mass at stage two.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan models walks by transition weights. These
completion payments on a two-stage route are defined here. -/
def bin (r s f g : ℝ) (n : ℕ) :=
  let z := (fun v : ℝ × ℝ ↦ (r*v.1,(1-r)*v.1+s*v.2))^[n] (1,0)
  f*(1-r)*z.1+g*(1-s)*z.2

/-- **Forward and reverse reward bins isolate a tied-intensity exchange.** The holds
are below one and the first reference reward is positive. The first four ticks in
both route orders determine the labeled holds and rewards, except that swapping the
stages is invisible when their first-tick payment intensities coincide. For a
probabilistic walk the holds are nonnegative; the equivalence also allows negative holds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes transition probabilities. The
calibrated four-tick comparison of checkpoint orders is proved here. -/
theorem fibers (r s f g R S F G : ℝ) (hr : r < 1) (hs : s < 1) (hR : R < 1) (hS : S < 1)
    (pf : 0 < f) :
    (∀ n<4,bin r s f g n=bin R S F G n ∧ bin s r g f n=bin S R G F n) ↔
      (r=R ∧ s=S ∧ f=F ∧ g=G) ∨ (f*(1-r)=g*(1-s) ∧ r=S ∧ s=R ∧ f=G ∧ g=F) := by
  let X := f*(1-r); let Y := g*(1-s)
  have calc2 (r s f g : ℝ) :
      let x := f*(1-r); let y := g*(1-s)
      bin r s f g 0=x ∧ bin r s f g 1=y+(x-y)*r ∧
        bin r s f g 2=x*r^2+y*(1-r)*(r+s) ∧
        bin r s f g 3=x*r^3+y*(1-r)*(r^2+r*s+s^2) := by
    dsimp [bin]; refine ⟨by ring,by ring,by ring,by ring⟩
  constructor
  · intro h; obtain ⟨x,y⟩ := h 0 (by decide)
    rw [(calc2 ..).1,(calc2 ..).1] at x y
    change X=F*(1-R) at x; change Y=G*(1-S) at y
    obtain ⟨a,b⟩ := h 1 (by decide); rw [(calc2 ..).2.1,(calc2 ..).2.1,← x,← y] at a b
    change Y+(X-Y)*r=Y+(X-Y)*R at a; change X+(Y-X)*s=X+(Y-X)*S at b
    have same (er : r=R) (es : s=S) : r=R ∧ s=S ∧ f=F ∧ g=G := by
      subst R; subst S; exact ⟨rfl,rfl,mul_right_cancel₀ (sub_ne_zero.mpr hr.ne') x,
        mul_right_cancel₀ (sub_ne_zero.mpr hs.ne') y⟩
    by_cases d : X=Y
    · have p := (h 2 (by decide)).1; have q := (h 3 (by decide)).1
      rw [(calc2 ..).2.2.1,(calc2 ..).2.2.1,← x,← y] at p
      rw [(calc2 ..).2.2.2,(calc2 ..).2.2.2,← x,← y] at q
      change X*r^2+Y*(1-r)*(r+s)=X*R^2+Y*(1-R)*(R+S) at p
      change X*r^3+Y*(1-r)*(r^2+r*s+s^2)=X*R^3+Y*(1-R)*(R^2+R*S+S^2) at q
      rw [← d] at p q; have nz : X≠0 := mul_ne_zero pf.ne' (sub_ne_zero.mpr hr.ne')
      have prod : (1-r)*(1-s)=(1-R)*(1-S) := by apply mul_left_cancel₀ nz; linear_combination -p
      have sum : r+s=R+S := by
        apply mul_left_cancel₀ (mul_ne_zero nz
          (mul_ne_zero (sub_ne_zero.mpr hr.ne') (sub_ne_zero.mpr hs.ne')))
        linear_combination -q-X*(1+R+S)*prod
      have z : (r-R)*(r-S)=0 := by linear_combination r*sum-prod-sum
      rcases mul_eq_zero.mp z with e|e
      · left; exact same (sub_eq_zero.mp e) (by linarith only [e,sum])
      · right; have er := sub_eq_zero.mp e; have es : s=R := by linarith only [e,sum]
        subst R; subst S; exact ⟨d,rfl,rfl,mul_right_cancel₀ (sub_ne_zero.mpr hr.ne') (d.trans y),
          mul_right_cancel₀ (sub_ne_zero.mpr hs.ne') (d.symm.trans x)⟩
    · left; exact same (mul_left_cancel₀ (sub_ne_zero.mpr d) (add_left_cancel a))
        (mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm d)) (add_left_cancel b))
  · rintro (⟨rfl,rfl,rfl,rfl⟩|⟨d,rfl,rfl,rfl,rfl⟩) n hn
    · exact ⟨rfl,rfl⟩
    · suffices e : bin r s f g n=bin s r g f n by exact ⟨e,e.symm⟩
      obtain ⟨a,b,c,k⟩ := calc2 r s f g; obtain ⟨A,B,C,K⟩ := calc2 s r g f
      interval_cases n
      · rw [a,A,d]
      · rw [b,B,d]; ring
      · rw [c,C,d]; ring
      · rw [k,K,d]; ring

end MathlibExt.Probability.ReversedCheckpointPaymentBins
