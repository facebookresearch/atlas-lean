/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Pure effort incentives in a uniform-noise tournament -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.UniformRankPrize

/-- **Expected rank prize less the contestant's effort cost.** Two contestants choose
nonnegative real efforts $x,y$ at private cost equal to half the square of effort. A
uniform performance discrepancy on $[-s,s]$, $s>0$, perturbs their effort difference.
Winner takes prize $v>0$. The clipped probability below includes ties at the endpoints,
which have zero probability under the uniform draw. Both contestants use the same rule.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns unilateral
choices. The performance discrepancy and payoff are specified here. -/
def payoff (v s x y : ℝ) := v * max 0 (min 1 ((s + x - y) / (2 * s))) - x ^ 2 / 2

/-- **Bounded scoring noise creates a sharp ceiling on prizes with a pure equilibrium.**
For every positive prize $v$ and positive noise half-width $s$, any pure equilibrium
is symmetric at effort $v/(2s)$ and exists exactly when $v≤4s^2$. Every nonnegative
real deviation is available; jumps into or out of a certain win or loss count. In
particular, for any prescribed positive effort $e$ the smallest implementing prize
when the organizer may also choose a positive width is $e^2$, attained with $s=e/2$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives a best-response
comparison. The prize ceiling and least implementation cost are derived here. -/
theorem design :
    let best := fun v s x y : ℝ => 0≤x ∧ ∀ z≥0, payoff v s z y≤payoff v s x y
    let eq := fun v s x y => best v s x y ∧ best v s y x
    (∀ v>0,∀ s>0,∀ x y, eq v s x y ↔ v≤4 * s ^ 2 ∧ x=v / (2 * s) ∧ y=x) ∧
      ∀ e>0, IsLeast {v : ℝ | 0<v ∧ ∃ s>0, eq v s e e} (e ^ 2) := by
  intro best eq
  have law v (vp : 0<v) s (sp : 0<s) x y : eq v s x y ↔ v≤4 * s ^ 2 ∧ x=v / (2 * s) ∧ y=x := by
    let p := v / (2 * s); have den : 0<2 * s := by linarith
    have pp : 0<p := div_pos vp den
    have id : p * (2 * s)=v := div_mul_cancel₀ _ den.ne'
    have mid z t (a : t - s≤z) (b : z≤t + s) : payoff v s z t=p * (s + z - t) - z ^ 2 / 2 := by
      dsimp [payoff]; rw [min_eq_right ((div_le_one den).2 (by linarith)),
        max_eq_right (div_nonneg (by linarith) den.le)]; dsimp [p]; ring
    have win z t (g : t + s≤z) : payoff v s z t=v - z ^ 2 / 2 := by
      dsimp [payoff]; rw [min_eq_left ((one_le_div den).2 (by linarith))]; norm_num
    have lose z t (g : z≤t - s) : payoff v s z t= -z ^ 2 / 2 := by
      dsimp [payoff]; rw [max_eq_left ((min_le_right ..).trans
        (div_nonpos_of_nonpos_of_nonneg (by linarith) den.le))]; ring
    have near a b (ab : best v s a b) (ba : best v s b a) : a<b + s := by
      by_contra! far; have l := ba.2 0 le_rfl
      rw [lose _ _ (by linarith only [far, ba.1]), lose _ _ (by linarith only [far])] at l
      have b0 : b=0 := by nlinarith only [l, sq_nonneg b]
      subst b
      have w := ab.2 s sp.le; rw [win _ _ (by linarith), win _ _ (by linarith)] at w
      have aS : a=s := by nlinarith only [w, far, mul_nonneg sp.le (show 0≤a - s by linarith)]
      subst a; let z := min s p; have zp : 0<z := lt_min sp pp
      have zs : z≤s := min_le_left ..; have zP : z≤p := min_le_right ..; have better := ba.2 z zp.le
      rw [mid _ _ (by linarith) (by linarith), lose _ _ (by linarith)] at better
      nlinarith only [better, mul_nonneg zp.le (sub_nonneg.mpr zP), sq_pos_of_pos zp]
    have interior a b (ab : best v s a b) (l : b - s<a) (h : a<b + s) : a=p := by
      by_contra ne; rcases lt_or_gt_of_ne ne with up|down
      · let d := min ((b + s - a) / 2) ((p - a) / 2)
        have d0 : 0<d := lt_min (by linarith) (by linarith)
        have d1 : d≤(b + s - a) / 2 := min_le_left ..; have d2 : d≤(p - a) / 2 := min_le_right ..
        have z := ab.2 (a + d) (by linarith only [ab.1, d0])
        rw [mid _ _ (by linarith) (by linarith), mid _ _ l.le h.le] at z
        nlinarith only [z, mul_pos d0 (show 0<2 * (p - a) - d by linarith)]
      · let d := min ((a - b + s) / 2) ((a - p) / 2)
        have d0 : 0<d := lt_min (by linarith) (by linarith)
        have d1 : d≤(a - b + s) / 2 := min_le_left ..; have d2 : d≤(a - p) / 2 := min_le_right ..
        have z := ab.2 (a - d) (by linarith only [d2, down, pp])
        rw [mid _ _ (by linarith) (by linarith), mid _ _ l.le h.le] at z
        nlinarith only [z, mul_pos d0 (show 0<2 * (a - p) - d by linarith)]
    have bound : p ^ 2≤v ↔ v≤4 * s ^ 2 := by
      dsimp [p]; rw [div_pow, div_le_iff₀ (sq_pos_of_pos den)]; constructor <;> intro z <;>
        by_contra! no <;> nlinarith only [z, mul_pos vp (sub_pos.mpr no)]
    have center : payoff v s p p=v / 2 - p ^ 2 / 2 := by
      rw [mid _ _ (by linarith) (by linarith)]; linarith only [id]
    constructor
    · rintro ⟨a, b⟩; have l := near _ _ a b; have h := near _ _ b a
      have X := interior _ _ a (by linarith) l; have Y := interior _ _ b (by linarith) h
      refine ⟨bound.1 ?_, X, Y.trans X.symm⟩; rw [X, Y] at a; have w := a.2 0 le_rfl
      have z : 0≤payoff v s 0 p := by dsimp [payoff]; simpa using mul_nonneg vp.le (le_max_left 0 _)
      rw [center] at w; linarith only [z, w]
    · rintro ⟨cap, rfl, rfl⟩; suffices ans : best v s p p from ⟨ans, ans⟩
      refine ⟨pp.le, ?_⟩; intro z _; rw [center]; rcases le_or_gt z (p - s) with lo|lo
      · rw [lose _ _ lo]; nlinarith only [sq_nonneg z, bound.2 cap]
      · rcases le_or_gt z (p + s) with hi|hi
        · rw [mid _ _ lo.le hi]; nlinarith only [id, sq_nonneg (z - p)]
        · rw [win _ _ hi.le]; nlinarith only [id, sq_nonneg (z - p),
            mul_nonneg pp.le (show 0≤z - p - s by linarith)]
  refine ⟨law, ?_⟩; intro e ep; constructor
  · refine ⟨sq_pos_of_pos ep, e / 2, by linarith, ?_⟩
    apply (law _ (sq_pos_of_pos ep) _ (by linarith) ..).2
    refine ⟨by nlinarith, ?_, rfl⟩; field_simp
  · rintro v ⟨vp, s, sp, h⟩; obtain ⟨cap, es, _⟩ := (law v vp s sp e e).1 h
    have p := (eq_div_iff (by positivity : 2 * s≠0)).1 es
    have z : e≤2 * s := by by_contra! no; nlinarith only [p, cap, mul_pos sp (sub_pos.mpr no)]
    nlinarith only [p, mul_nonneg ep.le (sub_nonneg.mpr z)]

end MathlibExt.GameTheory.UniformRankPrize
