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
# Calibrating an unmarked reused seed by order contrasts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2, independent repetition, p. 19. Vadhan amplifies one-sided tests by independent repetition.
The sticky common seed, disjoint classes and composition-matched inverse are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.StickySeedRunSwapMeter

/-- **A composition-matched swap contrast under sticky seed tests.** A seed in
class $i$ passes test $i$ only. After each test, conditionally on the past, keep the seed
with probability $r$ or else draw afresh. Write $x,y$ for the masses of two different
classes. Compare the
all-pass records on $i^{n+2}j$ and $i^{n+1}ji$. Each switch needs a redraw, while
a repeated $i$ passes with probability $r+(1-r)x$. An arbitrary common offset
for these two arrangements cancels, leaving the meter gain $g$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2, independent repetition, p. 19. Vadhan amplifies a one-sided test by fresh independent
trials. This class-word contrast with a partially reused seed is defined here. -/
def contrast (r g x y : ℝ) (n : ℕ) :=
  let d := r+(1-r)*x
  g*(x*d^(n+1)*(1-r)*y-x*d^n*(1-r)*y*(1-r)*x)

private theorem clean (r g x y : ℝ) (n : ℕ) :
    contrast r g x y n=g*r*(1-r)*x*y*(r+(1-r)*x)^n := by dsimp [contrast]; ring

/-- **Three disjoint live classes separate seed reuse from acceptance mass and gain.**
Assume $0<r<1$, $g>0$ and all tested class masses positive in every fit. Take two
distinct-mass classes and a third, different class. The two contrasts
with $n=0,1$ for every ordered pair identify the reuse probability, the common
gain and every class mass. The classes need not exhaust the seed population.
With only two classes the displayed different interior fits have identical swap
contrasts for every run length and for both orders, even though each fit leaves
positive mass outside the tested classes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2, independent repetition, p. 19. Vadhan considers independent repetition. The inverse uses
order contrasts at equal composition, with unknown gain; the two-class all-length obstruction is
derived here. -/
theorem recover {I : Type*} (p q : I → ℝ) (r R g G : ℝ) (a b c : I)
    (distinct : p a ≠ p b ∧ c ≠ a ∧ c ≠ b)
    (rate : r ∈ Set.Ioo (0 : ℝ) 1 ∧ R ∈ Set.Ioo (0 : ℝ) 1) (gain : 0 < g ∧ 0 < G)
    (positive : ∀ i, 0 < p i ∧ 0 < q i) :
    ((∀ i j,i≠j → ∀ n≤1,contrast r g (p i) (p j) n=contrast R G (q i) (q j) n) ↔
      r=R ∧ g=G ∧ p=q) ∧
      (let u := fun i : Bool ↦ if i then (1/5:ℝ) else 1/3
       let v := fun i : Bool ↦ if i then (1/10:ℝ) else 1/4
       ∀ i n,contrast (1/4) 1 (u i) (u (!i)) n=contrast (1/3) (9/4) (v i) (v (!i)) n) := by
  constructor
  · constructor
    · intro obs; let z := g*r*(1-r); let Z := G*R*(1-R)
      have nz : 0<z := mul_pos (mul_pos gain.1 rate.1.1) (sub_pos.mpr rate.1.2)
      have nZ : 0<Z := mul_pos (mul_pos gain.2 rate.2.1) (sub_pos.mpr rate.2.2)
      have e i j (ne : i≠j) : z*p i*p j=Z*q i*q j := by
        simpa [clean,z,Z] using obs i j ne 0 (by decide)
      have same i : r+(1-r)*p i=R+(1-R)*q i := by
        obtain ⟨j,ne⟩ : ∃ j,i≠j := by
          by_cases h : i=a
          · exact ⟨c,h ▸ Ne.symm distinct.2.1⟩
          · exact ⟨a,h⟩
        have h := obs i j ne 1 (by decide); simp only [clean,pow_one] at h
        change z*p i*p j*_=Z*q i*q j*_ at h; rw [←e i j ne] at h
        exact mul_left_cancel₀ (mul_pos (mul_pos nz (positive i).1) (positive j).1).ne' h
      have rel : p a*q b=p b*q a := by
        apply mul_left_cancel₀ (mul_pos nz (positive c).1).ne'
        linear_combination (q b)*(e c a distinct.2.1)-(q a)*(e c b distinct.2.2)
      have diff : (r-R)*(p a-p b)=0 := by
        linear_combination (p a)*(same b)-(p b)*(same a)+(1-R)*rel
      have eq := sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_right (sub_ne_zero.mpr distinct.1))
      subst R; have eqp : p=q := by
        funext i; apply mul_left_cancel₀ (sub_pos.mpr rate.1.2).ne'; linear_combination same i
      subst q; refine ⟨rfl,?_,rfl⟩
      apply mul_right_cancel₀ (mul_pos (mul_pos (mul_pos rate.1.1 (sub_pos.mpr rate.1.2))
        (positive c).1) (positive a).1).ne'
      have h := e c a distinct.2.1; dsimp only [z,Z] at h; linear_combination h
    · rintro ⟨rfl,rfl,rfl⟩ _ _ _ _ _; rfl
  · intro u v i n; cases i <;> norm_num [u,v,clean]

end MathlibExt.Probability.StickySeedRunSwapMeter
