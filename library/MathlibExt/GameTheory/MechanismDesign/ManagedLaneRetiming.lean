/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Controlled retiming of an express lane -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ManagedLaneRetiming

/-- **Toll supporting a specified share of express-lane use.** Sort drivers by public
value of time: at upper-tail mass $x$ the marginal value is $V(1-ax)$. The lane saves
$H(1-bx)$ time units per driver and a controlled change adds $d$ saved time units at
unchanged usage. The marginal driver's willingness to pay sets the monetary toll. The
baseline free-flow saving $H>0$ is metered separately. For the economic interpretation
shares lie in $[0,1]$ and both dimensionless declines are between zero and one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.6, p. 166, compares networks
under changed travel times. The sorting and constant-share pricing convention are defined here. -/
def toll (H V a b x d : ℝ) := V * (1 - a * x) * (H * (1 - b * x) + d)

/-- **One retiming quote separates sorting from congestion.** Let $H,V>0$. Observe
baseline tolls at zero and two distinct positive shares $x,y$. Two candidate markets
$(V,a,b)$ and $(W,A,B)$ fit the same three quotes precisely when the value scale agrees
and the two slopes agree up to exchange. They then give the same entire unperturbed
toll curve. At any positive share $s$, an additional positive saving $d$ produces one
more quote; equality there distinguishes the assignment of the slopes, including the
case where they coincide. The total direct time benefit at fixed $s$ is
$dVs(1-as/2)$, the integral of the users' linear values. This equals half the share
times the sum of the zero-share and marginal-share increments in toll. No distribution
of unobserved driver types, route equilibrium uniqueness or demand change is asserted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.6, p. 166, concerns changes in
latencies. The inverse from fixed-usage tolls and the retiming valuation are derived here. -/
theorem separate (H V W a b A B x y s d : ℝ) (time : 0 < H) (scale : 0 < V)
    (first : 0 < x) (second : 0 < y) (distinct : x ≠ y) (positive : 0 < s) (change' : 0 < d) :
    let p := toll H V a b; let q := toll H W A B
    let same := p 0 0=q 0 0 ∧ p x 0=q x 0 ∧ p y 0=q y 0
    (same ↔ V=W ∧ ((a=A ∧ b=B) ∨ (a=B ∧ b=A))) ∧
      (same → ∀ t, p t 0=q t 0) ∧ (same ∧ p s d=q s d ↔ V=W ∧ a=A ∧ b=B) ∧
      (d * V * s * (1 - a * s / 2)=s * ((p 0 d - p 0 0) + (p s d - p s 0)) / 2) ∧
      (same → (p s d=q s d ↔ d * V * s * (1 - a * s / 2)=d * W * s * (1 - A * s / 2))) := by
  intro p q same
  have char : same ↔ V=W ∧ ((a=A ∧ b=B) ∨ (a=B ∧ b=A)) := by
    constructor
    · rintro ⟨o, ex, ey⟩; have val : V=W := by
        dsimp [p, q, toll] at o; simp only [mul_zero, sub_zero, mul_one, add_zero] at o
        exact mul_right_cancel₀ time.ne' o
      have coef t (tn : 0 < t) (eq : p t 0=q t 0) : t * (a * b - A * B)=a + b - (A + B) := by
        dsimp [p, q, toll] at eq; rw [← val] at eq
        have z : (V * H * t) * (t * (a * b - A * B) - (a + b - (A + B)))=0 := by
          linear_combination eq
        exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (mul_pos (mul_pos scale time) tn).ne')
      have l := coef x first ex; have r := coef y second ey
      have zz : (x - y) * (a * b - A * B)=0 := by linear_combination l - r
      have pr := sub_eq_zero.mp ((mul_eq_zero.mp zz).resolve_left (sub_ne_zero.mpr distinct))
      have su : a + b=A + B := by rw [pr, sub_self, mul_zero] at l; linarith only [l]
      have factor : (a - A) * (a - B)=0 := by linear_combination a * su - pr
      refine ⟨val, ?_⟩; rcases mul_eq_zero.mp factor with f|f
      · exact Or.inl ⟨sub_eq_zero.mp f, by linarith only [f, su]⟩
      · exact Or.inr ⟨sub_eq_zero.mp f, by linarith only [f, su]⟩
    · rintro ⟨rfl, (⟨rfl, rfl⟩|⟨rfl, rfl⟩)⟩ <;> dsimp [same, p, q, toll] <;>
        refine ⟨?_, ?_, ?_⟩ <;> ring
  have all' (h : same) t : p t 0=q t 0 := by
    rcases char.1 h with ⟨eq, (⟨e, f⟩|⟨e, f⟩)⟩ <;> dsimp [p, q, toll] <;> rw [eq, e, f]; ring
  have pilot (h : same) : p s d=q s d ↔ a=A := by
    have eq := (char.1 h).1; have old := all' h s
    dsimp [p, q, toll] at old ⊢; rw [← eq] at old ⊢
    constructor
    · intro hh; have zz : (V * s * d) * (a - A)=0 := by linear_combination old - hh
      have pos := mul_pos (mul_pos scale positive) change'
      exact sub_eq_zero.mp ((mul_eq_zero.mp zz).resolve_left pos.ne')
    · intro h; rw [h] at old ⊢; linear_combination old
  refine ⟨char, all', ?_, by dsimp [p, toll]; ring, ?_⟩
  · constructor
    · rintro ⟨h, obs⟩; have sameA := (pilot h).1 obs
      rcases char.1 h with ⟨eq, (⟨_, eb⟩|⟨ea, eb⟩)⟩ <;> exact ⟨eq, sameA, by grind⟩
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨char.2 ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, rfl⟩
  · intro h; rw [pilot h,← (char.1 h).1]; constructor
    · rintro rfl; rfl
    · intro e; apply sub_eq_zero.mp
      have q : (d * V * s * s) * (a - A)=0 := by linear_combination -2 * e
      exact (mul_eq_zero.mp q).resolve_left (by positivity)

end MathlibExt.GameTheory.ManagedLaneRetiming
