/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

private theorem compressed_lag_equations (a b : ℝ) (pb : b < 1) (R : ℕ → ℝ)
    (unit : R 0 = 1) (first : R 1 = a + b * R 1)
    (next : ∀ k, R (k + 2) = a * R (k + 1) + b * R k) :
    R 2 = a^2/(1-b)+b ∧ ∀ k, R (k+4) = (a^2+2*b)*R (k+2)-b^2*R k := by
  have e := next 0; change R 2=a*R 1+b*R 0 at e; rw [unit] at e
  constructor
  · rw [e]; field_simp [(sub_pos.mpr pb).ne']; linear_combination a*first
  · intro k; linear_combination next (k+2)+a*(next (k+1))-b*(next k)

/-- **Even-tick correlations distinguish one-step and two-step copying except on the pure axes.**
At every tick, conditional on the entire past, a stationary fair sign reader copies the
preceding sign with probability $a$, the penultimate sign with probability $b$, and otherwise
samples a fresh fair sign independent of the past and the choice. Both probabilities are
nonnegative and their sum lies strictly between zero and one. Read
correlations at separations zero, two, four, six and eight through the same unknown real
floor and positive gain. These readings determine the gain and floor. If both kinds of
copying occur, they also determine both probabilities. Otherwise a rival must also use
only one kind of copying, and exactly the value $a^2+b$ is visible. Equality of the five
readings is equivalent to equality at every even separation. The zero-lag arm uses the
same calibration as the other arms, not an independently normalized table.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate
sampling. The even-tick echo classification is derived here. -/
theorem even_tick_echo_axes (a b A B g G f F : ℝ)
    (p : 0 ≤ a ∧ 0 ≤ b ∧ 0 < a + b ∧ a + b < 1) (q : 0 ≤ A ∧ 0 ≤ B ∧ 0 < A + B ∧ A + B < 1)
    (gain : 0 < g ∧ 0 < G) :
    let T := fun a b : ℝ => a^2+2*b
    let m := fun a b : ℝ => a^2/(1-b)+b
    let corr := fun (a b : ℝ) (j : ℕ) => (Nat.rec (motive:=fun _ => ℝ × ℝ) (1,m a b)
      (fun _ v => (v.2,T a b*v.2-b^2*v.1)) j).1
    let read := fun a b g f j => f+g*corr a b j
    let fit := ∀ j : Fin 5,read a b g f j.val=read A B G F j.val
    (fit ↔ g=G ∧ f=F ∧ ((a=A ∧ b=B) ∨ (a*b=0 ∧ A*B=0 ∧ a^2+b=A^2+B))) ∧
      (fit ↔ ∀ j,read a b g f j=read A B G F j) := by
  intro T m corr read fit
  have step x y j : corr x y (j+2)=T x y*corr x y (j+1)-y^2*corr x y j := by rfl
  let D := fun x y g f j => read x y g f j-read x y g f (j+1)
  have recD x y g f j : D x y g f (j+2)=T x y*D x y g f (j+1)-y^2*D x y g f j := by
    dsimp only [D,read]; linear_combination g*(step x y j)-g*(step x y (j+1))
  have det x y g f (h : y<1) :
      D x y g f 0*D x y g f 2-(D x y g f 1)^2=
        g^2*x^2*y*((1-y)^2-x^2)^2/(1-y)^2 := by
    let c0 := m x y; let c1 := T x y*c0-y^2*1; let c2 := T x y*c1-y^2*c0
    change ((f+g*1)-(f+g*c0))*((f+g*c1)-(f+g*c2))-((f+g*c0)-(f+g*c1))^2=_
    dsimp only [c2,c1,c0,T,m]; field_simp [(sub_pos.mpr h).ne']; ring
  have dec x y g f (p : 0≤x ∧ 0≤y ∧ x+y<1) (pg : 0<g) : 0<D x y g f 0 := by
    have z : 0<1-y := by linarith only [p.1,p.2.2]
    have u : 0<1-y-x := by linarith only [p.2.2]
    have v : 0<1-y+x := by linarith only [z,p.1]
    have e : 0<(1-y)^2-x^2 := by nlinarith only [mul_pos u v]
    change 0<(f+g*1)-(f+g*(x^2/(1-y)+y))
    have v := (div_lt_iff₀ z).mpr (show x^2<(1-y)*(1-y) by nlinarith only [e])
    nlinarith only [mul_pos pg (show 0<1-(x^2/(1-y)+y) by linarith only [v])]
  have axis x y (e : x*y=0) j : corr x y j=(x^2+y)^j := by
    induction j using Nat.twoStepInduction with
    | zero => simp [corr]
    | one => rcases mul_eq_zero.mp e with rfl|rfl <;> simp [corr,m]
    | more j l r => rw [step,l,r]; rcases mul_eq_zero.mp e with rfl|rfl <;> dsimp only [T] <;> ring
  have coeffs (h : fit) : (a=A ∧ b=B) ∨ (a*b=0 ∧ A*B=0 ∧ a^2+b=A^2+B) := by
    have e0 := h 0; have e1 := h 1; have e2 := h 2; have e3 := h 3; have e4 := h 4
    let d := D a b g f; let d' := D A B G F
    have sub {x y z w : ℝ} (a : x=y) (b : z=w) : x-z=y-w := by rw [a,b]
    have z : d 0=d' 0 := sub e0 e1
    have x : d 1=d' 1 := sub e1 e2
    have y : d 2=d' 2 := sub e2 e3
    have w : d 3=d' 3 := sub e3 e4
    have L := recD a b g f 0; have M := recD a b g f 1
    have N := recD A B G F 0; have O := recD A B G F 1
    change d 2=_*d 1-_*d 0 at L; change d 3=_*d 2-_*d 1 at M
    change d' 2=_*d' 1-_*d' 0 at N; change d' 3=_*d' 2-_*d' 1 at O
    rw [←z,←x,←y] at N; rw [←x,←y,←w] at O
    have cond (u v : ℝ) (h : 0≤u ∧ 0≤v ∧ u+v<1) : 0<(1-v)^2-u^2 := by
      nlinarith only [mul_pos (sub_pos.mpr h.2.2) (show 0<1-v+u by linarith only [h.1,h.2.2])]
    have rank (u v g f : ℝ) (h : 0≤u ∧ 0≤v ∧ u+v<1) (pg : 0<g) :
        D u v g f 0*D u v g f 2-(D u v g f 1)^2=0 ↔ u*v=0 := by
      rw [det _ _ _ _ (by linarith only [h.1,h.2.2])]; have hh := (cond u v h).ne'
      have nz : (1-v)^2≠0 := by positivity [show 0<1-v by linarith only [h.1,h.2.2]]
      simp [nz,hh,pg.ne',mul_eq_zero]
    have rr := rank a b g f ⟨p.1,p.2.1,p.2.2.2⟩ gain.1
    have ss := rank A B G F ⟨q.1,q.2.1,q.2.2.2⟩ gain.2
    by_cases bad : a*b=0
    · have d0 := rr.mpr bad; change d 0*d 2-(d 1)^2=0 at d0; rw [z,x,y] at d0
      have b0 := ss.mp d0; refine Or.inr ⟨bad,b0,?_⟩
      have gamma u v g f (h : u*v=0) : D u v g f 1=(u^2+v)*D u v g f 0 := by
        dsimp only [D,read]; simp only [axis _ _ h]; ring
      have a1 := gamma a b g f bad; have b1 := gamma A B G F b0
      change d 1=_*d 0 at a1; change d' 1=_*d' 0 at b1; rw [←x,←z] at b1
      apply mul_right_cancel₀ (dec a b g f ⟨p.1,p.2.1,p.2.2.2⟩ gain.1).ne'
      exact a1.symm.trans b1
    · have non : d 0*d 2-(d 1)^2≠0 := fun e => bad (rr.mp e)
      have ts : T a b=T A B := by
        apply mul_right_cancel₀ non; linear_combination (d 1)*(L-N)-(d 0)*(M-O)
      rw [←ts] at N; have b2 : b^2=B^2 := by
        apply mul_right_cancel₀ (dec a b g f ⟨p.1,p.2.1,p.2.2.2⟩ gain.1).ne'; linear_combination L-N
      have bb := (pow_left_strictMonoOn₀ (by decide : 2≠0)).injOn p.2.1 q.2.1 b2
      dsimp only [T] at ts; rw [bb] at ts
      exact Or.inl ⟨(pow_left_strictMonoOn₀ (by decide : 2≠0)).injOn p.1 q.1 (by linarith),bb⟩
  have rules (e : (a=A ∧ b=B) ∨ (a*b=0 ∧ A*B=0 ∧ a^2+b=A^2+B)) j : corr a b j=corr A B j := by
    rcases e with ⟨rfl,rfl⟩|⟨l,r,h⟩; · rfl
    rw [axis _ _ l,axis _ _ r,h]
  have rule : fit ↔ g=G ∧ f=F ∧ ((a=A ∧ b=B) ∨ (a*b=0 ∧ A*B=0 ∧ a^2+b=A^2+B)) := by
    constructor
    · intro h; have e := coeffs h; have h0 := h 0; have h1 := h 1
      change f+g*1=F+G*1 at h0; change f+g*corr a b 1=F+G*corr A B 1 at h1; rw [←rules e 1] at h1
      have lt := dec a b 1 0 ⟨p.1,p.2.1,p.2.2.2⟩ zero_lt_one
      change 0<(0+1*1)-(0+1*corr a b 1) at lt
      have eq : g=G := by
        apply mul_right_cancel₀ (show 0<1-corr a b 1 by linarith only [lt]).ne'
        linear_combination h0-h1
      exact ⟨eq,by linarith only [eq,h0],e⟩
    · rintro ⟨rfl,rfl,e⟩ j; dsimp only [read]; rw [rules e]
  refine ⟨rule,⟨?_,fun h j => h j.val⟩⟩
  intro h; obtain ⟨rfl,rfl,e⟩ := rule.mp h; intro j; dsimp only [read]; rw [rules e]

end MathlibExt.Probability
