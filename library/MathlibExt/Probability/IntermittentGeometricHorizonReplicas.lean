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
# Intermittently shared geometric walk horizons

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan describes iterating a walk. Independent geometric stopping and a sometimes
synchronized pair of replicas are added here.
-/

@[expose] public section
namespace MathlibExt.Probability.IntermittentGeometricHorizonReplicas

/-- **One endpoint mode and one joint mode after partly shared geometric stopping.**
A walk mode has multiplier $x$ per tick. The number of ticks starts at zero
and is geometric with mean $t>0$, so the mean multiplier is $1/(1+t(1-x))$.
For two replicas and $0<x,y<1$, first choose sharing with probability $r$. Then,
independently of that choice, draw one common duration or two independent,
identically distributed durations respectively, each zero-based geometric with
mean $t$. Conditional on their durations their transitions use
independent randomness. The joint register also uses the second mode $y$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan follows a walk for a prescribed number of steps. The geometric stopping and
partial synchronization of two copies are added here. -/
noncomputable def scan (t r x y : ℝ) : ℝ × ℝ :=
  let f := fun z ↦ 1/(1+t*(1-z))
  (f x,r*f (x*y)+(1-r)*f x*f y)

private theorem cov (t r x y : ℝ) (pos : 0 < t) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    let u := t*(1-x); let v := t*(1-y); let h := (scan t r x y).2
    (h*(1+u)*(1+v)-1)*(t*(1+u+v)-u*v)=r*(1+t)*(u*v) := by
  have px : 0<1+t*(1-x) := by have e := mul_pos pos (sub_pos.mpr hx.2); linarith
  have py : 0<1+t*(1-y) := by have e := mul_pos pos (sub_pos.mpr hy.2); linarith
  have pxy : 0<1+t*(1-x*y) := by
    have k := mul_lt_mul_of_pos_right hx.2 hy.1
    have e : 0<1-x*y := by linarith only [k,hy.2]
    linarith only [mul_pos pos e]
  dsimp [scan]; field_simp [px.ne',py.ne',pxy.ne']; ring

/-- **Two independent pair contrasts identify horizon length and clock sharing.**
Both mean durations are positive, both sharing probabilities lie in $(0,1]$,
and all mode multipliers in both fits lie in $(0,1)$. Observe all single-mode
means and two named pair registers. Write $u_i=t(1-x_i)$, observable as the
reciprocal single mean less one. Suppose the two rows $(1+u_i+u_j,u_i u_j)$
have nonzero determinant. The readings then fix both clock parameters and all
mode multipliers. On just one repeated mode two interior sharing chances and
different mean durations can agree on both the single and joint readings.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan relates repeated transitions to powers of mode multipliers. How partial
sharing of a geometric horizon affects recovery is derived here. -/
theorem recover {I : Type*} (i j k l : I) (x X : I → ℝ) (t r T R : ℝ)
    (means : 0 < t ∧ 0 < T) (share : r ∈ Set.Ioc (0 : ℝ) 1 ∧ R ∈ Set.Ioc (0 : ℝ) 1)
    (live : ∀ a, x a ∈ Set.Ioo (0 : ℝ) 1 ∧ X a ∈ Set.Ioo (0 : ℝ) 1) :
    let u := fun a ↦ t*(1-x a)
    let A := fun a b ↦ 1+u a+u b; let B := fun a b ↦ u a*u b
    (A i j*B k l ≠ A k l*B i j →
      (((∀ a,(scan t r (x a) (x a)).1=(scan T R (X a) (X a)).1) ∧
        (scan t r (x i) (x j)).2=(scan T R (X i) (X j)).2 ∧
        (scan t r (x k) (x l)).2=(scan T R (X k) (X l)).2) ↔ t=T ∧ r=R ∧ x=X)) ∧
      scan 1 (7/20) (1/2) (1/2)=scan 2 (1/2) (3/4) (3/4) := by
  intro u A B; refine ⟨?_,by norm_num [scan]⟩
  intro sep; constructor
  · rintro ⟨one,p,q⟩
    have same a : u a=T*(1-X a) := by
      have h := one a; dsimp [scan] at h; dsimp [u]; simpa using h
    let v := r*(1+t); let V := R*(1+T)
    have line a b (eq : (scan t r (x a) (x b)).2=(scan T R (X a) (X b)).2) :
        v*(T*A a b-B a b)=V*(t*A a b-B a b) := by
      let c := (scan t r (x a) (x b)).2*(1+u a)*(1+u b)-1
      have e : c*(t*A a b-B a b)=v*B a b := cov t r _ _ means.1 (live a).1 (live b).1
      have f : c*(T*A a b-B a b)=V*B a b := by
        dsimp only [c,A,B,V]; rw [same a,same b,eq]; exact cov T R _ _ means.2 (live a).2 (live b).2
      have pos a : 0<u a := mul_pos means.1 (sub_pos.mpr (live a).1.2)
      apply mul_right_cancel₀ (mul_pos (pos a) (pos b)).ne'
      linear_combination (t*A a b-B a b)*f-(T*A a b-B a b)*e
    have a := line _ _ p; have b := line _ _ q
    have equal : v=V := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr sep)
      linear_combination A k l*a-A i j*b
    rw [←equal] at a
    have pa : 0<A i j := by
      have h n : 0<u n := mul_pos means.1 (sub_pos.mpr (live n).1.2); dsimp [A]; linarith [h i,h j]
    have pv : 0<v := mul_pos share.1.1 (by linarith [means.1])
    have mt : t=T := by apply mul_right_cancel₀ (mul_pos pv pa).ne'; linear_combination -a
    subst T; have er := mul_right_cancel₀ (show 1+t≠0 by linarith [means.1]) equal
    refine ⟨rfl,er,funext fun n ↦ ?_⟩
    have e := same n; dsimp only [u] at e; apply mul_left_cancel₀ means.1.ne'; linear_combination -e
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨fun _ ↦ rfl,rfl,rfl⟩

end MathlibExt.Probability.IntermittentGeometricHorizonReplicas
