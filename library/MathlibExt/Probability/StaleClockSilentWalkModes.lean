/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Silent modes in independent stale-time readouts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36. Vadhan studies powers of a transition operator. Independently
stale timestamps on both ends and the spectral inverse are introduced here.
-/

@[expose] public section
namespace MathlibExt.Probability.StaleClockSilentWalkModes
open Matrix Finset

/-- **Mode coefficient at positive lag with independent one-tick timestamp errors.**
A mode has ordinary correlation $x^k$ at distance $k$. Each endpoint is read one step earlier
with probability $r$. The two timing errors are independent of each other and jointly
independent of the observed walk.
The coefficient below is for lag $n+1$: the effective separation can decrease
by one, stay the same or increase by one. Negative multipliers are permitted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36. Vadhan studies correlations through powers of a walk operator.
Independent timestamp delays can cancel a negative mode, as modeled here. -/
noncomputable def lag (r x : ℝ) (n : ℕ) := x^n*(x+r*(1-r)*(1-x)^2)

private theorem silent (r x y : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (px : -1 ≤ x) (py : -1 ≤ y)
    (hx : lag r x 0 = 0) (hy : lag r y 0 = 0) : x = y := by
  simp only [lag,pow_zero,one_mul] at hx hy; let t := r*(1-r); have bound : t≤1/4 := by
    dsimp [t]
    nlinarith only [sq_nonneg (r-1/2)]
  change x+t*(1-x)^2=0 at hx; change y+t*(1-y)^2=0 at hy
  have nonneg : 0≤t := mul_nonneg hr.1 (sub_nonneg.mpr hr.2)
  by_contra ne; have fact : (x-y)*(1-t*(2-x-y))=0 := by linear_combination hx-hy
  have e := (mul_eq_zero.mp fact).resolve_left (sub_ne_zero.mpr ne)
  have sum : -2<x+y := by by_contra! z; apply ne; linarith only [px,py,z]
  have pt : 0<t := by
    rcases nonneg.eq_or_lt with z|z
    · rw [←z] at e; norm_num at e
    · exact z
  nlinarith only [mul_pos pt (show 0<x+y+2 by linarith),e,bound]

/-- **A visible nonstationary mode calibrates even the entire silent subspace.**
On a finite state set work in a reference orthonormal eigenbasis. A rival uses
an arbitrary orthogonal basis change. Both spectra lie in $[-1,1]$ and both
delay probabilities lie in $[0,1]$. Suppose at least one reference multiplier
is different from one and has a nonzero first-lag coefficient. The operators at lags one and
two determine the ordinary operator and the delay up to complement.
No visibility condition is needed on the other modes. Without the visible
anchor, different negative multipliers of positive two-state stochastic walks
can give identical observations at every positive lag with different clocks.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36. Vadhan evolves a walk using its spectrum. Recovery across an
unobserved subspace from two stale-read lags is proved here. -/
theorem recover {I : Type*} [Fintype I] [DecidableEq I] (U : Matrix I I ℝ) (x y : I → ℝ)
    (r R : ℝ) (o : I) (orth : U * Uᵀ = 1) (clocks : r ∈ Set.Icc (0 : ℝ) 1 ∧ R ∈ Set.Icc (0 : ℝ) 1)
    (range : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1 ∧ y i ∈ Set.Icc (-1 : ℝ) 1) (active : x o ≠ 1 ∧ lag r
        (x o) 0 ≠ 0) :
    let diag := fun r (x : I → ℝ) n ↦ diagonal (fun i ↦ lag r (x i) n)
    ((diag r x 0 = U * diag R y 0 * Uᵀ ∧ diag r x 1 = U * diag R y 1 * Uᵀ) ↔
      (r=R ∨ r=1-R) ∧ diagonal x=U*diagonal y*Uᵀ) ∧
      (let K := fun (x : ℝ) (i j : Bool) ↦ if i=j then (1+x)/2 else (1-x)/2
       (∀ i j,0<K (-1/3) i j ∧ 0<K (-1/2) i j) ∧ K (-1/3)≠K (-1/2) ∧
       ∀ n : ℕ,lag (1/4) (-1/3) n=lag (1/3) (-1/2) n) := by
  classical
  intro diag; have rev := mul_eq_one_comm.mp orth
  have intertwine (d D : I → ℝ) : diagonal d=U*diagonal D*Uᵀ ↔ ∀ i j,U i j≠0 → d i=D j := by
    constructor
    · intro e i j ne; have h := congrArg (fun M : Matrix I I ℝ ↦ M*U) e
      simp only [mul_assoc,rev,mul_one] at h; have f := congrArg (fun M : Matrix I I ℝ ↦ M i j) h
      rw [diagonal_mul,mul_diagonal] at f; apply mul_right_cancel₀ ne; linear_combination f
    · intro eq; have h : diagonal d*U=U*diagonal D := by
        ext i j; rw [diagonal_mul,mul_diagonal]; by_cases ne : U i j=0
        · simp [ne]
        · rw [eq i j ne,mul_comm]
      have t := congrArg (fun M : Matrix I I ℝ ↦ M*Uᵀ) h
      simpa only [mul_assoc,orth,mul_one] using t
  have member : ∃ j,U o j≠0 := by
    by_contra! all; have e := congrArg (fun M : Matrix I I ℝ ↦ M o o) orth
    rw [Matrix.mul_apply,one_apply_eq] at e; simp [all] at e
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨l,h⟩; have first := (intertwine _ _).mp l; have second := (intertwine _ _).mp h
    have lit i j (nz : U i j≠0) (live : lag r (x i) 0≠0) : x i=y j := by
      have f := first i j nz; have e := second i j nz; have advance a z : lag a z 1=z*lag a z 0
          := by simp [lag]
      change lag r (x i) 1=lag R (y j) 1 at e; rw [advance,advance] at e
      rw [←f] at e; exact mul_right_cancel₀ live e
    obtain ⟨j,nz⟩ := member; have same := lit o j nz active.2; have z := first o j nz
    change lag r (x o) 0=lag R (y j) 0 at z; rw [←same] at z; simp only [lag,pow_zero,one_mul] at z
    have t : r*(1-r)=R*(1-R) := by
      apply mul_right_cancel₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm active.1))).ne'
      linear_combination z
    have factor : (r-R)*(r-(1-R))=0 := by linear_combination -t
    refine ⟨(mul_eq_zero.mp factor).imp sub_eq_zero.mp sub_eq_zero.mp,(intertwine _ _).mpr ?_⟩
    intro i j nz; by_cases a : lag r (x i) 0=0
    · have v := first i j nz; change lag r (x i) 0=lag R (y j) 0 at v
      apply silent r _ _ clocks.1 (range i).1.1 (range j).2.1 a
      simp only [lag,pow_zero,one_mul] at v a ⊢
      rw [t]
      exact v ▸ a
    · exact lit i j nz a
  · rintro ⟨c,h⟩; have e := (intertwine _ _).mp h; have prod : r*(1-r)=R*(1-R) := by
      rcases c with v|v <;> rw [v]; ring
    constructor <;> apply (intertwine _ _).mpr <;> intro i j nz <;> simp [lag,e i j nz,prod]
  · intro K; refine ⟨?_,?_,?_⟩
    · intro i j; cases i <;> cases j <;> norm_num [K]
    · intro h; have e := congrFun (congrFun h true) true; norm_num [K] at e
    · intro n; norm_num [lag]

end MathlibExt.Probability.StaleClockSilentWalkModes
