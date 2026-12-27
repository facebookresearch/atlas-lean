/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Every prescribed extra unanimity depth can be the unique confidence plateau.**
All advisers in a panel share an unobserved competence type. Each independently gives the
right binary verdict with probability $a>1/2$ in the good type and $0<b<1/2$ in the bad
type, with $a+b<1$ and $a<1$. Condition on all verdicts agreeing. For every integer
$k\ge2$ there is exactly one positive prior odds of good against bad at which depths $k$
and $k+1$ give the same conditional correctness. At that prior, conditional correctness
is strictly increasing up to depth $k$ and strictly decreasing after $k+1$. Thus these
are the only two best positive panel sizes. Depth zero in the equations is the neutral
reference $1/2$. The regression counts correct and incorrect unanimous reports and
exhibits consecutive improvements followed by consecutive losses for one actual prior.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate
sampling. The confidence plateau construction and exclusion of other maximizing depths are
derived here. -/
theorem unanimity_plateau_at_any_depth (a b : ℝ) (good : 1 / 2 < a) (top : a < 1)
    (live : 0 < b) (bad : b < 1 / 2) (skew : a + b < 1) (k : ℕ) (depth : 2 ≤ k) :
    let yes := fun (t : ℝ) (n : ℕ) => t*a^n+b^n
    let no := fun (t : ℝ) (n : ℕ) => t*(1-a)^n+(1-b)^n
    let U := fun t n => yes t n/(yes t n+no t n)
    ∃ t>0,(∀ u>0,U u k=U u (k+1) ↔ u=t) ∧
      (∀ i < k,U t i<U t (i+1)) ∧ ∀ i > k,U t (i+1)<U t i := by
  intro yes no U
  have pa : 0<a := by linarith only [good]
  have qa := sub_pos.mpr top
  have qb : 0<1-b := by linarith only [bad]
  have sep : b<a := by linarith only [bad,good]
  let A := 2*a-1; let B := 1-2*b; let C := 1-a-b
  let x := (1-b)/(1-a); let y := b/a; let z := x*y
  have pA : 0<A := by dsimp only [A]; linarith only [good]
  have pB : 0<B := by dsimp only [B]; linarith only [bad]
  have pC : 0<C := by dsimp only [C]; linarith only [skew]
  have px : 1<x := (one_lt_div qa).mpr (by linarith only [sep]); have py := div_pos live pa
  have pz : 0<z := mul_pos (zero_lt_one.trans px) py
  let H := fun (t : ℝ) (n : ℕ) => A*t^2-C*t*(x^n+y^n)-B*z^n
  have delta t n : yes t (n+1)*no t n-yes t n*no t (n+1)=(a*(1-a))^n*H t n := by
    have X : a*(1-a)*x=a*(1-b) := by dsimp only [x]; field_simp [qa.ne']
    have Y : a*(1-a)*y=b*(1-a) := by dsimp only [y]; field_simp [pa.ne']
    have Z : a*(1-a)*z=b*(1-b) := by dsimp only [z,x,y]; field_simp [pa.ne',qa.ne']
    dsimp only [yes,no,H,A,B,C]; rw [pow_succ,pow_succ,pow_succ,pow_succ]
    have X1 := congrArg (fun s : ℝ => s^n) X; have Y1 := congrArg (fun s : ℝ => s^n) Y
    have Z1 := congrArg (fun s : ℝ => s^n) Z
    simp only [mul_pow] at X1 Y1 Z1 ⊢; linear_combination
      (1-a-b)*t*X1+(1-a-b)*t*Y1+(1-2*b)*Z1
  have signs t (pt : 0<t) n : (U t n<U t (n+1) ↔ 0<H t n) ∧
      (U t (n+1)<U t n ↔ H t n<0) := by
    have den i : 0<yes t i+no t i := by dsimp only [yes,no]; positivity
    have P := pow_pos (mul_pos pa qa) n; have e := delta t n
    dsimp only [U]; rw [div_lt_div_iff₀ (den _) (den _),div_lt_div_iff₀ (den _) (den _)]
    constructor <;> constructor <;> intro h
    · exact pos_of_mul_pos_right (by nlinarith only [e,h]) P.le
    · nlinarith only [e,mul_pos P h]
    · exact neg_of_mul_neg_right (by nlinarith only [e,h]) P.le
    · nlinarith only [e,mul_neg_of_pos_of_neg P h]
  let inc := fun t n => H t (n+1)-H t n
  have fall t (pt : 0<t) n : inc t (n+1) < inc t n := by
    have boost := mul_pos (mul_pos pC pt) (pow_pos (zero_lt_one.trans px) n)
    dsimp only [inc,H]; simp only [pow_succ]; nlinarith only
      [mul_pos boost (sq_pos_of_pos (sub_pos.mpr px)),
       mul_nonneg (mul_pos (mul_pos pC pt) (pow_pos py n)).le (sq_nonneg (y-1)),
       mul_nonneg (mul_pos pB (pow_pos pz n)).le (sq_nonneg (z-1))]
  have anti t (pt : 0<t) : StrictAnti (inc t) := strictAnti_nat_of_succ_lt (fall t pt)
  let t0 := B/A; have t0p := div_pos pB pA; have prior : t0*A=B := div_mul_cancel₀ _ pA.ne'
  have base t : H t 0=(t+1)*(A*t-B) := by dsimp [H,A,B,C]; ring
  have h0 : H t0 0=0 := by rw [base]; linear_combination (t0+1)*prior
  have h1 : H t0 1=0 := by
    have tie : yes t0 1=no t0 1 := by
      dsimp only [yes,no,pow_one]; dsimp only [A,B] at prior; linarith only [prior]
    have tie2 : yes t0 2=no t0 2 := by
      dsimp only [yes,no]; dsimp only [A,B] at prior; nlinarith only [prior]
    have e := delta t0 1; change yes t0 2*no t0 1-yes t0 1*no t0 2=_ at e
    rw [tie,tie2,mul_comm (no t0 2),sub_self] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (pow_pos (mul_pos pa qa) 1).ne'
  have neg i (l : 1 < i) : H t0 i<0 := by
    have diff j (hi : 0<j) : H t0 (j+1)<H t0 j := by
      have z := anti t0 t0p hi; dsimp only [inc] at z; simpa [h0,h1] using z
    induction i,l using Nat.le_induction with
    | base => simpa only [h1] using diff 1 (by decide)
    | succ j hj ih => exact (diff j (by omega)).trans ih
  let L := C*(x^k+y^k); let R := B*z^k
  have pL : 0<L := by dsimp only [L]; positivity [zero_lt_one.trans px]
  have pR : 0<R := mul_pos pB (pow_pos pz k)
  let rad := Real.sqrt (L^2+4*A*R)
  let t := (L+rad)/(2*A)
  have pt : 0<t := by dsimp only [t,rad]; positivity
  have poly u : H u k=A*u^2-L*u-R := by dsimp only [H,L,R]; ring
  have root : H t k=0 := by
    have e : rad^2=L^2+4*A*R := Real.sq_sqrt (by positivity)
    rw [poly]; dsimp only [t]; field_simp [pA.ne']; nlinarith only [e]
  have upper : 0<A*t-L := by
    have z : t*(A*t-L)=R := by rw [poly] at root; linarith only [root]
    exact pos_of_mul_pos_right (z.symm ▸ pR) pt.le
  have cmp u (pu : 0<u) : H u k<0 ↔ u<t := by
    have shape : H u k=(u-t)*(A*u+(A*t-L)) := by
      rw [poly]; rw [poly] at root; linear_combination root
    rw [shape]; have coeff := add_pos (mul_pos pA pu) upper
    constructor
    · intro e; by_contra! ge; exact (mul_nonneg (sub_nonneg.mpr ge) coeff.le).not_gt e
    · intro lt; exact mul_neg_of_neg_of_pos (sub_neg.mpr lt) coeff
  have lead : 0<H t 0 := by
    have l := (cmp _ t0p).mp (neg k (by omega)); rw [base]; apply mul_pos (by positivity)
    nlinarith only [mul_pos pA (sub_pos.mpr l),prior]
  have before i (l : i < k) : 0<H t i := by
    by_contra! no
    have drop : inc t i<0 := by
      by_contra! ge
      have up j (le : j ≤ i) : H t 0≤H t j := by
        induction j with
        | zero => rfl
        | succ j ih =>
          have e := (anti t pt).antitone (show j ≤ i by omega)
          have d : 0≤H t (j+1)-H t j := ge.trans e
          change H t 0≤H t (j+1); linarith only [d,ih (by omega)]
      linarith only [up i le_rfl,no,lead]
    have later j (lt : i < j) : H t j<H t i := by
      induction j,lt using Nat.le_induction with
      | base => exact sub_neg.mp drop
      | succ j hj ih =>
        have e := ((anti t pt).antitone (show i≤j by omega)).trans_lt drop
        exact (sub_neg.mp e).trans ih
    linarith only [later k l,no,root]
  have after i (hi : k < i) : H t i<0 := by
    have l := before (k-1) (by omega)
    have s := (anti t pt) (show k-1<k by omega)
    dsimp only [inc] at s; rw [Nat.sub_add_cancel (by omega : 1≤k)] at s
    have drop : inc t k<0 := by dsimp only [inc]; linarith only [s,l,root]
    induction i,hi using Nat.le_induction with
    | base => change H t (k+1)<0; linarith only [sub_neg.mp drop,root]
    | succ j hj ih =>
      have d := ((anti t pt).antitone (show k≤j by omega)).trans_lt drop
      exact (sub_neg.mp d).trans ih
  have tie : U t k=U t (k+1) := by
    apply le_antisymm <;> apply le_of_not_gt
    · intro h; have z := (signs _ pt k).2.mp h; linarith only [root,z]
    · intro h; have z := (signs _ pt k).1.mp h; linarith only [root,z]
  refine ⟨t,pt,?_,fun i hi => (signs _ pt _).1.mpr (before i hi),
    fun i hi => (signs _ pt _).2.mpr (after i hi)⟩
  intro u pu; constructor
  · intro eq; have e : H u k=0 := by
      rcases lt_trichotomy (H u k) 0 with h|h|h
      · exact False.elim (((signs _ pu _).2.mpr h).ne eq.symm)
      · exact h
      · exact False.elim (((signs _ pu _).1.mpr h).ne eq)
    have fact : (u-t)*(A*u+(A*t-L))=0 := by
      rw [poly] at e root; linear_combination e-root
    exact sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right (add_pos (mul_pos pA pu) upper).ne')
  · rintro rfl; exact tie

end MathlibExt.Probability
