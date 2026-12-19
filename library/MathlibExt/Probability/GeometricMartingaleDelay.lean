/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# One-marginal calibration of a fair walk at geometric time

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan discusses transition powers of finite walks.
The stopped nearest-neighbor embedding from one pair of marginals and its feasible clock range are
local.
-/

@[expose] public section

namespace MathlibExt.Probability.GeometricMartingaleDelay
open Finset Filter Topology

private def avg (n : ℕ) (w f : ℕ → ℝ) := ∑ i ∈ range (n+2), w i*f i

/-- **Payoff from a walk stopped with a geometric clock and a hard cap.**
Start with mass $p$ on sites zero through $n+1$. At each opportunity stop with
probability $1-s$ or move according to the payoff operator $K$. At the cap pay on the
current site, so that even a clock that has not rung produces a reading. The parameter
$s$ is a continuation probability, not the expected number of moves.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan discusses powers of a finite transition
table. The capped geometric survey and its inverse calibration are local. -/
def capRun (n : ℕ) (p : ℕ → ℝ) (s : ℝ) (K : (ℕ → ℝ) → ℕ → ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0,f => ∑ i ∈ range (n+2),p i*f i
  | h+1,f => (1-s)*(∑ i ∈ range (n+2),p i*f i) + s*capRun n p s K h (K f)

private theorem geom (n : ℕ) (s : ℝ) (sp : 0 < s) (so : s < 1) (p q : ℕ → ℝ)
    (pos : ∀ i ≤ n + 1, 0 ≤ p i ∧ 0 ≤ q i)
    (pm : ∑ i ∈ range (n + 2), p i = 1) (qm : ∑ i ∈ range (n + 2), q i = 1)
    (K : (ℕ → ℝ) → ℕ → ℝ)
    (bound : ∀ f C, (∀ i ≤ n + 1, |f i| ≤ C) → ∀ i ≤ n + 1, |K f i| ≤ C) :
    (∀ f,Tendsto (fun h ↦ capRun n p s K h f) atTop (𝓝 (avg n q f))) ↔
      ∀ f,avg n q f=(1-s)*avg n p f+s*avg n q (K f) := by
  constructor
  · intro obs f
    have e := ((obs (K f)).const_mul s).const_add ((1-s)*avg n p f)
    exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (obs f)) e
  · intro fix f
    have estimate (h : ℕ) (g : ℕ → ℝ) (C : ℝ) (bounded : ∀ i ≤ n+1, |g i| ≤ C) :
        |capRun n p s K h g-avg n q g| ≤ s^h*(C+C) := by
      induction h generalizing g with
      | zero =>
        have massBound (w : ℕ → ℝ) (h : ∀ i ≤ n+1,0≤w i) (sum : ∑ i∈range (n+2),w i=1) : |avg n
            w g| ≤ C := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          calc
            _ ≤ ∑ i∈range (n+2),w i*C := by
              apply sum_le_sum; intro i hi; have le : i≤n+1 := Nat.le_of_lt_succ (mem_range.mp hi)
              rw [abs_mul,abs_of_nonneg (h i le)]
              exact mul_le_mul_of_nonneg_left (bounded i le) (h i le)
            _ = _ := by rw [←sum_mul,sum,one_mul]
        simpa only [capRun,pow_zero,one_mul,avg] using (abs_sub _ _).trans
          (add_le_add (massBound p (fun i le ↦ (pos i le).1) pm)
            (massBound q (fun i le ↦ (pos i le).2) qm))
      | succ h ih =>
        change |(1-s)*avg n p g+s*capRun n p s K h (K g)-avg n q g| ≤ _
        rw [fix g,show (1-s)*avg n p g+s*capRun n p s K h (K g)-
            ((1-s)*avg n p g+s*avg n q (K g))=s*(capRun n p s K h (K g)-avg n q (K g)) by ring,
          abs_mul,abs_of_pos sp,pow_succ',mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih (K g) (bound g C bounded)) sp.le
    let C := ∑ i∈range (n+2),|f i|
    have b (i) (hi : i≤n+1) : |f i| ≤ C := single_le_sum (fun i _ ↦ abs_nonneg (f i))
        (mem_range.mpr (by omega))
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun h ↦ by
      simpa only [Real.norm_eq_abs] using estimate h f C b)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one sp.le so).mul_const (C+C)

private def strike (k i : ℕ) : ℝ := (i-k : ℕ)

private def bend (f : ℕ → ℝ) (j : ℕ) := f (j+2)-2*f (j+1)+f j

private theorem increment (k i : ℕ) : strike k (i+1)-strike k i = if k ≤ i then 1 else 0 := by
  by_cases h : k ≤ i
  · have e : i+1-k=(i-k)+1 := by omega
    simp [strike,h,e]
  · simp [strike,h,show i+1-k=0 by omega,show i-k=0 by omega]

private theorem taylor (N : ℕ) (f : ℕ → ℝ) : ∀ j,j≤N+1 →
    f j=f 0+(j:ℝ)*(f 1-f 0)+∑ i∈range N,strike (i+1) j*bend f i := by
  intro j; induction j with
  | zero => intro _; simp [strike]
  | succ j ih =>
    intro le; have small : j≤N := by omega
    have change := sum_congr (s₁:=range N) rfl (fun i _ ↦ congrArg (fun x ↦ x*bend f i)
        (increment (i+1) j))
    simp only [sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul] at change
    have cut : ((range N).filter (fun i ↦ i+1 ≤ j))=range j := by ext i; simp; omega
    rw [←sum_filter,cut] at change
    have telesc := sum_range_sub (fun i ↦ f (i+1)-f i) j
    have aux (i) : bend f i=(f ((i+1)+1)-f (i+1))-(f (i+1)-f i) := by dsimp [bend]; ring
    simp_rw [←aux] at telesc; rw [telesc] at change
    push_cast; linarith only [change,ih (by omega)]

private theorem decomp (n : ℕ) (w f : ℕ → ℝ) :
    avg n w f=(∑ j∈range (n+2),w j)*f 0+avg n w Nat.cast*(f 1-f 0)+
      ∑ i∈range n,avg n w (strike (i+1))*bend f i := by
  unfold avg; rw [sum_mul,sum_mul]; simp_rw [sum_mul]; rw [sum_comm (s:=range n)]
  rw [←sum_add_distrib,←sum_add_distrib]; apply sum_congr rfl; intro j hj
  have h := taylor n f j (Nat.le_of_lt_succ (mem_range.mp hj))
  have e := congrArg (w j*·) h
  simpa only [mul_add,mul_sum,mul_assoc] using e

/-- **A fair walk with a separate holding probability at each interior site.**
For real numbers $r_i$ and a payoff $f$ on the sites $0,1,2,\dots$, the output at site $0$
and at every site from $n+1$ on is the payoff there; at site $i+1$, for $i < n$, it is
$r_i f(i)+(1-2r_i)f(i+1)+r_i f(i+2)$. When $0\le r_i\le 1/2$ for every $i<n$, this is the
expected payoff after one step of the walk on the sites $0$ through $n+1$, with absorbing
endpoints, that at site $i+1$ moves one place in each direction with probability $r_i$ and
otherwise stays.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan uses transition operators to describe
finite walks. This nearest-neighbor update with site-dependent holding is defined here. -/
def step (n : ℕ) (r f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | i+1 => if i < n then r i*f i+(1-2*r i)*f (i+1)+r i*f (i+2) else f (i+1)

private theorem transfer (n : ℕ) (r q f : ℕ → ℝ) : avg n q (step n r f)-avg n q f=
    ∑ i∈range n,q (i+1)*r i*bend f i := by
  simp only [avg,←sum_sub_distrib]
  rw [sum_range_succ,sum_range_succ' _ n]
  simp only [step,lt_irrefl,ite_false,sub_self,add_zero]
  apply sum_congr rfl; intro i hi; simp only [ite_eq_left (mem_range.mp hi),bend]; ring

private theorem curvature (i j : ℕ) : bend (strike (i+1)) j = if i=j then 1 else 0 := by
  have a := increment (i+1) j; have b := increment (i+1) (j+1)
  dsimp only [bend]; split_ifs at * <;> first | omega | linarith only [a,b]

/-- **One stopped marginal fixes the feasible clock means and every occupied-site move rate.**
Start a fair nearest-neighbor walk on an integer interval with absorbing endpoints, with a
specified law. Stop at an independent geometric time of positive mean $t$, counting zero
moves as possible.
Only the final marginal is supplied, not an endpoint table for each possible start.
Assume both supplied laws have equal means. At each interior strike compare their mean
positive excess above the strike, target minus initial. A fit exists exactly when each
gap is nonnegative and twice that gap is at most $t$ times the target mass at that site.
Move probabilities in $[0, 1/2]$ give a fit exactly when, at every interior site, the
product of the clock mean, the target site mass and the one-direction move probability
equals the gap there. Thus at an empty target site a fit needs zero gap, and leaves the
move probability there free in $[0, 1/2]$. Fit means convergence for every payoff as
the cap on the observation time grows, not merely a solution of formal balance equations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan discusses transition powers of finite
random walks. The one-marginal geometric-time embedding and local rate and clock constraints are
derived here. -/
theorem fit (n : ℕ) (p q : ℕ → ℝ) (pos : ∀ i ≤ n + 1, 0 ≤ p i ∧ 0 ≤ q i)
    (pm : (∑ i ∈ range (n + 2), p i) = 1) (qm : (∑ i ∈ range (n + 2), q i) = 1)
    (mean : (∑ i ∈ range (n + 2), p i * (i : ℝ)) = ∑ i ∈ range (n + 2), q i * (i : ℝ))
    (t : ℝ) (tp : 0 < t) :
    let gap := fun j ↦ ∑ i∈range (n+2),(q i-p i)*((i-(j+1):ℕ):ℝ)
    let legal := fun r : ℕ → ℝ ↦ ∀ i < n, 0≤r i ∧ 2*r i≤1
    let fits := fun r : ℕ → ℝ ↦ ∀ f : ℕ → ℝ, Tendsto
      (fun h ↦ capRun n p (t/(1+t)) (step n r) h f) atTop (𝓝 (∑ i∈range (n+2),q i*f i))
    (∀ r,legal r → (fits r ↔ ∀ i < n,t*q (i+1)*r i=gap i)) ∧
      ((∃ r,legal r ∧ fits r) ↔ ∀ i < n,0≤gap i ∧ 2*gap i≤t*q (i+1)) := by
  intro gap legal fits
  have g (j) : gap j=avg n q (strike (j+1))-avg n p (strike (j+1)) := by
    simp [gap,avg,strike,sub_mul,sum_sub_distrib]
  let s := t/(1+t); have op : 0<1+t := by linarith
  have sp : 0<s := div_pos tp op; have so : s<1 := (div_lt_one op).2 (by linarith)
  have identity (A B C : ℝ) : A=(1-s)*B+s*C ↔ A-B=t*(C-A) := by
    dsimp [s]; field_simp [op.ne']; constructor <;> intro h <;> linarith only [h]
  have fixed (r) (good : legal r) : fits r ↔ ∀ f,avg n q f-avg n p f=
      t*(∑ j∈range n,q (j+1)*r j*bend f j) := by
    have contract (f : ℕ → ℝ) (C) (bounded : ∀ i≤n+1,|f i|≤C) (i) (le : i≤n+1) : |step n r f
        i|≤C := by
      cases i with
      | zero => exact bounded 0 (by omega)
      | succ i =>
        by_cases h : i < n
        · obtain ⟨lo,hi⟩ := good i h
          calc
            _ ≤ |r i*f i|+|(1-2*r i)*f (i+1)|+|r i*f (i+2)| := by
              rw [step,ite_eq_left h]
              exact (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
            _ ≤ r i*C+(1-2*r i)*C+r i*C := by
              simp only [abs_mul,abs_of_nonneg lo,abs_of_nonneg (sub_nonneg.mpr hi)]
              gcongr <;> exact bounded _ (by omega)
            _ = _ := by ring
        · simpa only [step,ite_eq_right h] using bounded (i+1) le
    change (∀ f,Tendsto _ _ (𝓝 (avg n q f))) ↔ _
    rw [geom n s sp so p q pos pm qm _ contract]
    apply forall_congr'; intro f; rw [identity,transfer]
  have rate (r) (good : legal r) : fits r ↔ ∀ i < n,t*q (i+1)*r i=gap i := by
    rw [fixed r good]; constructor
    · intro eq i hi; have e := eq (strike (i+1)); rw [←g] at e
      simp only [curvature,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_range.mpr hi,ite_true] at e
      linarith only [e]
    · intro eq f
      rw [decomp n q f,decomp n p f,qm,pm]
      change avg n p Nat.cast=avg n q Nat.cast at mean
      rw [mean]
      simp only [add_sub_add_left_eq_sub,←sum_sub_distrib,mul_sum]
      apply sum_congr rfl
      intro j hj
      have h := eq j (mem_range.mp hj); rw [g] at h
      nlinarith only [congrArg (· * bend f j) h]
  refine ⟨rate,?_⟩; constructor
  · rintro ⟨r,good,fit⟩ i hi; rw [←(rate r good).1 fit i hi]; have pn := (pos (i+1) (by omega)).2
    refine ⟨mul_nonneg (mul_nonneg tp.le pn) (good i hi).1,?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left (good i hi).2 (mul_nonneg tp.le pn)]
  · intro ok; let r := fun i ↦ gap i/(t*q (i+1))
    have good (i) (hi : i < n) : 0≤r i ∧ 2*r i≤1 := by
      obtain ⟨gp,cap⟩ := ok i hi; have pn := (pos (i+1) (by omega)).2
      refine ⟨div_nonneg gp (mul_nonneg tp.le pn),?_⟩
      by_cases z : q (i+1)=0
      · simp [r,z]
      · have pz := mul_pos tp (lt_of_le_of_ne pn (Ne.symm z))
        dsimp [r]
        rw [mul_div_assoc',div_le_one pz]
        exact cap
    refine ⟨r,good,(rate r good).2 ?_⟩; intro i hi
    by_cases z : q (i+1)=0
    · have ⟨gp,cap⟩ := ok i hi; rw [z,mul_zero] at cap; rw [z,mul_zero,zero_mul]; linarith
    · exact mul_div_cancel₀ _ (mul_ne_zero tp.ne' z)

end MathlibExt.Probability.GeometricMartingaleDelay
