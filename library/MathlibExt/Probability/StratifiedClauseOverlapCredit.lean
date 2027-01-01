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
# Stratified overlap credit for two clauses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, clause occurrence sampling, p. 30. Vadhan samples clause-assignment occurrences to
estimate a DNF count. Separate strata, fractional credit and the sharp joint allocation rule are
derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.StratifiedClauseOverlapCredit

/-- **Variance of a split-credit two-clause stratified count estimate.** Write
$a,b$ for the numbers of exclusive assignments of the respective clauses and $c$
for the shared count. In the first stratum give shared assignments credit $t$,
and in the second give them $1-t$; exclusive assignments receive full credit.
Multiply each sample mean by its clause size. Take $n,m>0$ independent uniform draws
with replacement from the respective nonempty clauses, independently across clauses
as well. The two Bernoulli variance contributions are as below.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, clause occurrence sampling, p. 30. Vadhan samples clause-assignment occurrences. The
separately sampled two-clause variance with fractional credit is defined here. -/
noncomputable def risk (a b c t : ℝ) (n m : ℕ) := c*(a*(1-t)^2/n+b*t^2/m)

/-- **The joint optimum puts all but one sample in the smaller exclusive stratum.**
Suppose the first clause has strictly more exclusive assignments than the second
and both exclusive counts and the shared count are positive. With $N\ge2$ samples
in total and at least one in each stratum, determine the unique joint optimizer
over all allocations and real overlap credits. A sum of two nonnegative excesses
separates misassigned overlap credit from an inefficient choice of sample counts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, clause occurrence sampling, p. 30. Vadhan describes sampling satisfying occurrences in
DNF counting. The coupled allocation and overlap-credit optimum for two separate strata is
derived here. -/
theorem optimum (a b c : ℝ) (N n m : ℕ) (counts : 0 < b ∧ b < a ∧ 0 < c)
    (budget : n + m = N) (nonempty : 0 < n ∧ 0 < m) (t : ℝ) :
    let D := a*m+b*n; let H := a*((N:ℝ)-1)+b
    let target := a*m/D; let best := c*a*b/H
    risk a b c t n m-best=c*D/(n*m)*(t-target)^2+
      c*a*b*(a-b)*((n:ℝ)-1)/(D*H) ∧ best≤risk a b c t n m ∧
      (risk a b c t n m=best ↔ n=1 ∧ m=N-1 ∧ t=a*((N:ℝ)-1)/H) := by
  intro D H target best; obtain ⟨pb,ba,pc⟩ := counts; obtain ⟨pn,pm⟩ := nonempty
  have pa := pb.trans ba; have n0 : (0:ℝ)<n := by exact_mod_cast pn
  have m0 : (0:ℝ)<m := by exact_mod_cast pm
  have total : (n:ℝ)+m=N := by exact_mod_cast budget
  have n1 : (1:ℝ)≤n := by exact_mod_cast pn
  have pd : 0<D := by dsimp [D]; positivity
  have ph : 0<H := by dsimp [H]; exact add_pos (mul_pos pa (by linarith)) pb
  have gap : H-D=(a-b)*((n:ℝ)-1) := by dsimp [H,D]; linear_combination -a*total
  have first : risk a b c t n m-c*a*b/D=c*D/(n*m)*(t-target)^2 := by
    dsimp only [target,risk]; field_simp; dsimp [D]; ring
  have coeff : 0<c*D/(n*m) := by positivity
  have coef2 : 0<c*a*b*(a-b)/(D*H) := by positivity
  have second : c*a*b/D-best=c*a*b*(a-b)/(D*H)*((n:ℝ)-1) := by
    dsimp only [best]; field_simp; linear_combination gap
  have nn1 := mul_nonneg coeff.le (sq_nonneg (t-target))
  have nn2 := mul_nonneg coef2.le (sub_nonneg.mpr n1)
  constructor
  · linear_combination first+second
  refine ⟨by linarith only [first,second,nn1,nn2],?_⟩
  constructor
  · intro eq; have z : c*D/(n*m)*(t-target)^2=0 ∧ c*a*b*(a-b)/(D*H)*((n:ℝ)-1)=0 := by
      constructor <;> linarith only [eq,first,second,nn1,nn2]
    have nreal := sub_eq_zero.mp ((mul_eq_zero.mp z.2).resolve_left coef2.ne')
    have one : n=1 := by exact_mod_cast nreal
    have credit := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z.1).resolve_left coeff.ne'))
    have me : (m:ℝ)=(N:ℝ)-1 := by linarith only [total,nreal]
    have dh : D=H := by rw [nreal,sub_self,mul_zero] at gap; linarith only [gap]
    refine ⟨one,by omega,?_⟩; rw [credit]; change a*m/D=_; rw [me,dh]
  · rintro ⟨rfl,_,credit⟩; have me : (m:ℝ)=(N:ℝ)-1 := by push_cast at total; linarith
    have dh : D=H := by dsimp [D,H]; rw [me]; norm_num
    have z : t=target := by dsimp only [target]; rw [me,dh]; exact credit
    rw [z,sub_self,zero_pow (by decide : 2≠0),mul_zero] at first; rw [dh] at first
    dsimp only [best]; rw [z]; exact sub_eq_zero.mp first

end MathlibExt.Probability.StratifiedClauseOverlapCredit
