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
# Incompatible panels for consecutive discordance deadlines

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan repeats independent decisions. Our success
condition is the detection of disagreement by the deadline.
-/

@[expose] public section
namespace MathlibExt.Probability.DiscordanceDeadlinePanelReversal

/-- **Probability of seeing no disagreement in a panel, in sentinel failure units.**
A sentinel with positive odds $s$ is followed by $i+j$ trials. The sentinel and
all $i+j$ trials are mutually independent, with respective odds $s$, $A$
($i$ trials) and $B$ ($j$ trials), all positive. Missing any disagreement means all answers
are positive or all negative. The expression omits the common factor $1/(1+s)$,
which does not depend on panel composition. No ordering of the trials matters.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan repeats independent decisions. For this
deadline experiment the objective is observing at least one answer of each sign, not a majority
vote. -/
noncomputable def miss (s A B : ℝ) (i j : ℕ) :=
  (1+s*A^i*B^j)/((1+A)^i*(1+B)^j)

private theorem swap (s A B : ℝ) (pa : 0 < A) (pb : 0 < B) (i j : ℕ) :
    (miss s A B (i+1) j - miss s A B i (j+1))*
      ((1+A)^(i+1)*(1+B)^(j+1))=(A-B)*(s*A^i*B^j-1) := by
  have a : 0<1+A := by linarith
  have b : 0<1+B := by linarith
  dsimp [miss]; rw [pow_succ,pow_succ]; field_simp [a.ne',b.ne']; ring

/-- **At any two adjacent deadlines the best panel can replace every optional trial.**
The sentinel and all optional trials are mutually independent, as in `miss`.
Fix a positive integer $m$. There are strictly positive odds $s<1<B<A$ such
that any inventory with enough trials of each high type has incompatible best
panels. With a fixed sentinel and $m$ optional trials, only the all-strong
choice minimizes the probability of no disagreement. With one additional
optional trial, only the all-weaker choice does. Both comparisons are strict
against every other composition. All success chances are strictly interior.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan studies reductions in error through
independent repetitions. The sentinel and the switch in the best panel for disagreement detection
are derived here. -/
theorem incompatible (m : ℕ) (pm : 0 < m) :
    ∃ s A B : ℝ,s∈Set.Ioo (0:ℝ) 1 ∧ 1<B ∧ B<A ∧
      (∀ i j : ℕ,i+j=m → 0 < j → miss s A B m 0 < miss s A B i j) ∧
      ∀ i j : ℕ,i+j=m+1 → 0 < i → miss s A B 0 (m+1) < miss s A B i j := by
  cases m with
  | zero => omega
  | succ n =>
    let B := (2:ℝ)^(n+1); let A := (2:ℝ)^(n+2); let s := (3/4:ℝ)/A^n
    have pb : 1<B := one_lt_pow₀ (by norm_num) (by omega)
    have ab : B<A := pow_lt_pow_right₀ (by norm_num) (by omega)
    have pa := pb.trans ab; have pB := zero_lt_one.trans pb; have pA := zero_lt_one.trans pa
    have ps : 0<s := div_pos (by norm_num) (pow_pos pA _)
    have sa : s*A^n=3/4 := div_mul_cancel₀ _ (pow_pos pA _).ne'
    have ratio : B^(n+1)=2*A^n := by
      dsimp only [A,B]; rw [←pow_mul,←pow_mul,show (n+1)*(n+1)=(n+2)*n+1 by ring,pow_succ,mul_comm]
    have sb : s*B^(n+1)=3/2 := by rw [ratio]; linear_combination 2*sa
    have sm : s<1 := by
      have h := one_le_pow₀ pa.le (n:=n)
      nlinarith only [sa,mul_nonneg ps.le (sub_nonneg.mpr h)]
    have dec i j (h : i+j=n) : miss s A B (i+1) j<miss s A B i (j+1) := by
      have bound : A^i*B^j≤A^n := by
        rw [←h,pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pB.le ab.le _) (pow_pos pA _).le
      have neg : s*A^i*B^j<1 := by nlinarith only [sa,mul_nonneg ps.le (sub_nonneg.mpr bound)]
      have e := swap s A B pA pB i j; apply sub_neg.mp
      apply neg_of_mul_neg_left (e ▸ mul_neg_of_pos_of_neg (sub_pos.mpr ab) (sub_neg.mpr neg))
          (by positivity)
    have inc i j (h : i+j=n+1) : miss s A B i (j+1)<miss s A B (i+1) j := by
      have bound : B^(n+1)≤A^i*B^j := by
        rw [←h,pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pB.le ab.le _) (pow_pos pB _).le
      have pos : 1<s*A^i*B^j := by nlinarith only [sb,mul_nonneg ps.le (sub_nonneg.mpr bound)]
      have e := swap s A B pA pB i j; apply sub_pos.mp
      apply pos_of_mul_pos_left (e ▸ mul_pos (sub_pos.mpr ab) (sub_pos.mpr pos)) (by positivity)
    refine ⟨s,A,B,⟨ps,sm⟩,pb,ab,?_,?_⟩
    · intro i j h pj; induction j generalizing i with
      | zero => omega
      | succ j ih =>
        have step := dec i j (by omega); by_cases z : j=0
        · subst j; simpa [show i=n by omega] using step
        · exact (ih (i+1) (by omega) (by omega)).trans step
    · intro i j h pi; induction i generalizing j with
      | zero => omega
      | succ i ih =>
        have step := inc i j (by omega); by_cases z : i=0
        · subst i; simpa [show j=n+1 by omega] using step
        · exact (ih (j+1) (by omega) (by omega)).trans step

end MathlibExt.Probability.DiscordanceDeadlinePanelReversal
