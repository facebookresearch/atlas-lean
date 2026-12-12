/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Latent miss moments with intermittent seed refresh

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, repeated tests and sampling, pp. 68–71. Vadhan compares independent and
limited-independence repetition. The retain-or-refresh model and its gap-assisted moment inverse
are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.SkippedTrialPersistenceInverse
open Finset

/-- **Consecutive-miss readings for a persistent seed.** Retention decisions are independent
with fixed probability $r$, and fresh latent miss rates are i.i.d. and independent of those
decisions. Conditional on the rate sequence, the Bernoulli trials are independent. At
index $n$ the reading covers $n+1$ trials. The latent moments are indexed from the first
moment ($m_0$) onward. Either the first seed persists to the end, or the first refresh
splits the run into a single-seed prefix and an independent shorter experiment.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, repeated tests and sampling, pp. 68–71. Vadhan studies repetition with reused randomness.
The independent refresh model and its first-refresh recursion are defined here. -/
noncomputable def streak (r : ℝ) (m : ℕ → ℝ) (n : ℕ) : ℝ :=
  r^n*m n+∑ j : Fin n,(1-r)*r^(n-1-j.val)*m (n-1-j.val)*streak r m j.val
termination_by n

/-- **The first two consecutive readings separate the single-seed and refresh cases.**
The one-trial reading is the first latent moment. By conditional independence, two trials
with no refresh contribute the second moment, while an independent refresh gives the square
of the first moment.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, repeated tests and sampling, pp. 68–71. The first-refresh calculation is proved here. -/
theorem initial (r : ℝ) (m : ℕ → ℝ) : streak r m 0=m 0 ∧
    streak r m 1=r*m 1+(1-r)*(m 0)^2 := by
  have zero : streak r m 0=m 0 := by rw [streak]; simp
  refine ⟨zero,?_⟩; rw [streak]; simp [zero]; ring

/-- **A skipped trial separates a persistent seed from its latent miss dispersion.**
Compare finite-horizon consecutive-miss readings and the probability of misses at the two
ends of three trials, without observing the middle one. The reference persistence is
positive, the latent miss-rate variance is positive and there are at least two consecutive
readings. Agreement up to any such horizon is equivalent to agreement of the persistence
and all latent moments used up to that horizon. No higher moments enter the inverse.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, repeated tests and sampling, pp. 68–71. Vadhan compares sources of randomness for
repeated tests. The skipped-trial contrast and triangular moment recovery are derived here. -/
theorem recover (r s : ℝ) (m v : ℕ → ℝ) (hr : 0 < r) (disp : (m 0) ^ 2 < m 1)
    (n : ℕ) (hn : 1 ≤ n) :
    let gap := fun (u : ℝ) (a : ℕ → ℝ) ↦ (a 0)^2+u^2*(a 1-(a 0)^2)
    ((∀ j ≤ n,streak r m j=streak s v j) ∧ gap r m=gap s v) ↔
      r=s ∧ ∀ j ≤ n,m j=v j := by
  intro gap
  have zero u a : streak u a 0=a 0 := by rw [streak]; simp
  have one u a : streak u a 1=(a 0)^2+u*(a 1-(a 0)^2) := by
    rw [streak]; simp [zero]; ring
  constructor
  · rintro ⟨reads,skip⟩; have z := reads 0 (by omega); rw [zero,zero] at z
    have o := reads 1 hn; rw [one,one,← z] at o; dsimp only [gap] at skip; rw [← z] at skip
    have nz : r*(m 1-(m 0)^2)≠0 := mul_ne_zero hr.ne' (sub_pos.mpr disp).ne'
    have rs : r=s := by apply mul_right_cancel₀ nz; linear_combination skip-s*o
    subst s; refine ⟨rfl,?_⟩; intro j; induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro le; have eq := reads j le; rw [streak,streak] at eq
      have terms (i : Fin j) : m (j-1-i.val)=v (j-1-i.val) :=
        ih _ (by have := i.isLt; omega) (by omega)
      have sub (i : Fin j) : streak r m i.val=streak r v i.val := reads _ (i.isLt.le.trans le)
      simp only [terms,sub] at eq
      apply mul_left_cancel₀ (pow_ne_zero j hr.ne'); linarith only [eq]
  · rintro ⟨rfl,mom⟩; constructor
    · intro j; induction j using Nat.strong_induction_on with
      | ind j ih =>
        intro le; rw [streak,streak,mom j le]; congr 1; apply sum_congr rfl; intro i _
        rw [mom _ (by omega : j-1-i.val ≤ n),ih _ i.isLt (i.isLt.le.trans le)]
    · dsimp only [gap]; rw [mom 0 (by omega),mom 1 hn]

end MathlibExt.Probability.SkippedTrialPersistenceInverse
