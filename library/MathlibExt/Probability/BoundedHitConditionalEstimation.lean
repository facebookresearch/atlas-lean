/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Exact finite-cap bias of conditional sampling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, independent repetition, pp. 19–23; §2.3.1, bounded oracle means, p. 24. Vadhan
repeats randomized decisions and averages bounded scores. The missing-mark experiment and minimax
bias for a conditional mean are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.BoundedHitConditionalEstimation

/-- **Finite expected transcript score.** Independent trials return a hit with
probability $p$. Given a hit the mark is one with probability $m$ and zero otherwise.
An arbitrary estimator may depend on the whole ordered transcript. Absence of any
observation is represented by a miss, distinct from an accepted zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, independent repetition, pp. 19–23; §2.3.1, bounded oracle means, p. 24. Vadhan uses
independent repetitions and estimates a bounded average. The hit-mark transcript model is
specified here. -/
noncomputable def expect (p m : ℝ) : (n : ℕ) → (List (Option Bool) → ℝ) → ℝ
  | 0,F => F []
  | n+1,F => (1-p)*expect p m n (fun s ↦ F (none::s))+
      p*((1-m)*expect p m n (fun s ↦ F (some false::s))+m*expect p m n (fun s ↦ F (some true::s)))

/-- **First observed mark with a neutral fallback.** Return the first accepted bit
as zero or one. With no accepted bit, use one half rather than assigning a default class.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, independent repetition, pp. 19–23; §2.3.1, bounded oracle means, p. 24. Vadhan
discusses amplification by repeated independent decisions. This readout estimates the mark law
given a hit. -/
noncomputable def first : List (Option Bool) → ℝ
  | [] => 1/2
  | none::s => first s
  | some false::_ => 0
  | some true::_ => 1

/-- **Sharp worst absolute bias at a fixed read cap.** Use $n$ independent trials as in
`expect` with common hit rate $p\in[d,1]$, $d>0$, and common conditional Bernoulli mean $m$; take
the first hit. This estimator, with a half fallback on an empty result, has expectation
$m+(1-p)^n(1/2-m)$.
No estimator returning values in the unit interval on every transcript can have smaller
worst absolute bias than $(1-d)^n/2$: one of the two deterministic mark laws at the
smallest hit rate realizes at least that much bias. A randomized bounded estimator is
covered by its expected payment at each transcript. The guarantee is on bias, not MSE.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, independent repetition, pp. 19–23; §2.3.1, bounded oracle means, p. 24. Vadhan
analyzes independent repetitions and bounded oracle averages. The finite cap minimax
conditional-mean bias is proved here. -/
theorem minimax (n : ℕ) (d : ℝ) (hd : 0 < d) (hu : d ≤ 1) :
    (∀ p m,expect p m n first=m+(1-p)^n*(1/2-m)) ∧
      (∀ p m : ℝ,d≤p → p≤1 → 0≤m → m≤1 → |expect p m n first-m|≤(1-d)^n/2) ∧
      ∀ F : List (Option Bool) → ℝ,(∀ s,F s ∈ Set.Icc (0:ℝ) 1) →
        ∃ m ∈ ({0,1} : Set ℝ), (1-d)^n/2≤|expect d m n F-m| := by
  have con p m k (c : ℝ) : expect p m k (fun _ ↦ c)=c := by induction k with
    | zero => rfl
    | succ k ih => simp only [expect,ih]; ring
  have bias p m k : expect p m k first=m+(1-p)^k*(1/2-m) := by
    induction k with
    | zero => simp [first,expect]
    | succ k ih => simp only [expect,first,con,ih,pow_succ]; ring
  refine ⟨fun p m ↦ bias p m n,?_,?_⟩
  · intro p m dp pu lo hi; rw [bias]; rw [show m+(1-p)^n*(1/2-m)-m=(1-p)^n*(1/2-m) by ring,abs_mul]
    have np : 0≤(1-p)^n := pow_nonneg (by linarith) _
    rw [abs_of_nonneg np]; have small : |1/2-m|≤(1/2:ℝ) := abs_le.mpr ⟨by linarith,by linarith⟩
    have powr := pow_le_pow_left₀ (by linarith : 0≤1-p) (by linarith : 1-p≤1-d) n
    nlinarith [mul_le_mul_of_nonneg_left small np]
  · intro F bounded
    have payment k (f : List (Option Bool) → ℝ) (b : ∀ s,f s ∈ Set.Icc (0:ℝ) 1) :
        (1-d)^k*f (List.replicate k none)≤expect d 0 k f ∧
        (1-d)^k*(1-f (List.replicate k none))≤1-expect d 1 k f := by
      induction k generalizing f with
      | zero => simp [expect]
      | succ k ih =>
        have missing := ih (fun s ↦ f (none::s)) (fun s ↦ b _)
        have no := ih (fun s ↦ f (some false::s)) (fun s ↦ b _)
        have yes := ih (fun s ↦ f (some true::s)) (fun s ↦ b _)
        have np := pow_nonneg (sub_nonneg.mpr hu) k
        have lo : 0≤expect d 0 k (fun s ↦ f (some false::s)) :=
          le_trans (mul_nonneg np (b _).1) no.1
        have hi : 0≤1-expect d 1 k (fun s ↦ f (some true::s)) :=
          le_trans (mul_nonneg np (sub_nonneg.mpr (b _).2)) yes.2
        simp only [List.replicate_succ,expect,pow_succ,sub_zero,one_mul,zero_mul,add_zero,
          sub_self,zero_add]
        constructor
        · nlinarith [mul_le_mul_of_nonneg_left missing.1 (sub_nonneg.mpr hu),mul_nonneg hd.le lo]
        · nlinarith [mul_le_mul_of_nonneg_left missing.2 (sub_nonneg.mpr hu),mul_nonneg hd.le hi]
    have h := payment n F bounded; by_cases b : 1/2≤F (List.replicate n none)
    · refine ⟨0,by simp,?_⟩; rw [sub_zero]
      nlinarith [le_abs_self (expect d 0 n F),
        mul_nonneg (pow_nonneg (sub_nonneg.mpr hu) n) (sub_nonneg.mpr b)]
    · refine ⟨1,by simp,?_⟩; have z : 0≤1/2-F (List.replicate n none) := by linarith
      nlinarith [neg_le_abs (expect d 1 n F-1),mul_nonneg (pow_nonneg (sub_nonneg.mpr hu) n) z]

end MathlibExt.Probability.BoundedHitConditionalEstimation
