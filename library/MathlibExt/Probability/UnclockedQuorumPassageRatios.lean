/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Unknown quorum and trial origin from first-passage increments

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repeated majority decisions, pp. 22–23. Vadhan reduces decision error by repeated votes.
The unclocked observation of first quorum passage and the geometric obstruction are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.UnclockedQuorumPassageRatios

/-- **Meter increment at the first attainment of a success quorum.** Ballots are iid Bernoulli
trials with failure probability $q$, and the quorum is $k+1$ successes. The $j$th reading is gain
$g$ times the unconditional probability that success $k+1$ first occurs at trial $k+1+m+j$: that
ballot succeeds and the preceding $k+m+j$ ballots contain exactly $k$ successes. The unknown $m$
is an index offset, not a conditioning event. A common additive floor disappears on differencing
successive cumulative readings; $g$ is their multiplicative gain.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repeated majority decisions, pp. 22–23. Vadhan uses repeated votes to reduce decision
error. The unclocked first-passage register is defined here. -/
def arrival (k m : ℕ) (q g : ℝ) (j : ℕ) :=
  g*((k+m+j).choose k:ℝ)*(1-q)^(k+1)*q^(m+j)

private theorem next (k m j : ℕ) (q g : ℝ) :
    arrival k m q g (j+1)*((m:ℝ)+j+1)=arrival k m q g j*(q*((k:ℝ)+m+j+1)) := by
  have h := Nat.choose_mul_succ_eq (k+m+j) k
  rw [show k+m+j+1-k=m+j+1 by omega] at h
  have hh := congrArg (fun n : ℕ ↦ (n:ℝ)) h; push_cast at hh
  dsimp only [arrival]; rw [show k+m+(j+1)=k+m+j+1 by omega,show m+(j+1)=m+j+1 by omega,pow_succ]
  linear_combination -g*(1-q)^(k+1)*q^(m+j)*q*hh

private theorem pos (k m j : ℕ) (q g : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hg : 0 < g) :
    0<arrival k m q g j := by
  have h : 0<(k+m+j).choose k := Nat.choose_pos (by omega)
  have l := sub_pos.mpr hq.2; have r := hq.1; dsimp only [arrival]; positivity

/-- **Four passage increments recover both the missing clock and a nontrivial quorum.**
The reference quorum is at least two, failure probabilities are interior and gains
positive. Four consecutive recorded arrival masses with no absolute time label
fix the index offset, quorum, failure probability and gain. In contrast,
for first-success passage an arbitrary starting shift can be hidden at every
subsequent trial by increasing the gain, even at a known fair failure probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repeated majority decisions, pp. 22–23. Vadhan reduces voting error with a fixed number
of repetitions. This inverse fits the quorum and clock origin rather than assuming either to be
known. -/
theorem identify (k m K M : ℕ) (q g Q G : ℝ) (nontrivial : 0 < k)
    (prob : q ∈ Set.Ioo (0 : ℝ) 1 ∧ Q ∈ Set.Ioo (0 : ℝ) 1) (gain : 0 < g ∧ 0 < G) :
    ((∀ j<4,arrival k m q g j=arrival K M Q G j) ↔ k=K ∧ m=M ∧ q=Q ∧ g=G) ∧
      ∀ a j : ℕ,arrival 0 a (1/2) (2^a) j=arrival 0 0 (1/2) 1 j := by
  constructor
  · constructor
    · intro obs
      have e (j : ℕ) (hj : j < 3) :
          q*((k:ℝ)+m+j+1)*((M:ℝ)+j+1)=Q*((K:ℝ)+M+j+1)*((m:ℝ)+j+1) := by
        have l := next k m j q g; have h := next K M j Q G
        rw [←obs _ (by omega),←obs _ (by omega)] at h
        apply mul_left_cancel₀ (pos k m j q g prob.1 gain.1).ne'
        linear_combination ((m:ℝ)+j+1)*h-((M:ℝ)+j+1)*l
      have a := e 0 (by decide); have b := e 1 (by decide); have c := e 2 (by decide)
      norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at a b c
      have probEq : q=Q := by linear_combination (c-2*b+a)/2
      subst Q
      have order : (k:ℝ)=K := by
        apply mul_left_cancel₀ prob.1.1.ne'
        linear_combination b-a
      obtain rfl : k=K := by exact_mod_cast order
      have start : (m:ℝ)=M := by
        apply mul_left_cancel₀ (mul_ne_zero prob.1.1.ne'
          (by exact_mod_cast nontrivial.ne' : (k:ℝ)≠0))
        linear_combination -a
      obtain rfl : m=M := by exact_mod_cast start
      have g0 := obs 0 (by decide); have w := (pos k m 0 q 1 prob.1 (by norm_num)).ne'
      refine ⟨rfl,rfl,rfl,?_⟩
      apply mul_right_cancel₀ w; dsimp only [arrival] at *; linear_combination g0
    · rintro ⟨rfl,rfl,rfl,rfl⟩ _ _; rfl
  · intro a j; simp only [arrival,Nat.choose_zero_right,Nat.cast_one,mul_one,Nat.zero_add,pow_add]
    have eq : (2:ℝ)^a*(1/2)^a=1 := by rw [←mul_pow]; norm_num
    linear_combination ((1/2:ℝ)^j/2)*eq

end MathlibExt.Probability.UnclockedQuorumPassageRatios
