/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Correlated machine recommendations and load variance -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MachineVarianceObedience

open Finset

/-- **Gain from ignoring a machine recommendation.** There are $n>0$ unit jobs on two
machines. Given left load $x$, a uniformly designated job has probability $x/n$ of being
on the left. Its cost there is $x$; moving alone would cost $n-x+1$. The joint gain (old
cost minus new cost, multiplied by the recommendation probability) is computed below.
It represents an individual job's test if job labels are assigned uniformly at those loads.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.14, p. 169, charges jobs the machine
load; Remark 7.2.4, p. 143, uses weighted deviations. This gain is defined here. -/
def gain (n x : ℝ) := x / n * (x - (n - x + 1))

/-- **Obedience is exactly a load variance bound.** For $n>0$ jobs, take a probability distribution
$w$ on finitely many scenarios; scenario $i$ has mass $w_i$ and integer load $x_i$ between zero and
$n$. Toss a fair coin to decide which machine gets $x_i$ rather than $n-x_i$, then assign job labels
uniformly at these loads. The gain from switching conditional on either recommendation is
$(E[(2x_i-n)^2]-n)/n$. Thus obedience for both machines is equivalent to the variance of a machine
load about $n/2$ being at most $n/4$. At an obedient law the expected sum of squared machine loads
is at most $(n^2+n)/2$. This is not a makespan bound and does not require jobs to act independently.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.14, p. 169, asks about independent
play on identical machines. The symmetric correlated recommendation test is proved here. -/
theorem variance {I : Type*} [Fintype I] (w : I → ℝ) (x : I → ℕ) (n : ℕ) (pos : 0 < n)
    (mass : (∑ i, w i) = 1) (cap : ∀ i, x i ≤ n) : let N := (n : ℝ); let X := fun i => (x i : ℝ)
    let E := fun f : I → ℝ => ∑ i, w i * f i
    let L := E (fun i => (gain N (X i) + gain N ((n - x i : ℕ) : ℝ)) / 2)
    let R := E (fun i => (gain N ((n - x i : ℕ) : ℝ) + gain N (X i)) / 2)
    let V := E (fun i => (X i - N / 2) ^ 2); let Q := E (fun i => (X i) ^ 2 + (N - X i) ^ 2)
    (E (fun i => (X i / N + (N - X i) / N) / 2) = 1 / 2) ∧ R=L ∧ L=(4 * V - N) / (2 * N) ∧
      ((L ≤ 0 ∧ R ≤ 0) ↔ V ≤ N / 4) ∧ ((L ≤ 0 ∧ R ≤ 0) ↔ Q ≤ (N ^ 2 + N) / 2) := by
  intro N X E L R V Q; have np : 0 < N := by dsimp [N]; exact_mod_cast pos
  have linear (f : I → ℝ) (s t : ℝ) : E (fun i => s * f i + t)=s * E f + t := by
    dsimp [E]
    simp_rw [mul_add, mul_left_comm (w _) s, sum_add_distrib,← mul_sum,← sum_mul, mass, one_mul]
  have same : R=L := by dsimp [R, L]; simp_rw [add_comm (gain N (((n - x _) : ℕ) : ℝ))]
  have prob (i) : (X i / N + (N - X i) / N) / 2=(1 : ℝ) / 2 := by field_simp; ring
  have item (i) : (gain N (X i) + gain N ((n - x i : ℕ) : ℝ)) / 2 =
      (2 / N) * (X i - N / 2) ^ 2 + (-1 / 2) := by
    rw [Nat.cast_sub (cap i)]; change (gain N (X i) + gain N (N - X i)) / 2 = _
    dsimp [gain]; field_simp; ring
  have form : L=(4 * V - N) / (2 * N) := by
    dsimp only [L]; simp_rw [item]; rw [linear]; dsimp [V]; field_simp; ring
  have cost (i) : (X i) ^ 2 + (N - X i) ^ 2 = 2 * (X i - N / 2) ^ 2 + N ^ 2 / 2 := by ring
  have q : Q=2 * V + N ^ 2 / 2 := by dsimp only [Q]; simp_rw [cost]; exact linear ..
  have iff : (L ≤ 0 ∧ R ≤ 0) ↔ V ≤ N / 4 := by
    rw [same, and_self, form, div_le_iff₀ (by positivity)]; constructor <;> intro h <;> linarith
  refine ⟨?_, same, form, iff, ?_⟩
  · simp_rw [prob]; dsimp [E]; rw [← sum_mul, mass, one_mul]
  · rw [iff, q]; constructor <;> intro h <;> linarith

/-- **A sharp correlated recommendation for every even population.** With $n=2k>0$, put
probability $1/n$ on all jobs sharing one uniformly chosen machine. Otherwise put exactly
$k$ jobs on each, assigning job labels uniformly. The sole switch gain is zero and the
expected sum of squared loads is $(n^2+n)/2$. Thus the variance and cost bounds can be
attained by a law using at most two unordered load patterns.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.14, p. 169, uses unit jobs choosing
identical machines. The balanced-or-concentrated construction is proved here. -/
theorem sharp_even (k : ℕ) (pos : 0 < k) : let N := (2 : ℝ) * k; let p := 1 / N
    p ∈ Set.Icc (0 : ℝ) 1 ∧ p * ((gain N N + gain N 0) / 2) + (1 - p) * gain N k=0 ∧
      p * N ^ 2 + (1 - p) * (2 * (k : ℝ) ^ 2)=(N ^ 2 + N) / 2 := by
  intro N p; have one : (1 : ℝ) ≤ k := by exact_mod_cast pos
  have np : 0 < N := by dsimp [N]; positivity
  refine ⟨⟨by positivity [p], (div_le_one np).2 (by dsimp [N]; linarith)⟩, ?_, ?_⟩ <;>
    dsimp [p, N, gain] <;> field_simp <;> ring

end MathlibExt.GameTheory.MachineVarianceObedience
