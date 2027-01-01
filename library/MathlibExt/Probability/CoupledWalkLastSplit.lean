/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Last-split accounting for coupled walks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition probabilities, pp. 35–36. Vadhan evolves finite walk laws by their
transition matrices. This coupled experiment allows equal walkers to split again after meeting; it
is not an absorbing coupling.
-/

@[expose] public section
namespace MathlibExt.Probability.CoupledWalkLastSplit
open Finset
variable {I : Type*} [Fintype I]

/-- **Mass surviving consecutive steps inside a marked set.** One step moves a real profile
`u` forward by the table `P` (the row vector-matrix product `Matrix.vecMul u (Matrix.of P)`,
whose value at `j` is the sum over `i` of `u i * P i j`) and then discards a transition
if its destination leaves the set; iterate for the given number of steps on an initially
supported profile. In the application the marked set is disagreement, so this counts only
trajectories that have not met again since their most recent split.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition probabilities, pp. 35–36. The source studies walk hitting. Killing at
agreement here distinguishes the current disagreement excursion from all earlier ones. -/
noncomputable def survive (P : I → I → ℝ) (S : Finset I) [DecidableEq I] : ℕ → (I → ℝ) → I → ℝ
  | 0,u => u
  | n+1,u => fun j ↦ if j ∈ S then Matrix.vecMul (survive P S n u) (Matrix.of P) j else 0

/-- **Resolve terminal disagreement by the last entrance.** Let real weights $u_n$ on a finite
set evolve by an arbitrary real table $P$, $u_{n+1} = u_n P$, and fix an arbitrary marked set
$S$. Let $\mathrm{off}_n$ be $u_n$ restricted to $S$, and let the entrance $\mathrm{enter}_t$
put, at each $j \in S$, the weight sent to $j$ in one step from states outside $S$. Then for
every $n$, $\mathrm{off}_n$ is the surviving mass of $\mathrm{off}_0$ after $n$ steps plus, for
each $t < n$, the surviving mass of $\mathrm{enter}_t$ after $n-(t+1)$ steps. Let $D_n$ be the
sum of the time-$n$ weights on $S$. If $q \ge 0$, one surviving step from $\mathrm{off}_n$ has
total weight at most $q D_n$ for every $n$, and every entrance has total weight at most $e$,
then $D_n \le q^n D_0 + e\sum_{t=0}^{n-1} q^t$ for every $n$ (the sum is empty at $n = 0$).
In the coupled-walk reading the weights are probability laws of a pair of walkers, the rows of
$P$ are stochastic, and $S$ is the set of unequal pairs, so walkers may split again after
meeting.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition probabilities, pp. 35–36. Vadhan evolves a finite walk on a graph. The
killed excursions, reinjection term and repeated-split bound here are derived for a supplied
joint walk. -/
theorem resolve [DecidableEq I] (P : I → I → ℝ) (S : Finset I) (u : ℕ → I → ℝ)
    (evolve : ∀ n j, u (n + 1) j = Matrix.vecMul (u n) (Matrix.of P) j) :
    let off := fun n j ↦ if j ∈ S then u n j else 0
    let enter := fun n j ↦ if j ∈ S then ∑ i ∈ univ \ S,u n i*P i j else 0
    let mass := fun f : I → ℝ ↦ ∑ i,f i
    (∀ n j, off n j=survive P S n (off 0) j+
      ∑ t ∈ range n,survive P S (n-(t+1)) (enter t) j) ∧
      (∀ q e : ℝ,0 ≤ q → (∀ n,mass (survive P S 1 (off n)) ≤ q*mass (off n)) →
        (∀ n,mass (enter n) ≤ e) → ∀ n,mass (off n) ≤ q^n*mass (off 0)+e*∑ t ∈ range n,q^t) := by
  classical
  intro off enter mass
  have one n j : off (n+1) j=survive P S 1 (off n) j+enter n j := by
    by_cases h : j ∈ S
    · simp only [off,enter,survive,h,ite_true,evolve,Matrix.vecMul,dotProduct,Matrix.of_apply]
      simp_rw [ite_mul,zero_mul,sum_ite_mem]
      rw [univ_inter,add_comm,sum_sdiff (subset_univ S)]
    · simp [off,enter,survive,h]
  constructor
  · intro n; induction n with
    | zero => simp [survive]
    | succ n ih =>
      intro j; rw [one,sum_range_succ]; simp only [Nat.sub_self,survive]
      have step t (ht : t ∈ range n) : n+1-(t+1)=(n-(t+1))+1 := by have := mem_range.mp ht; omega
      rw [sum_congr rfl fun t ht ↦ congrArg (fun k ↦ survive P S k (enter t) j) (step t ht)]
      by_cases h : j ∈ S
      · simp only [h,ite_true,survive,Matrix.vecMul,dotProduct,Matrix.of_apply]
        simp_rw [ih,add_mul,sum_mul,sum_add_distrib]
        rw [sum_comm (s := (univ : Finset I)) (t := range n)]; ring
      · simp [h,survive]
  · intro q e hq stay fresh n; induction n with
    | zero => simp
    | succ n ih =>
      have update : mass (off (n+1))=mass (survive P S 1 (off n))+mass (enter n) := by
        dsimp [mass]; simp_rw [one,sum_add_distrib]
      have geom : q*(∑ t ∈ range n,q^t)+1=∑ t ∈ range (n+1),q^t := by
        rw [sum_range_succ',pow_zero,mul_sum]; congr 1; apply sum_congr rfl; intro t _; ring
      rw [update]; apply (add_le_add (stay n) (fresh n)).trans
      apply (add_le_add (mul_le_mul_of_nonneg_left ih hq) (le_refl e)).trans_eq
      rw [← geom,pow_succ]; ring

end MathlibExt.Probability.CoupledWalkLastSplit
