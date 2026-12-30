/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.DeterministicFiniteHorizon
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Probability.LearningTheory.Rademacher
import Mathlib.Algebra.BigOperators.Field

/-!
# Combining pieces of several runs that pass through the same checkpoints

Several runs of a task with deterministic moves are stored. When all runs pass through the same
checkpoints, one can imitate the best stored run, or build a new plan from the best available piece
on each segment between two checkpoints. How much is the second way worth?

**Setting.** $m \ge 1$ runs pass through the same checkpoints $c_0, \dots, c_K$, $K \ge 0$, and are
in the same complete state at each of them; run $i$ earns the real return $r(i, j)$ on the segment
$j$ from $c_j$ to $c_{j+1}$. Moves are deterministic: every stored segment can be replayed from its
starting checkpoint, however this checkpoint was reached, with its recorded return and its ending
checkpoint, and the returns of the segments add. So every choice of a run $i_j$ for each segment is
a feasible combined plan, with the return $\sum_j r(i_j, j)$. The best combined plan earns
$B = \sum_j \max_i r(i, j)$, the best stored run $L = \max_i \sum_j r(i, j)$.

* `planReturn`, `runReturn`: the return of a combined plan and of a stored run.
* `stitchedValue`, `bestRun`, `meanRun`: $B$, $L$ and the mean $\frac1m \sum_i \sum_j r(i, j)$
  of the stored runs.
* `spread`: the spread $\max_i r(i, j) - \min_i r(i, j)$ of a segment.
* `stitchProblem`: the deterministic decision process with the checkpoints as states, the runs as
  actions and the costs $-r(i, j)$.
* `cyclicTable`: the table $r(i, j) = 1$ when $j \equiv i \pmod m$ and $0$ otherwise, for
  $K = qm$.
* `coinTable`, `coinMean`: returns given by coins, and the mean over all $2^{mK}$ tables of coins.
* `stitchedValue_spec`: for deterministic moves and runs that all pass through the same
  checkpoints, $B$ is the largest return of a combined plan, the mean of the stored runs is at most
  $L$ and $L \le B$; $B = L$ exactly when one run is best on every segment, and always when
  $K \le 1$.
* `backwardValue_stitchProblem`: the backward-induction value of the decision process at the start
  is $-B$.
* `stitching_gain_le`: $B - L \le (1 - 1/m) \sum_j (\max_i r(i, j) - \min_i r(i, j))$.
* `cyclicTable_gain`: for the table with $r(i, j) = 1$ when $j \equiv i \pmod m$ and $K = qm$,
  $B = qm$, $L = q$, and the bound on $B - L$ is attained.
* `coinMean_stitchedValue_bestRun`: with returns given by independent fair coins equal to $1$ or
  $0$, $B$ has mean $K (1 - 2^{-m})$ and $L$ has mean at most $K/2 + \sqrt{K \log m / 2}$.

**Reading.** For deterministic moves, $m \ge 1$ runs that all pass through the same checkpoints and
segments that can be replayed, a combined plan can earn $B = \sum_j \max_i r(i, j)$, the best
available piece on each segment, while imitation of the best stored run earns
$L = \max_i \sum_j r(i, j)$. There are $m^K$ labelled sequences of segment choices, against $m$
stored runs; different choices need not give different paths or different returns (not formalized).
The gain $B - L$ is at most $1 - 1/m$ times the total spread of the segments; when $K = qm$, the
table in which run $i$ wins exactly the segments $j \equiv i \pmod m$ attains this bound, with
$B = K$ and $L = q = K/m$. With fair coins and $K \ge 1$, the best combined plan has mean
$1 - 2^{-m}$ per segment, while the mean per segment of the best stored run is at least $1/2$, the
mean of every stored run, and at most $1/2 + \sqrt{\log m / (2K)}$, a bound and not its value; for
$m = 8$ and $K = 100$ these are $\approx 0.996$ and at most $\approx 0.602$ (decimals not
formalized). So in this example, for a fixed number $m$ of runs, the mean per segment of the best
stored run tends to $1/2$ as $K$ grows, while that of the best combined plan remains $1 - 2^{-m}$
(not formalized). The coins give the table once; its entries are then fixed returns that can be
replayed, not fresh coin flips when a plan is carried out. The value of the checkpoints, as computed
by backward induction in the decision process with the checkpoints as states and the runs as
actions, uses the best available piece on each segment. The gain needs places where the runs meet:
for $K \le 1$, with no checkpoint between start and end, $B = L$.

Not claimed: whether the segments of a given task can be replayed; random moves, where a good return
may be luck; checkpoints that only look the same; how to find the plan from data with errors; the
comparison of means for segment returns with other laws than fair coins.

## References

* P. Massart, *About the constants in Talagrand's concentration inequalities for empirical
  processes*, Annals of Probability 28 (2000), 863–884, Lemma 2.2 (not read; unverified).
* P. Massart, *Some applications of concentration inequalities to statistics*, Ann. Fac. Sci.
  Toulouse Math. 9, 2000, Lemma 5.2 (not read; unverified).
* Shalev-Shwartz and Ben-David, *Understanding Machine Learning*, Lemma 26.8 (not read; unverified).
* D. P. Bertsekas, *A Course in Reinforcement Learning*, 2nd ed., Section 1.3.1, the DP algorithm
  (1.15) (not read; unverified).
* S. Ma, *Handout 4: Deterministic Systems and the Shortest Path Problem*, SEEM 3470, CUHK, 2014
  (its suggested reading: D. P. Bertsekas, *Dynamic Programming and Optimal Control*, Vol. I, 3rd
  ed., Athena Scientific, 2005, §§2.1–2.2), §2.1 and the DP recursion (1) (not read; unverified).
* D. P. Bertsekas, *Lecture Slides – Dynamic Programming*, based on lectures given at MIT, Fall
  2015, Lecture 2, slide *DP algorithm* (optimality of minimizing choices), and Lecture 3, slides
  *Deterministic finite-state problem* and *Backward and forward DP algorithms* (shortest paths)
  (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.CrossingTrajectories

open Finset Cslib.Algorithms.Lean.DeterministicFiniteHorizon

variable {m K : ℕ}

/-- **Return of a combined plan.** For $m$ runs, $K$ segments, a table $r(i, j)$ of real returns
of run $i$ on segment $j$ and a plan $(i_0, \dots, i_{K-1})$ that chooses a run for every segment,
the number $\sum_j r(i_j, j)$.

Source: introduced here. -/
def planReturn (r : Fin m → Fin K → ℝ) (plan : Fin K → Fin m) : ℝ :=
  ∑ j, r (plan j) j

/-- **Return of a stored run.** For $m$ runs, $K$ segments, a table $r(i, j)$ of real returns of
run $i$ on segment $j$ and a run $i$, the number $\sum_j r(i, j)$: the return of the plan that
follows run $i$ on every segment.

Source: introduced here. -/
def runReturn (r : Fin m → Fin K → ℝ) (i : Fin m) : ℝ :=
  ∑ j, r i j

/-- **Return of the best combined plan.** For $m \ge 1$ runs, $K$ segments and a table $r(i, j)$
of real returns of run $i$ on segment $j$, the number $B = \sum_j \max_i r(i, j)$: on every segment
the best of the runs, which is why it is also called the stitched value.

Source: introduced here. -/
noncomputable def stitchedValue [NeZero m] (r : Fin m → Fin K → ℝ) : ℝ :=
  ∑ j, univ.sup' univ_nonempty fun i => r i j

/-- **Return of the best stored run.** For $m \ge 1$ runs, $K$ segments and a table $r(i, j)$ of
real returns of run $i$ on segment $j$, the number $L = \max_i \sum_j r(i, j)$.

Source: introduced here. -/
noncomputable def bestRun [NeZero m] (r : Fin m → Fin K → ℝ) : ℝ :=
  univ.sup' univ_nonempty (runReturn r)

/-- **Mean return of the stored runs.** For $m$ runs, $K$ segments and a table $r(i, j)$ of real
returns of run $i$ on segment $j$, the number $A = \frac1m \sum_i \sum_j r(i, j)$, taken to be $0$
when $m = 0$.

Source: introduced here. -/
noncomputable def meanRun (r : Fin m → Fin K → ℝ) : ℝ :=
  (∑ i, runReturn r i) / m

/-- **Spread of a segment.** For $m \ge 1$ runs, $K$ segments, a table $r(i, j)$ of real returns of
run $i$ on segment $j$ and a segment $j$, the number $\max_i r(i, j) - \min_i r(i, j)$.

Source: introduced here. -/
noncomputable def spread [NeZero m] (r : Fin m → Fin K → ℝ) (j : Fin K) : ℝ :=
  (univ.sup' univ_nonempty fun i => r i j) - univ.inf' univ_nonempty fun i => r i j

/-- **The runs as a deterministic decision process.** For $m \ge 1$ runs, $K$ segments and a table
$r(i, j)$ of real returns of run $i$ on segment $j$, the deterministic finite-horizon control
problem with $K$ stages, one state at every stage (the checkpoint), every run as an admissible
action at every stage, the cost $-r(i, j)$ for the run $i$ at stage $j$, and the terminal cost
$0$.

Source: introduced here. -/
noncomputable def stitchProblem [NeZero m] (r : Fin m → Fin K → ℝ) :
    ControlProblem K Unit (Fin m) where
  admissible _ _ := univ
  admissible_nonempty _ _ := univ_nonempty
  transition _ _ _ := ()
  cost j _ i := -r i j
  terminalCost _ := 0

/-- **A table in which every run wins one segment in $m$.** For $m$ runs and $K = qm$ segments, the
returns $r(i, j) = 1$ when $j \equiv i \pmod m$ and $r(i, j) = 0$ otherwise.

Source: introduced here. -/
def cyclicTable (m q : ℕ) : Fin m → Fin (q * m) → ℝ :=
  fun i j => if (j : ℕ) % m = i then 1 else 0

/-- **Returns given by coins.** For $m$ runs, $K$ segments and a table $\omega(i, j)$ of coins, each
true or false, the returns $r(i, j) = 1$ when $\omega(i, j)$ is true and $r(i, j) = 0$
otherwise.

Source: introduced here. -/
def coinTable (ω : Fin m → Fin K → Bool) : Fin m → Fin K → ℝ :=
  fun i j => if ω i j then 1 else 0

/-- **Mean over fair coins.** For a real function $f$ of the tables $\omega$ of $m K$ coins
$\omega(i, j)$, $i < m$, $j < K$, the average $2^{-mK} \sum_\omega f(\omega)$ over all $2^{mK}$
tables: the mean of $f(\omega)$ when the coins are independent and fair.

Source: introduced here. -/
noncomputable def coinMean (f : (Fin m → Fin K → Bool) → ℝ) : ℝ :=
  (∑ ω, f ω) / 2 ^ (m * K)

/-- **For deterministic moves and runs that all pass through the same checkpoints, the best
combined plan earns $B = \sum_j \max_i r(i, j)$, at least the best stored run
$L = \max_i \sum_j r(i, j)$, which earns at least the mean of the stored runs; $B$ and $L$ are equal
exactly when one run is best on every segment, and always when $K \le 1$.** Let $m \ge 1$ runs of a
task with deterministic moves pass through the same checkpoints $c_0, \dots, c_K$, $K \ge 0$, and
let $r(i, j) \in \mathbb{R}$ be the return of run $i$ on the segment $j$ from $c_j$ to $c_{j+1}$. A
combined plan chooses a run $i_j$ for every segment and earns $\sum_j r(i_j, j)$. Write
$B = \sum_j \max_i r(i, j)$ and $L = \max_i \sum_j r(i, j)$. Then

1. $B$ is the largest return of a combined plan, and a plan that takes on every segment a run with
   the largest return there earns $B$;
2. $\frac1m \sum_i \sum_j r(i, j) \le L \le B$;
3. $B = L$ if and only if some run $i$ satisfies $r(i', j) \le r(i, j)$ for every segment $j$ and
   every run $i'$;
4. if $K \le 1$, then $B = L$.

Source: derived here, except that item 1 is, with the checkpoints as states, the runs as actions and
the returns as rewards, a case of the optimality of the finite-horizon dynamic programming
algorithm: Bertsekas, *A Course in Reinforcement Learning*, 2nd ed., Section 1.3.1, the DP algorithm
(1.15) (not read; unverified); and, with one state per stage and the costs $-r(i, j)$, a case of
backward induction for deterministic finite-horizon control: S. Ma, *Handout 4: Deterministic
Systems and the Shortest Path Problem*, SEEM 3470, CUHK, 2014 (its suggested reading: D. P.
Bertsekas, *Dynamic Programming and Optimal Control*, Vol. I, 3rd ed., Athena Scientific, 2005,
§§2.1–2.2), §2.1 and the DP recursion (1) (not read; unverified); D. P. Bertsekas, *Lecture Slides –
Dynamic Programming*, based on lectures given at MIT, Fall 2015, Lecture 2, slide *DP algorithm*
(optimality of minimizing choices), and Lecture 3, slides *Deterministic finite-state problem* and
*Backward and forward DP algorithms* (shortest paths) (not read; unverified). -/
theorem stitchedValue_spec [NeZero m] (r : Fin m → Fin K → ℝ) :
    IsGreatest (Set.range (planReturn r)) (stitchedValue r) ∧
    meanRun r ≤ bestRun r ∧ bestRun r ≤ stitchedValue r ∧
    (stitchedValue r = bestRun r ↔ ∃ i, ∀ j i', r i' j ≤ r i j) ∧
    (K ≤ 1 → stitchedValue r = bestRun r) := by
  have hcol : ∀ j, ∃ i, (univ.sup' univ_nonempty fun i => r i j) = r i j := fun j => by
    obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => r i j)
    exact ⟨i, hi⟩
  choose best hbest using hcol
  have hplan : ∀ plan, planReturn r plan ≤ stitchedValue r := fun plan =>
    sum_le_sum fun j _ => le_sup' (fun i => r i j) (mem_univ _)
  have hLB : bestRun r ≤ stitchedValue r := sup'_le _ _ fun i _ => hplan fun _ => i
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  refine ⟨⟨⟨best, by simp only [planReturn, stitchedValue, hbest]⟩, ?_⟩, ?_, hLB, ?_, ?_⟩
  · rintro _ ⟨plan, rfl⟩
    exact hplan plan
  · rw [meanRun, div_le_iff₀ hm]
    calc ∑ i, runReturn r i ≤ ∑ _i : Fin m, bestRun r :=
          sum_le_sum fun i _ => le_sup' (runReturn r) (mem_univ i)
      _ = bestRun r * m := by simp [mul_comm]
  · constructor
    · intro h
      obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty (runReturn r)
      refine ⟨i, fun j i' => ?_⟩
      have hsum : ∑ j, ((univ.sup' univ_nonempty fun i => r i j) - r i j) = 0 := by
        rw [sum_sub_distrib]
        change stitchedValue r - runReturn r i = 0
        rw [← hi]
        exact sub_eq_zero.2 h
      have hz := (sum_eq_zero_iff_of_nonneg fun j _ =>
        sub_nonneg.2 (le_sup' (fun i => r i j) (mem_univ i))).1 hsum j (mem_univ j)
      have := le_sup' (fun i => r i j) (mem_univ i')
      linarith
    · rintro ⟨i, hi⟩
      have hj : ∀ j, (univ.sup' univ_nonempty fun i => r i j) = r i j := fun j =>
        le_antisymm (sup'_le _ _ fun i' _ => hi j i') (le_sup' (fun i => r i j) (mem_univ i))
      refine le_antisymm ?_ hLB
      calc stitchedValue r = runReturn r i := by simp only [stitchedValue, runReturn, hj]
        _ ≤ bestRun r := le_sup' (runReturn r) (mem_univ i)
  · intro hK
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hK with rfl | rfl
    · have h0 : runReturn r = fun _ => 0 := funext fun i => by simp [runReturn]
      simp [stitchedValue, bestRun, h0]
    · have h1 : runReturn r = fun i => r i 0 := funext fun i => by simp [runReturn]
      simp [stitchedValue, bestRun, h1]

/-- **For deterministic moves and runs that all pass through the same checkpoints, the decision
process whose states are the checkpoints, whose actions are the runs and whose costs are the returns
with the opposite sign has backward-induction value $-B$ at the start, where $B$ is the return of
the best combined plan.** Let $m \ge 1$ runs of a task with deterministic moves pass through the
same checkpoints $c_0, \dots, c_K$, $K \ge 0$, and let $r(i, j) \in \mathbb{R}$ be the return of run
$i$ on the segment $j$ from $c_j$ to $c_{j+1}$. A combined plan chooses a run $i_j$ for every
segment and earns $\sum_j r(i_j, j)$. Write $B = \sum_j \max_i r(i, j)$. Consider the deterministic
finite-horizon control problem with stages $j = 0, \dots, K - 1$, one state at every stage, every
run as an admissible action, the cost $-r(i, j)$ for the run $i$ at stage $j$ and the terminal cost
$0$, and let $V$ be its backward-induction value: $V_K = 0$ and $V_j = \min_i (-r(i, j) + V_{j+1})$
for $j < K$. Then $V_0 = -B$.

Source: derived here. -/
theorem backwardValue_stitchProblem [NeZero m] (r : Fin m → Fin K → ℝ) :
    (stitchProblem r).backwardValue 0 () = -stitchedValue r := by
  have htot : ∀ (x : Fin (K + 1) → Unit) (u : Fin K → Fin m),
      (stitchProblem r).totalCost 0 x u = -planReturn r u := by
    intro x u
    simp [ControlProblem.totalCost, stitchProblem, planReturn]
  have hspec := ((stitchProblem r).backwardValue_spec 0 ()).1
  have hset : {J | ∃ x u, (stitchProblem r).IsAdmissibleSequence 0 () x u ∧
      (stitchProblem r).totalCost 0 x u = J} = Set.range fun plan => -planReturn r plan := by
    ext J
    constructor
    · rintro ⟨x, u, -, rfl⟩
      exact ⟨u, (htot x u).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨fun _ => (), u, ⟨rfl, fun i _ => ⟨mem_univ _, rfl⟩⟩, htot _ u⟩
  rw [hset] at hspec
  obtain ⟨⟨p, hp⟩, hub⟩ := (stitchedValue_spec r).1
  refine hspec.unique ⟨⟨p, by simp only [hp]⟩, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact neg_le_neg (hub ⟨u, rfl⟩)

/-- **For deterministic moves and $m \ge 1$ runs that all pass through the same checkpoints, the
best combined plan earns at most $(1 - 1/m) \sum_j (\max_i r(i, j) - \min_i r(i, j))$ more than the
best stored run.** Let $m \ge 1$ runs of a task with deterministic moves pass through the same
checkpoints $c_0, \dots, c_K$, $K \ge 0$, and let $r(i, j) \in \mathbb{R}$ be the return of run $i$
on the segment $j$ from $c_j$ to $c_{j+1}$. A combined plan chooses a run $i_j$ for every segment
and earns $\sum_j r(i_j, j)$. Write $B = \sum_j \max_i r(i, j)$ and $L = \max_i \sum_j r(i, j)$.
Then $B - L \le (1 - 1/m) \sum_j (\max_i r(i, j) - \min_i r(i, j))$.

Source: derived here. -/
theorem stitching_gain_le [NeZero m] (r : Fin m → Fin K → ℝ) :
    stitchedValue r - bestRun r ≤ (1 - 1 / (m : ℝ)) * ∑ j, spread r j := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hAL := (stitchedValue_spec r).2.1
  have hcol : ∀ j, (univ.sup' univ_nonempty fun i => r i j) - (∑ i, r i j) / m ≤
      (1 - 1 / (m : ℝ)) * spread r j := by
    intro j
    obtain ⟨i0, -, hi0⟩ := exists_mem_eq_sup' univ_nonempty (fun i => r i j)
    set M := univ.sup' univ_nonempty fun i => r i j with hM
    set μ := univ.inf' univ_nonempty fun i => r i j with hμ
    have hrest : ((m : ℝ) - 1) * μ ≤ ∑ i ∈ univ.erase i0, r i j := by
      have h1 : ∑ _i ∈ univ.erase i0, μ ≤ ∑ i ∈ univ.erase i0, r i j :=
        sum_le_sum fun i _ => inf'_le (fun i => r i j) (mem_univ i)
      rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne m)), Nat.cast_one] at h1
      exact h1
    have hsum : M + ((m : ℝ) - 1) * μ ≤ ∑ i, r i j := by
      rw [← add_sum_erase _ _ (mem_univ i0), ← hi0]
      linarith
    have hdiv : (M + ((m : ℝ) - 1) * μ) / m ≤ (∑ i, r i j) / m :=
      div_le_div_of_nonneg_right hsum hm.le
    calc M - (∑ i, r i j) / m ≤ M - (M + ((m : ℝ) - 1) * μ) / m := by linarith
      _ = (1 - 1 / (m : ℝ)) * spread r j := by
        simp only [spread, ← hM, ← hμ]
        field_simp
        ring
  have hBA : stitchedValue r - meanRun r =
      ∑ j, ((univ.sup' univ_nonempty fun i => r i j) - (∑ i, r i j) / m) := by
    rw [sum_sub_distrib, ← Finset.sum_div, meanRun]
    simp only [runReturn]
    simp only [stitchedValue]
    rw [sum_comm]
  calc stitchedValue r - bestRun r ≤ stitchedValue r - meanRun r := by linarith
    _ = ∑ j, ((univ.sup' univ_nonempty fun i => r i j) - (∑ i, r i j) / m) := hBA
    _ ≤ ∑ j, (1 - 1 / (m : ℝ)) * spread r j := sum_le_sum fun j _ => hcol j
    _ = (1 - 1 / (m : ℝ)) * ∑ j, spread r j := by rw [mul_sum]

/-- **For deterministic moves and $m \ge 1$ runs that all pass through the same $qm + 1$
checkpoints, with returns $r(i, j) = 1$ when $j \equiv i \pmod m$ and $0$ otherwise, the best
combined plan earns $qm$ and the best stored run $q$, so that the bound
$(1 - 1/m) \sum_j (\max_i r(i, j) - \min_i r(i, j))$ on the difference is attained.** Let $m \ge 1$
and $q \ge 0$, let $K = qm$, and let $r(i, j) = 1$ when $j \equiv i \pmod m$ and $r(i, j) = 0$
otherwise, for runs $i < m$ and segments $j < K$. With $B = \sum_j \max_i r(i, j)$ and
$L = \max_i \sum_j r(i, j)$,

1. $B = qm$;
2. $L = q$;
3. $B - L = (1 - 1/m) \sum_j (\max_i r(i, j) - \min_i r(i, j))$.

Source: derived here. -/
theorem cyclicTable_gain [NeZero m] (q : ℕ) :
    stitchedValue (cyclicTable m q) = q * m ∧ bestRun (cyclicTable m q) = q ∧
    stitchedValue (cyclicTable m q) - bestRun (cyclicTable m q) =
      (1 - 1 / (m : ℝ)) * ∑ j, spread (cyclicTable m q) j := by
  have hmod : ∀ (b : Fin q) (a : Fin m), ((finProdFinEquiv (b, a) : Fin (q * m)) : ℕ) % m = a :=
    fun b a => by
      rw [finProdFinEquiv_apply_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.2]
  have hreindex : ∀ f : Fin (q * m) → ℝ, ∑ j, f j = ∑ b : Fin q, ∑ a : Fin m,
      f (finProdFinEquiv (b, a)) := fun f => by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl).symm
  have hmax : ∀ j : Fin (q * m), (univ.sup' univ_nonempty fun i => cyclicTable m q i j) = 1 := by
    intro j
    have hjm : (j : ℕ) % m < m := Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))
    refine le_antisymm (sup'_le _ _ fun i _ => ?_) ?_
    · unfold cyclicTable
      split_ifs <;> norm_num
    · have h := le_sup' (fun i => cyclicTable m q i j) (mem_univ ⟨(j : ℕ) % m, hjm⟩)
      have hv : cyclicTable m q ⟨(j : ℕ) % m, hjm⟩ j = 1 := by simp [cyclicTable]
      rw [hv] at h
      exact h
  have hrun : ∀ i, runReturn (cyclicTable m q) i = q := by
    intro i
    rw [runReturn, hreindex]
    simp only [cyclicTable, hmod, Fin.val_inj, sum_ite_eq', mem_univ, ite_true, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hB : stitchedValue (cyclicTable m q) = q * m := by
    simp only [stitchedValue, hmax, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_mul]
  have hL : bestRun (cyclicTable m q) = q := by
    have : runReturn (cyclicTable m q) = fun _ => (q : ℝ) := funext hrun
    simp [bestRun, this]
  refine ⟨hB, hL, ?_⟩
  rw [hB, hL]
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have hm1 : m = 1 := by have := NeZero.ne m; omega
    subst hm1
    simp
  · have hmin : ∀ j : Fin (q * m),
        (univ.inf' univ_nonempty fun i => cyclicTable m q i j) = 0 := by
      intro j
      have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
      have hjm : (j : ℕ) % m < m := Nat.mod_lt _ (by omega)
      obtain ⟨i, hi⟩ := exists_ne (⟨(j : ℕ) % m, hjm⟩ : Fin m)
      refine le_antisymm ?_ (le_inf' _ _ fun i' _ => ?_)
      · have h := inf'_le (fun i => cyclicTable m q i j) (mem_univ i)
        have hne : (j : ℕ) % m ≠ i := fun h => hi (Fin.ext h.symm)
        have hv : cyclicTable m q i j = 0 := by simp [cyclicTable, hne]
        rw [hv] at h
        exact h
      · unfold cyclicTable
        split_ifs <;> norm_num
    have hspread : ∀ j, spread (cyclicTable m q) j = 1 := fun j => by
      rw [spread, hmax, hmin, sub_zero]
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    simp only [hspread, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_mul]
    field_simp

-- The best combined plan of a table of coins counts the segments that some run wins.
private theorem stitchedValue_coinTable [NeZero m] (ω : Fin m → Fin K → Bool) :
    stitchedValue (coinTable ω) = ∑ j, if ∃ i, ω i j = true then (1 : ℝ) else 0 := by
  refine sum_congr rfl fun j _ => ?_
  have hle : ∀ i, coinTable ω i j ≤ 1 := fun i => by
    unfold coinTable
    split_ifs <;> norm_num
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    refine le_antisymm (sup'_le _ _ fun i' _ => hle i') ?_
    have h1 := le_sup' (fun i => coinTable ω i j) (mem_univ i)
    have hv : coinTable ω i j = 1 := by simp [coinTable, hi]
    rw [hv] at h1
    exact h1
  · have h0 : ∀ i, coinTable ω i j = 0 := fun i => by
      have : ω i j = false := by simpa using fun h' => h ⟨i, h'⟩
      simp [coinTable, this]
    simp only [h0, sup'_const]

-- Summing a function of one column of a table of coins.
private theorem sum_column (j : Fin K) (g : (Fin m → Bool) → ℝ) :
    ∑ ω : Fin m → Fin K → Bool, g (fun i => ω i j) =
      (Fintype.card ({j' // j' ≠ j} → Fin m → Bool) : ℝ) * ∑ c : Fin m → Bool, g c := by
  rw [Fintype.sum_equiv (Equiv.piComm fun (_ : Fin m) (_ : Fin K) => Bool)
    (fun ω => g (fun i => ω i j)) (fun ω' => g (ω' j)) fun _ => rfl]
  rw [Fintype.sum_equiv (Equiv.funSplitAt j (Fin m → Bool))
    (fun ω' => g (ω' j)) (fun p => g p.1) fun _ => rfl]
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_sum]

-- The number of tables of coins that agree with a given column.
private theorem card_column (j : Fin K) :
    (Fintype.card ({j' // j' ≠ j} → Fin m → Bool) : ℝ) * 2 ^ m = 2 ^ (m * K) := by
  have h := Fintype.card_congr (Equiv.funSplitAt j (Fin m → Bool))
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_fin] at h
  rw [mul_comm, pow_mul]
  exact_mod_cast h.symm

-- The tables of coins, read from the sign vectors of length `m K`.
private def coinEquiv : (Fin (m * K) → Bool) ≃ (Fin m → Fin K → Bool) where
  toFun σ i j := σ (finProdFinEquiv (i, j))
  invFun ω k := ω (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv σ := by
    funext k
    change σ (finProdFinEquiv (finProdFinEquiv.symm k)) = σ k
    rw [Equiv.apply_symm_apply]
  right_inv ω := by
    funext i j
    simp

-- The vector of run `i` in the coordinates of the sign vectors.
private noncomputable def runVector (i : Fin m) : Fin (m * K) → ℝ :=
  fun k => if (finProdFinEquiv.symm k).1 = i then 1 / 2 else 0

-- Reindexing a sum over the sign coordinates by pairs of a run and a segment.
private theorem sum_coord (F : Fin (m * K) → ℝ) :
    ∑ k, F k = ∑ i : Fin m, ∑ j : Fin K, F (finProdFinEquiv (i, j)) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl).symm

-- The return of a run of coins is `K / 2` plus a Rademacher sum.
private theorem runReturn_coinEquiv (σ : Fin (m * K) → Bool) (i : Fin m) :
    runReturn (coinTable (coinEquiv σ)) i =
      K / 2 + ∑ k, (if σ k then (1 : ℝ) else -1) * runVector i k := by
  have hR : ∑ k, (if σ k then (1 : ℝ) else -1) * runVector i k =
      ∑ j : Fin K, (if σ (finProdFinEquiv (i, j)) then (1 : ℝ) else -1) * (1 / 2) := by
    rw [sum_coord, sum_eq_single i]
    · refine sum_congr rfl fun j _ => ?_
      simp [runVector]
    · intro i' _ hi'
      refine sum_eq_zero fun j _ => ?_
      simp [runVector, hi']
    · simp
  rw [hR, runReturn]
  have hterm : ∀ j : Fin K, coinTable (coinEquiv σ) i j =
      1 / 2 + (if σ (finProdFinEquiv (i, j)) then (1 : ℝ) else -1) * (1 / 2) := fun j => by
    simp only [coinTable, coinEquiv, Equiv.coe_fn_mk]
    by_cases h : σ (finProdFinEquiv (i, j)) = true <;> norm_num [h]
  simp only [hterm, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

-- The squared length of the vector of a run.
private theorem sum_runVector_sq (i : Fin m) : ∑ k, runVector (K := K) i k ^ 2 = K / 4 := by
  rw [sum_coord, sum_eq_single i]
  · simp only [runVector, Equiv.symm_apply_apply, ite_true, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  · intro i' _ hi'
    refine sum_eq_zero fun j _ => ?_
    simp [runVector, hi']
  · simp

/-- **For deterministic moves and $m \ge 1$ runs that all pass through the same $K + 1$
checkpoints, with returns given by independent fair coins equal to $1$ or $0$, the best combined
plan has mean $K (1 - 2^{-m})$ and the best stored run has mean at most
$K/2 + \sqrt{K \log m / 2}$.** Let $m \ge 1$ and $K \ge 0$, let $\omega(i, j)$, $i < m$, $j < K$,
be coins, true or false, and let $r(i, j) = 1$ when $\omega(i, j)$ is true and $0$ otherwise.
Write $B(\omega) = \sum_j \max_i r(i, j)$ and $L(\omega) = \max_i \sum_j r(i, j)$, and let
$\mathbb{E}$ be the average over all $2^{mK}$ tables $\omega$, the mean under independent fair
coins. Then

1. $\mathbb{E} B = K (1 - 2^{-m})$;
2. $\mathbb{E} L \le K/2 + \sqrt{K \log m / 2}$.

Source: derived here, except that the bound on the mean of the best run follows from Massart's
finite-class lemma, applied to the signs $2 r(i, j) - 1$ and to the $m$ vectors that put $1/2$ on
the $K$ coordinates of one run: P. Massart, *About the constants in Talagrand's concentration
inequalities for empirical processes*, Annals of Probability 28 (2000), 863–884, Lemma 2.2 (not
read; unverified); P. Massart, *Some applications of concentration inequalities to statistics*, Ann.
Fac. Sci. Toulouse Math. 9, 2000, Lemma 5.2 (not read; unverified); Shalev-Shwartz and Ben-David,
*Understanding Machine Learning*, Lemma 26.8 (not read; unverified), which state it with the vectors
centred at their mean. -/
theorem coinMean_stitchedValue_bestRun [NeZero m] :
    coinMean (fun ω : Fin m → Fin K → Bool => stitchedValue (coinTable ω)) =
      K * (1 - (1 / 2 : ℝ) ^ m) ∧
    coinMean (fun ω : Fin m → Fin K → Bool => bestRun (coinTable ω)) ≤
      K / 2 + Real.sqrt (K * Real.log m / 2) := by
  have hpow : (0 : ℝ) < 2 ^ (m * K) := by positivity
  refine ⟨?_, ?_⟩
  · have hcol : ∀ j : Fin K, (∑ ω : Fin m → Fin K → Bool,
        if ∃ i, ω i j = true then (1 : ℝ) else 0) / 2 ^ (m * K) = 1 - (1 / 2 : ℝ) ^ m := by
      intro j
      rw [sum_column j (fun c => if ∃ i, c i = true then (1 : ℝ) else 0)]
      have hc : ∑ c : Fin m → Bool, (if ∃ i, c i = true then (1 : ℝ) else 0) = 2 ^ m - 1 := by
        have hiff : ∀ c : Fin m → Bool, (if ∃ i, c i = true then (1 : ℝ) else 0) =
            1 - if c = (fun _ => false) then 1 else 0 := fun c => by
          by_cases h : c = fun _ => false
          · subst h
            simp
          · have : ∃ i, c i = true := by
              by_contra hn
              exact h (funext fun i => by simpa using fun h' => hn ⟨i, h'⟩)
            simp [this, h]
        simp only [hiff, sum_sub_distrib, sum_const, card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, sum_ite_eq', mem_univ,
          ite_true]
        push_cast
        ring
      rw [hc, ← card_column j]
      have hpos : (0 : ℝ) < Fintype.card ({j' // j' ≠ j} → Fin m → Bool) := by
        exact_mod_cast Fintype.card_pos
      have h2 : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by
        rw [← mul_pow]
        norm_num
      field_simp
      rw [mul_sub, mul_one, h2]
    simp only [coinMean, stitchedValue_coinTable]
    rw [sum_comm, sum_div]
    simp only [hcol, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  · set S : Finset (Fin (m * K) → ℝ) := univ.image (runVector (K := K)) with hSdef
    have hS : S.Nonempty := univ_nonempty.image _
    have hpt : ∀ σ : Fin (m * K) → Bool, bestRun (coinTable (coinEquiv σ)) ≤
        K / 2 + S.sup' hS (fun v => ∑ k, (if σ k then (1 : ℝ) else -1) * v k) := by
      intro σ
      refine sup'_le _ _ fun i _ => ?_
      rw [runReturn_coinEquiv]
      have hmem : runVector i ∈ S := mem_image_of_mem _ (mem_univ i)
      have := le_sup' (fun v => ∑ k, (if σ k then (1 : ℝ) else -1) * v k) hmem
      linarith
    have hmass := massart_finite_class hS
    have hnorm : S.sup' hS (fun v => Real.sqrt (∑ k, v k ^ 2)) = Real.sqrt (K / 4) := by
      rw [sup'_image]
      simp only [Function.comp_def, sum_runVector_sq, sup'_const]
    have hcard : Real.log S.card ≤ Real.log m := by
      have h1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
      have h2 : (S.card : ℝ) ≤ m := by
        exact_mod_cast card_image_le.trans (by simp)
      exact Real.log_le_log (by linarith) h2
    have hlogm : 0 ≤ Real.log m :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m))
    calc coinMean (fun ω : Fin m → Fin K → Bool => bestRun (coinTable ω))
        = (∑ σ : Fin (m * K) → Bool, bestRun (coinTable (coinEquiv σ))) / 2 ^ (m * K) := by
          rw [coinMean, Fintype.sum_equiv coinEquiv
            (fun σ => bestRun (coinTable (coinEquiv σ))) (fun ω => bestRun (coinTable ω))
            fun _ => rfl]
      _ ≤ (∑ σ : Fin (m * K) → Bool,
            (K / 2 + S.sup' hS (fun v => ∑ k, (if σ k then (1 : ℝ) else -1) * v k))) /
              2 ^ (m * K) :=
          div_le_div_of_nonneg_right (sum_le_sum fun σ _ => hpt σ) hpow.le
      _ = K / 2 + (∑ σ : Fin (m * K) → Bool,
            S.sup' hS (fun v => ∑ k, (if σ k then (1 : ℝ) else -1) * v k)) / 2 ^ (m * K) := by
          rw [sum_add_distrib, add_div, sum_const, card_univ]
          simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          field_simp
      _ ≤ K / 2 + Real.sqrt (2 * Real.log S.card) *
            S.sup' hS (fun v => Real.sqrt (∑ k, v k ^ 2)) := by linarith [hmass]
      _ ≤ K / 2 + Real.sqrt (2 * Real.log m) * Real.sqrt (K / 4) := by
          rw [hnorm]
          gcongr
      _ = K / 2 + Real.sqrt (K * Real.log m / 2) := by
          rw [← Real.sqrt_mul (by positivity)]
          congr 2
          ring

end Cslib.MachineLearning.CrossingTrajectories
