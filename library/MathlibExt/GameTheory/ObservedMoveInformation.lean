/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SignalingBeliefs
public import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Private payoff matrices and observable row choices

**A row has two roles.** A hidden state $s$ selects a payoff matrix. The maximizing player sees
$s$ and chooses a row; the minimizing player sees that row, not the state, before choosing a
column. The row determines both which entries can be paid and what the opponent can infer.
Pooling means using the same row lottery in all states. Its benchmark here retains observation
of the realized row; it is not the simultaneous-move value of the prior-average matrix.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §2.5.1, Example 2.5.5, p. 44 (an observed first move),
and §6.3.3, Example 6.3.4, pp. 127–128 (public moves between simultaneous rounds).
The general one-stage formulas below are proved here, not asserted for the repeated game.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ObservedMoveInformation

open Finset Convexity MathlibExt.Probability.Statistics.Bayesian

variable {S I J : Type*} [Fintype S] (p : StdSimplex ℝ S) (A : S → I → J → ℝ)

/-- **The observed-row game.** Nature uses $p$ to select a state. The informed sender's message
is the actual row $i$, and the receiver's reply $j$ determines opposite payoffs for the two
players, with $A_s(i,j)$ going to the sender.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §2.5.1, Example 2.5.5, p. 44, for the observed-row timing;
the finite matrix family is defined here. -/
def matrixGame : SignalingGame S I J where
  prior := p.weights
  prior_nonneg := p.weights_nonneg
  sum_prior := p.total_of_fintype
  senderPayoff := A
  receiverPayoff s i j := -A s i j

variable (σ : S → StdSimplex ℝ I)

/-- **Unnormalized column payoff.** If the column player answers row $i$ with $j$, that row
contributes $\sum_s p(s)\sigma_s(i)A_s(i,j)$ to the sender's ex ante payoff. The contribution
is weighted by the probability of seeing the row.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §2.5.1, Example 2.5.5, p. 44, for the game;
the general payoff expression is defined here. -/
noncomputable def columnContribution (i : I) (j : J) : ℝ :=
  ∑ s, (matrixGame p A).reach (fun s => (σ s).weights) (s, i) * A s i j

variable [Fintype I] [Fintype J]

/-- **Payoff against a response policy.** After seeing $i$, the receiver draws a column from
$y_i$. The sender's expected payoff sums the joint contributions over rows and columns;
$y_i$ has no state argument.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §2.5.1, Example 2.5.5, p. 44, for the information pattern;
the mixed-response payoff is defined here. -/
noncomputable def payoff (y : I → StdSimplex ℝ J) : ℝ :=
  ∑ i, ∑ j, (y i).weights j * columnContribution p A σ i j

variable [Nonempty J]

/-- **Security of a sender policy.** Minimize the contribution at each observed row $i$ over
columns and add the resulting amounts. A row with zero probability contributes zero.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §2.5.1, Example 2.5.5, p. 44, for responding to a row;
the general security formula is defined and its attainment proved here. -/
noncomputable def security : ℝ :=
  ∑ i, univ.inf' univ_nonempty (columnContribution p A σ i)

/-- **An attained worst response.** With finitely many states, rows and columns, and at least
one column, the security of $\sigma$ is the least sender payoff among all randomized column
policies that observe only the chosen row.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §2.5.1, Example 2.5.5, p. 44, for the example;
attainment and optimality for the finite model are proved here. -/
theorem isLeast_security : IsLeast (Set.range (payoff p A σ)) (security p A σ) := by
  classical
  let v := columnContribution p A σ
  choose r _ hr using fun i => exists_mem_eq_inf' (univ_nonempty (α := J)) (v i)
  constructor
  · refine ⟨fun i => StdSimplex.single (r i), sum_congr rfl fun i _ => ?_⟩
    simp only [StdSimplex.weights_single, Finsupp.single_apply, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, ite_true]
    exact (hr i).symm
  · rintro _ ⟨y, rfl⟩
    apply sum_le_sum
    intro i _
    calc univ.inf' univ_nonempty (v i) = ∑ j, (y i).weights j * univ.inf' univ_nonempty (v i) := by
           rw [← sum_mul, (y i).total_of_fintype, one_mul]
      _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (inf'_le _ (mem_univ j))
        ((y i).weights_nonneg j)

/-- **Posterior best-response formula.** With finitely many states, rows and columns, and at
least one column: for any state-dependent row lottery $\sigma$, the least payoff against
randomized responses is the sum, over rows, of the row probability times the smallest posterior
expected entry in that row. On a null row the quotient used for the posterior is zero rather
than a probability vector; its whole term is zero, regardless of the response.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §2.5.1, Example 2.5.5, p. 44 (a response to a revealed
row), and §6.3.3, Example 6.3.4, pp. 127–128 (learning from earlier play); the posterior
minimum formula for general finite matrices, including null rows, is proved here. -/
theorem isLeast_payoff_posterior : IsLeast (Set.range (payoff p A σ))
    (∑ i, finiteEvidence p.weights (fun s => (σ s).weights i) * univ.inf' univ_nonempty
      (fun j => ∑ s, finitePosterior p.weights (fun z => (σ z).weights i) s * A s i j)) := by
  classical
  convert isLeast_security p A σ using 1
  apply sum_congr rfl
  intro i _
  let G := matrixGame p A
  let w := fun s => (σ s).weights i
  let e := finiteEvidence p.weights w
  have he : 0 ≤ e := finiteEvidence_nonneg p.weights_nonneg (fun s => (σ s).weights_nonneg i)
  have hcons : G.IsBayesConsistentAt (fun s => (σ s).weights) i (finitePosterior p.weights w) := by
    by_cases h : G.cellReach (fun s => (σ s).weights) i = 0
    · exact G.isBayesConsistentAt_of_cellReach_eq_zero
        (fun s => ⟨(σ s).weights_nonneg, (σ s).total_of_fintype⟩) h _
    · exact G.isBayesConsistentAt_finitePosterior _ h
  have hm := (G.isBayesConsistentAt_iff _ _ _).mp hcons
  rw [apply_inf'_eq_inf'_comp univ_nonempty (e * ·)
    (fun _ _ => (monotone_mul_left_of_nonneg he).map_inf _ _)]
  congr 1
  funext j
  rw [Function.comp_apply, mul_sum]
  exact sum_congr rfl fun s _ => by
    change e * (finitePosterior p.weights w s * A s i j) = _
    rw [← mul_assoc, mul_comm e]
    exact congrArg (· * A s i j) (hm s)

/-- **Pooling against observation.** If every type chooses according to $q$, security equals
the $q$-average of the row minima in the prior-average matrix. The minimizer still observes
the row before responding; pooling conceals only the state.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §2.5.1, Example 2.5.5, p. 44, for ignoring private
information in a particular game; the general identity is proved here. -/
theorem security_pooling (q : StdSimplex ℝ I) : security p A (fun _ => q) =
    ∑ i, q.weights i * univ.inf' univ_nonempty (fun j => ∑ s, p.weights s * A s i j) := by
  apply sum_congr rfl
  intro i _
  rw [apply_inf'_eq_inf'_comp univ_nonempty (q.weights i * ·)
    (fun _ _ => (monotone_mul_left_of_nonneg (q.weights_nonneg i)).map_inf _ _)]
  congr 1
  funext j
  rw [Function.comp_apply, mul_sum]
  exact sum_congr rfl fun s _ => by
    change p.weights s * q.weights i * A s i j = _
    ring

/-- **Optimal pooling.** With nonempty finite row and column sets,
the greatest security among state-independent row policies is $\max_i\min_j\sum_s p(s)A_s(i,j)$.
It is attained by pooling, so an informed sender can secure that benchmark as well.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §2.5.1, Example 2.5.5, p. 44, for the comparison with
ignoring the state; the optimized pooling guarantee for finite games is proved here. -/
theorem isGreatest_pooling_security [Nonempty I] :
    IsGreatest (Set.range fun q : StdSimplex ℝ I => security p A (fun _ => q))
      (univ.sup' univ_nonempty fun i =>
        univ.inf' univ_nonempty fun j => ∑ s, p.weights s * A s i j) := by
  classical
  let v := fun i => univ.inf' univ_nonempty fun j => ∑ s, p.weights s * A s i j
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty v
  constructor
  · refine ⟨StdSimplex.single i, ?_⟩
    simp only [security_pooling]
    simpa only [StdSimplex.weights_single, Finsupp.single_apply, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, ite_true] using hi.symm
  · rintro _ ⟨q, rfl⟩
    simp only [security_pooling]
    calc ∑ i, q.weights i * v i ≤ ∑ i, q.weights i * univ.sup' univ_nonempty v :=
           sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_sup' v (mem_univ i))
             (q.weights_nonneg i)
      _ = _ := by rw [← sum_mul, q.total_of_fintype, one_mul]

/-- **Bonus for matching the hidden bit.** The sender earns $d$ for matching the state with its
row and another $k$ if the receiver's column misses the state. Both terms contribute to the
same zero-sum payoff.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §2.5.1, Example 2.5.5, p. 44, for the role of a visible
first action; this parameterized payoff family is introduced here. -/
def matchingBonus (d k : ℝ) (s i j : Bool) : ℝ :=
  (if i = s then d else 0) + (if j = s then 0 else k)

/-- **The cost of revealing a dominant row.** With equally likely binary states and
$0<d<k$, matching the state strictly improves the sender's payoff against either fixed column
in that state. Yet always matching reveals the state and yields security $d$, strictly below
the $(d+k)/2$ secured by always playing the false row.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §2.5.1, Example 2.5.5, p. 44, for the disclosure effect;
the matching-bonus example and its strict inequalities are proved here. -/
theorem revealing_match_lt_pooling (q : StdSimplex ℝ Bool) (hq : ∀ s, q.weights s = 1 / 2)
    {d k : ℝ} (hd : 0 < d) (hk : d < k) :
    (∀ s j, matchingBonus d k s (!s) j < matchingBonus d k s s j) ∧
    security q (matchingBonus d k) (fun s => StdSimplex.single s) = d ∧
    security q (matchingBonus d k) (fun _ => StdSimplex.single false) = (d + k) / 2 ∧
    security q (matchingBonus d k) (fun s => StdSimplex.single s) <
      security q (matchingBonus d k) (fun _ => StdSimplex.single false) := by
  have hrev : security q (matchingBonus d k) (fun s => StdSimplex.single s) = d := by
    simp [security, columnContribution, SignalingGame.reach, matrixGame,
      matchingBonus, StdSimplex.weights_single, Finsupp.single_apply, hq]
    grind
  have hpool : security q (matchingBonus d k) (fun _ => StdSimplex.single false) = (d + k) / 2 := by
    rw [security_pooling]
    simp [matchingBonus, StdSimplex.weights_single, Finsupp.single_apply, hq]
    grind
  refine ⟨fun s j => ?_, hrev, hpool, ?_⟩
  · cases s <;> simp [matchingBonus, hd]
  · rw [hrev, hpool]; linarith

end MathlibExt.GameTheory.ObservedMoveInformation
