/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ZeroSumLP
public import MathlibExt.GameTheory.ApproximateNash
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.GameTheory.ZeroSumBestResponse
import MathlibExt.GameTheory.CumulativeBestResponse
import MathlibExt.Probability.HoeffdingBounded

/-!
# How many games before an equilibrium can be trusted

Agents are compared by playing games, and an equilibrium of the table of measured results is used to
choose among them. The table is noisy. How many games are needed, what can then be trusted, and what
cannot?

The true table $S$ and the measured table $\hat S$ are real $m \times n$ matrices; the row player
maximizes $p^\top S q$ and the column player minimizes it.

* `abs_matrixGameValue_sub_le`: if every entry of $\hat S$ is within $\varepsilon \ge 0$ of the
  entry of $S$, the values differ by at most $\varepsilon$.
* `approx_optimal_of_optimal`: under the same closeness, optimal laws of $\hat S$ lose at most
  $2\varepsilon$ in $S$, for each player, and no pure deviation in $S$ gains more than
  $2\varepsilon$.
* `measure_stable_ge`: on a probability space, let each $\hat S_{ij}$ be the average of $N$ results
  that are independent within the pair $(i,j)$, almost everywhere measurable, in $[0,1]$ almost
  surely, and each of mean $S_{ij}$. For $\varepsilon > 0$, $0 < \delta \le 1$ and $N \ge
  \log(2mn/\delta)/(2\varepsilon^2)$, the following event has outer measure at least $1-\delta$: all
  entries and the value are within $\varepsilon$ of their true counterparts, and every optimal pair
  for $\hat S$ is a $2\varepsilon$-equilibrium of $S$. Here $\log 0 = 0$ and $1/0 = 0$.
* `jumpScores`: the table with rows $(t, -t)$ and $(-1, -2)$.
* `optimal_law_jumps`: for $0 < \varepsilon \le 1$, the tables with $t = \varepsilon$ and
  $t = -\varepsilon$ differ by at most $2\varepsilon$ in each entry and have the same value and a
  common optimal law of the row player, while the only optimal law of the column player moves from
  the second column to the first and the second row's payoff against it moves from $-2$ to $-1$.

**Reading.** Under the sampling hypotheses above, with outer measure at least $1-\delta$, the
measured value differs from the true value by at most $\varepsilon$ and every optimal pair of the
measured game is a $2\varepsilon$-equilibrium of the true game. In a separate deterministic example,
for every $0 < \varepsilon \le 1$ two tables within $2\varepsilon$ entrywise have the same value but
different unique optimal column laws, and the second row’s payoffs against those laws differ by $1$.



## References

* Y. Vorobeychik, *Probabilistic analysis of simulation-based games*, ACM Transactions on Modeling
  and Computer Simulation 20 (2010).
* K. Tuyls, J. Perolat, M. Lanctot, J. Z. Leibo and T. Graepel, *A generalised method for empirical
  game theoretic analysis*, International Conference on Autonomous Agents and Multiagent Systems
  (AAMAS), 2018.
* L. S. Shapley, *Stochastic games*, Proceedings of the National Academy of Sciences of the United
  States of America 39 (1953).
-/

@[expose] public section

open Matrix Convexity Finset MeasureTheory ProbabilityTheory
open MathlibExt.GameTheory.ZeroSumOptimal MathlibExt.GameTheory.ZeroSumLP
open MathlibExt.GameTheory.LemkeHowsonWanted (bilinPayoff bilinPayoff_eq_left)
open MathlibExt.GameTheory.ZeroSumBestResponse (single_weights_dotProduct)
open scoped ENNReal

namespace MathlibExt.GameTheory.EquilibriumFromSamples

/-! ### Helpers -/

-- A law exists only on a nonempty finite set.
private theorem pos_of_stdSimplex {k : ℕ} (w : StdSimplex ℝ (Fin k)) : 0 < k :=
  Fin.pos_iff_nonempty.2 w.nonempty

-- There is no law on an empty set.
private theorem isEmpty_stdSimplex_zero : IsEmpty (StdSimplex ℝ (Fin 0)) :=
  ⟨fun w ↦ lt_irrefl 0 (pos_of_stdSimplex w)⟩

-- Without rows the value is `0`.
private theorem matrixGameValue_of_zero_rows {n : ℕ} (S : Matrix (Fin 0) (Fin n) ℝ) :
    matrixGameValue S = 0 := by
  have := isEmpty_stdSimplex_zero
  simp [matrixGameValue]

-- Without columns the value is `0`.
private theorem matrixGameValue_of_zero_cols {m : ℕ} (S : Matrix (Fin m) (Fin 0) ℝ) :
    matrixGameValue S = 0 := by
  have := isEmpty_stdSimplex_zero
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [matrixGameValue]
  · have : Nonempty (StdSimplex ℝ (Fin m)) := ⟨StdSimplex.single ⟨0, hm⟩⟩
    simp [matrixGameValue]


-- Both players have laws that certify the value.
private theorem exists_certificate {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (S : Matrix (Fin m) (Fin n) ℝ) :
    ∃ p : StdSimplex ℝ (Fin m), ∃ q : StdSimplex ℝ (Fin n),
      (∀ j, matrixGameValue S ≤ (p.weights ᵥ* S) j) ∧
        ∀ i, (S *ᵥ q.weights) i ≤ matrixGameValue S := by
  obtain ⟨p, q, hp, hq⟩ := matrixGame_exists_isSaddlePointOn hm hn S
  have h1 : ∀ j, p.weights ⬝ᵥ (S *ᵥ q.weights) ≤ (p.weights ᵥ* S) j := fun j ↦ by
    have := hq (StdSimplex.single j)
    rwa [Matrix.dotProduct_mulVec _ _ (StdSimplex.single (R := ℝ) j).weights,
      dotProduct_comm _ (StdSimplex.single (R := ℝ) j).weights, single_weights_dotProduct] at this
  have h2 : ∀ i, (S *ᵥ q.weights) i ≤ p.weights ⬝ᵥ (S *ᵥ q.weights) := fun i ↦ by
    have := hp (StdSimplex.single i)
    rwa [single_weights_dotProduct] at this
  obtain ⟨hv, -, -⟩ := matrixGameValue_eq_of_certificate p q h1 h2
  exact ⟨p, q, by rw [hv]; exact h1, by rw [hv]; exact h2⟩

-- The payoff of two laws is at least what the row law guarantees against pure columns.
private theorem le_payoff {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (p : StdSimplex ℝ (Fin m))
    (q : StdSimplex ℝ (Fin n)) {t : ℝ} (h : ∀ j, t ≤ (p.weights ᵥ* S) j) :
    t ≤ p.weights ⬝ᵥ (S *ᵥ q.weights) := by
  rw [Matrix.dotProduct_mulVec, dotProduct_comm]
  exact CumulativeBestResponse.le_sum_weights_mul q h

-- The payoff of two laws is at most what the column law concedes to pure rows.
private theorem payoff_le {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (p : StdSimplex ℝ (Fin m))
    (q : StdSimplex ℝ (Fin n)) {u : ℝ} (h : ∀ i, (S *ᵥ q.weights) i ≤ u) :
    p.weights ⬝ᵥ (S *ᵥ q.weights) ≤ u :=
  CumulativeBestResponse.sum_weights_mul_le p h

-- Entries within `ε` move the payoffs of a row law against pure columns by at most `ε`.
private theorem vecMul_close {m n : ℕ} {S Ŝ : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ}
    (hclose : ∀ i j, |S i j - Ŝ i j| ≤ ε) (p : StdSimplex ℝ (Fin m)) (j : Fin n) :
    |(p.weights ᵥ* S) j - (p.weights ᵥ* Ŝ) j| ≤ ε := by
  have h : (p.weights ᵥ* S) j - (p.weights ᵥ* Ŝ) j = ∑ i, p.weights i * (S i j - Ŝ i j) := by
    simp only [Matrix.vecMul, dotProduct, mul_sub, Finset.sum_sub_distrib]
  rw [h]
  calc |∑ i, p.weights i * (S i j - Ŝ i j)| ≤ ∑ i, |p.weights i * (S i j - Ŝ i j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, p.weights i * ε := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (StdSimplex.weights_nonneg i)]
        exact mul_le_mul_of_nonneg_left (hclose i j) (StdSimplex.weights_nonneg i)
    _ = ε := by rw [← Finset.sum_mul, p.total_of_fintype, one_mul]

-- Entries within `ε` move the payoffs of pure rows against a column law by at most `ε`.
private theorem mulVec_close {m n : ℕ} {S Ŝ : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ}
    (hclose : ∀ i j, |S i j - Ŝ i j| ≤ ε) (q : StdSimplex ℝ (Fin n)) (i : Fin m) :
    |(S *ᵥ q.weights) i - (Ŝ *ᵥ q.weights) i| ≤ ε := by
  have h : (S *ᵥ q.weights) i - (Ŝ *ᵥ q.weights) i = ∑ j, (S i j - Ŝ i j) * q.weights j := by
    simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
  rw [h]
  calc |∑ j, (S i j - Ŝ i j) * q.weights j| ≤ ∑ j, |(S i j - Ŝ i j) * q.weights j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ε * q.weights j := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (StdSimplex.weights_nonneg (w := q) j)]
        exact mul_le_mul_of_nonneg_right (hclose i j) (StdSimplex.weights_nonneg j)
    _ = ε := by rw [← Finset.mul_sum, q.total_of_fintype, mul_one]

-- A row law that guarantees `t` against every column gives `t ≤ v`.
private theorem le_value {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (S : Matrix (Fin m) (Fin n) ℝ)
    {t : ℝ} (p : StdSimplex ℝ (Fin m)) (hp : ∀ j, t ≤ (p.weights ᵥ* S) j) :
    t ≤ matrixGameValue S := by
  obtain ⟨-, q₀, -, hq₀⟩ := exists_certificate hm hn S
  exact (le_payoff S p q₀ hp).trans (payoff_le S p q₀ hq₀)

/-! ### The value is stable -/

/-- **If every entry of one real matrix is within $\varepsilon \ge 0$ of the entry of another, the
values of the two zero-sum games differ by at most $\varepsilon$.** Let $S$ and $\hat S$ be real
$m \times n$ matrices and $\varepsilon \ge 0$ with $|S_{ij} - \hat S_{ij}| \le \varepsilon$ for all
$i, j$. In the zero-sum game in which a row player chooses a law $p$ on the rows, a column player
chooses a law $q$ on the columns and the row player receives $p^\top S q$, let $v(S)$ be the value
$\sup_p \inf_q p^\top S q$, which is $0$ when there is no row or no column; the supremum and infimum
run over all laws. Then $|v(S) - v(\hat S)| \le \varepsilon$.

Source: the inequality $|v(S) - v(\hat S)| \le \max_{i, j} |S_{ij} - \hat S_{ij}|$ is in L. S.
Shapley, *Stochastic games*, Proceedings of the National Academy of Sciences of the United States of
America 39 (1953), where it makes his operator a contraction. Derived here: the case without a row
or a column, with its proof. -/
theorem abs_matrixGameValue_sub_le {m n : ℕ} {S Ŝ : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hclose : ∀ i j, |S i j - Ŝ i j| ≤ ε) :
    |matrixGameValue S - matrixGameValue Ŝ| ≤ ε := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [matrixGameValue_of_zero_rows, matrixGameValue_of_zero_rows, sub_zero, abs_zero]
    exact hε
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [matrixGameValue_of_zero_cols, matrixGameValue_of_zero_cols, sub_zero, abs_zero]
    exact hε
  have hclose' : ∀ i j, |Ŝ i j - S i j| ≤ ε := fun i j ↦ by rw [abs_sub_comm]; exact hclose i j
  obtain ⟨p, -, hp, -⟩ := exists_certificate hm hn S
  obtain ⟨p', -, hp', -⟩ := exists_certificate hm hn Ŝ
  have h1 : matrixGameValue Ŝ - ε ≤ matrixGameValue S := le_value hm hn S p'
    fun j ↦ by have := (abs_le.1 (vecMul_close hclose p' j)).1; linarith [hp' j]
  have h2 : matrixGameValue S - ε ≤ matrixGameValue Ŝ := le_value hm hn Ŝ p
    fun j ↦ by have := (abs_le.1 (vecMul_close hclose' p j)).1; linarith [hp j]
  rw [abs_le]
  constructor <;> linarith

/-! ### Optimal laws of the measured table are nearly optimal -/

/-- **If every entry of the measured matrix is within $\varepsilon$ of the true one, optimal laws of
the measured game lose at most $2\varepsilon$ in the true game, for each player, and no pure
deviation gains more than $2\varepsilon$ in the true game.** Let $S$ and $\hat S$ be real $m \times
n$ matrices with $|S_{ij} - \hat S_{ij}| \le \varepsilon$ for all $i, j$. In the zero-sum game in
which a row player chooses a law $p$ on the rows, a column player chooses a law $q$ on the columns
and the row player receives $p^\top S q$, let $v(S)$ be the value $\sup_p \inf_q p^\top S q$, which
is $0$ when there is no row or no column; call $p$ optimal for the row player of $\hat S$ when
$\inf_q p^\top \hat S q = \sup_{p'} \inf_q p'^\top \hat S q$, and $q$ optimal for the column player
of $\hat S$ when $\sup_p p^\top \hat S q = \inf_{q'} \sup_p p^\top \hat S q'$. Let $p$ and $q$ be
optimal for $\hat S$. Then

1. $(p^\top S)_j \ge v(S) - 2\varepsilon$ for every column $j$;
2. $(S q)_i \le v(S) + 2\varepsilon$ for every row $i$;
3. $0 \le 2\varepsilon$, $(S q)_i \le p^\top S q + 2\varepsilon$ for every row $i$, and
   $p^\top S q \le (p^\top S)_j + 2\varepsilon$ for every column $j$: in the true game, the row
   player gains at most $2\varepsilon$ by any pure deviation, and so does the column player, whose
   payoff is $-p^\top S q$.

Source: in substance Y. Vorobeychik, *Probabilistic analysis of simulation-based games*, ACM
Transactions on Modeling and Computer Simulation 20 (2010), and K. Tuyls, J. Perolat, M. Lanctot, J.
Z. Leibo and T. Graepel, *A generalised method for empirical game theoretic analysis*, International
Conference on Autonomous Agents and Multiagent Systems (AAMAS), 2018. -/
theorem approx_optimal_of_optimal {m n : ℕ} {S Ŝ : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ}
    (hclose : ∀ i j, |S i j - Ŝ i j| ≤ ε) {p : StdSimplex ℝ (Fin m)} {q : StdSimplex ℝ (Fin n)}
    (hp : IsMaximinStrategy Ŝ p) (hq : IsMinimaxStrategy Ŝ q) :
    (∀ j, matrixGameValue S - 2 * ε ≤ (p.weights ᵥ* S) j) ∧
    (∀ i, (S *ᵥ q.weights) i ≤ matrixGameValue S + 2 * ε) ∧
    IsAdditiveApproxBimatrixNash (2 * ε) S (fun i j ↦ -S i j) p q := by
  have hm := pos_of_stdSimplex p
  have hn := pos_of_stdSimplex q
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hclose ⟨0, hm⟩ ⟨0, hn⟩)
  have hv := abs_le.1 (abs_matrixGameValue_sub_le hε hclose)
  have hp' := (isMaximinStrategy_iff hm hn Ŝ p).1 hp
  have hq' := (isMinimaxStrategy_iff hm hn Ŝ q).1 hq
  have hrow : ∀ j, matrixGameValue Ŝ - ε ≤ (p.weights ᵥ* S) j := fun j ↦ by
    have := (abs_le.1 (vecMul_close hclose p j)).1
    linarith [hp' j]
  have hcol : ∀ i, (S *ᵥ q.weights) i ≤ matrixGameValue Ŝ + ε := fun i ↦ by
    have := (abs_le.1 (mulVec_close hclose q i)).2
    linarith [hq' i]
  have hlow := le_payoff S p q hrow
  have hhigh := payoff_le S p q hcol
  refine ⟨fun j ↦ by linarith [hrow j], fun i ↦ by linarith [hcol i],
    by linarith, fun i ↦ ?_, fun j ↦ ?_⟩
  · have h1 : bilinPayoff S (StdSimplex.single i) q = (S *ᵥ q.weights) i :=
      (bilinPayoff_eq_left S (StdSimplex.single i) q).trans (single_weights_dotProduct _ _)
    have h2 : bilinPayoff S p q = p.weights ⬝ᵥ (S *ᵥ q.weights) := bilinPayoff_eq_left S p q
    rw [h1, h2]
    linarith [hcol i]
  · have h1 : bilinPayoff (fun i j ↦ -S i j) p (StdSimplex.single j) = -(p.weights ᵥ* S) j := by
      simp [bilinPayoff, StdSimplex.single, Finsupp.single_apply, Matrix.vecMul, dotProduct]
    have h2 : bilinPayoff (fun i j ↦ -S i j) p q = -(p.weights ⬝ᵥ (S *ᵥ q.weights)) := by
      simp only [bilinPayoff_eq_left, Matrix.mulVec,
        dotProduct, mul_neg, neg_mul, Finset.sum_neg_distrib]
    rw [h1, h2]
    linarith [hrow j]

/-! ### Number of games -/

/-- **On a probability space, for $\varepsilon > 0$, $0 < \delta \le 1$ and $N \ge
\log(2mn/\delta)/(2\varepsilon^2)$, with $\log 0 = 0$, suppose each measured entry is the average of
$N$ almost everywhere measurable results in $[0,1]$ almost surely that are independent within that
entry and have the corresponding true entry as their mean. On an event of outer measure at least
$1-\delta$, every measured entry and the measured value are within $\varepsilon$ of their true
counterparts, and every optimal pair of the measured game is a $2\varepsilon$-equilibrium of the
true game.** Let $P$ be a probability measure on $\Omega$, let $S$ be a real $m \times n$ matrix,
let $N \ge 0$, and for every row $i$ and column $j$ let $X_{ij1}, \dots, X_{ijN}$ be independent
real random variables, measurable up to a null set, with $X_{ijk} \in [0, 1]$ almost surely and mean
$S_{ij}$; variables of different pairs may depend on each other. Let $\hat S_{ij} = \frac1N \sum_k
X_{ijk}$, with $1/0 = 0$. Let $\varepsilon > 0$ and $0 < \delta \le 1$ with $N \ge
\log(2mn/\delta)/(2\varepsilon^2)$, taking $\log 0 = 0$. In the zero-sum game in which a row player
chooses a law $p$ on the rows, a column player chooses a law $q$ on the columns and the row player
receives $p^\top S q$, let $v(S)$ be the value $\sup_p \inf_q p^\top S q$, which is $0$ when there
is no row or no column; call $p$ optimal for the row player of $\hat S$ when $\inf_q p^\top \hat S
q = \sup_{p'} \inf_q p'^\top \hat S q$, and $q$ optimal for the column player of $\hat S$ when
$\sup_p p^\top \hat S q = \inf_{q'} \sup_p p^\top \hat S q'$. Then the event that

1. $|S_{ij} - \hat S_{ij}| \le \varepsilon$ for all $i, j$,
2. $|v(S) - v(\hat S)| \le \varepsilon$, and
3. for all laws $p$ and $q$ optimal for $\hat S$, $(S q)_i \le p^\top S q + 2\varepsilon$ for every
   row $i$ and $p^\top S q \le (p^\top S)_j + 2\varepsilon$ for every column $j$

has outer measure at least $1 - \delta$; its measurability is not claimed. For $m = 0$ or $n = 0$
the event holds everywhere.

Source: in substance Y. Vorobeychik, *Probabilistic analysis of simulation-based games*, ACM
Transactions on Modeling and Computer Simulation 20 (2010), and K. Tuyls, J. Perolat, M. Lanctot, J.
Z. Leibo and T. Graepel, *A generalised method for empirical game theoretic analysis*, International
Conference on Autonomous Agents and Multiagent Systems (AAMAS), 2018. -/
theorem measure_stable_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m n N : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (X : Fin m → Fin n → Fin N → Ω → ℝ) (hind : ∀ i j, iIndepFun (X i j) P)
    (hmeas : ∀ i j k, AEMeasurable (X i j k) P)
    (hrange : ∀ i j k, ∀ᵐ ω ∂P, X i j k ω ∈ Set.Icc 0 1)
    (hmean : ∀ i j k, ∫ ω, X i j k ω ∂P = S i j) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hN : Real.log (2 * m * n / δ) / (2 * ε ^ 2) ≤ N) :
    ENNReal.ofReal (1 - δ) ≤ P {ω | (∀ i j, |S i j - (1 / N : ℝ) * ∑ k, X i j k ω| ≤ ε) ∧
      |matrixGameValue S - matrixGameValue (Matrix.of fun i j ↦ (1 / N : ℝ) * ∑ k, X i j k ω)|
        ≤ ε ∧
      ∀ p q, IsMaximinStrategy (Matrix.of fun i j ↦ (1 / N : ℝ) * ∑ k, X i j k ω) p →
        IsMinimaxStrategy (Matrix.of fun i j ↦ (1 / N : ℝ) * ∑ k, X i j k ω) q →
        IsAdditiveApproxBimatrixNash (2 * ε) S (fun i j ↦ -S i j) p q} := by
  set T := {ω | (∀ i j, |S i j - (1 / N : ℝ) * ∑ k, X i j k ω| ≤ ε) ∧
      |matrixGameValue S - matrixGameValue (Matrix.of fun i j ↦ (1 / N : ℝ) * ∑ k, X i j k ω)|
        ≤ ε ∧
      ∀ p q, IsMaximinStrategy (Matrix.of fun i j ↦ (1 / N : ℝ) * ∑ k, X i j k ω) p →
        IsMinimaxStrategy (Matrix.of fun i j ↦ (1 / N : ℝ) * ∑ k, X i j k ω) q →
        IsAdditiveApproxBimatrixNash (2 * ε) S (fun i j ↦ -S i j) p q} with hT
  set E := {ω | ∀ i j, |S i j - (1 / N : ℝ) * ∑ k, X i j k ω| ≤ ε} with hE
  have hsub : E ⊆ T := fun ω hω ↦ by
    have hc : ∀ i j, |S i j - (Matrix.of fun i j ↦ (1 / N : ℝ) * ∑ k, X i j k ω) i j| ≤ ε :=
      fun i j ↦ by simpa using hω i j
    exact ⟨hω, abs_matrixGameValue_sub_le hε.le hc,
      fun p q hp hq ↦ (approx_optimal_of_optimal hc hp hq).2.2⟩
  -- each pair is far from its mean with probability at most `δ / (m n)`
  have hpair : ∀ i j, P {ω | ε < |S i j - (1 / N : ℝ) * ∑ k, X i j k ω|} ≤
      ENNReal.ofReal (δ / (m * n)) := by
    intro i j
    have hm : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne')
    have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (Fin.pos j).ne')
    have hmn : 0 < (m : ℝ) * n := by positivity
    have hlog : 0 < Real.log (2 * m * n / δ) := Real.log_pos (by
      rw [lt_div_iff₀ hδ0]; nlinarith)
    have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (div_pos hlog (by positivity)) hN
    have hN' : Real.log (2 * m * n / δ) ≤ 2 * N * ε ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hN; linarith
    have hH := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le (hind i j)
      (hmeas i j) (hrange i j) hε.le
    have hmeanN : (1 / N : ℝ) * ∑ k, ∫ ω, X i j k ω ∂P = S i j := by
      simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [hmeanN] at hH
    have hexp : 2 * Real.exp (-2 * N * ε ^ 2 / (1 - 0) ^ 2) ≤ δ / (m * n) := by
      have h1 : Real.exp (-2 * N * ε ^ 2 / (1 - 0) ^ 2) ≤ Real.exp (-Real.log (2 * m * n / δ)) :=
        Real.exp_le_exp.2 (by norm_num; linarith)
      rw [Real.exp_neg, Real.exp_log (by positivity)] at h1
      calc 2 * Real.exp (-2 * N * ε ^ 2 / (1 - 0) ^ 2) ≤ 2 * (2 * m * n / δ)⁻¹ := by linarith
        _ = δ / (m * n) := by field_simp
    calc P {ω | ε < |S i j - (1 / N : ℝ) * ∑ k, X i j k ω|}
        ≤ P {ω | ε ≤ |(1 / N : ℝ) * ∑ k, X i j k ω - S i j|} := measure_mono fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq] at hω ⊢
          rw [abs_sub_comm]; exact hω.le
      _ = ENNReal.ofReal (P.real {ω | ε ≤ |(1 / N : ℝ) * ∑ k, X i j k ω - S i j|}) :=
          (ofReal_measureReal).symm
      _ ≤ ENNReal.ofReal (δ / (m * n)) := ENNReal.ofReal_le_ofReal (hH.trans hexp)
  have hbad : P Eᶜ ≤ ENNReal.ofReal δ := by
    have hcover : Eᶜ ⊆ ⋃ i, ⋃ j, {ω | ε < |S i j - (1 / N : ℝ) * ∑ k, X i j k ω|} := by
      intro ω hω
      simp only [hE, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨i, j, h⟩ := hω
      exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, h⟩⟩
    calc P Eᶜ ≤ ∑ i, ∑ j, P {ω | ε < |S i j - (1 / N : ℝ) * ∑ k, X i j k ω|} :=
          (measure_mono hcover).trans ((measure_iUnion_fintype_le _ _).trans
            (Finset.sum_le_sum fun i _ ↦ measure_iUnion_fintype_le _ _))
      _ ≤ ∑ _i : Fin m, ∑ _j : Fin n, ENNReal.ofReal (δ / (m * n)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j
      _ ≤ ENNReal.ofReal δ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rcases Nat.eq_zero_or_pos m with hm | hm
          · simp [hm]
          rcases Nat.eq_zero_or_pos n with hn | hn
          · simp [hn]
          have hmn : (0 : ℝ) < m * n := by positivity
          rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast n,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          field_simp
  have h1 : (1 : ℝ≥0∞) ≤ P T + P Eᶜ :=
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ ≤ P (T ∪ Eᶜ) := measure_mono fun ω _ ↦ by
          by_cases h : ω ∈ E
          · exact Or.inl (hsub h)
          · exact Or.inr h
      _ ≤ P T + P Eᶜ := measure_union_le _ _
  calc ENNReal.ofReal (1 - δ) = 1 - ENNReal.ofReal δ := by
        rw [ENNReal.ofReal_sub _ hδ0.le, ENNReal.ofReal_one]
    _ ≤ P T := tsub_le_iff_right.2 (h1.trans (add_le_add_right hbad _))

/-! ### What cannot be trusted -/

/-- **A table of two rows and two columns with a parameter.** For a real number $t$, the
$2 \times 2$ matrix with rows $(t, -t)$ and $(-1, -2)$.

Source: introduced here as an example. -/
def jumpScores (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![t, -t; -1, -2]

-- A law on two points with weight `0` on the first point is the point mass at the second.
private theorem eq_single_one {q : StdSimplex ℝ (Fin 2)} (h : q.weights 0 = 0) :
    q = StdSimplex.single 1 := by
  have h1 : q.weights 1 = 1 := by
    have := q.total_of_fintype
    rw [Fin.sum_univ_two, h, zero_add] at this
    exact this
  refine StdSimplex.weights_inj.1 (Finsupp.ext fun j ↦ ?_)
  fin_cases j <;> simp [StdSimplex.single, h, h1]

-- A law on two points with weight `1` on the first point is the point mass at the first.
private theorem eq_single_zero {q : StdSimplex ℝ (Fin 2)} (h : q.weights 0 = 1) :
    q = StdSimplex.single 0 := by
  have h1 : q.weights 1 = 0 := by
    have := q.total_of_fintype
    rw [Fin.sum_univ_two, h] at this
    linarith
  refine StdSimplex.weights_inj.1 (Finsupp.ext fun j ↦ ?_)
  fin_cases j <;> simp [StdSimplex.single, h, h1]

/-- **For $0 < \varepsilon \le 1$, the tables with rows $(\varepsilon, -\varepsilon)$, $(-1, -2)$
and $(-\varepsilon, \varepsilon)$, $(-1, -2)$ differ by at most $2\varepsilon$ in each entry and
have the same value $-\varepsilon$ and a common optimal law of the row player, while the only
optimal law of the column player moves from the second column to the first and the second row's
payoff against it moves from $-2$ to $-1$.** Let $0 < \varepsilon \le 1$, let $S^+$ be the matrix
with rows $(\varepsilon, -\varepsilon)$ and $(-1, -2)$ and $S^-$ the matrix with rows
$(-\varepsilon, \varepsilon)$ and $(-1, -2)$. In the zero-sum game in which a row player chooses a
law $p$ on the rows, a column player chooses a law $q$ on the columns and the row player receives
$p^\top S q$, let $v(S)$ be the value $\sup_p \inf_q p^\top S q$, which is $0$ when there is no row
or no column; call $q$ optimal for the column player when
$\sup_p p^\top S q = \inf_{q'} \sup_p p^\top S q'$, and let $e_1, e_2$ be the point masses at the
first and the second column. Then

1. $|S^+_{ij} - S^-_{ij}| \le 2\varepsilon$ for all $i, j$;
2. $v(S^+) = v(S^-) = -\varepsilon$;
3. the point mass at the first row is optimal for the row player of $S^+$ and of $S^-$, where $p$ is
   optimal for the row player of $S$ when $\inf_q p^\top S q = \sup_{p'} \inf_q p'^\top S q$;
4. a law $q$ is optimal for the column player of $S^+$ if and only if $q = e_2$;
5. a law $q$ is optimal for the column player of $S^-$ if and only if $q = e_1$;
6. $S^+ e_2 = (-\varepsilon, -2)$ and $S^- e_1 = (-\varepsilon, -1)$.

So for $\varepsilon$ as small as one likes, two tables that differ by at most $2\varepsilon$ have
the same value and a common optimal law of the row player, while the unique optimal law of the
column player moves from one column to the other and the payoff of the second row against it changes
by $1$.

Source: derived here. -/
theorem optimal_law_jumps {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    (∀ i j, |jumpScores ε i j - jumpScores (-ε) i j| ≤ 2 * ε) ∧
    matrixGameValue (jumpScores ε) = -ε ∧ matrixGameValue (jumpScores (-ε)) = -ε ∧
    IsMaximinStrategy (jumpScores ε) (StdSimplex.single 0) ∧
    IsMaximinStrategy (jumpScores (-ε)) (StdSimplex.single 0) ∧
    (∀ q, IsMinimaxStrategy (jumpScores ε) q ↔ q = StdSimplex.single 1) ∧
    (∀ q, IsMinimaxStrategy (jumpScores (-ε)) q ↔ q = StdSimplex.single 0) ∧
    jumpScores ε *ᵥ (StdSimplex.single (R := ℝ) (1 : Fin 2)).weights = ![-ε, -2] ∧
    jumpScores (-ε) *ᵥ (StdSimplex.single (R := ℝ) (0 : Fin 2)).weights = ![-ε, -1] := by
  have hrow : ∀ (t : ℝ) (q : StdSimplex ℝ (Fin 2)),
      (jumpScores t *ᵥ q.weights) 0 = t * q.weights 0 - t * q.weights 1 ∧
      (jumpScores t *ᵥ q.weights) 1 = -q.weights 0 - 2 * q.weights 1 := fun t q ↦ by
    constructor <;> simp [jumpScores, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hcol : ∀ (t : ℝ) (j : Fin 2),
      ((StdSimplex.single (R := ℝ) (0 : Fin 2)).weights ᵥ* jumpScores t) j = ![t, -t] j :=
    fun t j ↦ by
      fin_cases j <;> simp [jumpScores, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        StdSimplex.single]
  have hs1 : ∀ t : ℝ, jumpScores t *ᵥ (StdSimplex.single (R := ℝ) (1 : Fin 2)).weights =
      ![-t, -2] := fun t ↦ by
    ext i
    fin_cases i <;> simp [jumpScores, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      StdSimplex.single]
  have hs0 : ∀ t : ℝ, jumpScores t *ᵥ (StdSimplex.single (R := ℝ) (0 : Fin 2)).weights =
      ![t, -1] := fun t ↦ by
    ext i
    fin_cases i <;> simp [jumpScores, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      StdSimplex.single]
  have hc1 : matrixGameValue (jumpScores ε) = -ε ∧
      IsMaximinStrategy (jumpScores ε) (StdSimplex.single 0) ∧
      IsMinimaxStrategy (jumpScores ε) (StdSimplex.single 1) := by
    refine matrixGameValue_eq_of_certificate (StdSimplex.single 0) (StdSimplex.single 1)
      (fun j ↦ ?_) (fun i ↦ ?_)
    · rw [hcol]
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        linarith
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith
    · rw [hs1]
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        linarith
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith
  have hc2 : matrixGameValue (jumpScores (-ε)) = -ε ∧
      IsMaximinStrategy (jumpScores (-ε)) (StdSimplex.single 0) ∧
      IsMinimaxStrategy (jumpScores (-ε)) (StdSimplex.single 0) := by
    refine matrixGameValue_eq_of_certificate (StdSimplex.single 0) (StdSimplex.single 0)
      (fun j ↦ ?_) (fun i ↦ ?_)
    · rw [hcol]
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        linarith
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_neg]
        linarith
    · rw [hs0]
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        linarith
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith
  have hv1 := hc1.1
  have hv2 := hc2.1
  refine ⟨fun i j ↦ ?_, hv1, hv2, hc1.2.1, hc2.2.1, fun q ↦ ?_, fun q ↦ ?_, hs1 ε, by rw [hs0]⟩
  · fin_cases i <;> fin_cases j
    · change |ε - -ε| ≤ 2 * ε
      rw [abs_le]; constructor <;> linarith
    · change |-ε - - -ε| ≤ 2 * ε
      rw [abs_le]; constructor <;> linarith
    · change |(-1 : ℝ) - -1| ≤ 2 * ε
      rw [sub_self, abs_zero]; linarith
    · change |(-2 : ℝ) - -2| ≤ 2 * ε
      rw [sub_self, abs_zero]; linarith
  · rw [isMinimaxStrategy_iff (by norm_num) (by norm_num), hv1]
    constructor
    · intro h
      have h0' := h 0
      rw [(hrow ε q).1] at h0'
      have htot := q.total_of_fintype
      rw [Fin.sum_univ_two] at htot
      refine eq_single_one (le_antisymm ?_ (StdSimplex.weights_nonneg 0))
      nlinarith
    · rintro rfl i
      rw [hs1]
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        linarith
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith
  · rw [isMinimaxStrategy_iff (by norm_num) (by norm_num), hv2]
    constructor
    · intro h
      have h0' := h 0
      rw [(hrow (-ε) q).1] at h0'
      have htot := q.total_of_fintype
      rw [Fin.sum_univ_two] at htot
      refine eq_single_zero (le_antisymm (StdSimplex.weights_apply_le_one q 0) ?_)
      nlinarith [StdSimplex.weights_nonneg (w := q) 1]
    · rintro rfl i
      rw [hs0]
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        linarith
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith

end MathlibExt.GameTheory.EquilibriumFromSamples
