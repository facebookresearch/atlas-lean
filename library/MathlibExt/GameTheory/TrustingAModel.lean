/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ZeroSumLP

/-! # Trusting a model of the opponent

In a zero-sum game a player has a model of how the opponent plays, perhaps a wrong one. The best
answer to the model wins the most if the model is right, but can lose much if it is wrong; a safe
strategy guarantees the value of the game but may leave gains against the model aside. What lies
between?

The row player of a matrix game $A$ has the model $y_0$ of the column player. For a mixed strategy
$x$ let $g(x) = \inf_q x A q$ be its guarantee, $e(x) = x A y_0$ its payoff if the model is right,
and for a confidence $\lambda \in [0, 1]$ let $F_\lambda(x) = (1 - \lambda) g(x) + \lambda e(x)$.
For $\lambda \in [0, 1]$, read $\lambda$ as the probability that the opponent plays the model, and
$1 - \lambda$ as the probability that it plays its best answer to $x$.

* `guarantee`, `modelPayoff`, `trustObjective`: $g$, $e$ and $F_\lambda$.
* `trustObjective_eq_iInf`: for $\lambda \in [0, 1]$, $F_\lambda(x)$ is the least payoff of $x$
  against an opponent who plays the model with probability $\lambda$ and any column law otherwise;
  the formula and the existence of a best strategy hold for every $\lambda \le 1$.
* `trustObjective_frontier`: for $0 < \lambda < 1$ a best strategy cannot be improved in both
  criteria at once, and with a larger confidence a best strategy never guarantees more and never
  gets less against the model.
* `value_sub_guarantee_le`: for $\lambda < 1$, a best strategy $x$ and any strategy $x^\circ$
  satisfy
  $$g(x^\circ) - g(x) \le \frac{\lambda}{1 - \lambda}(e(x) - e(x^\circ)).$$
  For $0 < \lambda < 1$ and a safe $x^\circ$, what $x$ risks is at most $\lambda/(1 - \lambda)$
  times what it gains against the model.
* `rockPaperScissors_trust`: rock–paper–scissors with a model that plays rock too often.

**Reading.** With a larger confidence in $[0, 1]$ a best strategy gets no less against the model
and guarantees no more. For $0 < \lambda < 1$, what it risks compared with a safe strategy is at
most $\lambda/(1 - \lambda)$ times what it gains against the model, a factor that grows without
bound as $\lambda$ tends to $1$. In every game the best strategies are safe when $\lambda \ge 0$ is
small enough, how small depending on the game and on the model (not formalized); in the example
this holds for $\lambda < 2/3$. Among several safe strategies a small confidence already chooses:
in the game with the rows $(0, 0)$ and $(0, 1)$ every strategy is safe, and for the model that
plays the second column only the second row is best for every $\lambda \in (0, 1]$ (not
formalized). If the model is a minimax strategy of the column player, nothing can be gained against
it beyond the value, and every safe strategy is best for every confidence in $[0, 1]$ (not
formalized in this module). Nothing is claimed on learning the model, on repeated play, or on games
that are not zero-sum.

## References

* M. Johanson, M. Zinkevich and M. Bowling, *Computing Robust Counter-Strategies*, NeurIPS 2007 (not
  read; unverified)
-/

@[expose] public section

open Matrix Convexity
open MathlibExt.GameTheory.ZeroSumOptimal (IsMaximinStrategy)
open MathlibExt.GameTheory.ZeroSumLP (matrixGameValue rockPaperScissors)

namespace MathlibExt.GameTheory.TrustingAModel

variable {m n : ℕ}

/-- **The guarantee of a mixed strategy.** For a real $m \times n$ matrix game $A$ in which the row
player receives $x A q$, the guarantee of a mixed strategy $x$ of the rows is $g(x) = \inf_q x A q$,
the infimum over the mixed strategies $q$ of the columns.

Source: introduced here. Background: M. Johanson, M. Zinkevich and M. Bowling, *Computing Robust
Counter-Strategies*, NeurIPS 2007 (not read; unverified). -/
noncomputable def guarantee (A : Matrix (Fin m) (Fin n) ℝ) (x : StdSimplex ℝ (Fin m)) : ℝ :=
  ⨅ q : StdSimplex ℝ (Fin n), x.weights ⬝ᵥ (A *ᵥ q.weights)

/-- **The payoff against a model.** For a real $m \times n$ matrix game $A$ in which the row player
receives $x A q$ and a mixed strategy $y_0$ of the columns, the model of the opponent, the payoff of
a mixed strategy $x$ of the rows if the model is right is $e(x) = x A y_0$.

Source: introduced here. Background: M. Johanson, M. Zinkevich and M. Bowling, *Computing Robust
Counter-Strategies*, NeurIPS 2007 (not read; unverified). -/
noncomputable def modelPayoff (A : Matrix (Fin m) (Fin n) ℝ) (y₀ : StdSimplex ℝ (Fin n))
    (x : StdSimplex ℝ (Fin m)) : ℝ :=
  x.weights ⬝ᵥ (A *ᵥ y₀.weights)

/-- **The objective of a confidence in the model.** For a real $m \times n$ matrix game $A$, a model
$y_0$ of the column player and a real number $\lambda$, the confidence in the model, the objective
of a mixed strategy $x$ of the rows is $F_\lambda(x) = (1 - \lambda) g(x) + \lambda e(x)$, where
$g(x)$ is the guarantee of $x$ and $e(x) = x A y_0$ its payoff if the model is right.

Source: introduced here. Background: M. Johanson, M. Zinkevich and M. Bowling, *Computing Robust
Counter-Strategies*, NeurIPS 2007 (not read; unverified). -/
noncomputable def trustObjective (A : Matrix (Fin m) (Fin n) ℝ) (y₀ : StdSimplex ℝ (Fin n))
    (c : ℝ) (x : StdSimplex ℝ (Fin m)) : ℝ :=
  (1 - c) * guarantee A x + c * modelPayoff A y₀ x

/-! ### Guarantees and pure columns -/

-- The payoff against a mixed column is the mixture of the payoffs against the pure columns.
private theorem payoff_eq_sum (A : Matrix (Fin m) (Fin n) ℝ) (x : StdSimplex ℝ (Fin m))
    (q : Fin n → ℝ) : x.weights ⬝ᵥ (A *ᵥ q) = ∑ j, q j * (x.weights ᵥ* A) j := by
  rw [dotProduct_mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

-- The guarantee is at most the payoff against any mixed column.
private theorem guarantee_le (A : Matrix (Fin m) (Fin n) ℝ) (x : StdSimplex ℝ (Fin m))
    (q : StdSimplex ℝ (Fin n)) : guarantee A x ≤ x.weights ⬝ᵥ (A *ᵥ q.weights) :=
  ciInf_le (MathlibExt.GameTheory.ZeroSumOptimal.bddBelow_payoff_left A x) q

-- The guarantee is at most the payoff against any pure column.
private theorem guarantee_le_col (A : Matrix (Fin m) (Fin n) ℝ) (x : StdSimplex ℝ (Fin m))
    (j : Fin n) : guarantee A x ≤ (x.weights ᵥ* A) j := by
  classical
  refine (guarantee_le A x (.single j)).trans_eq ?_
  rw [payoff_eq_sum]
  simp [StdSimplex.single, Finsupp.single_apply]

-- A lower bound on the payoffs against the pure columns bounds the guarantee.
private theorem le_guarantee (A : Matrix (Fin m) (Fin n) ℝ) (x : StdSimplex ℝ (Fin m))
    [Nonempty (Fin n)] {L : ℝ} (hL : ∀ j, L ≤ (x.weights ᵥ* A) j) : L ≤ guarantee A x := by
  have : Nonempty (StdSimplex ℝ (Fin n)) := ⟨.single (Classical.arbitrary _)⟩
  refine le_ciInf fun q ↦ ?_
  rw [payoff_eq_sum]
  calc L = ∑ j, q.weights j * L := by
        rw [← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hL j) (q.weights_nonneg j)

/-- **For $\lambda \le 1$, $F_\lambda(x) = \inf_q x A ((1 - \lambda) q + \lambda y_0)$, which for
$\lambda \in [0, 1]$ is the least payoff of $x$ against an opponent who plays the model $y_0$ with
probability $\lambda$ and any mixed strategy $q$ otherwise; and with at least one row a best
strategy exists.** Let $A$ be a real $m \times n$ matrix game in which the row player receives
$x A q$ for mixed strategies $x$ of the rows and $q$ of the columns, and let $y_0$ be a mixed
strategy of the columns, the model of the opponent. Write $g(x) = \inf_q x A q$ for the guarantee
of $x$, $e(x) = x A y_0$ for its payoff if the model is right, and
$F_\lambda(x) = (1 - \lambda) g(x) + \lambda e(x)$. Let $\lambda \le 1$. Then:

1. $F_\lambda(x) = \inf_q x A ((1 - \lambda) q + \lambda y_0)$ for every mixed strategy $x$;
2. if $m \ge 1$, some mixed strategy $x^*$ has $F_\lambda(x) \le F_\lambda(x^*)$ for every $x$.

Source: derived here. Background: M. Johanson, M. Zinkevich and M. Bowling, *Computing Robust
Counter-Strategies*, NeurIPS 2007 (not read; unverified). -/
theorem trustObjective_eq_iInf (A : Matrix (Fin m) (Fin n) ℝ) (y₀ : StdSimplex ℝ (Fin n))
    {c : ℝ} (hc1 : c ≤ 1) :
    (∀ x, trustObjective A y₀ c x =
      ⨅ q : StdSimplex ℝ (Fin n), x.weights ⬝ᵥ (A *ᵥ ((1 - c) • q.weights + c • y₀.weights))) ∧
    (0 < m → ∃ x, ∀ x', trustObjective A y₀ c x' ≤ trustObjective A y₀ c x) := by
  have hne : Nonempty (Fin n) := y₀.nonempty
  have hn : 0 < n := Fin.pos_iff_nonempty.2 hne
  have hq : Nonempty (StdSimplex ℝ (Fin n)) := ⟨y₀⟩
  -- The payoff against the mixture of a column and the model.
  have hmix : ∀ (x : StdSimplex ℝ (Fin m)) (q : StdSimplex ℝ (Fin n)),
      x.weights ⬝ᵥ (A *ᵥ ((1 - c) • q.weights + c • y₀.weights)) =
        (1 - c) * x.weights ⬝ᵥ (A *ᵥ q.weights) + c * modelPayoff A y₀ x := by
    intro x q
    rw [mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, modelPayoff]
  have h1 : ∀ x, trustObjective A y₀ c x =
      ⨅ q : StdSimplex ℝ (Fin n), x.weights ⬝ᵥ (A *ᵥ ((1 - c) • q.weights + c • y₀.weights)) := by
    intro x
    simp only [hmix]
    obtain ⟨L, hL⟩ := MathlibExt.GameTheory.ZeroSumOptimal.bddBelow_payoff_left A x
    have hbdd : BddBelow (Set.range fun q : StdSimplex ℝ (Fin n) ↦
        (1 - c) * x.weights ⬝ᵥ (A *ᵥ q.weights)) := by
      refine ⟨(1 - c) * L, ?_⟩
      rintro _ ⟨q, rfl⟩
      exact mul_le_mul_of_nonneg_left (hL ⟨q, rfl⟩) (by linarith)
    rw [trustObjective, guarantee, Real.mul_iInf_of_nonneg (by linarith)]
    exact (OrderIso.addRight (c * modelPayoff A y₀ x)).map_ciInf hbdd
  refine ⟨h1, fun hm ↦ ?_⟩
  -- The objective is the guarantee of the matrix game with entries
  -- `(1 - c) A i j + c (A y₀) i`.
  set B : Matrix (Fin m) (Fin n) ℝ :=
    (1 - c) • A + c • Matrix.of fun i _ ↦ (A *ᵥ y₀.weights) i with hBdef
  have hB : ∀ (x : StdSimplex ℝ (Fin m)) (q : StdSimplex ℝ (Fin n)),
      x.weights ⬝ᵥ (B *ᵥ q.weights) =
        x.weights ⬝ᵥ (A *ᵥ ((1 - c) • q.weights + c • y₀.weights)) := by
    intro x q
    rw [hmix, hBdef, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, modelPayoff]
    congr 2
    have : (Matrix.of fun i (_ : Fin n) ↦ (A *ᵥ y₀.weights) i) *ᵥ q.weights =
        A *ᵥ y₀.weights := by
      funext i
      simp [mulVec, dotProduct, ← Finset.mul_sum, StdSimplex.total_of_fintype]
    rw [this]
  have hF : ∀ x, trustObjective A y₀ c x = guarantee B x := fun x ↦ by
    rw [h1, guarantee]
    simp only [hB]
  obtain ⟨a, b, ha, hb, -, -⟩ :=
    MathlibExt.GameTheory.ZeroSumLP.exists_isRowLPOptimal_isColLPOptimal hm hn B
  obtain ⟨xs, -, hxs⟩ := ha.exists_isMaximinStrategy
  obtain ⟨qs, -, hqs⟩ := hb.exists_isMinimaxStrategy
  rw [MathlibExt.GameTheory.ZeroSumLP.isMaximinStrategy_iff hm hn] at hxs
  rw [MathlibExt.GameTheory.ZeroSumLP.isMinimaxStrategy_iff hm hn] at hqs
  refine ⟨xs, fun x' ↦ ?_⟩
  rw [hF, hF]
  -- Every strategy is held to the value by the minimax column; the maximin row guarantees it.
  refine ((guarantee_le B x' qs).trans ?_).trans (le_guarantee B xs hxs)
  rw [dotProduct]
  calc ∑ i, x'.weights i * (B *ᵥ qs.weights) i ≤ ∑ i, x'.weights i * matrixGameValue B :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hqs i) (x'.weights_nonneg i)
    _ = matrixGameValue B := by rw [← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]

/-- **For $0 < \lambda < 1$ no strategy is at least as good as a best strategy in both the guarantee
and the payoff against the model and better in one of them; and with a larger confidence a best
strategy never guarantees more and never gets less against the model.** Let $A$ be a real
$m \times n$ matrix game in which the row player receives $x A q$ for mixed strategies $x$ of the
rows and $q$ of the columns, and let $y_0$ be a mixed strategy of the columns, the model of the
opponent. Write $g(x) = \inf_q x A q$ for the guarantee of $x$, $e(x) = x A y_0$ for its payoff if
the model is right, and $F_\lambda(x) = (1 - \lambda) g(x) + \lambda e(x)$. Call $x$ best for
$\lambda$ if $F_\lambda(z) \le F_\lambda(x)$ for every mixed strategy $z$. Then:

1. if $0 < \lambda < 1$ and $x$ is best for $\lambda$, no $x'$ has $g(x) \le g(x')$ and
   $e(x) \le e(x')$ with at least one of the two inequalities strict;
2. if $0 \le \lambda < \lambda' \le 1$, $x$ is best for $\lambda$ and $x'$ is best for $\lambda'$,
   then $e(x) \le e(x')$ and $g(x') \le g(x)$.

Source: derived here. Background: M. Johanson, M. Zinkevich and M. Bowling, *Computing Robust
Counter-Strategies*, NeurIPS 2007 (not read; unverified). -/
theorem trustObjective_frontier (A : Matrix (Fin m) (Fin n) ℝ) (y₀ : StdSimplex ℝ (Fin n)) :
    (∀ c x, 0 < c → c < 1 → (∀ x', trustObjective A y₀ c x' ≤ trustObjective A y₀ c x) →
      ¬ ∃ x', guarantee A x ≤ guarantee A x' ∧ modelPayoff A y₀ x ≤ modelPayoff A y₀ x' ∧
        (guarantee A x < guarantee A x' ∨ modelPayoff A y₀ x < modelPayoff A y₀ x')) ∧
    ∀ c c' x x', 0 ≤ c → c < c' → c' ≤ 1 →
      (∀ z, trustObjective A y₀ c z ≤ trustObjective A y₀ c x) →
      (∀ z, trustObjective A y₀ c' z ≤ trustObjective A y₀ c' x') →
      modelPayoff A y₀ x ≤ modelPayoff A y₀ x' ∧ guarantee A x' ≤ guarantee A x := by
  refine ⟨fun c x hc0 hc1 hx ⟨x', hg, he, hlt⟩ ↦ ?_, fun c c' x x' hc0 hcc hc1 hx hx' ↦ ?_⟩
  · -- A strategy at least as good in both criteria and better in one has a larger objective.
    have h := hx x'
    simp only [trustObjective] at h
    rcases hlt with hlt | hlt
    · nlinarith [mul_lt_mul_of_pos_left hlt (sub_pos.2 hc1), mul_le_mul_of_nonneg_left he hc0.le]
    · nlinarith [mul_lt_mul_of_pos_left hlt hc0,
        mul_le_mul_of_nonneg_left hg (sub_pos.2 hc1).le]
  · -- Compare each best strategy with the other at both confidences.
    have h1 := hx x'
    have h2 := hx' x
    simp only [trustObjective] at h1 h2
    set g := guarantee A x
    set g' := guarantee A x'
    set e := modelPayoff A y₀ x
    set e' := modelPayoff A y₀ x'
    have hc0' : 0 ≤ c' := by linarith
    constructor
    · -- `(1 - c') h1 + (1 - c) h2` gives `(c' - c) (e' - e) ≥ 0`.
      have := add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - c'))
        (mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - c))
      nlinarith
    · -- `c' h1 + c h2` gives `(c' - c) (g - g') ≥ 0`.
      have := add_le_add (mul_le_mul_of_nonneg_left h1 hc0')
        (mul_le_mul_of_nonneg_left h2 hc0)
      nlinarith

/-- **For $\lambda < 1$, a best strategy $x$ and any strategy $x^\circ$ satisfy
$g(x^\circ) - g(x) \le \frac{\lambda}{1 - \lambda}(e(x) - e(x^\circ))$; for $0 < \lambda < 1$ and a
safe strategy $x^\circ$, what $x$ risks, $v - g(x)$, is at most $\lambda/(1 - \lambda)$ times what
it gains against the model, $e(x) - e(x^\circ)$.** Let $A$ be a real $m \times n$ matrix game in
which the row player receives $x A q$ for mixed strategies $x$ of the rows and $q$ of the columns,
and let $y_0$ be a mixed strategy of the columns, the model of the opponent. Write
$g(x) = \inf_q x A q$ for the guarantee of $x$, $e(x) = x A y_0$ for its payoff if the model is
right, and $F_\lambda(x) = (1 - \lambda) g(x) + \lambda e(x)$. Let $\lambda < 1$, let $x$ be best
for $\lambda$, that is $F_\lambda(z) \le F_\lambda(x)$ for every mixed strategy $z$, and let
$x^\circ$ be any mixed strategy. Write $v = \sup_x g(x)$ for the value of the game. Then:

1. $g(x^\circ) - g(x) \le \frac{\lambda}{1 - \lambda}(e(x) - e(x^\circ))$;
2. if $x^\circ$ is safe, that is $g(x^\circ) = v$, then
   $v - g(x) \le \frac{\lambda}{1 - \lambda}(e(x) - e(x^\circ))$.

Source: derived here. Background: M. Johanson, M. Zinkevich and M. Bowling, *Computing Robust
Counter-Strategies*, NeurIPS 2007 (not read; unverified). -/
theorem value_sub_guarantee_le (A : Matrix (Fin m) (Fin n) ℝ) (y₀ : StdSimplex ℝ (Fin n))
    {c : ℝ} (hc1 : c < 1) {x : StdSimplex ℝ (Fin m)}
    (hx : ∀ x', trustObjective A y₀ c x' ≤ trustObjective A y₀ c x) (xs : StdSimplex ℝ (Fin m)) :
    guarantee A xs - guarantee A x ≤ c / (1 - c) * (modelPayoff A y₀ x - modelPayoff A y₀ xs) ∧
    (IsMaximinStrategy A xs → matrixGameValue A - guarantee A x ≤
      c / (1 - c) * (modelPayoff A y₀ x - modelPayoff A y₀ xs)) := by
  have h := hx xs
  simp only [trustObjective] at h
  have hpos : 0 < 1 - c := sub_pos.2 hc1
  have h1 : guarantee A xs - guarantee A x ≤
      c / (1 - c) * (modelPayoff A y₀ x - modelPayoff A y₀ xs) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    linarith
  refine ⟨h1, fun hxs ↦ ?_⟩
  -- A maximin strategy guarantees the value.
  have hv : guarantee A xs = matrixGameValue A := hxs
  rw [← hv]
  exact h1

/-- **In an example, rock–paper–scissors with the model $(1/2, 1/4, 1/4)$: the uniform strategy is
best exactly for $\lambda \le 2/3$, the strategy $(1/3, 2/3, 0)$, with guarantee $-1/3$ and payoff
$1/6$ against the model, exactly for $2/3 \le \lambda \le 8/9$, and paper, with guarantee $-1$ and
payoff $1/4$, exactly for $\lambda \ge 8/9$.** The rows and the columns are rock, paper and
scissors; a win pays $1$, a loss $-1$ and a tie $0$. The model plays rock with probability $1/2$ and
paper and scissors with probability $1/4$ each. With the guarantee $g$, the payoff $e$ against the
model and $F_\lambda = (1 - \lambda) g + \lambda e$:

1. the uniform strategy has $g = 0$ and $e = 0$;
2. the strategy $(1/3, 2/3, 0)$ has $g = -1/3$ and $e = 1/6$;
3. paper has $g = -1$ and $e = 1/4$;
4. for $0 \le \lambda \le 1$, the uniform strategy maximizes $F_\lambda$ if and only if
   $\lambda \le 2/3$, the strategy $(1/3, 2/3, 0)$ if and only if $2/3 \le \lambda \le 8/9$, and
   paper if and only if $\lambda \ge 8/9$.

At the thresholds $2/3$ and $8/9$ both neighbouring strategies are best.

Source: derived here. Background: M. Johanson, M. Zinkevich and M. Bowling, *Computing Robust
Counter-Strategies*, NeurIPS 2007 (not read; unverified). -/
theorem rockPaperScissors_trust (y₀ u x₂ p : StdSimplex ℝ (Fin 3))
    (hy₀ : ⇑y₀.weights = ![1 / 2, 1 / 4, 1 / 4]) (hu : ⇑u.weights = ![1 / 3, 1 / 3, 1 / 3])
    (hx₂ : ⇑x₂.weights = ![1 / 3, 2 / 3, 0]) (hp : ⇑p.weights = ![0, 1, 0]) :
    guarantee rockPaperScissors u = 0 ∧ modelPayoff rockPaperScissors y₀ u = 0 ∧
    guarantee rockPaperScissors x₂ = -1 / 3 ∧ modelPayoff rockPaperScissors y₀ x₂ = 1 / 6 ∧
    guarantee rockPaperScissors p = -1 ∧ modelPayoff rockPaperScissors y₀ p = 1 / 4 ∧
    ∀ c, 0 ≤ c → c ≤ 1 →
      ((∀ x, trustObjective rockPaperScissors y₀ c x ≤ trustObjective rockPaperScissors y₀ c u) ↔
        c ≤ 2 / 3) ∧
      ((∀ x, trustObjective rockPaperScissors y₀ c x ≤ trustObjective rockPaperScissors y₀ c x₂) ↔
        2 / 3 ≤ c ∧ c ≤ 8 / 9) ∧
      ((∀ x, trustObjective rockPaperScissors y₀ c x ≤ trustObjective rockPaperScissors y₀ c p) ↔
        8 / 9 ≤ c) := by
  set A := rockPaperScissors
  -- The payoffs of a strategy against the three pure columns and against the model.
  have hvec : ∀ x : StdSimplex ℝ (Fin 3), (x.weights ᵥ* A) 0 = x.weights 1 - x.weights 2 ∧
      (x.weights ᵥ* A) 1 = x.weights 2 - x.weights 0 ∧
      (x.weights ᵥ* A) 2 = x.weights 0 - x.weights 1 := by
    intro x
    refine ⟨?_, ?_, ?_⟩ <;> simp [A, vecMul, dotProduct, Fin.sum_univ_three, rockPaperScissors] <;>
      ring
  have hmod : ∀ x : StdSimplex ℝ (Fin 3),
      modelPayoff A y₀ x = x.weights 1 / 4 - x.weights 2 / 4 := by
    intro x
    simp [A, modelPayoff, mulVec, dotProduct, Fin.sum_univ_three, rockPaperScissors, hy₀]
    ring
  have htot : ∀ x : StdSimplex ℝ (Fin 3), x.weights 0 + x.weights 1 + x.weights 2 = 1 := by
    intro x
    have := x.total_of_fintype
    rw [Fin.sum_univ_three] at this
    exact this
  -- The guarantee is at most each of the three payoffs.
  have hg : ∀ x : StdSimplex ℝ (Fin 3), guarantee A x ≤ x.weights 1 - x.weights 2 ∧
      guarantee A x ≤ x.weights 2 - x.weights 0 ∧ guarantee A x ≤ x.weights 0 - x.weights 1 := by
    intro x
    obtain ⟨h0, h1, h2⟩ := hvec x
    exact ⟨h0 ▸ guarantee_le_col A x 0, h1 ▸ guarantee_le_col A x 1, h2 ▸ guarantee_le_col A x 2⟩
  -- The guarantee of a strategy whose three payoffs are at least `L`, one of them equal to `L`.
  have hgval : ∀ (x : StdSimplex ℝ (Fin 3)) (L : ℝ), L ≤ x.weights 1 - x.weights 2 →
      L ≤ x.weights 2 - x.weights 0 → L ≤ x.weights 0 - x.weights 1 →
      (x.weights 1 - x.weights 2 = L ∨ x.weights 2 - x.weights 0 = L ∨
        x.weights 0 - x.weights 1 = L) → guarantee A x = L := by
    intro x L h0 h1 h2 h
    obtain ⟨e0, e1, e2⟩ := hvec x
    obtain ⟨g0, g1, g2⟩ := hg x
    refine le_antisymm ?_ (le_guarantee A x fun j ↦ ?_)
    · rcases h with h | h | h <;> linarith
    · fin_cases j
      · simpa [e0] using h0
      · simpa [e1] using h1
      · simpa [e2] using h2
  have hgu : guarantee A u = 0 := hgval u 0 (by norm_num [hu]) (by norm_num [hu])
    (by norm_num [hu]) (Or.inl (by norm_num [hu]))
  have heu : modelPayoff A y₀ u = 0 := by rw [hmod]; norm_num [hu]
  have hgx : guarantee A x₂ = -1 / 3 := hgval x₂ (-1 / 3) (by norm_num [hx₂])
    (by norm_num [hx₂]) (by norm_num [hx₂]) (Or.inr (Or.inl (by norm_num [hx₂])))
  have hex : modelPayoff A y₀ x₂ = 1 / 6 := by rw [hmod]; norm_num [hx₂]
  have hgp : guarantee A p = -1 := hgval p (-1) (by norm_num [hp]) (by norm_num [hp])
    (by norm_num [hp]) (Or.inr (Or.inr (by norm_num [hp])))
  have hep : modelPayoff A y₀ p = 1 / 4 := by rw [hmod]; norm_num [hp]
  refine ⟨hgu, heu, hgx, hex, hgp, hep, fun c hc0 hc1 ↦ ?_⟩
  have hFu : trustObjective A y₀ c u = 0 := by simp [trustObjective, hgu, heu]
  have hFx : trustObjective A y₀ c x₂ = -(1 - c) / 3 + c / 6 := by
    simp only [trustObjective, hgx, hex]; ring
  have hFp : trustObjective A y₀ c p = -(1 - c) + c / 4 := by
    simp only [trustObjective, hgp, hep]; ring
  -- The objective of any strategy, bounded through a mixture `d` of the three columns.
  have hbound : ∀ (x : StdSimplex ℝ (Fin 3)) (d₀ d₁ d₂ : ℝ), 0 ≤ d₀ → 0 ≤ d₁ → 0 ≤ d₂ →
      d₀ + d₁ + d₂ = 1 - c → trustObjective A y₀ c x ≤
        d₀ * (x.weights 1 - x.weights 2) + d₁ * (x.weights 2 - x.weights 0) +
          d₂ * (x.weights 0 - x.weights 1) + c * (x.weights 1 / 4 - x.weights 2 / 4) := by
    intro x d₀ d₁ d₂ h0 h1 h2 hd
    obtain ⟨g0, g1, g2⟩ := hg x
    rw [trustObjective, hmod, ← hd]
    nlinarith [mul_le_mul_of_nonneg_left g0 h0, mul_le_mul_of_nonneg_left g1 h1,
      mul_le_mul_of_nonneg_left g2 h2]
  refine ⟨⟨fun h ↦ ?_, fun h x ↦ ?_⟩, ⟨fun h ↦ ?_, fun h x ↦ ?_⟩, ⟨fun h ↦ ?_, fun h x ↦ ?_⟩⟩
  · have := h x₂
    rw [hFu, hFx] at this
    linarith
  · rw [hFu]
    have hb := hbound x (1 / 3 - c / 2) (1 / 3 - c / 4) (1 / 3 - c / 4) (by linarith)
      (by linarith) (by linarith) (by ring)
    nlinarith [hb]
  · have h1 := h u
    have h2 := h p
    rw [hFu, hFx] at h1
    rw [hFp, hFx] at h2
    constructor <;> linarith
  · rw [hFx]
    have hb := hbound x 0 ((8 - 9 * c) / 12) (1 / 3 - c / 4) le_rfl (by linarith [h.2])
      (by linarith) (by ring)
    have ht := htot x
    have hx0 := x.weights_nonneg 0
    have hx2 := x.weights_nonneg 2
    nlinarith [mul_nonneg (by linarith [h.1] : (0 : ℝ) ≤ 3 * c - 2) hx2]
  · have := h x₂
    rw [hFp, hFx] at this
    linarith
  · rw [hFp]
    have hb := hbound x 0 0 (1 - c) le_rfl le_rfl (by linarith) (by ring)
    have ht := htot x
    have hx0 := x.weights_nonneg 0
    have hx2 := x.weights_nonneg 2
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 9 * c - 8) hx0,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 6 * c - 4) hx2]

end MathlibExt.GameTheory.TrustingAModel
