/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LemkeHowson
import MathlibExt.Analysis.Convex.LinearProgrammingFiniteIndices
import MathlibExt.Analysis.Convex.StdSimplexWeights
import MathlibExt.GameTheory.ZeroSumMinimax

/-!
# Strictly complementary equilibria of zero-sum matrix games

In the zero-sum game with payoff `xᵀ A y`, the row player maximizing and the column player
minimizing, a row outside the support of an optimal strategy of the row player may still earn the
value against an optimal strategy of the column player. Some equilibrium excludes this for every
row and every column at once.

* `exists_forall_ge_pos_or_exists_forall_le_lt`: for every real `v` and every row `i`, either
  some mixed strategy of the row player guarantees at least `v` against every column and plays
  `i`, or some mixed strategy of the column player holds every row to at most `v` and row `i`
  below `v`.
* `exists_strictly_complementary_equilibrium`: some Nash equilibrium `(x*, y*)` of value `v` has `x*
  i > 0` exactly when row `i` earns `v` against `y*` and `y* j > 0` exactly when column `j` gives
  `v` against `x*`, and its supports contain those of every Nash equilibrium. It is Lemma C.3 of the
  work of Mertikopoulos, Papadimitriou and Piliouras listed below (not read; unverified); the proof
  here goes through the duality theorem of linear programming.

## References

* P. Mertikopoulos, C. Papadimitriou and G. Piliouras, *Cycles in adversarial regularized learning*,
  Proceedings of the 29th ACM-SIAM Symposium on Discrete Algorithms (SODA 2018), arXiv:1709.02738,
  Lemma C.3 (not read; unverified).
* C.-Y. Wei, C.-W. Lee, M. Zhang and H. Luo, *Linear Last-iterate Convergence in Constrained
  Saddle-point Optimization*, ICLR 2021, Lemma 13 (not read; unverified).
* A. J. Goldman and A. W. Tucker, *Theory of linear programming*, in H. W. Kuhn and A. W. Tucker
  (eds.), Linear Inequalities and Related Systems, Annals of Mathematics Studies 38, Princeton
  University Press, 1956 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GameTheory.StrictlyComplementaryEquilibrium

open Finset Matrix Convexity MathlibExt.GameTheory.LemkeHowsonWanted

variable {M N : Type*} [Fintype M] [Fintype N]

-- Normalizing a nonnegative vector with a positive sum averages against it.
private theorem sum_normalize_mul {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → ℝ)
    (h0 : ∀ i, 0 ≤ p i) (hs : 0 < ∑ i, p i) (g : ι → ℝ) :
    ∑ i, (StdSimplex.normalize p h0).weights i * g i = (∑ i, p i * g i) / ∑ i', p i' := by
  simp only [StdSimplex.normalize_weights, StdSimplex.normalizeWeights_of_pos hs, sum_div]
  exact sum_congr rfl fun i _ => by ring

private theorem normalize_weights_eq {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → ℝ)
    (h0 : ∀ i, 0 ≤ p i) (hs : 0 < ∑ i, p i) (i : ι) :
    (StdSimplex.normalize p h0).weights i = p i / ∑ i', p i' := by
  rw [StdSimplex.normalize_weights, StdSimplex.normalizeWeights_of_pos hs]

/-- **At every level, a row is played by a strategy that guarantees the level, or kept below it by a
strategy that concedes no more.** Let $M$ and $N$ be finite sets, $A$ a real $M \times N$ matrix,
$v$ a real number and $i \in M$. A mixed strategy of the row player is a probability vector $x$
indexed by $M$, and one of the column player a probability vector $y$ indexed by $N$; write
$(A y)_k = \sum_j A_{kj} y_j$ and $(A^{\top} x)_j = \sum_k x_k A_{kj}$. Then at least one of the
following holds:

1. some mixed strategy $x$ of the row player has $(A^{\top} x)_j \ge v$ for every $j \in N$ and
   $x_i > 0$;
2. some mixed strategy $y$ of the column player has $(A y)_k \le v$ for every $k \in M$ and
   $(A y)_i < v$.

Source: derived here, from the duality theorem of linear programming. -/
theorem exists_forall_ge_pos_or_exists_forall_le_lt (A : M → N → ℝ) (v : ℝ) (i : M) :
    (∃ x : StdSimplex ℝ M, (∀ j, v ≤ ∑ k, x.weights k * A k j) ∧ 0 < x.weights i) ∨
      ∃ y : StdSimplex ℝ N, (∀ k, ∑ j, A k j * y.weights j ≤ v) ∧
        ∑ j, A i j * y.weights j < v := by
  classical
  -- The program: maximize `x i` over `x ≥ 0` with `v ∑ x ≤ (Aᵀ x) j` for every `j` and
  -- `∑ x ≤ 1`.
  let L : Matrix (Option N) M ℝ := Matrix.of fun r k => r.elim 1 fun j => v - A k j
  let b : Option N → ℝ := fun r => r.elim 1 fun _ => 0
  let c : M → ℝ := fun k => if k = i then 1 else 0
  have hLs : ∀ (x : M → ℝ) (j : N), (L *ᵥ x) (some j) = v * ∑ k, x k - ∑ k, x k * A k j := by
    intro x j
    simp only [L, mulVec, dotProduct, of_apply, Option.elim_some, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  have hLn : ∀ x : M → ℝ, (L *ᵥ x) none = ∑ k, x k := by
    intro x
    simp [L, mulVec, dotProduct]
  have hLt : ∀ (w : Option N → ℝ) (k : M),
      (Lᵀ *ᵥ w) k = w none + (v * ∑ j, w (some j) - ∑ j, A k j * w (some j)) := by
    intro w k
    simp only [L, mulVec, dotProduct, transpose_apply, of_apply, Fintype.sum_option,
      Option.elim_none, Option.elim_some, one_mul, mul_sum, ← sum_sub_distrib]
    exact congrArg _ (sum_congr rfl fun j _ => by ring)
  have hc : ∀ x : M → ℝ, c ⬝ᵥ x = x i := by
    intro x
    simp [c, dotProduct]
  have hb : ∀ w : Option N → ℝ, b ⬝ᵥ w = w none := by
    intro w
    simp [b, dotProduct, Fintype.sum_option]
  obtain ⟨x, w, hx0, hLx, hw0, hLw, heq⟩ :=
    MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality_of_fintype L b c
      ⟨0, fun _ => le_rfl, fun r => by cases r <;> simp [b, mulVec_zero]⟩
      ⟨1, fun x hx0 hLx => by
        rw [hc]
        have h := hLx none
        rw [hLn] at h
        exact (single_le_sum (fun k _ => hx0 k) (mem_univ i)).trans h⟩
  rw [hc, hb] at heq
  rcases (hx0 i).lt_or_eq with hxi | hxi
  · -- A positive optimal value: the normalized solution plays `i`.
    left
    have hs : 0 < ∑ k, x k := hxi.trans_le (single_le_sum (fun k _ => hx0 k) (mem_univ i))
    have : Nonempty M := ⟨i⟩
    refine ⟨StdSimplex.normalize x hx0, fun j => ?_, ?_⟩
    · have h := hLx (some j)
      rw [hLs] at h
      simp only [b, Option.elim_some] at h
      rw [sum_normalize_mul x hx0 hs, le_div_iff₀ hs]
      linarith
    · rw [normalize_weights_eq x hx0 hs]
      exact div_pos hxi hs
  · -- A zero optimal value: the dual solution, normalized, beats row `i`.
    right
    rw [← hxi] at heq
    set y : N → ℝ := fun j => w (some j) with hy
    have hrow : ∀ k, (if k = i then 1 else 0) + ∑ j, A k j * y j ≤ v * ∑ j, y j := by
      intro k
      have h := hLw k
      rw [hLt, ← heq] at h
      simp only [c] at h
      linarith
    have hy0 : ∀ j, 0 ≤ y j := fun j => hw0 (some j)
    have hrowi : 1 + ∑ j, A i j * y j ≤ v * ∑ j, y j := by simpa using hrow i
    have hs : 0 < ∑ j, y j := by
      rcases (sum_nonneg fun j _ => hy0 j : 0 ≤ ∑ j, y j).lt_or_eq with h | h
      · exact h
      · have hz : ∀ j, y j = 0 := fun j =>
          (sum_eq_zero_iff_of_nonneg fun j _ => hy0 j).1 h.symm j (mem_univ j)
        simp [hz] at hrowi
        linarith
    obtain ⟨j₀, -, -⟩ := exists_lt_of_sum_lt (by simpa using hs : ∑ j, (0 : ℝ) < ∑ j, y j)
    have : Nonempty N := ⟨j₀⟩
    have hcomm : ∀ k, ∑ j, A k j * (StdSimplex.normalize y hy0).weights j =
        ∑ j, (StdSimplex.normalize y hy0).weights j * A k j := fun k =>
      sum_congr rfl fun j _ => mul_comm _ _
    refine ⟨StdSimplex.normalize y hy0, fun k => ?_, ?_⟩
    · rw [hcomm, sum_normalize_mul y hy0 hs, div_le_iff₀ hs]
      have h := hrow k
      have e : ∑ j, y j * A k j = ∑ j, A k j * y j := sum_congr rfl fun j _ => mul_comm _ _
      split_ifs at h <;> linarith
    · rw [hcomm, sum_normalize_mul y hy0 hs, div_lt_iff₀ hs]
      have e : ∑ j, y j * A i j = ∑ j, A i j * y j := sum_congr rfl fun j _ => mul_comm _ _
      linarith

-- Von Neumann's minimax theorem: the zero-sum game has a Nash equilibrium.
private theorem exists_isBimatrixNash [Nonempty M] [Nonempty N] (A : M → N → ℝ) :
    ∃ (x : StdSimplex ℝ M) (y : StdSimplex ℝ N), IsBimatrixNash A (fun i j => -A i j) x y := by
  obtain ⟨x, y, h1, h2⟩ := matrixGame_exists_isSaddlePointOn_of_fintype (Matrix.of A)
  have hpay : ∀ (x' : StdSimplex ℝ M) (y' : StdSimplex ℝ N),
      bilinPayoff A x' y' = x'.weights ⬝ᵥ (Matrix.of A *ᵥ y'.weights) := fun x' y' => by
    rw [bilinPayoff_eq_left]
    simp [dotProduct, mulVec]
  have hneg : ∀ y' : StdSimplex ℝ N, bilinPayoff (fun i j => -A i j) x y' =
      -bilinPayoff A x y' := fun y' => by
    simp only [bilinPayoff, mul_neg, neg_mul, sum_neg_distrib]
  refine ⟨x, y, fun x' => ?_, fun y' => ?_⟩
  · rw [hpay, hpay]
    exact h1 x'
  · rw [hneg, hneg, neg_le_neg_iff, hpay, hpay]
    exact h2 y'

-- The two families of inequalities of an equilibrium, by pure strategies.
private theorem pay_of_isBimatrixNash {A : M → N → ℝ} {x : StdSimplex ℝ M} {y : StdSimplex ℝ N}
    (h : IsBimatrixNash A (fun i j => -A i j) x y) :
    (∀ i, ∑ j, A i j * y.weights j ≤ bilinPayoff A x y) ∧
      ∀ j, bilinPayoff A x y ≤ ∑ i, x.weights i * A i j := by
  classical
  obtain ⟨h1, h2⟩ := (isBimatrixNash_iff_forall_pure_deviation_le _ _ x y).1 h
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have := h1 i
    simpa [bilinPayoff, StdSimplex.weights_single, Finsupp.single_apply] using this
  · have := h2 j
    simp only [bilinPayoff, mul_neg, neg_mul, sum_neg_distrib, neg_le_neg_iff] at this
    simpa [bilinPayoff, StdSimplex.weights_single, Finsupp.single_apply] using this

-- The payoff against a column strategy that holds every row to at most `v`.
private theorem bilinPayoff_le {A : M → N → ℝ} {y : StdSimplex ℝ N} {v : ℝ}
    (h : ∀ i, ∑ j, A i j * y.weights j ≤ v) (x : StdSimplex ℝ M) : bilinPayoff A x y ≤ v := by
  rw [bilinPayoff_eq_left]
  calc ∑ i, x.weights i * ∑ j, A i j * y.weights j ≤ ∑ i, x.weights i * v :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (x.weights_nonneg i)
    _ = v := by rw [← sum_mul, x.total_of_fintype, one_mul]

-- The payoff against a row strategy that guarantees at least `v` against every column.
private theorem le_bilinPayoff {A : M → N → ℝ} {x : StdSimplex ℝ M} {v : ℝ}
    (h : ∀ j, v ≤ ∑ i, x.weights i * A i j) (y : StdSimplex ℝ N) : v ≤ bilinPayoff A x y := by
  rw [bilinPayoff_eq_right]
  calc v = ∑ j, y.weights j * v := by rw [← sum_mul, y.total_of_fintype, one_mul]
    _ ≤ ∑ j, y.weights j * ∑ i, x.weights i * A i j :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (y.weights_nonneg j)

-- The average of finitely many mixed strategies: its payoffs are the averages, and its support
-- is the union of the supports.
private theorem exists_average {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (X : κ → StdSimplex ℝ ι) :
    ∃ p : StdSimplex ℝ ι, (∀ g : ι → ℝ,
      ∑ i, p.weights i * g i = (∑ t, ∑ i, (X t).weights i * g i) / Fintype.card κ) ∧
      ∀ i, 0 < p.weights i ↔ ∃ t, 0 < (X t).weights i := by
  have hc : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have h0 : ∀ i, 0 ≤ ∑ t, (X t).weights i := fun i => sum_nonneg fun t _ => (X t).weights_nonneg i
  have hs : ∑ i, ∑ t, (X t).weights i = Fintype.card κ := by
    rw [sum_comm]
    simp [StdSimplex.total_of_fintype]
  have hs' : 0 < ∑ i, ∑ t, (X t).weights i := hs ▸ hc
  refine ⟨StdSimplex.normalize _ h0, fun g => ?_, fun i => ?_⟩
  · rw [sum_normalize_mul _ h0 hs', hs]
    congr 1
    simp only [sum_mul]
    exact sum_comm
  · rw [normalize_weights_eq _ h0 hs', hs]
    constructor
    · intro h
      have h' : 0 < ∑ t, (X t).weights i := by
        by_contra h''
        have : ∑ t, (X t).weights i = 0 := le_antisymm (not_lt.1 h'') (h0 i)
        rw [this, zero_div] at h
        exact lt_irrefl _ h
      obtain ⟨t, -, ht⟩ := (sum_pos_iff_of_nonneg fun t _ => (X t).weights_nonneg i).1 h'
      exact ⟨t, ht⟩
    · rintro ⟨t, ht⟩
      exact div_pos ((single_le_sum (fun t _ => (X t).weights_nonneg i) (mem_univ t)).trans_lt'
        ht) hc

-- An average of numbers that are all at least `v` exceeds `v` exactly when one of them does.
private theorem lt_avg_iff {κ : Type*} [Fintype κ] [Nonempty κ] {a : κ → ℝ} {v : ℝ}
    (ha : ∀ t, v ≤ a t) : v < (∑ t, a t) / Fintype.card κ ↔ ∃ t, v < a t := by
  have hc : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have e : (∑ t, a t) / Fintype.card κ - v = (∑ t, (a t - v)) / Fintype.card κ := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  rw [← sub_pos, e, div_pos_iff_of_pos_right hc,
    sum_pos_iff_of_nonneg fun t _ => sub_nonneg.2 (ha t)]
  simp [sub_pos]

-- An average of numbers that are all at most `v` is below `v` exactly when one of them is.
private theorem avg_lt_iff {κ : Type*} [Fintype κ] [Nonempty κ] {a : κ → ℝ} {v : ℝ}
    (ha : ∀ t, a t ≤ v) : (∑ t, a t) / Fintype.card κ < v ↔ ∃ t, a t < v := by
  have h := lt_avg_iff (a := fun t => -a t) (v := -v) fun t => neg_le_neg (ha t)
  simp only [sum_neg_distrib, neg_div, neg_lt_neg_iff] at h
  exact h

private theorem avg_le {κ : Type*} [Fintype κ] [Nonempty κ] {a : κ → ℝ} {v : ℝ}
    (ha : ∀ t, a t ≤ v) : (∑ t, a t) / Fintype.card κ ≤ v := by
  have hc : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hc, mul_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  exact sum_le_sum fun t _ => ha t

/-- **Every zero-sum matrix game has a strictly complementary equilibrium.** Let $M$ and $N$ be
finite nonempty sets and $A$ a real $M \times N$ matrix. In the zero-sum game with payoff
$x^{\top} A y = \sum_{i, j} x_i A_{ij} y_j$, the row player chooses a mixed strategy $x$, a
probability vector indexed by $M$, and maximizes the payoff, and the column player chooses a mixed
strategy $y$ indexed by $N$ and minimizes it. A Nash equilibrium is a pair $(x^*, y^*)$ with
$x^{\top} A y^* \le x^{*\top} A y^* \le x^{*\top} A y$ for all mixed strategies $x$ and $y$; write
$(A y)_i = \sum_j A_{ij} y_j$ and $(A^{\top} x)_j = \sum_i x_i A_{ij}$. There is a Nash
equilibrium $(x^*, y^*)$ such that, with $v = x^{*\top} A y^*$:

1. for every $i \in M$, $x^*_i > 0$ exactly when $(A y^*)_i = v$;
2. for every $j \in N$, $y^*_j > 0$ exactly when $(A^{\top} x^*)_j = v$;
3. every Nash equilibrium $(x, y)$ has $x^*_i > 0$ whenever $x_i > 0$ and $y^*_j > 0$ whenever
   $y_j > 0$.

Source: the statement is Lemma C.3 of P. Mertikopoulos, C. Papadimitriou and G. Piliouras, *Cycles
in adversarial regularized learning*, Proceedings of the 29th ACM-SIAM Symposium on Discrete
Algorithms (SODA 2018), arXiv:1709.02738 (not read; unverified), an equilibrium that plays every
essential strategy: each nonessential row earns strictly less than the row value $v$ against the
equilibrium column strategy, and each nonessential column gives the row player strictly more than
$v$ against the equilibrium row strategy, there for games without an interior equilibrium (an
interior equilibrium is itself one that plays every essential strategy); it is restated as Lemma 13
of C.-Y. Wei, C.-W. Lee, M. Zhang and H. Luo, *Linear Last-iterate Convergence in Constrained
Saddle-point Optimization*, ICLR 2021 (not read; unverified). For linear programs, the existence of
strictly complementary optimal solutions is the theorem of A. J. Goldman and A. W. Tucker, *Theory
of linear programming*, in H. W. Kuhn and A. W. Tucker (eds.), Linear Inequalities and Related
Systems, Annals of Mathematics Studies 38, Princeton University Press, 1956 (not read; unverified).
Derived here: the proof, through the duality theorem of linear programming. -/
theorem exists_strictly_complementary_equilibrium [Nonempty M] [Nonempty N] (A : M → N → ℝ) :
    ∃ (xs : StdSimplex ℝ M) (ys : StdSimplex ℝ N), IsBimatrixNash A (fun i j => -A i j) xs ys ∧
      (∀ i, 0 < xs.weights i ↔ ∑ j, A i j * ys.weights j = bilinPayoff A xs ys) ∧
      (∀ j, 0 < ys.weights j ↔ ∑ i, xs.weights i * A i j = bilinPayoff A xs ys) ∧
      ∀ (x : StdSimplex ℝ M) (y : StdSimplex ℝ N), IsBimatrixNash A (fun i j => -A i j) x y →
        (∀ i, 0 < x.weights i → 0 < xs.weights i) ∧ ∀ j, 0 < y.weights j → 0 < ys.weights j := by
  classical
  obtain ⟨x₀, y₀, hNE₀⟩ := exists_isBimatrixNash A
  set v := bilinPayoff A x₀ y₀ with hv
  obtain ⟨hy₀, hx₀⟩ := pay_of_isBimatrixNash hNE₀
  -- the alternatives for the rows and, through `-Aᵀ`, for the columns
  have hcolalt : ∀ j : N,
      (∃ y : StdSimplex ℝ N, (∀ k, ∑ j', A k j' * y.weights j' ≤ v) ∧ 0 < y.weights j) ∨
        ∃ x : StdSimplex ℝ M, (∀ j', v ≤ ∑ k, x.weights k * A k j') ∧
          v < ∑ k, x.weights k * A k j := by
    intro j
    have h := exists_forall_ge_pos_or_exists_forall_le_lt (fun j i => -A i j) (-v) j
    simp only [mul_neg, neg_mul, sum_neg_distrib, neg_le_neg_iff, neg_lt_neg_iff] at h
    simpa only [mul_comm] using h
  -- optimal row strategies, chosen to play a row or to beat a column when some optimal one does
  let PX : M ⊕ N → StdSimplex ℝ M → Prop := fun t x =>
    t.elim (fun i => 0 < x.weights i) fun j => v < ∑ k, x.weights k * A k j
  have hX : ∀ t, ∃ x : StdSimplex ℝ M, (∀ j, v ≤ ∑ k, x.weights k * A k j) ∧
      ((∃ x' : StdSimplex ℝ M, (∀ j, v ≤ ∑ k, x'.weights k * A k j) ∧ PX t x') → PX t x) := by
    intro t
    by_cases h : ∃ x' : StdSimplex ℝ M, (∀ j, v ≤ ∑ k, x'.weights k * A k j) ∧ PX t x'
    · obtain ⟨x', h1, h2⟩ := h
      exact ⟨x', h1, fun _ => h2⟩
    · exact ⟨x₀, fun j => (hx₀ j), fun h' => (h h').elim⟩
  choose X hXo hXs using hX
  -- optimal column strategies, chosen to beat a row or to play a column when some optimal one does
  let PY : M ⊕ N → StdSimplex ℝ N → Prop := fun t y =>
    t.elim (fun i => ∑ j, A i j * y.weights j < v) fun j => 0 < y.weights j
  have hY : ∀ t, ∃ y : StdSimplex ℝ N, (∀ i, ∑ j, A i j * y.weights j ≤ v) ∧
      ((∃ y' : StdSimplex ℝ N, (∀ i, ∑ j, A i j * y'.weights j ≤ v) ∧ PY t y') → PY t y) := by
    intro t
    by_cases h : ∃ y' : StdSimplex ℝ N, (∀ i, ∑ j, A i j * y'.weights j ≤ v) ∧ PY t y'
    · obtain ⟨y', h1, h2⟩ := h
      exact ⟨y', h1, fun _ => h2⟩
    · exact ⟨y₀, fun i => (hy₀ i), fun h' => (h h').elim⟩
  choose Y hYo hYs using hY
  -- the averages
  obtain ⟨xs, hxs_avg, hxs_pos⟩ := exists_average X
  obtain ⟨ys, hys_avg, hys_pos⟩ := exists_average Y
  have hxs_col : ∀ j, ∑ k, xs.weights k * A k j =
      (∑ t, ∑ k, (X t).weights k * A k j) / Fintype.card (M ⊕ N) := fun j => hxs_avg _
  have hys_row : ∀ i, ∑ j, A i j * ys.weights j =
      (∑ t, ∑ j, A i j * (Y t).weights j) / Fintype.card (M ⊕ N) := fun i => by
    have h := hys_avg (fun j => A i j)
    simp only [mul_comm (ys.weights _), mul_comm ((Y _).weights _)] at h
    exact h
  have hxs_o : ∀ j, v ≤ ∑ k, xs.weights k * A k j := fun j => by
    rw [hxs_col]
    have := (lt_avg_iff (v := v) fun t => hXo t j)
    by_contra hlt
    push Not at hlt
    have h2 : (∑ t, ∑ k, (X t).weights k * A k j) / Fintype.card (M ⊕ N) ≥ v := by
      have hc : (0 : ℝ) < Fintype.card (M ⊕ N) := by exact_mod_cast Fintype.card_pos
      rw [ge_iff_le, le_div_iff₀ hc, mul_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
      exact sum_le_sum fun t _ => hXo t j
    linarith
  have hys_o : ∀ i, ∑ j, A i j * ys.weights j ≤ v := fun i => by
    rw [hys_row]
    exact avg_le fun t => hYo t i
  -- consequences of the choices
  have hP2 : ∀ (x : StdSimplex ℝ M), (∀ j, v ≤ ∑ k, x.weights k * A k j) →
      ∀ i, 0 < x.weights i → 0 < xs.weights i := fun x hx i hi =>
    (hxs_pos i).2 ⟨Sum.inl i, hXs (Sum.inl i) ⟨x, hx, hi⟩⟩
  have hP3 : ∀ (x : StdSimplex ℝ M), (∀ j, v ≤ ∑ k, x.weights k * A k j) →
      ∀ j, v < ∑ k, x.weights k * A k j → v < ∑ k, xs.weights k * A k j := fun x hx j hj => by
    rw [hxs_col]
    exact (lt_avg_iff fun t => hXo t j).2 ⟨Sum.inr j, hXs (Sum.inr j) ⟨x, hx, hj⟩⟩
  have hQ2 : ∀ (y : StdSimplex ℝ N), (∀ i, ∑ j, A i j * y.weights j ≤ v) →
      ∀ j, 0 < y.weights j → 0 < ys.weights j := fun y hy j hj =>
    (hys_pos j).2 ⟨Sum.inr j, hYs (Sum.inr j) ⟨y, hy, hj⟩⟩
  have hQ3 : ∀ (y : StdSimplex ℝ N), (∀ i, ∑ j, A i j * y.weights j ≤ v) →
      ∀ i, ∑ j, A i j * y.weights j < v → ∑ j, A i j * ys.weights j < v := fun y hy i hi => by
    rw [hys_row]
    exact (avg_lt_iff fun t => hYo t i).2 ⟨Sum.inl i, hYs (Sum.inl i) ⟨y, hy, hi⟩⟩
  -- the value and the equilibrium
  have hval : bilinPayoff A xs ys = v :=
    le_antisymm (bilinPayoff_le hys_o xs) (le_bilinPayoff hxs_o ys)
  have hNE : IsBimatrixNash A (fun i j => -A i j) xs ys := by
    refine ⟨fun x' => ?_, fun y' => ?_⟩
    · rw [hval]
      exact bilinPayoff_le hys_o x'
    · simp only [bilinPayoff, mul_neg, neg_mul, sum_neg_distrib, neg_le_neg_iff]
      have h := le_bilinPayoff hxs_o y'
      rw [← hval] at h
      exact h
  -- every equilibrium consists of optimal strategies
  have hopt : ∀ (x : StdSimplex ℝ M) (y : StdSimplex ℝ N),
      IsBimatrixNash A (fun i j => -A i j) x y →
        (∀ j, v ≤ ∑ k, x.weights k * A k j) ∧ ∀ i, ∑ j, A i j * y.weights j ≤ v := by
    intro x y h
    obtain ⟨hy, hx⟩ := pay_of_isBimatrixNash h
    have h1 : bilinPayoff A x y ≤ v :=
      (le_bilinPayoff hx ys).trans (bilinPayoff_le hys_o x)
    have h2 : v ≤ bilinPayoff A x y :=
      (le_bilinPayoff hxs_o y).trans (bilinPayoff_le hy xs)
    have he : bilinPayoff A x y = v := le_antisymm h1 h2
    rw [he] at hx hy
    exact ⟨hx, hy⟩
  refine ⟨xs, ys, hNE, fun i => ?_, fun j => ?_, fun x y h =>
    ⟨hP2 x (hopt x y h).1, hQ2 y (hopt x y h).2⟩⟩
  · rw [hval]
    constructor
    · -- complementary slackness
      intro hi
      by_contra hne
      have hlt : ∑ j, A i j * ys.weights j < v := lt_of_le_of_ne (hys_o i) hne
      have hgap : 0 < ∑ k, xs.weights k * (v - ∑ j, A k j * ys.weights j) :=
        lt_of_lt_of_le (mul_pos hi (sub_pos.2 hlt)) (single_le_sum
          (fun k _ => mul_nonneg (xs.weights_nonneg k) (sub_nonneg.2 (hys_o k))) (mem_univ i))
      have e : ∑ k, xs.weights k * (v - ∑ j, A k j * ys.weights j) =
          v - bilinPayoff A xs ys := by
        rw [bilinPayoff_eq_left]
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, xs.total_of_fintype, one_mul]
      rw [e, hval] at hgap
      linarith
    · intro heq
      rcases exists_forall_ge_pos_or_exists_forall_le_lt A v i with ⟨x, hx, hxi⟩ | ⟨y, hy, hyi⟩
      · exact hP2 x hx i hxi
      · exact absurd heq (hQ3 y hy i hyi).ne
  · rw [hval]
    constructor
    · intro hj
      by_contra hne
      have hlt : v < ∑ k, xs.weights k * A k j := lt_of_le_of_ne (hxs_o j) (Ne.symm hne)
      have hgap : 0 < ∑ l, ys.weights l * (∑ k, xs.weights k * A k l - v) :=
        lt_of_lt_of_le (mul_pos hj (sub_pos.2 hlt)) (single_le_sum
          (fun l _ => mul_nonneg (ys.weights_nonneg l) (sub_nonneg.2 (hxs_o l))) (mem_univ j))
      have e : ∑ l, ys.weights l * (∑ k, xs.weights k * A k l - v) =
          bilinPayoff A xs ys - v := by
        rw [bilinPayoff_eq_right]
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, ys.total_of_fintype, one_mul]
      rw [e, hval] at hgap
      linarith
    · intro heq
      rcases hcolalt j with ⟨y, hy, hyj⟩ | ⟨x, hx, hxj⟩
      · exact hQ2 y hy j hyj
      · exact absurd heq (hP3 x hx j hxj).ne'

end MathlibExt.GameTheory.StrictlyComplementaryEquilibrium
