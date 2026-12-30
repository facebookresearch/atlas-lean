/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import MathlibExt.Analysis.Convex.StdSimplexWeights
import MathlibExt.Combinatorics.SimpleGraph.MotzkinStraus

/-!
# The observability of a feedback graph

In a bandit problem with side observations, the arms are the vertices of a directed graph, and
playing the arm `j` reveals the loss of every arm `i` with an arc `j → i`. For arm probabilities
`p_i`, the sum `∑_i p_i / (p_i + P_i + c)` occurs in the regret analysis of Kocák, Neu, Valko and
Munos for implicit exploration `c > 0`, where `P_i = ∑_{j ≠ i, j → i} p_j` is the probability of
observing `i` through another arm. For nonnegative vertex weights of total `s` and `c > 0`, the sum
is bounded by `α log (1 + s / (α c))`, where `α` is the independence number; both sides are zero on
the empty graph.

* `Digraph.sum_div_le_indepNum_mul_log`: the bound `α log (1 + s / (α c))` for every finite directed
  graph, nonnegative weights `p` and `c > 0`, and the same bound in the normalization of Kocák, Neu,
  Valko and Munos.
* `Digraph.observability_transitiveTournament`: on the transitive tournaments with at least one
  vertex, whose independence number is `1`, sums with positive weights come as close as one wants to
  `log (1 + s / c)`, for every value of `s / c > 0`.

The independence number of a directed graph is that of `Digraph.toSimpleGraphInclusive`, the graph
with an edge wherever there is an arc in either direction; loops play no role. The bound rests on
the theorem of Motzkin and Straus (`SimpleGraph.isLeast_half_sq_add_simplexEdgeMass`).

## References

* [T. Kocák, G. Neu, M. Valko and R. Munos, *Efficient Learning by Implicit Exploration in Bandit
  Problems with Side Observations*, NIPS 2014, arXiv:2604.24555][kocak2014efficient], Sections 1 and
  2 and proof of Lemma 1 in the appendix.
* N. Alon, N. Cesa-Bianchi, C. Gentile and Y. Mansour, *From bandits to experts: a tale of
  domination and independence*, NIPS 2013 (not read; unverified).
* T. S. Motzkin and E. G. Straus, *Maxima for graphs and a new proof of a theorem of Turán*,
  Canadian Journal of Mathematics 17 (1965) (not read; unverified).
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V]

-- The theorem of Motzkin and Straus, scaled: `(∑ p)² ≤ α (∑ p_i² + ∑_{i ~ j} p_i p_j)`, the
-- second sum running over ordered pairs of adjacent vertices.
private theorem sq_sum_le_indepNum_mul (H : SimpleGraph V) [DecidableRel H.Adj] {p : V → ℝ}
    (hp : ∀ v, 0 ≤ p v) :
    (∑ i, p i) ^ 2 ≤
      H.indepNum * (∑ i, p i ^ 2 + ∑ i, ∑ j, if H.Adj i j then p i * p j else 0) := by
  set s := ∑ i, p i with hsdef
  set B := ∑ i, ∑ j, if H.Adj i j then p i * p j else 0 with hB
  have hB0 : 0 ≤ B := sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ by
    split_ifs
    · exact mul_nonneg (hp i) (hp j)
    · exact le_rfl
  have hA0 : 0 ≤ ∑ i, p i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
  have hs0 : 0 ≤ s := sum_nonneg fun i _ ↦ hp i
  rcases hs0.eq_or_lt with hs | hs
  · rw [← hs]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [s] at hs
  set q : Convexity.StdSimplex ℝ V := Convexity.StdSimplex.ofWeights (fun i ↦ p i / s)
    (fun i ↦ div_nonneg (hp i) hs.le) (by rw [← sum_div]; exact div_self hs.ne') with hqdef
  have hq : ∀ i, q.weights i = p i / s := fun i ↦ Convexity.StdSimplex.ofWeights_weights _ _ _ i
  have hM : 1 / (2 * (H.indepNum : ℝ)) ≤ (∑ i, q.weights i ^ 2) / 2 + H.simplexEdgeMass q :=
    (isLeast_half_sq_add_simplexEdgeMass H).2 ⟨q, rfl⟩
  have hsq : ∑ i, q.weights i ^ 2 = (∑ i, p i ^ 2) / s ^ 2 := by
    rw [sum_div]
    exact sum_congr rfl fun i _ ↦ by rw [hq, div_pow]
  have hmass : H.simplexEdgeMass q = B / s ^ 2 / 2 := by
    simp only [simplexEdgeMass, Matrix.mulVec, dotProduct, adjMatrix_apply, hq]
    congr 1
    rw [hB, sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · field_simp
    · simp
  rw [hsq, hmass] at hM
  have hα : (0 : ℝ) < H.indepNum := by
    obtain ⟨v⟩ := hne
    have := (show H.IsIndepSet ({v} : Finset V) by simp [IsIndepSet]).card_le_indepNum
    have h1 : 1 ≤ H.indepNum := by simpa using this
    exact_mod_cast (show 0 < H.indepNum by omega)
  have hs2 : 0 < s ^ 2 := by positivity
  rw [div_le_iff₀ (by positivity)] at hM
  have : 1 ≤ ((∑ i, p i ^ 2) + B) / s ^ 2 * H.indepNum := by
    have e : ((∑ i, p i ^ 2) / s ^ 2 / 2 + B / s ^ 2 / 2) * (2 * H.indepNum) =
        ((∑ i, p i ^ 2) + B) / s ^ 2 * H.indepNum := by
      field_simp
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hs2, one_mul] at this
  linarith

end SimpleGraph

namespace Digraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Total weight of the other vertices with an arc into a given vertex.** For a directed graph on
a finite set of vertices, real weights $p$ on the vertices and a vertex $i$, the number $P_i =
\sum_{j \ne i,\ j \to i} p_j$, the total weight of the other vertices with an arc into $i$; it is
$0$ when there is no such vertex.

Source: For arm probabilities this is the incoming observation probability from other arms in [T.
Kocák, G. Neu, M. Valko and R. Munos, *Efficient Learning by Implicit Exploration in Bandit Problems
with Side Observations*, NIPS 2014, arXiv:2604.24555][kocak2014efficient]. Here the sum is defined
for arbitrary real vertex weights. -/
noncomputable def inWeight (G : Digraph V) [DecidableRel G.Adj] (p : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ univ.filter (fun j ↦ j ≠ i ∧ G.Adj j i), p j

-- The weight of the vertices with an arc into `i` is nonnegative.
private theorem inWeight_nonneg (G : Digraph V) [DecidableRel G.Adj] {p : V → ℝ}
    (hp : ∀ v, 0 ≤ p v) (i : V) : 0 ≤ G.inWeight p i :=
  sum_nonneg fun j _ ↦ hp j

-- If `A` implies `B` or `C`, then `x ≥ 0` counted when `A` holds is at most `x` counted when `B`
-- holds plus `x` counted when `C` holds.
private theorem ite_le_ite_add_ite {A B C : Prop} [Decidable A] [Decidable B] [Decidable C]
    {x : ℝ} (hx : 0 ≤ x) (h : A → B ∨ C) :
    (if A then x else 0) ≤ (if B then x else 0) + (if C then x else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;>
    simp only [hA, hB, hC, ↓reduceIte] <;> first | linarith | exact absurd (h hA) (by tauto)

-- `(∑ p)² ≤ 2 α ∑_i p_i (p_i + P_i)`, from the theorem of Motzkin and Straus for the graph with an
-- edge wherever there is an arc in either direction.
private theorem sq_sum_le (G : Digraph V) [DecidableRel G.Adj] {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) :
    (∑ i, p i) ^ 2 ≤
      2 * G.toSimpleGraphInclusive.indepNum * ∑ i, p i * (p i + G.inWeight p i) := by
  classical
  have h := SimpleGraph.sq_sum_le_indepNum_mul G.toSimpleGraphInclusive hp
  set α : ℝ := (G.toSimpleGraphInclusive.indepNum : ℝ)
  have hα : 0 ≤ α := Nat.cast_nonneg _
  set T := ∑ i, p i * G.inWeight p i
  have hT : T = ∑ i, ∑ j, if j ≠ i ∧ G.Adj j i then p i * p j else 0 := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [inWeight, sum_filter, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  have hT' : T = ∑ i, ∑ j, if i ≠ j ∧ G.Adj i j then p i * p j else 0 := by
    rw [hT, sum_comm]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hB : (∑ i, ∑ j, if G.toSimpleGraphInclusive.Adj i j then p i * p j else 0) ≤ 2 * T := by
    calc (∑ i, ∑ j, if G.toSimpleGraphInclusive.Adj i j then p i * p j else 0)
        ≤ ∑ i, ∑ j, ((if j ≠ i ∧ G.Adj j i then p i * p j else 0) +
            (if i ≠ j ∧ G.Adj i j then p i * p j else 0)) := by
          refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
          refine ite_le_ite_add_ite (mul_nonneg (hp i) (hp j)) fun hA ↦ ?_
          obtain ⟨hne, h1 | h2⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hA
          · exact Or.inr ⟨hne, h1⟩
          · exact Or.inl ⟨Ne.symm hne, h2⟩
      _ = 2 * T := by
          simp only [sum_add_distrib]
          rw [← hT, ← hT']
          ring
  have hA : ∑ i, p i * (p i + G.inWeight p i) = ∑ i, p i ^ 2 + T := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [hA]
  have hA0 : 0 ≤ ∑ i, p i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
  nlinarith

-- The weight of the vertices with an arc into `i` is monotone in the weights.
private theorem inWeight_mono (G : Digraph V) [DecidableRel G.Adj] {p q : V → ℝ}
    (h : ∀ v, q v ≤ p v) (i : V) : G.inWeight q i ≤ G.inWeight p i :=
  sum_le_sum fun j _ ↦ h j

-- The inequality `(∑ p)² ≤ 2 α ∑ p_i (p_i + P_i)` for the weights of the vertices of a set `T`: the
-- weights outside `T` are set to `0`, which cannot increase any `P_i`.
private theorem sq_sum_le_on (G : Digraph V) [DecidableRel G.Adj] {p : V → ℝ} (hp : ∀ v, 0 ≤ p v)
    (T : Finset V) :
    (∑ i ∈ T, p i) ^ 2 ≤
      2 * G.toSimpleGraphInclusive.indepNum * ∑ i ∈ T, p i * (p i + G.inWeight p i) := by
  set q : V → ℝ := fun v ↦ if v ∈ T then p v else 0 with hq
  have hq0 : ∀ v, 0 ≤ q v := fun v ↦ by
    simp only [q]
    split_ifs
    · exact hp v
    · exact le_rfl
  have hqp : ∀ v, q v ≤ p v := fun v ↦ by
    simp only [q]
    split_ifs
    · exact le_rfl
    · exact hp v
  have h := sq_sum_le G hq0
  have h1 : ∑ i, q i = ∑ i ∈ T, p i := by simp [q, sum_ite_mem]
  have h2 : ∑ i, q i * (q i + G.inWeight q i) ≤ ∑ i ∈ T, p i * (p i + G.inWeight p i) := by
    calc ∑ i, q i * (q i + G.inWeight q i) = ∑ i ∈ T, p i * (q i + G.inWeight q i) := by
          rw [← sum_filter_add_sum_filter_not univ (· ∈ T), sum_eq_zero (s := univ.filter (· ∉ T)),
            add_zero, filter_mem_eq_inter, univ_inter]
          · exact sum_congr rfl fun i hi ↦ by simp [q, hi]
          · exact fun i hi ↦ by simp [q, (mem_filter.1 hi).2]
      _ ≤ _ := sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (add_le_add (hqp i) (G.inWeight_mono hqp i)) (hp i)
  rw [h1] at h
  exact h.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

-- For `0 < x ≤ z` and `y > 0`, `(z - x) (2 / y - (x + z) / (2 y²)) ≤ log z - log x`: the left side
-- is largest at `y = (x + z) / 2`, where it is `2 (z - x) / (x + z)`.
private theorem sub_mul_two_div_sub_le_log {x z y : ℝ} (hx : 0 < x) (hxz : x ≤ z) (hy : 0 < y) :
    (z - x) * (2 / y - (x + z) / (2 * y ^ 2)) ≤ Real.log z - Real.log x := by
  have hz : 0 < z := hx.trans_le hxz
  have h1 : 2 / y - (x + z) / (2 * y ^ 2) ≤ 2 / (x + z) := by
    have e : 2 / (x + z) - (2 / y - (x + z) / (2 * y ^ 2)) =
        (x + z - 2 * y) ^ 2 / (2 * y ^ 2 * (x + z)) := by
      field_simp
      ring
    have : 0 ≤ (x + z - 2 * y) ^ 2 / (2 * y ^ 2 * (x + z)) := by positivity
    linarith
  have h3 := Real.le_log_one_add_of_nonneg (x := (z - x) / x)
    (div_nonneg (sub_nonneg.2 hxz) hx.le)
  have e1 : 1 + (z - x) / x = z / x := by
    field_simp
    ring
  have e2 : 2 * ((z - x) / x) / ((z - x) / x + 2) = (z - x) * (2 / (x + z)) := by
    field_simp
    ring
  rw [e1, e2, Real.log_div hz.ne' hx.ne'] at h3
  exact (mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hxz)).trans h3

-- The bound for a set `T`, from the inequality `(∑ p)² ≤ 2 a ∑ p w` for all sets. With the
-- remainder `(∑_T p w - (∑_T p)² / (2 a)) / y²`, where `y` is at least every `w i + c`, it is
-- proved by adding the elements of `T` in the order of increasing `w`.
private theorem sum_div_add_le {ι : Type*} {p w : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hw : ∀ i, 0 ≤ w i) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : ∀ T : Finset ι, (∑ i ∈ T, p i) ^ 2 ≤ 2 * a * ∑ i ∈ T, p i * w i) (T : Finset ι) :
    ∀ y, 0 < y → (∀ i ∈ T, w i + c ≤ y) →
      ∑ i ∈ T, p i / (w i + c) +
          (∑ i ∈ T, p i * w i - (∑ i ∈ T, p i) ^ 2 / (2 * a)) / y ^ 2 ≤
        a * (Real.log (∑ i ∈ T, p i + a * c) - Real.log (a * c)) := by
  classical
  induction T using Finset.induction_on_max_value w with
  | empty =>
    intro y _ _
    simp
  | insert i T hiT hmax ih =>
    intro y hy hyT
    have hac : 0 < a * c := mul_pos ha hc
    have hwi : 0 < w i + c := by linarith [hw i]
    have hih := ih (w i + c) hwi fun j hj ↦ by linarith [hmax j hj]
    have hE := h (insert i T)
    have ht : 0 ≤ ∑ j ∈ T, p j := sum_nonneg fun j _ ↦ hp j
    rw [sum_insert hiT, sum_insert hiT] at hE
    rw [sum_insert hiT, sum_insert hiT, sum_insert hiT]
    set t := ∑ j ∈ T, p j
    set A := ∑ j ∈ T, p j * w j
    have hlog := sub_mul_two_div_sub_le_log (x := t + a * c) (z := p i + t + a * c)
      (y := a * (w i + c)) (by positivity) (by linarith [hp i]) (mul_pos ha hwi)
    -- the term of `i`
    have hterm : p i / (w i + c) + (p i * w i - ((p i + t) ^ 2 - t ^ 2) / (2 * a)) / (w i + c) ^ 2 ≤
        a * (Real.log (p i + t + a * c) - Real.log (t + a * c)) := by
      have e : p i / (w i + c) + (p i * w i - ((p i + t) ^ 2 - t ^ 2) / (2 * a)) / (w i + c) ^ 2 =
          a * ((p i + t + a * c - (t + a * c)) * (2 / (a * (w i + c)) -
            (t + a * c + (p i + t + a * c)) / (2 * (a * (w i + c)) ^ 2))) := by
        field_simp
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hlog ha.le
    -- the remainder is nonnegative, so it is largest for the least `y`
    have hE0 : 0 ≤ p i * w i + A - (p i + t) ^ 2 / (2 * a) := by
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      linarith
    have hrem : (p i * w i + A - (p i + t) ^ 2 / (2 * a)) / y ^ 2 ≤
        (p i * w i + A - (p i + t) ^ 2 / (2 * a)) / (w i + c) ^ 2 :=
      div_le_div_of_nonneg_left hE0 (by positivity)
        (pow_le_pow_left₀ hwi.le (hyT i (mem_insert_self _ _)) 2)
    have e : (p i * w i + A - (p i + t) ^ 2 / (2 * a)) / (w i + c) ^ 2 =
        (p i * w i - ((p i + t) ^ 2 - t ^ 2) / (2 * a)) / (w i + c) ^ 2 +
          (A - t ^ 2 / (2 * a)) / (w i + c) ^ 2 := by
      rw [← add_div]
      congr 1
      ring
    linarith

-- The bound for `c > 0`.
private theorem sum_div_le_log (G : Digraph V) [DecidableRel G.Adj] {p : V → ℝ}
    (hp : ∀ v, 0 ≤ p v) {c : ℝ} (hc : 0 < c) :
    ∑ i, p i / (p i + G.inWeight p i + c) ≤
      G.toSimpleGraphInclusive.indepNum *
        Real.log (1 + (∑ i, p i) / (G.toSimpleGraphInclusive.indepNum * c)) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [univ_eq_empty]
  have hα : (0 : ℝ) < G.toSimpleGraphInclusive.indepNum := by
    obtain ⟨v⟩ := hV
    have := (show G.toSimpleGraphInclusive.IsIndepSet ({v} : Finset V) by
      simp [SimpleGraph.IsIndepSet]).card_le_indepNum
    have h1 : 1 ≤ G.toSimpleGraphInclusive.indepNum := by simpa using this
    exact_mod_cast (show 0 < G.toSimpleGraphInclusive.indepNum by omega)
  have hw : ∀ i, 0 ≤ p i + G.inWeight p i := fun i ↦ add_nonneg (hp i) (G.inWeight_nonneg hp i)
  have hsum : ∀ i, p i + G.inWeight p i + c ≤ ∑ j, (p j + G.inWeight p j + c) := fun i ↦
    single_le_sum (f := fun j ↦ p j + G.inWeight p j + c)
      (fun j _ ↦ add_nonneg (hw j) hc.le) (mem_univ i)
  have hy : 0 < ∑ j, (p j + G.inWeight p j + c) := by
    obtain ⟨v⟩ := hV
    exact lt_of_lt_of_le (by linarith [hw v]) (hsum v)
  have h := sum_div_add_le hp hw hα hc (G.sq_sum_le_on hp) univ _ hy fun i _ ↦ hsum i
  have hrem : 0 ≤ (∑ i, p i * (p i + G.inWeight p i) -
      (∑ i, p i) ^ 2 / (2 * G.toSimpleGraphInclusive.indepNum)) /
        (∑ j, (p j + G.inWeight p j + c)) ^ 2 := by
    refine div_nonneg ?_ (by positivity)
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith [G.sq_sum_le_on hp univ]
  have hs0 : 0 ≤ ∑ i, p i := sum_nonneg fun i _ ↦ hp i
  have hac : 0 < G.toSimpleGraphInclusive.indepNum * c := mul_pos hα hc
  have e : Real.log (1 + (∑ i, p i) / (G.toSimpleGraphInclusive.indepNum * c)) =
      Real.log (∑ i, p i + G.toSimpleGraphInclusive.indepNum * c) -
        Real.log (G.toSimpleGraphInclusive.indepNum * c) := by
    rw [← Real.log_div (by positivity) hac.ne']
    congr 1
    field_simp
    ring
  rw [e]
  linarith

/-- **A logarithmic observability bound in terms of the independence number.** Let $G$ be a directed
graph on a finite set of vertices (the arms of a bandit problem, an arc $j \to i$ meaning that
playing $j$ reveals the loss of $i$), let $\alpha$ be its independence number, the largest number of
vertices with no arc between any two of them in either direction, let $p$ be nonnegative weights
with total $s$, and let $c > 0$. For a vertex $i$ let $P_i = \sum_{j \ne i,\ j \to i} p_j$ be the
weight of the other vertices with an arc into $i$. The logarithm is the natural one, and loops play
no role. If there is no vertex, both right-hand sides are read as $0$.

1. $\sum_i \frac{p_i}{p_i + P_i + c} \le \alpha \log\left(1 + \frac{s}{\alpha c}\right)$.
2. If $m > 0$ and $s \le m$, then $\sum_i \frac{p_i}{p_i / m + P_i / m + c} \le
   m \alpha \log\left(1 + \frac{1}{\alpha c}\right)$.

In words, for the law $p$ of the arm played, $P_i$ the probability of observing $i$ through another
arm, $m = 1$ and $c$ the implicit exploration of exponential weights: without side observations
($P_i = 0$) the sum is at most the number $N$ of arms, and item 2 bounds it by $\alpha \log(1 +
1/(\alpha c))$.

Source: The quantity in item 2 and an earlier bound are from [T. Kocák, G. Neu, M. Valko and R.
Munos, *Efficient Learning by Implicit Exploration in Bandit Problems with Side Observations*, NIPS
2014, arXiv:2604.24555][kocak2014efficient]. For $N$ vertices, $0 \le p_i \le 1$ and $\sum_i p_i \le
m$, their Lemma 1 gives $2m\alpha\log(1+(m\lceil N^2/c\rceil+N)/\alpha)+2m$; they credit N. Alon, N.
Cesa-Bianchi, C. Gentile and Y. Mansour, *From bandits to experts: a tale of domination and
independence*, NIPS 2013 (not read; unverified). Derived here: the bounds of items 1 and 2, using
the theorem of T. S. Motzkin and E. G. Straus, *Maxima for graphs and a new proof of a theorem of
Turán*, Canadian Journal of Mathematics 17 (1965) (not read; unverified). -/
theorem sum_div_le_indepNum_mul_log (G : Digraph V) [DecidableRel G.Adj] {p : V → ℝ}
    (hp : ∀ v, 0 ≤ p v) {c : ℝ} (hc : 0 < c) :
    ∑ i, p i / (p i + G.inWeight p i + c) ≤
        G.toSimpleGraphInclusive.indepNum *
          Real.log (1 + (∑ i, p i) / (G.toSimpleGraphInclusive.indepNum * c)) ∧
      ∀ m : ℝ, 0 < m → ∑ i, p i ≤ m →
        ∑ i, p i / (p i / m + G.inWeight p i / m + c) ≤
          m * G.toSimpleGraphInclusive.indepNum *
            Real.log (1 + 1 / (G.toSimpleGraphInclusive.indepNum * c)) := by
  refine ⟨sum_div_le_log G hp hc, fun m hm hsm ↦ ?_⟩
  set α : ℝ := (G.toSimpleGraphInclusive.indepNum : ℝ) with hαdef
  have hα0 : 0 ≤ α := Nat.cast_nonneg _
  have hmc : 0 < m * c := mul_pos hm hc
  have h := sum_div_le_log G hp hmc
  have e : ∀ i, p i / (p i / m + G.inWeight p i / m + c) =
      m * (p i / (p i + G.inWeight p i + m * c)) := fun i ↦ by
    have hpos : 0 < p i + G.inWeight p i + m * c := by
      have := G.inWeight_nonneg hp i
      linarith [hp i]
    field_simp
  rw [sum_congr rfl fun i _ ↦ e i, ← mul_sum]
  have hs0 : 0 ≤ ∑ i, p i := sum_nonneg fun i _ ↦ hp i
  have hlog : Real.log (1 + (∑ i, p i) / (α * (m * c))) ≤ Real.log (1 + 1 / (α * c)) := by
    rcases hα0.eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · refine Real.log_le_log (by positivity) ?_
      have : (∑ i, p i) / (α * (m * c)) ≤ 1 / (α * c) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hpos hc]
      linarith
  calc m * ∑ i, p i / (p i + G.inWeight p i + m * c)
      ≤ m * (α * Real.log (1 + (∑ i, p i) / (α * (m * c)))) := mul_le_mul_of_nonneg_left h hm.le
    _ ≤ m * (α * Real.log (1 + 1 / (α * c))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hα0) hm.le
    _ = m * α * Real.log (1 + 1 / (α * c)) := by ring

/-- **Transitive tournament.** For a natural number $n$, the directed graph on the vertices $0,
\dots, n - 1$ with an arc $j \to i$ exactly when $j < i$; for $n = 0$ it has no vertex.

Source: introduced here as notation. -/
def transitiveTournament (n : ℕ) : Digraph (Fin n) where
  Adj j i := j < i

/-- **It can be decided whether two vertices of a transitive tournament are joined by an arc.** For
a natural number $n$ and vertices $j, i$ among $0, \dots, n - 1$, the arc $j \to i$ exists exactly
when $j < i$, which is decidable.

Source: introduced here as notation. -/
instance decidableRelTransitiveTournament (n : ℕ) : DecidableRel (transitiveTournament n).Adj :=
  fun j i ↦ inferInstanceAs (Decidable (j < i))

-- Any two vertices of the transitive tournament are joined by an arc.
private theorem indepNum_transitiveTournament_le (n : ℕ) :
    (transitiveTournament n).toSimpleGraphInclusive.indepNum ≤ 1 := by
  obtain ⟨s, hs⟩ := (transitiveTournament n).toSimpleGraphInclusive.exists_isNIndepSet_indepNum
  rw [← hs.card_eq, card_le_one]
  intro a ha b hb
  by_contra hab
  have hadj : (transitiveTournament n).toSimpleGraphInclusive.Adj a b := by
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, transitiveTournament]
    exact ⟨hab, lt_or_gt_of_ne hab⟩
  exact hs.isIndepSet (mem_coe.2 ha) (mem_coe.2 hb) hab hadj

-- The weight of the arcs into the vertex `i` of the transitive tournament.
private theorem inWeight_transitiveTournament (n : ℕ) (f : ℕ → ℝ) (i : Fin n) :
    (transitiveTournament n).inWeight (fun j ↦ f j) i = ∑ k ∈ range i, f k := by
  have h1 : (transitiveTournament n).inWeight (fun j ↦ f j) i =
      ∑ j : Fin n, if (j : ℕ) < i then f j else 0 := by
    rw [Digraph.inWeight, sum_filter]
    refine sum_congr rfl fun j _ ↦ if_congr ?_ rfl rfl
    simp only [transitiveTournament, Fin.lt_def]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun e ↦ by rw [e] at h; exact lt_irrefl _ h, h⟩⟩
  rw [h1, Fin.sum_univ_eq_sum_range (fun k ↦ if k < (i : ℕ) then f k else 0), ← sum_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_range]
  omega

-- The weight of the arcs into the vertex `i`, for geometric weights.
private theorem inWeight_geometric (n : ℕ) {r : ℝ} (c : ℝ) (hr : r ≠ 1) (i : Fin n) :
    (transitiveTournament n).inWeight (fun j ↦ c * (r - 1) * r ^ (j : ℕ)) i =
      c * (r ^ (i : ℕ) - 1) := by
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.2 hr
  rw [inWeight_transitiveTournament n (fun k ↦ c * (r - 1) * r ^ k) i, ← mul_sum, geom_sum_eq hr]
  field_simp

-- The sum of the geometric weights.
private theorem sum_geometric (n : ℕ) {r : ℝ} (c : ℝ) (hr : r ≠ 1) :
    ∑ i : Fin n, c * (r - 1) * r ^ (i : ℕ) = c * (r ^ n - 1) := by
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.2 hr
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ c * (r - 1) * r ^ k) n, ← mul_sum, geom_sum_eq hr]
  field_simp

-- With geometric weights every term is `1 - 1 / r`.
private theorem sum_div_geometric (n : ℕ) {r c : ℝ} (hr : 1 < r) (hc : 0 < c) :
    ∑ i : Fin n, c * (r - 1) * r ^ (i : ℕ) / (c * (r - 1) * r ^ (i : ℕ) +
      (transitiveTournament n).inWeight (fun j ↦ c * (r - 1) * r ^ (j : ℕ)) i + c) =
        n * (1 - 1 / r) := by
  have hr0 : 0 < r := by linarith
  have h : ∀ i : Fin n, c * (r - 1) * r ^ (i : ℕ) / (c * (r - 1) * r ^ (i : ℕ) +
      (transitiveTournament n).inWeight (fun j ↦ c * (r - 1) * r ^ (j : ℕ)) i + c) =
        1 - 1 / r := fun i ↦ by
    rw [inWeight_geometric n c hr.ne' i]
    have h1 : c * (r - 1) * r ^ (i : ℕ) + c * (r ^ (i : ℕ) - 1) + c = c * r ^ (i : ℕ) * r := by ring
    have : r ^ (i : ℕ) ≠ 0 := (pow_pos hr0 _).ne'
    rw [h1]
    field_simp
  rw [sum_congr rfl fun i _ ↦ h i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Sharpness over transitive tournaments with positive weights at each positive ratio of total
weight to exploration parameter.** For $n \ge 1$ let $T_n$ be the transitive tournament: its
vertices are $0, \dots, n - 1$, with an arc $j \to i$ whenever $j < i$. For $c > 0$ and positive
weights $p$ of total $s$ let $Q = \sum_i \frac{p_i}{p_i + P_i + c}$, where $P_i = \sum_{j < i} p_j$
is the weight of the vertices with an arc into $i$. Then:

1. the independence number of $T_n$ is $1$;
2. for $r > 1$ and the weights $p_i = c (r - 1) r^i$, $1 + s/c = r^n$, $Q = n (1 - 1/r)$ and
   $Q \le \log(1 + s/c) \le r\, Q$;
3. for every $x > 0$ and every $K < 1$ there are $n \ge 1$ and positive weights $p$ on $T_n$ with
   $s = x c$ and $Q > K \log(1 + x)$.

So for each value $x > 0$ of $s/c$, the bound $\log(1 + x)$ on $Q$ cannot be replaced by a smaller
number that is valid for all transitive tournaments with at least one vertex and all positive
weights with $s = x c$.

Source: derived here. -/
theorem observability_transitiveTournament {c : ℝ} (hc : 0 < c) :
    (∀ n : ℕ, (transitiveTournament (n + 1)).toSimpleGraphInclusive.indepNum = 1) ∧
    (∀ (n : ℕ) (r : ℝ), 1 < r →
      let p : Fin n → ℝ := fun i ↦ c * (r - 1) * r ^ (i : ℕ)
      let Q := ∑ i, p i / (p i + (transitiveTournament n).inWeight p i + c)
      1 + (∑ i, p i) / c = r ^ n ∧ Q = n * (1 - 1 / r) ∧
        Q ≤ Real.log (1 + (∑ i, p i) / c) ∧ Real.log (1 + (∑ i, p i) / c) ≤ r * Q) ∧
    ∀ x K : ℝ, 0 < x → K < 1 → ∃ (n : ℕ) (p : Fin (n + 1) → ℝ), (∀ i, 0 < p i) ∧
      ∑ i, p i = x * c ∧
      K * Real.log (1 + x) <
        ∑ i, p i / (p i + (transitiveTournament (n + 1)).inWeight p i + c) := by
  have key : ∀ (n : ℕ) (r : ℝ), 1 < r →
      1 + (∑ i : Fin n, c * (r - 1) * r ^ (i : ℕ)) / c = r ^ n ∧
        Real.log (r ^ n) ≤ r * (n * (1 - 1 / r)) := fun n r hr ↦ by
    have hr0 : 0 < r := by linarith
    refine ⟨?_, ?_⟩
    · rw [sum_geometric n c hr.ne']
      field_simp
      ring
    · have e : r * (n * (1 - 1 / r)) = n * (r - 1) := by
        field_simp
      rw [e, Real.log_pow]
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr0) (Nat.cast_nonneg n)
  refine ⟨fun n ↦ ?_, fun n r hr ↦ ?_, fun x K hx hK ↦ ?_⟩
  · refine le_antisymm (indepNum_transitiveTournament_le _) ?_
    have := (show (transitiveTournament (n + 1)).toSimpleGraphInclusive.IsIndepSet
      ({0} : Finset (Fin (n + 1))) by simp [SimpleGraph.IsIndepSet]).card_le_indepNum
    simpa using this
  · intro p Q
    have hr0 : 0 < r := by linarith
    have hQ : Q = n * (1 - 1 / r) := sum_div_geometric n hr hc
    obtain ⟨h1, h2⟩ := key n r hr
    refine ⟨h1, hQ, ?_, ?_⟩
    · rw [h1, hQ, Real.log_pow, one_div]
      exact mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hr0) (Nat.cast_nonneg n)
    · rw [h1, hQ]
      exact h2
  · have hL : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
    -- the ratio `r = (1 + x) ^ (1 / (n + 1))` tends to `1`
    have hlim : Filter.Tendsto (fun n : ℕ ↦ K * Real.exp (Real.log (1 + x) / ((n : ℝ) + 1)))
        Filter.atTop (nhds (K * Real.exp 0)) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ Real.log (1 + x) / ((n : ℝ) + 1)) Filter.atTop
          (nhds 0) := tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      exact ((Real.continuous_exp.tendsto 0).comp h0).const_mul K
    rw [Real.exp_zero, mul_one] at hlim
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hK)).exists
    set r := Real.exp (Real.log (1 + x) / ((n : ℝ) + 1)) with hrdef
    have hr : 1 < r := Real.one_lt_exp_iff.2 (by positivity)
    have hr0 : 0 < r := by linarith
    have hpow : r ^ (n + 1) = 1 + x := by
      rw [hrdef, ← Real.exp_nat_mul]
      push_cast
      rw [mul_div_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0), Real.exp_log (by linarith)]
    obtain ⟨h1, h2⟩ := key (n + 1) r hr
    rw [hpow] at h1 h2
    refine ⟨n, fun i ↦ c * (r - 1) * r ^ (i : ℕ),
      fun i ↦ mul_pos (mul_pos hc (by linarith)) (pow_pos hr0 _), ?_, ?_⟩
    · rw [sum_geometric (n + 1) c hr.ne', hpow]
      ring
    · rw [sum_div_geometric (n + 1) hr hc]
      have hQ : 0 < ((n + 1 : ℕ) : ℝ) * (1 - 1 / r) := by
        have : 1 / r < 1 := (div_lt_one hr0).2 hr
        have : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        exact mul_pos this (by linarith)
      rcases le_or_gt K 0 with h0 | h0
      · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg h0 hL.le) hQ
      · calc K * Real.log (1 + x) ≤ K * (r * (((n + 1 : ℕ) : ℝ) * (1 - 1 / r))) :=
              mul_le_mul_of_nonneg_left h2 h0.le
          _ = K * r * (((n + 1 : ℕ) : ℝ) * (1 - 1 / r)) := by ring
          _ < 1 * (((n + 1 : ℕ) : ℝ) * (1 - 1 / r)) := mul_lt_mul_of_pos_right hn hQ
          _ = _ := one_mul _

end Digraph
