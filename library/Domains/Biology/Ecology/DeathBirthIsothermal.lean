/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.DeathBirthWeakSelection
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Domains.Biology.Ecology.IsothermalEffectiveDegree
import MathlibExt.Analysis.Calculus.DerivSignNearPoint
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The weak-selection isothermal theorem for death-Birth updating

A weighted graph on `N` vertices is given by a real matrix `W` with `w_ij = W i j`. It is
*isothermal* when all its vertices have the same weighted degree `w_i = ∑_j w_ij`. Let `N ≥ 2` and
let `W` be the weight matrix of a connected weighted undirected graph without self-loops
(`w_ij = w_ji ≥ 0`, `w_ii = 0`, and the edges of positive weight form a connected graph) that is
isothermal. Then the effective population size `N_eff = ∑_i π_i τ_i` of `DeathBirthWeakSelection`,
computed from any solution of the coalescence-time equations, is `N`, and the death-Birth fixation
probabilities `ρ(1 + δ)` of the graph and of the complete graph `K_N` agree to first order in `δ`;
here `π_i` are the relative weighted degrees and `τ_i` the remeeting times. For `N ≥ 2`, a family
`W_ε` with entries differentiable at `ε = 0` and symmetric for `ε` near `0`, where `W_0` has
nonnegative entries, its edges of positive weight form a connected graph and its weighted degrees
are equal, and solutions `τ(ε)` of the coalescence-time equations of `W_ε` for `ε` near `0`, the
derivative of `N_eff` at `0` is `-∑_i τ_i(0) π_i'(0)`.

## Main definitions

* `IsIsothermal`: all vertices have the same weighted degree.

## Main results

* `isIsothermal_iff_statDist_eq`: for a real `N × N` matrix whose weighted degrees have a nonzero
  sum, isothermal means `π_i = 1/N` for every vertex.
* `sum_statDist_sq_mul_remeetingTime`: Kac's formula `∑_i π_i² τ_i = 1`, for a symmetric real
  matrix on `N ≥ 1` vertices with positive weighted degrees and any solution `τ` of the
  coalescence-time equations.
* `effectivePopSize_eq_of_isIsothermal`: under the same hypotheses, an isothermal matrix has
  `N_eff = N`.
* `fixationProb_weakSelection_of_isIsothermal`: the weak-selection isothermal theorem: for the
  weight matrix of a connected weighted undirected isothermal graph without self-loops on `N ≥ 2`
  vertices, `N_eff = N` for every solution of the coalescence-time equations, and
  `ρ_G(1 + δ) = ρ_{K_N}(1 + δ) + O(δ²)` as `δ → 0`.
* `hasDerivAt_effectivePopSize_of_isIsothermal`: for the family `W_ε` and solutions `τ(ε)`
  described above (`N ≥ 2`), the derivative of `N_eff` at `0` is `-∑_i τ_i(0) π_i'(0)`, and
  `N_eff > N` for all small `ε > 0` when that derivative is positive.
* `isIsothermal_adjMatrix_of_isRegularOfDegree`, `isIsothermal_adjMatrix_cycleGraph`: the adjacency
  matrix of a regular simple graph on a finite vertex set is isothermal, and so is that of the cycle
  `SimpleGraph.cycleGraph N`, for every `N`; `fromRel_pos_adjMatrix`: for every simple graph, the
  graph whose edges are the pairs of distinct vertices with a positive entry of its adjacency matrix
  is the graph itself.

## Implementation notes

The complete graph `K_N` and the cycle `C_N` are Mathlib's `SimpleGraph.completeGraph (Fin N)` and
`SimpleGraph.cycleGraph N`, with unit weights given by their adjacency matrices.

## References

* [B. Allen, C. Sample, R. Jencks, J. Withers, P. Steinhagen, L. Brizuela, J. Kolodny, D. Parke,
  G. Lippner and Y. A. Dementieva, *Transient amplifiers of selection and reducers of fixation for
  death-Birth updating on graphs* (Methods, Eq. (7); Results, "Weak-selection Isothermal Theorem",
  Eqs. (11) and (12), and "Generating amplifiers of weak selection",
  Eq. (13))][allen2020transient] (not read; unverified)
-/

@[expose] public section

namespace Domains.Biology.Ecology.DeathBirthIsothermal

open Finset Filter Topology Asymptotics
open Domains.Biology.Ecology.DeathBirthMoran (fixationProb)
open Domains.Biology.Ecology.DeathBirthWeakSelection

/-! ### Isothermal weight matrices -/

/-- **Isothermal weight matrix.** A real matrix $W$ on a finite vertex set $V$, with entries
$w_{ij}$, is isothermal when all vertices have the same weighted degree $w_i = \sum_k w_{ik}$:
$w_i = w_j$ for all vertices $i$ and $j$. In the source $W$ is the weight matrix of a connected
weighted undirected graph without self-loops ($w_{ij} = w_{ji} \ge 0$ and $w_{ii} = 0$)
(not read; unverified); the definition applies to every real matrix.

Source: [B. Allen et al., *Transient amplifiers of selection and reducers of fixation for
death-Birth updating on graphs* (Methods, "Model"; Results, "Weak-selection Isothermal Theorem",
first paragraph)][allen2020transient] (not read; unverified). -/
def IsIsothermal {V : Type*} [Fintype V] (W : Matrix V V ℝ) : Prop :=
  ∀ i j, ∑ k, W i k = ∑ k, W j k

variable {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}

/-- **Isothermal means uniform relative weighted degrees.** Let $W$ be a real $N \times N$ matrix
whose weighted degrees $w_i = \sum_j w_{ij}$ have a nonzero sum. Then $W$ is isothermal (all $w_i$
are equal) if and only if the relative weighted degrees $\pi_i = w_i / \sum_j w_j$ all equal
$1/N$.

Source: [B. Allen et al., *Transient amplifiers of selection and reducers of fixation for
death-Birth updating on graphs* (Results, "Weak-selection Isothermal Theorem", first
paragraph)][allen2020transient] (not read; unverified), stated there for connected weighted
undirected graphs; derived here. -/
theorem isIsothermal_iff_statDist_eq (hW : ∑ j, vertexWeight W j ≠ 0) :
    IsIsothermal W ↔ ∀ i, statDist W i = 1 / N := by
  constructor
  · intro hiso i
    have hsum : ∑ j, vertexWeight W j = N * vertexWeight W i := by
      rw [show ∑ j, vertexWeight W j = ∑ _j : Fin N, vertexWeight W i from
        sum_congr rfl fun j _ => hiso j i]
      simp
    rw [hsum] at hW
    have hw : vertexWeight W i ≠ 0 := right_ne_zero_of_mul hW
    have hN : (N : ℝ) ≠ 0 := left_ne_zero_of_mul hW
    unfold statDist
    rw [hsum]
    field_simp
  · intro h i j
    have hw (k : Fin N) : vertexWeight W k = (∑ l, vertexWeight W l) / N := by
      have := h k
      unfold statDist at this
      rw [div_eq_iff hW] at this
      rw [this]
      ring
    exact (hw i).trans (hw j).symm

/-! ### Kac's formula and the effective population size -/

/-- **Kac's formula for the remeeting times.** Let $W$ be a symmetric real matrix on $N \ge 1$
vertices whose weighted degrees $w_i = \sum_j w_{ij}$ are positive, and let $\tau$ solve the
coalescence-time equations $\tau_{ii} = 0$ and
$\tau_{ij} = 1 + \tfrac12 \sum_k (p_{ik} \tau_{jk} + p_{jk} \tau_{ik})$ for $i \ne j$, where
$p_{ij} = w_{ij} / w_i$. Then the remeeting times $\tau_i = 1 + \sum_j p_{ij} \tau_{ij}$ satisfy
$\sum_i \pi_i^2 \tau_i = 1$, where $\pi_i = w_i / \sum_j w_j$.

Source: [B. Allen et al., *Transient amplifiers of selection and reducers of fixation for
death-Birth updating on graphs* (Methods, "Coalescing random walks",
Eqs. (5)–(7))][allen2020transient] (not read; unverified), stated there for connected weighted
undirected graphs without self-loops; derived here. -/
theorem sum_statDist_sq_mul_remeetingTime (hN : 0 < N) (hsymm : W.IsSymm)
    (hpos : ∀ i, 0 < vertexWeight W i) {τ : Fin N → Fin N → ℝ} (hτ : IsCoalescenceTime W τ) :
    ∑ i, statDist W i ^ 2 * remeetingTime W τ i = 1 := by
  have hS : 0 < ∑ j, vertexWeight W j :=
    sum_pos (fun j _ => hpos j) ⟨⟨0, hN⟩, mem_univ _⟩
  have hsum : ∑ i, statDist W i = 1 := by
    unfold statDist
    rw [← sum_div, div_self hS.ne']
  have hstat := sum_statDist_mul_transProb hsymm hpos
  -- the coalescence-time equations with their defect `-(τ_i - 1)` on the diagonal
  have hdef (i j : Fin N) :
      τ i j - (∑ k, (transProb W i k * τ j k + transProb W j k * τ i k)) / 2 =
        1 - if i = j then remeetingTime W τ i else 0 := by
    split_ifs with hij
    · subst hij
      have h2 : ∑ k, (transProb W i k * τ i k + transProb W i k * τ i k) =
          2 * ∑ k, transProb W i k * τ i k := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by ring
      rw [hτ.1 i, h2, remeetingTime]
      ring
    · rw [hτ.2 i j hij]
      ring
  set T := ∑ i, ∑ j, statDist W i * statDist W j * τ i j with hT
  -- each half of the averaged step reproduces `T`, by stationarity of `π`
  have h1 : ∑ i, ∑ j, statDist W i * statDist W j * ∑ k, transProb W i k * τ j k = T := by
    calc ∑ i, ∑ j, statDist W i * statDist W j * ∑ k, transProb W i k * τ j k
        = ∑ j, ∑ k, statDist W j * τ j k * ∑ i, statDist W i * transProb W i k := by
          simp only [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
      _ = T := by
          simp only [hstat, hT]
          exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  have h2 : ∑ i, ∑ j, statDist W i * statDist W j * ∑ k, transProb W j k * τ i k = T := by
    calc ∑ i, ∑ j, statDist W i * statDist W j * ∑ k, transProb W j k * τ i k
        = ∑ i, ∑ k, statDist W i * τ i k * ∑ j, statDist W j * transProb W j k := by
          refine sum_congr rfl fun i _ => ?_
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
      _ = T := by
          simp only [hstat, hT]
          exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have hL : ∑ i, ∑ j, statDist W i * statDist W j *
      (τ i j - (∑ k, (transProb W i k * τ j k + transProb W j k * τ i k)) / 2) = 0 := by
    have hsplit (i j : Fin N) : statDist W i * statDist W j *
        (τ i j - (∑ k, (transProb W i k * τ j k + transProb W j k * τ i k)) / 2) =
          statDist W i * statDist W j * τ i j -
            (statDist W i * statDist W j * ∑ k, transProb W i k * τ j k) / 2 -
            (statDist W i * statDist W j * ∑ k, transProb W j k * τ i k) / 2 := by
      rw [sum_add_distrib]
      ring
    simp only [hsplit, sum_sub_distrib, ← sum_div, h1, h2, hT]
    ring
  have hR : ∑ i, ∑ j, statDist W i * statDist W j *
      (1 - if i = j then remeetingTime W τ i else 0) =
        1 - ∑ i, statDist W i ^ 2 * remeetingTime W τ i := by
    have hsplit (i j : Fin N) : statDist W i * statDist W j *
        (1 - if i = j then remeetingTime W τ i else 0) =
          statDist W i * statDist W j -
            if i = j then statDist W i ^ 2 * remeetingTime W τ i else 0 := by
      split_ifs with hij
      · subst hij
        ring
      · ring
    simp only [hsplit, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum, ← sum_mul,
      hsum, one_mul]
  simp only [hdef] at hL
  linarith

/-- **The effective population size of an isothermal graph is its size.** Let $W$ be a symmetric
real matrix on $N \ge 1$ vertices with positive and equal weighted degrees $w_i = \sum_j w_{ij}$,
and let $\tau$ solve the coalescence-time equations
($\tau_{ii} = 0$, $\tau_{ij} = 1 + \tfrac12 \sum_k (p_{ik} \tau_{jk} + p_{jk} \tau_{ik})$ for
$i \ne j$, with $p_{ij} = w_{ij} / w_i$). Then
$N_{\mathrm{eff}} = \sum_i \pi_i \tau_i = N$, where $\pi_i = w_i / \sum_j w_j$ and
$\tau_i = 1 + \sum_j p_{ij} \tau_{ij}$.

Source: [B. Allen et al., *Transient amplifiers of selection and reducers of fixation for
death-Birth updating on graphs* (Methods, "Coalescing random walks", Eqs. (5) and (6); Results,
"Fixation probability under weak selection", Eq. (9), and "Weak-selection Isothermal Theorem",
Eq. (11))][allen2020transient] (not read; unverified), stated there for connected weighted
undirected graphs without self-loops; derived here. -/
theorem effectivePopSize_eq_of_isIsothermal (hN : 0 < N) (hsymm : W.IsSymm)
    (hpos : ∀ i, 0 < vertexWeight W i) (hiso : IsIsothermal W) {τ : Fin N → Fin N → ℝ}
    (hτ : IsCoalescenceTime W τ) : effectivePopSize W τ = N := by
  have hS : ∑ j, vertexWeight W j ≠ 0 :=
    (sum_pos (fun j _ => hpos j) ⟨⟨0, hN⟩, mem_univ _⟩).ne'
  have hπ := (isIsothermal_iff_statDist_eq hS).1 hiso
  have hkac := sum_statDist_sq_mul_remeetingTime hN hsymm hpos hτ
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [hπ, ← mul_sum] at hkac
  unfold effectivePopSize
  simp only [hπ, ← mul_sum]
  field_simp at hkac ⊢
  linarith

/-! ### Graphs with unit weights -/

/-- **The positive weights of an adjacency matrix.** For a simple graph $G$, the graph whose
edges are the pairs $\{i, j\}$ with $i \ne j$ and $w_{ij} > 0$ or $w_{ji} > 0$, where $w$ is the
adjacency matrix of $G$ ($w_{ij} = 1$ when $i$ and $j$ are adjacent and $w_{ij} = 0$ otherwise),
is $G$ itself.

Source: derived here. -/
theorem fromRel_pos_adjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph.fromRel (fun i j => (0 : ℝ) < G.adjMatrix ℝ i j) = G := by
  have hpos (i j : V) : (0 : ℝ) < G.adjMatrix ℝ i j ↔ G.Adj i j := by
    by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]
  ext i j
  rw [SimpleGraph.fromRel_adj, hpos, hpos, G.adj_comm j i, or_self]
  exact ⟨And.right, fun h => ⟨G.ne_of_adj h, h⟩⟩

/-- **Regular graphs are isothermal.** Let $G$ be a simple graph on a finite vertex set in which
every vertex has degree $d$. Then its adjacency matrix, with $w_{ij} = 1$ when $i$ and $j$ are
adjacent and $w_{ij} = 0$ otherwise, is isothermal: all its vertices have the same weighted degree.

Source: corollary of Mathlib's `SimpleGraph.adjMatrix_mulVec_const_apply_of_regular`. -/
theorem isIsothermal_adjMatrix_of_isRegularOfDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hG : G.IsRegularOfDegree d) : IsIsothermal (G.adjMatrix ℝ) := by
  intro i j
  have hi := SimpleGraph.adjMatrix_mulVec_const_apply_of_regular (α := ℝ) (a := 1) hG (v := i)
  have hj := SimpleGraph.adjMatrix_mulVec_const_apply_of_regular (α := ℝ) (a := 1) hG (v := j)
  simp only [Matrix.mulVec, dotProduct, Function.const_apply, mul_one] at hi hj
  rw [hi, hj]

/-- **The cycle is isothermal.** For every $N$, let $C_N$ be the cycle on the vertices
$0, \dots, N - 1$ with unit weights: for $N \ge 2$ the vertices $i$ and $i \pm 1 \bmod N$ are
joined by edges of weight $1$, and for $N \le 1$ there are no edges. Then all vertices of $C_N$
have the same weighted degree: its adjacency matrix is isothermal.

Source: [B. Allen et al., *Transient amplifiers of selection and reducers of fixation for
death-Birth updating on graphs* (Results, "Weak-selection Isothermal Theorem", first
paragraph)][allen2020transient] (not read; unverified); derived here. -/
theorem isIsothermal_adjMatrix_cycleGraph (N : ℕ) :
    IsIsothermal ((SimpleGraph.cycleGraph N).adjMatrix ℝ) :=
  match N with
  | 0 => fun i => i.elim0
  | 1 => fun i j => by rw [Subsingleton.elim i j]
  | 2 => by
    refine isIsothermal_adjMatrix_of_isRegularOfDegree (d := 1) _ fun v => ?_
    rw [SimpleGraph.cycleGraph_degree_two_le]
    fin_cases v <;> decide
  | n + 3 => isIsothermal_adjMatrix_of_isRegularOfDegree _ fun _ =>
      SimpleGraph.cycleGraph_degree_three_le

/-! ### The weak-selection isothermal theorem -/

-- On a connected isothermal graph the coalescence-time equations have a solution: they are the
-- equations of `IsothermalEffectiveDegree` for the symmetric stochastic matrix `p_ij = w_ij / w`.
private theorem exists_isCoalescenceTime_of_isIsothermal (hN : 2 ≤ N) (hW : ∀ i j, 0 ≤ W i j)
    (hsymm : W.IsSymm) (hconn : (SimpleGraph.fromRel fun i j => 0 < W i j).Connected)
    (hiso : IsIsothermal W) : ∃ τ, IsCoalescenceTime W τ := by
  have hpos := vertexWeight_pos hN hW hsymm hconn
  set P : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => transProb W i j with hP
  have hPnonneg : ∀ i j, 0 ≤ P i j := fun i j => div_nonneg (hW i j) (hpos i).le
  have hPsymm : P.IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [hP, Matrix.of_apply, transProb]
    rw [hsymm.apply i j]
    exact congrArg (W i j / ·) (hiso j i)
  have hProw : ∀ i, ∑ j, P i j = 1 := fun i => by
    simp only [hP, Matrix.of_apply, transProb, ← sum_div]
    exact div_self (hpos i).ne'
  have hPconn : (SimpleGraph.fromRel fun i j => 0 < P i j).Connected := by
    have hrel : (SimpleGraph.fromRel fun i j => 0 < P i j) =
        SimpleGraph.fromRel fun i j => 0 < W i j := by
      ext i j
      simp only [SimpleGraph.fromRel_adj, hP, Matrix.of_apply, transProb,
        div_pos_iff_of_pos_right (hpos i), div_pos_iff_of_pos_right (hpos j)]
    rwa [hrel]
  obtain ⟨τ, hτ, -⟩ := IsothermalEffectiveDegree.effectiveDegree.existsUnique_isCoalescenceTime
    hPnonneg hPsymm hProw hPconn
  exact ⟨τ, hτ⟩

/-- **Weak-selection isothermal theorem for death-Birth updating.** Let $G$ be a connected
weighted undirected graph on $N \ge 2$ vertices without self-loops: a real $N \times N$ matrix $W$
with $w_{ij} = w_{ji} \ge 0$ and $w_{ii} = 0$ whose edges of positive weight form a connected
graph. Suppose $G$ is isothermal: all weighted degrees $w_i = \sum_j w_{ij}$ are equal. Then

* for every solution $\tau$ of the coalescence-time equations ($\tau_{ii} = 0$ and
  $\tau_{ij} = 1 + \tfrac12 \sum_k (p_{ik} \tau_{jk} + p_{jk} \tau_{ik})$ for $i \ne j$, with
  $p_{ij} = w_{ij} / w_i$), the effective population size is
  $N_{\mathrm{eff}} = \sum_i \pi_i \tau_i = N$, where $\pi_i = w_i / \sum_j w_j$ and
  $\tau_i = 1 + \sum_j p_{ij} \tau_{ij}$; in the source's terms, $G$ is neither an amplifier
  ($N_{\mathrm{eff}} > N$) nor a suppressor ($N_{\mathrm{eff}} < N$) of weak selection
  (not read; unverified);
* $\rho_G(1 + \delta) = \rho_{K_N}(1 + \delta) + O(\delta^2)$ as $\delta \to 0$, where
  $\rho_G(r)$ is the probability that a single mutant of fitness $r$, placed at a uniformly random
  vertex of $G$, reaches fixation under death-Birth updating, and $\rho_{K_N}(r)$ is the same
  probability on the complete graph $K_N$ with unit weights. That is, the graphs of $\rho_G$ and
  $\rho_{K_N}$ are tangent at $r = 1$.

Source: [B. Allen et al., *Transient amplifiers of selection and reducers of fixation for
death-Birth updating on graphs* (Methods, "Model" and "Coalescing random walks", Eqs. (5) and
(6); Results, "Fixation probability under weak selection", Eq. (9) and the definition of
amplifiers and suppressors of weak selection; "Weak-selection Isothermal Theorem", Eqs. (11) and
(12), the theorem between them and the paragraph after
Eq. (12))][allen2020transient] (not read; unverified); derived here. -/
theorem fixationProb_weakSelection_of_isIsothermal (hN : 2 ≤ N) (W : Matrix (Fin N) (Fin N) ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hsymm : W.IsSymm) (hloop : ∀ i, W i i = 0)
    (hconn : (SimpleGraph.fromRel fun i j => 0 < W i j).Connected) (hiso : IsIsothermal W) :
    (∀ τ, IsCoalescenceTime W τ → effectivePopSize W τ = N) ∧
      (fun δ => fixationProb W (1 + δ) -
        fixationProb ((SimpleGraph.completeGraph (Fin N)).adjMatrix ℝ) (1 + δ)) =O[𝓝 0]
        fun δ => δ ^ 2 := by
  have hN0 : 0 < N := by omega
  have hNeff : ∀ τ, IsCoalescenceTime W τ → effectivePopSize W τ = N := fun τ hτ =>
    effectivePopSize_eq_of_isIsothermal hN0 hsymm (vertexWeight_pos hN hW hsymm hconn) hiso hτ
  refine ⟨hNeff, ?_⟩
  set K := (SimpleGraph.completeGraph (Fin N)).adjMatrix ℝ with hK
  have hKnonneg : ∀ i j, 0 ≤ K i j := fun i j => by
    by_cases h : i = j <;> simp [hK, h]
  have hKsymm : K.IsSymm := SimpleGraph.isSymm_adjMatrix _
  have hKloop : ∀ i, K i i = 0 := fun i => by simp [hK]
  have hKconn : (SimpleGraph.fromRel fun i j => 0 < K i j).Connected := by
    have : Nonempty (Fin N) := ⟨⟨0, hN0⟩⟩
    rw [hK, fromRel_pos_adjMatrix]
    exact SimpleGraph.connected_top
  have hKiso : IsIsothermal K :=
    isIsothermal_adjMatrix_of_isRegularOfDegree _ SimpleGraph.IsRegularOfDegree.top
  obtain ⟨τ, hτ⟩ := exists_isCoalescenceTime_of_isIsothermal hN hW hsymm hconn hiso
  obtain ⟨σ, hσ⟩ := exists_isCoalescenceTime_of_isIsothermal hN hKnonneg hKsymm hKconn hKiso
  have hG := (fixationProb_weakSelection hN W hW hsymm hloop hconn τ hτ).1
  have hC := (fixationProb_weakSelection hN K hKnonneg hKsymm hKloop hKconn σ hσ).1
  rw [hNeff τ hτ] at hG
  rw [effectivePopSize_eq_of_isIsothermal hN0 hKsymm (vertexWeight_pos hN hKnonneg hKsymm hKconn)
    hKiso hσ] at hC
  exact (hG.sub hC).congr_left fun δ => by ring

/-! ### Perturbations of an isothermal graph -/

-- The coalescence-time equations of `W` are the linear system `L_W τ = b` on `Fin N → Fin N → ℝ`,
-- with `(L_W τ)_ij = τ_ij - [i ≠ j] ½ ∑_k (p_ik τ_jk + p_jk τ_ik)` and `b_ij = [i ≠ j]`. Uniqueness
-- of the solution at `ε = 0` makes `L_{W_0}` invertible, so near `0` the solutions are
-- `τ(ε) = L_{W_ε}⁻¹ b`, differentiable at `0` because inversion is differentiable on the units of
-- the Banach algebra of operators. Kac's formula holds for every `ε` near `0`, so the derivative of
-- `∑_i π_i² τ_i` vanishes at `0`; with `π_i(0) = 1/N` this eliminates the derivatives of the
-- remeeting times from that of `N_eff = ∑_i π_i τ_i`.

-- The evaluation `τ ↦ τ_jk` on pair functions. It is the same two-projection functional as the
-- private `entryForm` of `Domains/Biology/Epidemiology/CommutingMetapopulationSIR.lean` and the
-- public `ajCoord` of `MathlibExt/Probability/Statistics/Survival/ProcessAsymptotics.lean`; that
-- module is not imported here because of the size of its import closure.
private noncomputable def evalPair (j k : Fin N) : (Fin N → Fin N → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) k).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Fin N → ℝ) j)

-- The part of one step of the pair walk carried by the edge `(a, k)`: off the diagonal,
-- `τ ↦ ½ ([i = a] τ_jk + [j = a] τ_ik)`.
private noncomputable def pairStep (a k : Fin N) :
    (Fin N → Fin N → ℝ) →L[ℝ] (Fin N → Fin N → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    if i = j then 0 else (1 / 2 : ℝ) •
      ((if i = a then evalPair j k else 0) + if j = a then evalPair i k else 0)

private theorem pairStep_apply (a k : Fin N) (τ : Fin N → Fin N → ℝ) (i j : Fin N) :
    pairStep a k τ i j = if i = j then 0 else
      ((if i = a then τ j k else 0) + if j = a then τ i k else 0) / 2 := by
  simp only [pairStep, ContinuousLinearMap.pi_apply]
  split_ifs <;> simp [evalPair] <;> ring

-- The operator `L_W` of the coalescence-time equations `L_W τ = b`.
private noncomputable def pairOperator (W : Matrix (Fin N) (Fin N) ℝ) :
    (Fin N → Fin N → ℝ) →L[ℝ] (Fin N → Fin N → ℝ) :=
  1 - ∑ a, ∑ k, transProb W a k • pairStep a k

private theorem pairOperator_apply (W : Matrix (Fin N) (Fin N) ℝ) (τ : Fin N → Fin N → ℝ)
    (i j : Fin N) :
    pairOperator W τ i j = τ i j -
      if i = j then 0 else (∑ k, (transProb W i k * τ j k + transProb W j k * τ i k)) / 2 := by
  simp only [pairOperator, sub_apply, one_apply_eq_self, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pairStep_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ite_false]
    congr 1
    have e1 : ∑ a, ∑ k, transProb W a k * (if i = a then τ j k else 0) =
        ∑ k, transProb W i k * τ j k := by
      rw [Finset.sum_eq_single i (fun a _ hai => by simp [Ne.symm hai]) (by simp)]
      simp
    have e2 : ∑ a, ∑ k, transProb W a k * (if j = a then τ i k else 0) =
        ∑ k, transProb W j k * τ i k := by
      rw [Finset.sum_eq_single j (fun a _ haj => by simp [Ne.symm haj]) (by simp)]
      simp
    rw [sum_add_distrib, ← e1, ← e2, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib, sum_div]
    exact sum_congr rfl fun k _ => by ring

private theorem isCoalescenceTime_iff_pairOperator (W : Matrix (Fin N) (Fin N) ℝ)
    (τ : Fin N → Fin N → ℝ) :
    IsCoalescenceTime W τ ↔ pairOperator W τ = fun i j => if i = j then (0 : ℝ) else 1 := by
  constructor
  · rintro ⟨hdiag, hoff⟩
    funext i j
    rw [pairOperator_apply]
    by_cases hij : i = j
    · subst hij
      simp [hdiag]
    · simp only [hij, ite_false]
      rw [hoff i j hij]
      ring
  · intro h
    have h' (i j : Fin N) := congrFun (congrFun h i) j
    refine ⟨fun i => by simpa [pairOperator_apply] using h' i i, fun i j hij => ?_⟩
    have := h' i j
    rw [pairOperator_apply] at this
    simp only [hij, ite_false] at this
    linarith

-- When the coalescence-time equations have a solution, uniqueness makes `L_W` invertible.
private theorem isUnit_pairOperator (hN : 2 ≤ N) (hW : ∀ i j, 0 ≤ W i j) (hsymm : W.IsSymm)
    (hconn : (SimpleGraph.fromRel fun i j => 0 < W i j).Connected) {τ : Fin N → Fin N → ℝ}
    (hτ : IsCoalescenceTime W τ) : IsUnit (pairOperator W) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hinj : Function.Injective (pairOperator W) := by
    intro σ₁ σ₂ h
    have hsol : IsCoalescenceTime W (τ + (σ₁ - σ₂)) := by
      rw [isCoalescenceTime_iff_pairOperator, map_add, map_sub, h, sub_self, add_zero,
        ← isCoalescenceTime_iff_pairOperator]
      exact hτ
    have h0 : σ₁ - σ₂ = 0 := by
      simpa using congrArg (· - τ) (isCoalescenceTime_unique hN hW hsymm hconn hsol hτ)
    exact sub_eq_zero.mp h0
  exact ⟨hinj, LinearMap.injective_iff_surjective (f := (pairOperator W).toLinearMap).mp hinj⟩

private theorem differentiableAt_pairOperator {W : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hp : ∀ a k, DifferentiableAt ℝ (fun ε => transProb (W ε) a k) 0) :
    DifferentiableAt ℝ (fun ε => pairOperator (W ε)) 0 := by
  unfold pairOperator
  exact (differentiableAt_const _).sub
    (DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun k _ => (hp a k).smul_const _)

/-- **Perturbing an isothermal graph.** Let $N \ge 2$ and let $\epsilon \mapsto W_\epsilon$ be a
family of real $N \times N$ matrices whose entries $w_{ij}(\epsilon)$ are differentiable at
$\epsilon = 0$, such that $W_\epsilon$ is symmetric for all $\epsilon$ near $0$ and $W_0$ is the
weight matrix of a connected isothermal weighted graph: $w_{ij}(0) \ge 0$, the edges of positive
weight form a connected graph, and all weighted degrees $w_i(0) = \sum_j w_{ij}(0)$ are equal.
Let $\tau(\epsilon)$ solve the coalescence-time equations of $W_\epsilon$ for all $\epsilon$ near
$0$: $\tau_{ii} = 0$ and $\tau_{ij} = 1 + \tfrac12 \sum_k (p_{ik} \tau_{jk} + p_{jk} \tau_{ik})$
for $i \ne j$, with $p_{ij} = w_{ij} / w_i$ and $w_i = \sum_j w_{ij}$, all taken at $\epsilon$.
Write $\pi_i(\epsilon) = w_i(\epsilon) / \sum_j w_j(\epsilon)$ for the relative weighted degrees,
$\tau_i(\epsilon) = 1 + \sum_j p_{ij}(\epsilon) \tau_{ij}(\epsilon)$ for the remeeting times and
$N_{\mathrm{eff}}(\epsilon) = \sum_i \pi_i(\epsilon) \tau_i(\epsilon)$ for the effective population
size of $W_\epsilon$, and $\pi_i'(0)$ for the derivative of $\pi_i$ at $0$. Then

* $N_{\mathrm{eff}}$ is differentiable at $0$, with derivative
  $-\sum_i \tau_i(0) \, \pi_i'(0)$;
* if this derivative is positive, then $N_{\mathrm{eff}}(\epsilon) > N$ for all small enough
  $\epsilon > 0$, which is the source's definition of an amplifier of weak selection when
  $W_\epsilon$ is a connected weighted undirected graph without self-loops (nonnegative weights,
  zero diagonal) (not read; unverified).

Source: [B. Allen et al., *Transient amplifiers of selection and reducers of fixation for
death-Birth updating on graphs* (Methods, "Model" and "Coalescing random walks", Eqs. (5) and
(6); Results, "Fixation probability under weak selection", Eq. (9) and the definition of
amplifiers of weak selection, and "Generating amplifiers of weak selection", Eq. (13) and the
paragraphs around it)][allen2020transient] (not read; unverified), stated there for a family of
weighted graphs that is isothermal at $\epsilon = 0$; derived here. -/
theorem hasDerivAt_effectivePopSize_of_isIsothermal (hN : 2 ≤ N)
    (W : ℝ → Matrix (Fin N) (Fin N) ℝ) (τ : ℝ → Fin N → Fin N → ℝ)
    (hdiff : ∀ i j, DifferentiableAt ℝ (fun ε => W ε i j) 0)
    (hsymm : ∀ᶠ ε in 𝓝 0, (W ε).IsSymm) (hW : ∀ i j, 0 ≤ W 0 i j)
    (hconn : (SimpleGraph.fromRel fun i j => 0 < W 0 i j).Connected)
    (hiso : IsIsothermal (W 0)) (hτ : ∀ᶠ ε in 𝓝 0, IsCoalescenceTime (W ε) (τ ε)) :
    HasDerivAt (fun ε => effectivePopSize (W ε) (τ ε))
        (-∑ i, remeetingTime (W 0) (τ 0) i * deriv (fun ε => statDist (W ε) i) 0) 0 ∧
      (0 < -∑ i, remeetingTime (W 0) (τ 0) i * deriv (fun ε => statDist (W ε) i) 0 →
        ∀ᶠ ε in 𝓝[>] 0, (N : ℝ) < effectivePopSize (W ε) (τ ε)) := by
  have hN0 : 0 < N := by omega
  have hsymm0 : (W 0).IsSymm := hsymm.self_of_nhds
  have hτ0 : IsCoalescenceTime (W 0) (τ 0) := hτ.self_of_nhds
  have hpos0 := vertexWeight_pos hN hW hsymm0 hconn
  -- the weighted degrees, the walk and the relative weighted degrees are differentiable
  have hdw (i : Fin N) : DifferentiableAt ℝ (fun ε => vertexWeight (W ε) i) 0 := by
    unfold vertexWeight
    exact DifferentiableAt.fun_sum fun j _ => hdiff i j
  have hS0 : ∑ j, vertexWeight (W 0) j ≠ 0 :=
    (sum_pos (fun j _ => hpos0 j) ⟨⟨0, hN0⟩, mem_univ _⟩).ne'
  have hdp (i k : Fin N) : DifferentiableAt ℝ (fun ε => transProb (W ε) i k) 0 :=
    (hdiff i k).div (hdw i) (hpos0 i).ne'
  have hdπ (i : Fin N) : DifferentiableAt ℝ (fun ε => statDist (W ε) i) 0 :=
    (hdw i).div (DifferentiableAt.fun_sum fun j _ => hdw j) hS0
  -- the coalescence times are differentiable: near `0` they are `L_ε⁻¹ b`
  have hL := differentiableAt_pairOperator hdp
  have hunit := isUnit_pairOperator hN hW hsymm0 hconn hτ0
  have hinv : DifferentiableAt ℝ (fun ε => Ring.inverse (pairOperator (W ε))
      (fun i j => if i = j then (0 : ℝ) else 1)) 0 :=
    (hL.inverse hunit).clm_apply (differentiableAt_const _)
  have hev : ∀ᶠ ε in 𝓝 0, IsUnit (pairOperator (W ε)) :=
    hL.continuousAt.eventually_mem (Units.isOpen.mem_nhds hunit)
  have heq : (fun ε => Ring.inverse (pairOperator (W ε))
      (fun i j => if i = j then (0 : ℝ) else 1)) =ᶠ[𝓝 0] τ := by
    filter_upwards [hev, hτ] with ε hu hε
    rw [← (isCoalescenceTime_iff_pairOperator _ _).1 hε, ← mul_apply_eq_comp,
      Ring.inverse_mul_cancel _ hu, one_apply_eq_self]
  have hdτ : DifferentiableAt ℝ τ 0 := hinv.congr_of_eventuallyEq heq.symm
  have hdτij (i j : Fin N) : DifferentiableAt ℝ (fun ε => τ ε i j) 0 :=
    differentiableAt_pi.1 (differentiableAt_pi.1 hdτ i) j
  have hdr (i : Fin N) : DifferentiableAt ℝ (fun ε => remeetingTime (W ε) (τ ε) i) 0 := by
    have h1 : DifferentiableAt ℝ (fun ε => ∑ j, transProb (W ε) i j * τ ε i j) 0 :=
      DifferentiableAt.fun_sum fun j _ => (hdp i j).fun_mul (hdτij i j)
    exact h1.const_add 1
  -- the derivatives of `N_eff` and of Kac's sum
  have hNeff : HasDerivAt (fun ε => effectivePopSize (W ε) (τ ε))
      (∑ i, (deriv (fun ε => statDist (W ε) i) 0 * remeetingTime (W 0) (τ 0) i +
        statDist (W 0) i * deriv (fun ε => remeetingTime (W ε) (τ ε) i) 0)) 0 := by
    unfold effectivePopSize
    exact HasDerivAt.fun_sum fun i _ => (hdπ i).hasDerivAt.fun_mul (hdr i).hasDerivAt
  have hKac : HasDerivAt (fun ε => ∑ i, statDist (W ε) i ^ 2 * remeetingTime (W ε) (τ ε) i)
      (∑ i, ((2 : ℕ) * statDist (W 0) i ^ (2 - 1) * deriv (fun ε => statDist (W ε) i) 0 *
        remeetingTime (W 0) (τ 0) i +
        statDist (W 0) i ^ 2 * deriv (fun ε => remeetingTime (W ε) (τ ε) i) 0)) 0 :=
    HasDerivAt.fun_sum fun i _ => ((hdπ i).hasDerivAt.fun_pow 2).fun_mul (hdr i).hasDerivAt
  -- Kac's formula holds near `0`, so the derivative of its sum vanishes
  have hposev : ∀ᶠ ε in 𝓝 0, ∀ i, 0 < vertexWeight (W ε) i :=
    eventually_all.2 fun i => (hdw i).continuousAt.eventually (lt_mem_nhds (hpos0 i))
  have hconst : (fun ε => ∑ i, statDist (W ε) i ^ 2 * remeetingTime (W ε) (τ ε) i) =ᶠ[𝓝 0]
      fun _ => 1 := by
    filter_upwards [hsymm, hposev, hτ] with ε hs hp ht
    exact sum_statDist_sq_mul_remeetingTime hN0 hs hp ht
  have hzero := hKac.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hconst)
  -- at `0` the graph is isothermal, `π_i = 1/N`; eliminate the derivatives of `τ_i`
  have hπ0 := (isIsothermal_iff_statDist_eq hS0).1 hiso
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
  have hderiv : HasDerivAt (fun ε => effectivePopSize (W ε) (τ ε))
      (-∑ i, remeetingTime (W 0) (τ 0) i * deriv (fun ε => statDist (W ε) i) 0) 0 := by
    simp only [hπ0] at hNeff hzero
    convert hNeff using 1
    simp only [sum_add_distrib, ← mul_sum] at hzero ⊢
    have hA : ∑ i, 2 * (1 / (N : ℝ)) ^ (2 - 1) * deriv (fun ε => statDist (W ε) i) 0 *
        remeetingTime (W 0) (τ 0) i = 2 / N * ∑ i, remeetingTime (W 0) (τ 0) i *
          deriv (fun ε => statDist (W ε) i) 0 := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    have hB : ∑ i, deriv (fun ε => statDist (W ε) i) 0 * remeetingTime (W 0) (τ 0) i =
        ∑ i, remeetingTime (W 0) (τ 0) i * deriv (fun ε => statDist (W ε) i) 0 :=
      sum_congr rfl fun i _ => mul_comm _ _
    push_cast at hzero
    rw [hA] at hzero
    rw [hB]
    field_simp at hzero ⊢
    linarith
  refine ⟨hderiv, fun hd => ?_⟩
  -- a positive derivative pushes `N_eff` above its value `N` at `0`
  have h0 : effectivePopSize (W 0) (τ 0) = N :=
    effectivePopSize_eq_of_isIsothermal hN0 hsymm0 hpos0 hiso hτ0
  have := (MathlibExt.Analysis.Calculus.eventually_lt_of_hasDerivAt_pos hderiv hd).1
  simpa only [h0] using this

end Domains.Biology.Ecology.DeathBirthIsothermal
