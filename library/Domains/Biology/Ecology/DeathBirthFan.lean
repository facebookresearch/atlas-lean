/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.DeathBirthFixationClasses
public import Domains.Biology.Ecology.DeathBirthWeakSelection
import CSLibExt.Coding.LowDensityParityCheck
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Fan graph under death-Birth updating

The **Fan** $F_{n,m}$ of Allen et al. has one hub and $n \ge 2$ blades of $m \ge 2$ vertices, with
weight $1$ between two vertices of the same blade and weight $\epsilon > 0$ between the hub and
each blade vertex (the definitions here are total in their arguments). Allen et al. compare
its death-Birth fixation probabilities, as functions of the mutant fitness $r > 0$, with those of
the complete graph through the classes of `Domains.Biology.Ecology.DeathBirthFixationClasses`: a
transient amplifier of selection lowers the fixation probability of every deleterious mutant
($0 < r < 1$), raises that of the beneficial mutants with $1 < r < r^*$ for some $r^* > 1$, and
lowers it for $r > r^*$; a reducer of fixation lowers the fixation probability of every mutant with
$r > 0$ and $r \ne 1$.

## Main definitions

* `fanWeights n m ε`: the weight matrix of the Fan $F_{n,m}$, on $n m + 1$ vertices.
* `fanLimitFixation n m r`: the closed form that Allen et al. give, for $n, m \ge 2$, $r > 0$ and
  $r \ne 1$, for the limit of the fixation probability of the Fan as $\epsilon \to 0^+$. At the
  neutral fitness $r = 1$ the fixation probability is $1/(n m + 1)$ for every $\epsilon > 0$
  (`DeathBirthWeakSelection.fixationProb_one`).

## Main results

* `fanWeights_isSymm`, `fanWeights_nonneg`, `fanWeights_self`, `fanWeights_connected`: for
  $\epsilon > 0$ the Fan is a connected weighted undirected graph with no self-loops.
* `vertexWeight_fanWeights_zero`, `vertexWeight_fanWeights_succ`: the hub has weighted degree
  $n m \epsilon$, and every blade vertex $m - 1 + \epsilon$.
* `fanWeights_isothermal_iff`: for $n, m \ge 2$, the Fan is isothermal exactly when
  $\epsilon = (m - 1) / (n m - 1)$.

## References

* [B. Allen, C. Sample, R. Jencks, J. Withers, P. Steinhagen, L. Brizuela, J. Kolodny, D. Parke,
  G. Lippner, Y. A. Dementieva, *Transient amplifiers of selection and reducers of fixation for
  death-Birth updating on graphs* (Results, Examples, Fan; Fig 3)][allen2020transient]
-/

@[expose] public section

open Finset

namespace Domains.Biology.Ecology.DeathBirthFan

open Domains.Biology.Ecology.DeathBirthWeakSelection (vertexWeight)

/-- **The Fan graph.** The weight matrix of the Fan $F_{n,m}$, a graph on $N = n m + 1$ vertices
with one hub and $n$ blades of $m$ vertices each. Vertex $0$ is the hub, and vertex $1 + m b + k$,
for $b < n$ and $k < m$, is vertex $k$ of blade $b$, so a vertex $i \ge 1$ lies on blade
$\lfloor (i - 1) / m \rfloor$. The weight between two different vertices of the same blade is $1$,
between the hub and a blade vertex $\epsilon$, and every other weight, the diagonal included, is
$0$. Allen et al. take $n \ge 2$, $m \ge 2$ and $\epsilon > 0$; the definition is total.

Source: [B. Allen, C. Sample, R. Jencks, J. Withers, P. Steinhagen, L. Brizuela, J. Kolodny,
D. Parke, G. Lippner, Y. A. Dementieva, *Transient amplifiers of selection and reducers of fixation
for death-Birth updating on graphs* (Results, Examples, Fan; Fig 3A)][allen2020transient]. -/
def fanWeights (n m : ℕ) (ε : ℝ) : Matrix (Fin (n * m + 1)) (Fin (n * m + 1)) ℝ :=
  fun i j => if i = j then 0 else if (i : ℕ) = 0 ∨ (j : ℕ) = 0 then ε
    else if ((i : ℕ) - 1) / m = ((j : ℕ) - 1) / m then 1 else 0

/-- **Fixation on the Fan as the hub weight vanishes.** The closed form
$\dfrac{n (m - 1) (1 - r^{-1}) (1 - r^{-(m+1)})}{(m n + 1) (1 - r^{-(m-1)}) (1 - r^{-n(m+1)})}$
in the number $n$ of blades, the number $m \ge 1$ of vertices per blade and the mutant fitness
$r$. For $n \ge 2$, $m \ge 2$, $r > 0$ and $r \ne 1$ it is the limit, as the hub weight
$\epsilon$ tends to $0$, of the death-Birth fixation probability of a single mutant of fitness $r$
on the Fan $F_{n,m}$ (the source's Eq (15); not proved here). The definition is total: it takes
the exponent $m - 1$ in the natural numbers, where $0 - 1 = 0$, and uses the conventions
$0^{-1} = 0$ and $x / 0 = 0$. For $n \ge 1$, $m \ge 1$ and $r > 0$ the formula is $0 / 0$ exactly
at $r = 1$ and at $m = 1$, where the definition gives $0$; for $n = 0$ it gives $0$ for every
$r$.

Source: [B. Allen, C. Sample, R. Jencks, J. Withers, P. Steinhagen, L. Brizuela, J. Kolodny,
D. Parke, G. Lippner, Y. A. Dementieva, *Transient amplifiers of selection and reducers of fixation
for death-Birth updating on graphs* (Results, Examples, Fan, Eq (15))][allen2020transient]. -/
noncomputable def fanLimitFixation (n m : ℕ) (r : ℝ) : ℝ :=
  (n : ℝ) * ((m : ℝ) - 1) * (1 - r⁻¹) * (1 - r⁻¹ ^ (m + 1)) /
    (((m : ℝ) * n + 1) * (1 - r⁻¹ ^ (m - 1)) * (1 - r⁻¹ ^ (n * (m + 1))))

variable {n m : ℕ} {ε : ℝ}

/-- **The Fan is undirected.** For all $n$, $m$ and $\epsilon$, the weight matrix of the Fan
$F_{n,m}$ with hub weight $\epsilon$ is symmetric.

Source: derived here. -/
theorem fanWeights_isSymm : (fanWeights n m ε).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, fanWeights]
  split_ifs <;> simp_all [eq_comm, or_comm]

/-- **The Fan has nonnegative weights.** For a hub weight $\epsilon \ge 0$, every weight of the Fan
$F_{n,m}$ is nonnegative.

Source: derived here. -/
theorem fanWeights_nonneg (hε : 0 ≤ ε) (i j : Fin (n * m + 1)) : 0 ≤ fanWeights n m ε i j := by
  unfold fanWeights
  split_ifs <;> norm_num [hε]

/-- **The Fan has no self-loops.** For all $n$, $m$ and $\epsilon$, every diagonal weight of the
Fan $F_{n,m}$ with hub weight $\epsilon$ is $0$.

Source: derived here. -/
theorem fanWeights_self (i : Fin (n * m + 1)) : fanWeights n m ε i i = 0 := by
  simp [fanWeights]

/-- **The Fan is connected.** For a hub weight $\epsilon > 0$, the graph of the Fan $F_{n,m}$,
whose edges are the pairs of vertices with positive weight, is connected.

Source: derived here. -/
theorem fanWeights_connected (hε : 0 < ε) :
    (SimpleGraph.fromRel fun i j => 0 < fanWeights n m ε i j).Connected := by
  have hhub (i : Fin (n * m + 1)) :
      (SimpleGraph.fromRel fun i j => 0 < fanWeights n m ε i j).Reachable 0 i := by
    by_cases hi : i = 0
    · subst hi
      rfl
    · refine SimpleGraph.Adj.reachable ?_
      rw [SimpleGraph.fromRel_adj]
      refine ⟨Ne.symm hi, Or.inl ?_⟩
      simpa [fanWeights, Ne.symm hi] using hε
  exact ⟨fun i j => (hhub i).symm.trans (hhub j)⟩

/-- **Weighted degree of the hub.** In the Fan $F_{n,m}$ with hub weight $\epsilon$, the hub has
weighted degree $w_0 = n m \epsilon$.

Source: derived here. -/
theorem vertexWeight_fanWeights_zero : vertexWeight (fanWeights n m ε) 0 = n * m * ε := by
  rw [vertexWeight, Fin.sum_univ_succ]
  simp [fanWeights, Ne.symm (Fin.succ_ne_zero _)]

/-- **Weighted degree of a blade vertex.** In the Fan $F_{n,m}$ with hub weight $\epsilon$, for
$0 \le i < n m$ the blade vertex $i + 1$ has weighted degree $w_{i+1} = m - 1 + \epsilon$.

Source: derived here. -/
theorem vertexWeight_fanWeights_succ (i : Fin (n * m)) :
    vertexWeight (fanWeights n m ε) i.succ = m - 1 + ε := by
  rw [vertexWeight, Fin.sum_univ_succ]
  have h0 : fanWeights n m ε i.succ 0 = ε := by
    simp [fanWeights, Fin.succ_ne_zero]
  have hsucc (j : Fin (n * m)) : fanWeights n m ε i.succ j.succ =
      (if (i : ℕ) / m = (j : ℕ) / m then 1 else 0) - if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij
      simp [fanWeights]
    · simp [fanWeights, hij, Fin.succ_inj]
  -- The blade of `i` has `m` vertices: the count of the indices with a given quotient
  -- (`Cslib.CodingTheory.LDPC.card_filter_div_eq`).
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by
    have := i.2
    simp [h] at this
  have hc : (i : ℕ) / m < n := (Nat.div_lt_iff_lt_mul hm).2 i.2
  have hcard : #{j : Fin (n * m) | (i : ℕ) / m = (j : ℕ) / m} = m := by
    refine Eq.trans ?_ (Cslib.CodingTheory.LDPC.card_filter_div_eq (k := m) ⟨(i : ℕ) / m, hc⟩)
    congr 1
    ext j
    simp [eq_comm]
  simp only [h0, hsucc, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_boole]
  rw [hcard]
  ring

/-- **The Fan is isothermal exactly when $\epsilon = (m - 1) / (n m - 1)$.** For $n \ge 2$ blades
of $m \ge 2$ vertices, every vertex of the Fan $F_{n,m}$ with hub weight $\epsilon$ has the same
weighted degree exactly when $\epsilon = (m - 1) / (n m - 1)$.

Source: [B. Allen, C. Sample, R. Jencks, J. Withers, P. Steinhagen, L. Brizuela, J. Kolodny,
D. Parke, G. Lippner, Y. A. Dementieva, *Transient amplifiers of selection and reducers of fixation
for death-Birth updating on graphs* (Results, Examples, Fan: the "if" direction; Results,
Weak-selection Isothermal Theorem: isothermal graphs)][allen2020transient]. The converse is derived
here. -/
theorem fanWeights_isothermal_iff (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (∀ i j, vertexWeight (fanWeights n m ε) i = vertexWeight (fanWeights n m ε) j) ↔
      ε = ((m : ℝ) - 1) / ((n : ℝ) * m - 1) := by
  have hnm : 0 < n * m := Nat.mul_pos (by omega) (by omega)
  have hpos : (0 : ℝ) < (n : ℝ) * m - 1 := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) * m := by
      have := Nat.mul_le_mul hn hm
      exact_mod_cast this
    linarith
  constructor
  · intro h
    have h01 := h 0 (Fin.succ ⟨0, hnm⟩)
    rw [vertexWeight_fanWeights_zero, vertexWeight_fanWeights_succ] at h01
    rw [eq_div_iff hpos.ne']
    linarith
  · intro h
    have hall (i : Fin (n * m + 1)) : vertexWeight (fanWeights n m ε) i = m - 1 + ε := by
      cases i using Fin.cases with
      | zero =>
        rw [vertexWeight_fanWeights_zero]
        rw [eq_div_iff hpos.ne'] at h
        linarith
      | succ i => exact vertexWeight_fanWeights_succ i
    intro i j
    rw [hall i, hall j]

end Domains.Biology.Ecology.DeathBirthFan
