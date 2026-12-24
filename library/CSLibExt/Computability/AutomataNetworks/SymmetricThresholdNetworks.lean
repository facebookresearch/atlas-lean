/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import CSLibExt.MachineLearning.EnergyBased.Hopfield
import Mathlib.Order.Prod.Lex.Basic
import MathlibExt.Dynamics.FiniteTransformationPowers

/-!
# Attractor periods of symmetric threshold Boolean automata networks

A threshold Boolean automata network on $n$ nodes has states $x_i \in \{0, 1\}$, an interaction
matrix $W = (w_{ij})$ and thresholds $\theta_i$, and node $i$ updates to
$H(\sum_j w_{ij} x_j - \theta_i)$, where $H(u) = 1$ exactly when $u > 0$. An iteration mode
fixes the order of these updates; on the finite space $\{0, 1\}^n$ the resulting deterministic
global map drives every configuration to a fixed point or a limit cycle, the attractors. The
statement `symmetric_threshold_attractor_periods` says that for a symmetric matrix every
attractor of the parallel mode has period $1$ or $2$, and that for a symmetric matrix with
non-negative diagonal every attractor of a sequential mode is a fixed point.

The diagonal condition matters for sequential modes: with $W = \begin{pmatrix} -1 & 1 \\ 1 & -2
\end{pmatrix}$ and $\theta = (-1/2, 1/2)$, updating node $1$ and then node $2$ sends
$(0, 0) \mapsto (1, 1) \mapsto (1, 0) \mapsto (0, 0)$, an attractor of period $3$.

## Implementation notes

* A configuration is a map `Fin n → Bool`, with `true` for the state $1$; the interaction matrix
  is a `Matrix (Fin n) (Fin n) ℝ`.
* A block-sequential mode is given by a list of blocks of nodes. The parallel mode is the single
  block of all nodes, and a sequential mode is a list of single nodes; the sequential statement is
  proved for every list of nodes, not only for those listing each node once.
* An attractor is the cycle `Function.periodicOrbit F x` of a periodic point `x` of the global map
  `F`, and its period, the number of configurations on it, is `Function.minimalPeriod F x`.

## References

* [J. Demongeot, E. Goles, M. Morvan, M. Noual and S. Sené, *Attraction basins as gauges of
  robustness against boundary conditions in biological complex systems*][demongeot2010attraction]
-/

@[expose] public section

namespace Cslib.Computability.AutomataNetworks

open Finset Function

variable {n : ℕ}

/-- **Interaction potential.** For a network on $n$ nodes with interaction matrix
$W = (w_{ij}) \in \mathbb{R}^{n \times n}$, thresholds $\theta \in \mathbb{R}^n$ and a
configuration $x \in \{0, 1\}^n$, the interaction potential of node $i$ is
$\sum_j w_{ij} x_j - \theta_i$, the weights of the interactions from the nodes in state $1$ minus
the activation threshold of node $i$.

Source: [J. Demongeot, E. Goles, M. Morvan, M. Noual and S. Sené, *Attraction basins as gauges of
robustness against boundary conditions in biological complex systems* (Materials and Methods,
section *Threshold Boolean Automata Networks as a Model of Regulation Networks
Dynamics*)][demongeot2010attraction]. -/
noncomputable def potential (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) (x : Fin n → Bool)
    (i : Fin n) : ℝ :=
  ∑ j, W i j * ((x j).toNat : ℝ) - θ i

/-- **Local transition functions.** For a network on $n$ nodes with interaction matrix
$W = (w_{ij}) \in \mathbb{R}^{n \times n}$ and thresholds $\theta \in \mathbb{R}^n$, the
local transition function of node $i$ maps a configuration $x \in \{0, 1\}^n$ to
$f_i(x) = H\big(\sum_j w_{ij} x_j - \theta_i\big)$, where $H$ is the Heaviside step function:
$H(u) = 1$ if $u > 0$ and $H(u) = 0$ if $u \le 0$.

Source: [J. Demongeot, E. Goles, M. Morvan, M. Noual and S. Sené, *Attraction basins as gauges of
robustness against boundary conditions in biological complex systems* (Materials and Methods,
section *Threshold Boolean Automata Networks as a Model of Regulation Networks
Dynamics*)][demongeot2010attraction]. -/
noncomputable def localRule (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) (x : Fin n → Bool)
    (i : Fin n) : Bool :=
  decide (0 < potential W θ x i)

/-- **Updating a block of nodes.** For a network on $n$ nodes with interaction matrix
$W = (w_{ij}) \in \mathbb{R}^{n \times n}$, thresholds $\theta \in \mathbb{R}^n$ and a set $B$
of nodes, a configuration $x \in \{0, 1\}^n$ is updated on $B$ in parallel: each node $i \in B$
takes the state $f_i(x) = H(\sum_j w_{ij} x_j - \theta_i)$, computed from $x$, where $H(u) = 1$ if
$u > 0$ and $H(u) = 0$ otherwise, and every other node keeps its state.

Source: [J. Demongeot, E. Goles, M. Morvan, M. Noual and S. Sené, *Attraction basins as gauges of
robustness against boundary conditions in biological complex systems* (Materials and Methods,
section *Threshold Boolean Automata Networks as a Model of Regulation Networks
Dynamics*)][demongeot2010attraction]. -/
noncomputable def blockUpdate (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) (B : Finset (Fin n))
    (x : Fin n → Bool) : Fin n → Bool :=
  B.piecewise (localRule W θ x) x

/-- **Block-sequential iteration.** For a network on $n$ nodes with interaction matrix
$W = (w_{ij}) \in \mathbb{R}^{n \times n}$, thresholds $\theta \in \mathbb{R}^n$ and a list of
blocks $B_1, \dots, B_k$ of nodes, one step of the global map on $\{0, 1\}^n$ updates the nodes of
$B_1$ in parallel, each node $i \in B_1$ taking the state
$f_i(x) = H(\sum_j w_{ij} x_j - \theta_i)$ computed from the current configuration $x$, where
$H(u) = 1$ if $u > 0$ and $H(u) = 0$ otherwise; then it updates the nodes of $B_2$ in the same way
from the configuration so obtained, and so on up to $B_k$. The empty list gives the identity map.
When the blocks form an ordered partition of the nodes, this is the block-sequential iteration mode
with these blocks.

Source: introduced here, for the block-sequential iteration modes of [J. Demongeot, E. Goles,
M. Morvan, M. Noual and S. Sené, *Attraction basins as gauges of robustness against boundary
conditions in biological complex systems* (Materials and Methods, section *Threshold Boolean
Automata Networks as a Model of Regulation Networks Dynamics*)][demongeot2010attraction], which are
defined there for ordered partitions of the nodes into disjoint blocks. -/
noncomputable def blockSequentialMap (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (blocks : List (Finset (Fin n))) (x : Fin n → Bool) : Fin n → Bool :=
  blocks.foldl (fun y B => blockUpdate W θ B y) x

/-- **Parallel iteration.** For a network on $n$ nodes with interaction matrix
$W = (w_{ij}) \in \mathbb{R}^{n \times n}$ and thresholds $\theta \in \mathbb{R}^n$, the
parallel global map updates all nodes at once: it sends a configuration $x \in \{0, 1\}^n$ to
$(f_1(x), \dots, f_n(x))$, with $f_i(x) = H(\sum_j w_{ij} x_j - \theta_i)$, where $H(u) = 1$ if
$u > 0$ and $H(u) = 0$ otherwise. It is the block-sequential iteration with the single block of
all nodes.

Source: [J. Demongeot, E. Goles, M. Morvan, M. Noual and S. Sené, *Attraction basins as gauges of
robustness against boundary conditions in biological complex systems* (Materials and Methods,
section *Threshold Boolean Automata Networks as a Model of Regulation Networks
Dynamics*)][demongeot2010attraction]. -/
noncomputable def parallelMap (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    (Fin n → Bool) → (Fin n → Bool) :=
  blockSequentialMap W θ [Finset.univ]

/-- **Sequential iteration.** For a network on $n$ nodes with interaction matrix
$W = (w_{ij}) \in \mathbb{R}^{n \times n}$, thresholds $\theta \in \mathbb{R}^n$ and a list of
nodes $i_1, \dots, i_k$, one step of the sequential global map on $\{0, 1\}^n$ updates node
$i_1$, then node $i_2$ from the configuration so obtained, and so on up to node $i_k$, each time by
its local transition function $f_i(x) = H(\sum_j w_{ij} x_j - \theta_i)$, where $H(u) = 1$ if
$u > 0$ and $H(u) = 0$ otherwise. The empty list gives the identity map. When the list contains
each node exactly once, this is the sequential iteration mode with that order. It is the
block-sequential iteration with the blocks $\{i_1\}, \dots, \{i_k\}$.

Source: introduced here, for the sequential iteration modes of [J. Demongeot, E. Goles,
M. Morvan, M. Noual and S. Sené, *Attraction basins as gauges of robustness against boundary
conditions in biological complex systems* (Materials and Methods, section *Threshold Boolean
Automata Networks as a Model of Regulation Networks Dynamics*)][demongeot2010attraction], which are
defined there by a fixed order of the nodes. -/
noncomputable def sequentialMap (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (order : List (Fin n)) : (Fin n → Bool) → (Fin n → Bool) :=
  blockSequentialMap W θ (order.map fun i => {i})

section Proofs

-- The proofs use two energies. For a sequential mode it is the threshold energy
-- `Cslib.MachineLearning.Hopfield.energyWithThreshold` with the thresholds `θ i - W i i / 2`,
-- which on `{0, 1}ⁿ` equals `-½ ∑ i j, W i j x i x j + ∑ i, θ i x i`; for the parallel mode it is
-- a function of two consecutive configurations. Ties are broken by the number of nodes in
-- state `1`.

variable {W : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ}

open Cslib.MachineLearning.Hopfield (energyWithThreshold energyWithThreshold_update localField)

private lemma sequentialMap_nil (x : Fin n → Bool) : sequentialMap W θ [] x = x := rfl

private lemma sequentialMap_cons (k : Fin n) (order : List (Fin n)) (x : Fin n → Bool) :
    sequentialMap W θ (k :: order) x =
      sequentialMap W θ order (update x k (localRule W θ x k)) := by
  simp [sequentialMap, blockSequentialMap, blockUpdate, Finset.piecewise_singleton]

/-- The number of nodes in state `1`. -/
private def ones (x : Fin n → Bool) : ℕ := ∑ i, (x i).toNat

private lemma ones_lt {c a : Fin n → Bool} (hle : ∀ i, c i = true → a i = true) (hne : c ≠ a) :
    ones c < ones a := by
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ a i := by
    by_contra h
    exact hne (funext fun i => by simpa using not_exists.1 h i)
  apply Finset.sum_lt_sum
  · intro j _
    cases hc : c j <;> cases ha : a j <;> simp_all
  · refine ⟨i, mem_univ _, ?_⟩
    cases hc : c i <;> cases ha : a i <;> simp_all

/-! ### Sequential iteration -/

/-- The energy for sequential iteration: Hopfield's threshold energy with thresholds
`θ i - W i i / 2`. -/
private noncomputable def seqEnergy (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (x : Fin n → Bool) : ℝ :=
  energyWithThreshold W (fun i => θ i - W i i / 2) x

private lemma potential_eq (x : Fin n → Bool) (k : Fin n) :
    potential W θ x k = localField W x k + W k k * (x k).toNat - θ k := by
  unfold potential localField
  rw [← Finset.add_sum_erase _ _ (mem_univ k)]
  ring

/-- One node update lowers the pair (energy, number of nodes in state `1`) lexicographically, and
strictly when it changes the configuration. -/
private lemma step_lex (hW : W.IsSymm) (hd : ∀ i, 0 ≤ W i i) (x : Fin n → Bool) (k : Fin n) :
    toLex (seqEnergy W θ (update x k (localRule W θ x k)), ones (update x k (localRule W θ x k)))
        ≤ toLex (seqEnergy W θ x, ones x) ∧
      (update x k (localRule W θ x k) ≠ x →
        toLex (seqEnergy W θ (update x k (localRule W θ x k)),
            ones (update x k (localRule W θ x k))) < toLex (seqEnergy W θ x, ones x)) := by
  set a := localRule W θ x k with ha
  by_cases hak : a = x k
  · rw [hak, update_eq_self]
    exact ⟨le_rfl, fun h => absurd rfl h⟩
  have hE := energyWithThreshold_update (U := fun i => θ i - W i i / 2) hW x k a
  have hp := potential_eq (W := W) (θ := θ) x k
  have hlt : toLex (seqEnergy W θ (update x k a), ones (update x k a)) <
      toLex (seqEnergy W θ x, ones x) := by
    rw [Prod.Lex.toLex_lt_toLex]
    cases hx : x k <;> cases hav : a
    · exact absurd (hav.trans hx.symm) hak
    · -- `false → true`: the potential is positive and the energy drops
      have hpos : 0 < potential W θ x k := by simpa [ha, localRule] using hav
      left
      simp only [seqEnergy]
      rw [hx, hav] at hE
      rw [hx] at hp
      simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, mul_zero,
        add_zero] at hE hp
      linarith [hd k]
    · -- `true → false`: the potential is not positive; ties lower the number of ones
      have hnp : potential W θ x k ≤ 0 := by simpa [ha, localRule] using hav
      rw [hx, hav] at hE
      rw [hx] at hp
      simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, mul_one]
        at hE hp
      have hle : seqEnergy W θ (update x k false) ≤ seqEnergy W θ x := by
        simp only [seqEnergy]
        linarith [hd k]
      rcases hle.lt_or_eq with h | h
      · exact Or.inl h
      · refine Or.inr ⟨h, ones_lt (fun i hi => ?_) ?_⟩
        · by_cases hik : i = k
          · subst hik
            simp at hi
          · simpa [hik] using hi
        · intro he
          have := congrFun he k
          simp [hx] at this
    · exact absurd (hav.trans hx.symm) hak
  have hne : update x k a ≠ x := by
    intro he
    exact hak (by simpa using congrFun he k)
  exact ⟨hlt.le, fun _ => hlt⟩

/-- A sequential step lowers the pair (energy, number of nodes in state `1`) lexicographically, and
strictly when it changes the configuration. -/
private lemma sequential_lex (hW : W.IsSymm) (hd : ∀ i, 0 ≤ W i i) (order : List (Fin n))
    (x : Fin n → Bool) :
    toLex (seqEnergy W θ (sequentialMap W θ order x), ones (sequentialMap W θ order x))
        ≤ toLex (seqEnergy W θ x, ones x) ∧
      (sequentialMap W θ order x ≠ x →
        toLex (seqEnergy W θ (sequentialMap W θ order x), ones (sequentialMap W θ order x))
          < toLex (seqEnergy W θ x, ones x)) := by
  induction order generalizing x with
  | nil => exact ⟨le_rfl, fun h => absurd (sequentialMap_nil x) h⟩
  | cons k order ih =>
    rw [sequentialMap_cons]
    obtain ⟨h1, h2⟩ := step_lex (θ := θ) hW hd x k
    obtain ⟨h3, h4⟩ := ih (update x k (localRule W θ x k))
    refine ⟨h3.trans h1, fun hne => ?_⟩
    by_cases hy : update x k (localRule W θ x k) = x
    · rw [hy] at h4 ⊢
      exact h4 (by rwa [hy] at hne)
    · exact h3.trans_lt (h2 hy)

/-! ### Parallel iteration -/

/-- The energy of two consecutive configurations `a`, `b` for parallel iteration. -/
private noncomputable def pairEnergy (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (a b : Fin n → Bool) : ℝ :=
  -∑ i, ∑ j, W i j * (b i).toNat * (a j).toNat + ∑ i, θ i * ((a i).toNat + (b i).toNat)

private lemma pairEnergy_sub (hW : W.IsSymm) (a b c : Fin n → Bool) :
    pairEnergy W θ b c - pairEnergy W θ a b =
      -∑ i, (((c i).toNat : ℝ) - (a i).toNat) * potential W θ b i := by
  have h1 : ∑ i, ∑ j, W i j * ((c i).toNat : ℝ) * (b j).toNat =
      ∑ i, ((c i).toNat : ℝ) * ∑ j, W i j * (b j).toNat := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, W i j * ((b i).toNat : ℝ) * (a j).toNat =
      ∑ i, ((a i).toNat : ℝ) * ∑ j, W i j * (b j).toNat := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hW.apply i j]
    ring
  simp only [pairEnergy, potential, h1, h2, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_add,
    Finset.sum_add_distrib]
  have h3 : ∀ i, ((c i).toNat : ℝ) * θ i = θ i * (c i).toNat := fun i => mul_comm _ _
  have h4 : ∀ i, ((a i).toNat : ℝ) * θ i = θ i * (a i).toNat := fun i => mul_comm _ _
  simp only [h3, h4]
  ring

/-- Each term of the energy change of a parallel step is nonnegative, and it vanishes only if the
node does not go from state `0` two steps before to state `1`. -/
private lemma term_nonneg (a b : Fin n → Bool) (i : Fin n) :
    0 ≤ ((((parallelMap W θ b) i).toNat : ℝ) - (a i).toNat) * potential W θ b i ∧
      (((((parallelMap W θ b) i).toNat : ℝ) - (a i).toNat) * potential W θ b i = 0 →
        (parallelMap W θ b) i = true → a i = true) := by
  have hpar : parallelMap W θ b i = localRule W θ b i :=
    Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_univ i)
  rw [hpar]
  cases hc : localRule W θ b i
  · have hnp : potential W θ b i ≤ 0 := by simpa [localRule] using hc
    refine ⟨?_, fun _ h => absurd h (by simp)⟩
    cases a i
    · simp
    · simpa using hnp
  · have hpos : 0 < potential W θ b i := by simpa [localRule] using hc
    refine ⟨?_, fun h0 _ => ?_⟩
    · cases a i
      · simpa using hpos.le
      · simp
    · cases ha : a i
      · simp [ha] at h0
        linarith
      · rfl

private lemma pair_lex (hW : W.IsSymm) (a b : Fin n → Bool) :
    toLex (pairEnergy W θ b (parallelMap W θ b), ones b + ones (parallelMap W θ b))
        ≤ toLex (pairEnergy W θ a b, ones a + ones b) ∧
      (parallelMap W θ b ≠ a →
        toLex (pairEnergy W θ b (parallelMap W θ b), ones b + ones (parallelMap W θ b))
          < toLex (pairEnergy W θ a b, ones a + ones b)) := by
  set c := parallelMap W θ b with hc
  have hsub := pairEnergy_sub (θ := θ) hW a b c
  have hnn : ∀ i ∈ (univ : Finset (Fin n)),
      0 ≤ (((c i).toNat : ℝ) - (a i).toNat) * potential W θ b i := fun i _ =>
    (term_nonneg (W := W) (θ := θ) a b i).1
  have hsum := Finset.sum_nonneg hnn
  rcases (show pairEnergy W θ b c ≤ pairEnergy W θ a b by linarith).lt_or_eq with h | h
  · have hlt : toLex (pairEnergy W θ b c, ones b + ones c) <
        toLex (pairEnergy W θ a b, ones a + ones b) := Prod.Lex.toLex_lt_toLex.2 (Or.inl h)
    exact ⟨hlt.le, fun _ => hlt⟩
  · have hzero : ∑ i, (((c i).toNat : ℝ) - (a i).toNat) * potential W θ b i = 0 := by linarith
    have hle : ∀ i, c i = true → a i = true := fun i hi =>
      (term_nonneg (W := W) (θ := θ) a b i).2
        ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 hzero i (mem_univ i)) hi
    by_cases hca : c = a
    · refine ⟨?_, fun hne => absurd hca hne⟩
      rw [h, hca, add_comm (ones a)]
    · have hlt : toLex (pairEnergy W θ b c, ones b + ones c) <
          toLex (pairEnergy W θ a b, ones a + ones b) := by
        rw [Prod.Lex.toLex_lt_toLex]
        exact Or.inr ⟨h, by have := ones_lt hle hca; omega⟩
      exact ⟨hlt.le, fun _ => hlt⟩

end Proofs

/-- **Attractor periods of symmetric threshold Boolean automata networks.** Let a threshold
Boolean automata network on $n$ nodes have states $x_i \in \{0, 1\}$, an interaction matrix
$W = (w_{ij}) \in \mathbb{R}^{n \times n}$ and thresholds $\theta \in \mathbb{R}^n$, with local
transition functions $f_i(x) = H\big(\sum_j w_{ij} x_j - \theta_i\big)$, where $H(u) = 1$ if
$u > 0$ and $H(u) = 0$ otherwise. Then:

1. for every list of blocks of nodes updated in turn, the nodes of a block in parallel (in
   particular for every block-sequential iteration mode), every trajectory of the global map $F$ on
   $\{0, 1\}^n$ reaches a periodic configuration: for every $x$ some iterate $F^k(x)$ is periodic,
   and so lies on an attractor, a fixed point or a limit cycle;
2. if $W$ is symmetric, then under parallel iteration, where all nodes are updated at once, every
   attractor has period $1$ or $2$: every periodic configuration of the parallel global map has
   minimal period $1$ or $2$;
3. if $W$ is symmetric and $w_{ii} \ge 0$ for every $i$, then for every list of nodes updated one
   at a time in that order, in particular for every sequential iteration mode, every attractor is a
   fixed point: every periodic configuration of the sequential global map is fixed by it.

The period of an attractor is the number of configurations on it, the minimal period of any of
them.

Source: [J. Demongeot, E. Goles, M. Morvan, M. Noual and S. Sené, *Attraction basins as gauges of
robustness against boundary conditions in biological complex systems* (Materials and Methods,
section *Dynamical System, Attractor and Attraction Basin*; section *Original Mendoza &
Alvarez-Buylla Network*, Theorems 1 and 2)][demongeot2010attraction], whose Theorem 1 is stated
there for every iteration mode and whose Theorem 2 is stated for every sequential iteration mode;
it credits both theorems to Goles. The proofs, and the form of the third item for an arbitrary
list of nodes, are derived here. -/
theorem symmetric_threshold_attractor_periods (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    (∀ (blocks : List (Finset (Fin n))) (x : Fin n → Bool), ∃ k,
      (blockSequentialMap W θ blocks)^[k] x ∈ periodicPts (blockSequentialMap W θ blocks)) ∧
    (W.IsSymm → ∀ x ∈ periodicPts (parallelMap W θ),
      minimalPeriod (parallelMap W θ) x = 1 ∨ minimalPeriod (parallelMap W θ) x = 2) ∧
    (W.IsSymm → (∀ i, 0 ≤ W i i) → ∀ order : List (Fin n),
      ∀ x ∈ periodicPts (sequentialMap W θ order), IsFixedPt (sequentialMap W θ order) x) := by
  refine ⟨fun blocks x => ?_, fun hW x hx => ?_, fun hW hd order x hx => ?_⟩
  · -- every trajectory of a map on a finite set reaches a periodic point
    exact ⟨_, iterate_card_mem_periodicPts _ x⟩
  · -- parallel iteration: the two-step energy forces period at most two
    set F := parallelMap W θ
    obtain ⟨m, hm, hper⟩ := hx
    let s : ℕ → ℝ ×ₗ ℕ := fun t =>
      toLex (pairEnergy W θ (F^[t] x) (F^[t + 1] x), ones (F^[t] x) + ones (F^[t + 1] x))
    have hs : ∀ t, s (t + 1) ≤ s t := fun t => by
      have := (pair_lex (θ := θ) hW (F^[t] x) (F^[t + 1] x)).1
      simpa [s, iterate_succ_apply'] using this
    have hanti : Antitone s := antitone_nat_of_succ_le hs
    have h2 : F^[2] x = x := by
      by_contra hne
      have hlt : s 1 < s 0 := by
        have := (pair_lex (θ := θ) hW x (F x)).2 (by simpa [iterate_succ_apply'] using hne)
        simpa [s, iterate_succ_apply'] using this
      have hm1 : s m ≤ s 1 := hanti (by omega)
      have hsm : s m = s 0 := by
        have h1 : F^[m + 1] x = F x := by rw [iterate_succ_apply', hper.eq]
        simp only [s, hper.eq, h1, iterate_zero_apply, zero_add, iterate_one]
      have hcon := hm1.trans_lt hlt
      rw [hsm] at hcon
      exact lt_irrefl _ hcon
    have hdvd : minimalPeriod F x ∣ 2 := IsPeriodicPt.minimalPeriod_dvd h2
    exact (Nat.dvd_prime Nat.prime_two).1 hdvd
  · -- sequential iteration: the energy forces a fixed point
    set G := sequentialMap W θ order
    obtain ⟨m, hm, hper⟩ := hx
    let s : ℕ → ℝ ×ₗ ℕ := fun t => toLex (seqEnergy W θ (G^[t] x), ones (G^[t] x))
    have hs : ∀ t, s (t + 1) ≤ s t := fun t => by
      have := (sequential_lex (θ := θ) hW hd order (G^[t] x)).1
      simpa [s, iterate_succ_apply'] using this
    have hanti : Antitone s := antitone_nat_of_succ_le hs
    by_contra hne
    have hlt : s 1 < s 0 := by
      have := (sequential_lex (θ := θ) hW hd order x).2 hne
      simpa [s] using this
    have hm1 : s m ≤ s 1 := hanti (by omega)
    have hsm : s m = s 0 := by simp only [s, hper.eq, iterate_zero_apply]
    have hcon := hm1.trans_lt hlt
    rw [hsm] at hcon
    exact lt_irrefl _ hcon

end Cslib.Computability.AutomataNetworks
