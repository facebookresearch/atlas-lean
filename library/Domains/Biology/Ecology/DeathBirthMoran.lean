/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The death-Birth Moran process on a weighted graph

A population structure on a finite vertex set `V` of size `N` is given by a weight matrix `W`:
`w_uv = W u v ≥ 0` is the weight of the edge from `u` to `v`, the edges are the pairs of positive
weight, and they may be directed, with weights that need not be symmetric. Each vertex holds one
individual, a mutant of fitness `r` or a resident of fitness `1`. In one step of the death-Birth
Moran process a vertex `v` is chosen uniformly at random to die, and a vertex `u` is chosen to place
a copy of itself on `v` with probability proportional to `w_uv f(u)`, where `f` is the fitness.

The process is the Markov chain on mutant sets `S ⊆ V` whose transition matrix is
`transitionMatrix W r`. The all-mutant state `V` is absorbing, so `Pⁿ(S, V)` is the probability of
fixation within `n` steps; it increases with `n`, and its limit `fixationProbFrom W r S` is the
probability that the mutants started from `S` reach fixation. `fixationProb W r` is the fixation
probability `ρ_dB` of a single mutant placed at a uniformly random vertex.

## Main definitions

* `transitionMatrix W r`: the transition matrix of the process on mutant sets.
* `fixationProbFrom W r S`: the fixation probability from the mutant set `S`.
* `fixationProb W r`: the fixation probability `ρ_dB` of a uniformly placed single mutant.
* `averageOutDegree W`: the average out-degree `d = (1/N) ∑_u #{v | w_uv > 0}`.

## Main results

Throughout, the weights are nonnegative, `r > 0`, the vertex set is nonempty and every vertex has
an in-neighbour of positive weight; further hypotheses are stated where they are needed.

* `transitionMatrix_mem_rowStochastic`: the transition matrix is stochastic.
* `tendsto_fixationProbFrom`, `fixationProbFrom_eq_sum`, `fixationProbFrom_empty`,
  `fixationProbFrom_univ`: the fixation probabilities are limits, solve the first-step equations,
  and take the values `0` and `1` at the absorbing states.
* `fixationProbFrom_singleton_le`: if moreover there are no self-loops, the single mutant at `v`
  reaches fixation with probability at most `Q / (1 + Q)`, where `Q = ∑_x q(v, x)` and `q(v, x)`
  is the probability that `v` fills the vacancy at `x` when `x` dies: with no self-loop, the
  mutant is lost if `v` dies before it reproduces.
* `fixationProb_le_averageOutDegree`: **Lemma 1 of Tkadlec, Pavlogiannis, Chatterjee and Nowak**.
  For an irreducible weight matrix (strongly connected through paths of positive length) with no
  self-loops, `ρ_dB ≤ d r / (d r + d + r - 1)` for every `r > 1`; the bound tends to `d / (d + 1)`
  as `r → ∞`, and `ρ_dB ≤ d / (d + 1) < 1`.

## Implementation notes

The proof of the bound follows the source's: the single-mutant bound, averaged over the starting
vertex, and three applications of Jensen's inequality, to `t ↦ t / (1 + t)`, to
`w ↦ r w / ((r - 1) w + s)` over the in-neighbours of each vertex, and to `k ↦ k r / (k + r - 1)`
over the in-degrees. Each is the tangent-line bound of a concave function (`tangent_le`), summed
(`sum_div_le_card_mul`).

## References

* J. Tkadlec, A. Pavlogiannis, K. Chatterjee and M. A. Nowak, *Limits on amplifiers of natural
  selection under death-Birth updating*, PLoS Comput. Biol. 16 (2020) e1007494, Model section,
  Lemma 1 and its proof in S1 Appendix, <https://doi.org/10.1371/journal.pcbi.1007494>.
-/

@[expose] public section

open Finset Filter Topology

namespace Domains.Biology.Ecology.DeathBirthMoran

variable {V : Type*} [DecidableEq V]

/-! ### The model -/

-- The fitness of the individual at `u` when the mutants occupy `S`: `r` for a mutant and `1` for
-- a resident.
def fitness (r : ℝ) (S : Finset V) (u : V) : ℝ :=
  if u ∈ S then r else 1

/-- **Next mutant set of a death-Birth step.** When the individual at $u$ places a copy of itself
on the vacant vertex $v$, the mutant set $S$ becomes $S \cup \{v\}$ if $u \in S$ and
$S \setminus \{v\}$ otherwise.

Source: as defined on the repository page `transition-matrix.md` in the folder
`evolutionary-dynamics-on-graphs/` of
`graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/`
`moran-processes-and-fixation-on-graphs/`, which credits J. Tkadlec, A. Pavlogiannis, K. Chatterjee
and M. A. Nowak, "Limits on amplifiers of natural selection under death-Birth updating", PLoS
Comput. Biol. 16 (2020) e1007494 (Model section) (not read; unverified). -/
def replace (S : Finset V) (u v : V) : Finset V :=
  if u ∈ S then insert v S else S.erase v

theorem fitness_pos {r : ℝ} (hr : 0 < r) (S : Finset V) (u : V) : 0 < fitness r S u := by
  unfold fitness
  split_ifs
  · exact hr
  · exact one_pos

theorem replace_empty (u v : V) : replace ∅ u v = ∅ := by
  simp [replace]

variable [Fintype V]

/-- **Transition matrix of the death-Birth Moran process** on a weighted graph (Tkadlec,
Pavlogiannis, Chatterjee and Nowak 2020, Model section). The population structure on the finite
vertex set `V`, of size `N`, is the weight matrix `W`, with `w_uv = W u v` the weight of the edge
from `u` to `v`. A state is the set `S` of the vertices occupied by mutants, of fitness `r`; the
other vertices are occupied by residents, of fitness `1`. In one step a vertex `v` is chosen
uniformly at random to die, and a vertex `u` is chosen to place a copy of itself on `v` with
probability `w_uv f_S(u) / ∑_u' w_u'v f_S(u')`, where `f_S(u)` is `r` for `u ∈ S` and `1`
otherwise. The next state is `S ∪ {v}` if `u ∈ S`, and `S \ {v}` otherwise. The entry at `(S, T)`
is the probability of moving from `S` to `T` in one step: `1/N` times the sum, over the pairs
`(v, u)` whose next state is `T`, of `w_uv f_S(u) / ∑_u' w_u'v f_S(u')`.

For nonnegative weights, `r > 0`, a nonempty vertex set and an in-neighbour of positive weight at
every vertex, this is a stochastic matrix (`transitionMatrix_mem_rowStochastic`). The formula is
defined for every real matrix and every `r`, with Lean's convention `x / 0 = 0`.

Source: J. Tkadlec, A. Pavlogiannis, K. Chatterjee and M. A. Nowak, "Limits on amplifiers of
natural selection under death-Birth updating", PLoS Comput. Biol. 16 (2020) e1007494, Model
section. -/
noncomputable def transitionMatrix (W : Matrix V V ℝ) (r : ℝ) :
    Matrix (Finset V) (Finset V) ℝ :=
  Matrix.of fun S T => (Fintype.card V : ℝ)⁻¹ * ∑ v, ∑ u,
    W u v * fitness r S u / (∑ u', W u' v * fitness r S u') * if replace S u v = T then 1 else 0

/-- **Fixation probability from a mutant set.** For the death-Birth Moran process on the weighted
graph $W$ with mutant fitness $r$, $\rho(S)$ is the limit as $n \to \infty$ of the entry
$P^n(S, V)$ of the $n$-th power of the transition matrix $P$, where $V$ is the set of all vertices.

Here $W$ and $r$ are any real values, and where the limit does not exist the value is unspecified.
Allowing this is introduced here; the page's setting, nonnegative weights, $r > 0$, a nonempty
vertex set and an in-neighbour of positive weight at every vertex, is the intended one.

Source: as defined on the repository page `fixation-prob.md` in the folder
`evolutionary-dynamics-on-graphs/` of
`graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/`
`moran-processes-and-fixation-on-graphs/`, which credits J. Tkadlec, A. Pavlogiannis, K. Chatterjee
and M. A. Nowak, "Limits on amplifiers of natural selection under death-Birth updating", PLoS
Comput. Biol. 16 (2020) e1007494 (Model section) (not read; unverified). -/
noncomputable def fixationProbFrom (W : Matrix V V ℝ) (r : ℝ) (S : Finset V) : ℝ :=
  limUnder atTop fun n => (transitionMatrix W r ^ n) S univ

/-- **Fixation probability of the death-Birth Moran process** (Tkadlec, Pavlogiannis,
Chatterjee and Nowak 2020, Model section): the probability `ρ_dB` that a single mutant of fitness
`r`, placed at a uniformly random vertex of the weighted graph `W` on `N` vertices, reaches
fixation under death-Birth updating, `ρ_dB = (1/N) ∑_v ρ({v})`. Here `ρ(S)` (`fixationProbFrom`)
is the limit as `n → ∞` of `Pⁿ(S, V)`, where `P = transitionMatrix W r` and `V` is the set of all
vertices.

For nonnegative weights, `r > 0`, a nonempty vertex set and an in-neighbour of positive weight at
every vertex, `P` is a transition matrix and the all-mutant state `V` is absorbing, so `Pⁿ(S, V)`
is the probability that the process started from the mutant set `S` reaches fixation within `n`
steps. It increases with `n` (`monotone_pow_apply_univ`) and converges
(`tendsto_fixationProbFrom`), its limit is the probability of fixation, and `ρ_dB` lies between
`0` and `1` (`fixationProb_nonneg`, `fixationProb_le_one`). The definition is total: otherwise
the limit may fail to exist, and `limUnder` then gives an unspecified value; for an empty
vertex set the formula gives `0`.

Source: J. Tkadlec, A. Pavlogiannis, K. Chatterjee and M. A. Nowak, "Limits on amplifiers of
natural selection under death-Birth updating", PLoS Comput. Biol. 16 (2020) e1007494, Model
section. -/
noncomputable def fixationProb (W : Matrix V V ℝ) (r : ℝ) : ℝ :=
  (∑ v, fixationProbFrom W r {v}) / Fintype.card V

/-- **Average out-degree of a weighted graph.** For a weight matrix $W$ on $N$ vertices, the
average out-degree is $d = \frac{1}{N} \sum_u \#\{v \mid w_{uv} > 0\}$.

Here $W$ is any real matrix, and for $N = 0$ division by $0$ is read as $0$, so $d = 0$. Allowing
this is introduced here; the page's setting, nonnegative weights with no self-loops on a strongly
connected structure, is the intended one.

Source: as defined on the repository page `fixation-prob-le-average-out-degree.md` in the folder
`evolutionary-dynamics-on-graphs/` of
`graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/`
`moran-processes-and-fixation-on-graphs/`, which credits J. Tkadlec, A. Pavlogiannis, K. Chatterjee
and M. A. Nowak, "Limits on amplifiers of natural selection under death-Birth updating", PLoS
Comput. Biol. 16 (2020) e1007494 (Lemma 1; proof in S1 Appendix) (not read; unverified). -/
noncomputable def averageOutDegree (W : Matrix V V ℝ) : ℝ :=
  (∑ u, (#{v | 0 < W u v} : ℝ)) / Fintype.card V

/-! ### The transition matrix -/

section Transition

variable {W : Matrix V V ℝ} {r : ℝ}

theorem replace_univ (u v : V) : replace univ u v = univ := by
  simp [replace]

-- The total weighted fitness `∑_u w_uv f_S(u)` of the candidates for the vacancy at `v` is
-- positive when `v` has an in-neighbour.
theorem sum_mul_fitness_pos (hW : ∀ u v, 0 ≤ W u v) (hr : 0 < r) {v : V} (hv : ∃ u, 0 < W u v)
    (S : Finset V) : 0 < ∑ u, W u v * fitness r S u := by
  obtain ⟨u₀, hu₀⟩ := hv
  exact sum_pos' (fun u _ => mul_nonneg (hW u v) (fitness_pos hr S u).le)
    ⟨u₀, mem_univ _, mul_pos hu₀ (fitness_pos hr S u₀)⟩

-- The one-step expectation of a function `g` of the mutant set.
theorem sum_transitionMatrix_mul (W : Matrix V V ℝ) (r : ℝ) (S : Finset V)
    (g : Finset V → ℝ) :
    ∑ T, transitionMatrix W r S T * g T = (Fintype.card V : ℝ)⁻¹ *
      ∑ v, ∑ u, W u v * fitness r S u / (∑ u', W u' v * fitness r S u') * g (replace S u v) := by
  simp only [transitionMatrix, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, mul_assoc]

-- The one-step expectation of a function that takes the value `c` on every mutant set reachable
-- in one step is `c`.
theorem sum_transitionMatrix_mul_of_forall [Nonempty V] (hW : ∀ u v, 0 ≤ W u v) (hr : 0 < r)
    (hin : ∀ v, ∃ u, 0 < W u v) (S : Finset V) {g : Finset V → ℝ} {c : ℝ}
    (hg : ∀ u v, g (replace S u v) = c) :
    ∑ T, transitionMatrix W r S T * g T = c := by
  rw [sum_transitionMatrix_mul]
  have hv (v : V) :
      ∑ u, W u v * fitness r S u / (∑ u', W u' v * fitness r S u') * g (replace S u v) = c := by
    simp only [hg, ← Finset.sum_mul, ← Finset.sum_div]
    rw [div_self (sum_mul_fitness_pos hW hr (hin v) S).ne', one_mul]
  simp only [hv, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]

-- Under these hypotheses the transition matrix is stochastic.
theorem transitionMatrix_mem_rowStochastic [Nonempty V] (hW : ∀ u v, 0 ≤ W u v) (hr : 0 < r)
    (hin : ∀ v, ∃ u, 0 < W u v) :
    transitionMatrix W r ∈ Matrix.rowStochastic ℝ (Finset V) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun S T => ?_, fun S => ?_⟩
  · simp only [transitionMatrix, Matrix.of_apply]
    refine mul_nonneg (by positivity) (sum_nonneg fun v _ => sum_nonneg fun u _ => ?_)
    refine mul_nonneg (div_nonneg (mul_nonneg (hW u v) (fitness_pos hr S u).le)
      (sum_nonneg fun u' _ => mul_nonneg (hW u' v) (fitness_pos hr S u').le)) ?_
    split_ifs <;> norm_num
  · simpa using sum_transitionMatrix_mul_of_forall hW hr hin S (g := fun _ => 1) (c := 1)
      fun _ _ => rfl

end Transition

/-! ### Absorption -/

section Absorption

variable {W : Matrix V V ℝ} {r : ℝ} [Nonempty V]

/-- For nonnegative weights, `r > 0`, a finite, nonempty vertex set with decidable equality
and an in-neighbour of positive weight at every vertex, if the mutant set `S` is closed
(`replace S u v = S` for all `u`, `v`), then for every `n` the probability `Pⁿ(S, univ)` is `1`
if `S = univ` and `0` otherwise. -/
private theorem pow_apply_univ_of_closed (hW : ∀ u v, 0 ≤ W u v) (hr : 0 < r)
    (hin : ∀ v, ∃ u, 0 < W u v) {S : Finset V} (hS : ∀ u v, replace S u v = S) (n : ℕ) :
    (transitionMatrix W r ^ n) S univ = if S = univ then 1 else 0 := by
  induction n with
  | zero => rw [pow_zero, Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact sum_transitionMatrix_mul_of_forall hW hr hin S
      (g := fun T => (transitionMatrix W r ^ n) T univ) fun u v => by simp only [hS, ih]

-- The all-mutant state is absorbing.
theorem transitionMatrix_univ_univ (hW : ∀ u v, 0 ≤ W u v) (hr : 0 < r)
    (hin : ∀ v, ∃ u, 0 < W u v) : transitionMatrix W r univ univ = 1 := by
  simpa using pow_apply_univ_of_closed hW hr hin replace_univ 1

-- The probability `Pⁿ(S, univ)` of fixation within `n` steps increases with `n`.
theorem monotone_pow_apply_univ (hW : ∀ u v, 0 ≤ W u v) (hr : 0 < r)
    (hin : ∀ v, ∃ u, 0 < W u v) (S : Finset V) :
    Monotone fun n => (transitionMatrix W r ^ n) S univ := by
  have hP := transitionMatrix_mem_rowStochastic hW hr hin
  refine monotone_nat_of_le_succ fun n => ?_
  rw [pow_succ, Matrix.mul_apply]
  calc (transitionMatrix W r ^ n) S univ
      = (transitionMatrix W r ^ n) S univ * transitionMatrix W r univ univ := by
        rw [transitionMatrix_univ_univ hW hr hin, mul_one]
    _ ≤ ∑ T, (transitionMatrix W r ^ n) S T * transitionMatrix W r T univ :=
        Finset.single_le_sum
          (f := fun T => (transitionMatrix W r ^ n) S T * transitionMatrix W r T univ)
          (fun T _ => mul_nonneg (Matrix.nonneg_of_mem_rowStochastic (pow_mem hP n))
            (Matrix.nonneg_of_mem_rowStochastic hP)) (mem_univ univ)

-- The probability of fixation within `n` steps converges to `fixationProbFrom`.
theorem tendsto_fixationProbFrom (hW : ∀ u v, 0 ≤ W u v) (hr : 0 < r)
    (hin : ∀ v, ∃ u, 0 < W u v) (S : Finset V) :
    Tendsto (fun n => (transitionMatrix W r ^ n) S univ) atTop
      (𝓝 (fixationProbFrom W r S)) := by
  have hP := transitionMatrix_mem_rowStochastic hW hr hin
  have h := tendsto_atTop_ciSup (monotone_pow_apply_univ hW hr hin S)
    ⟨1, by rintro _ ⟨n, rfl⟩; exact Matrix.le_one_of_mem_rowStochastic (pow_mem hP n)⟩
  rwa [fixationProbFrom, h.limUnder_eq]

theorem fixationProbFrom_nonneg (hW : ∀ u v, 0 ≤ W u v) (hr : 0 < r)
    (hin : ∀ v, ∃ u, 0 < W u v) (S : Finset V) : 0 ≤ fixationProbFrom W r S :=
  ge_of_tendsto' (tendsto_fixationProbFrom hW hr hin S) fun n =>
    Matrix.nonneg_of_mem_rowStochastic (pow_mem (transitionMatrix_mem_rowStochastic hW hr hin) n)

theorem fixationProbFrom_le_one (hW : ∀ u v, 0 ≤ W u v) (hr : 0 < r)
    (hin : ∀ v, ∃ u, 0 < W u v) (S : Finset V) : fixationProbFrom W r S ≤ 1 :=
  le_of_tendsto' (tendsto_fixationProbFrom hW hr hin S) fun n =>
    Matrix.le_one_of_mem_rowStochastic (pow_mem (transitionMatrix_mem_rowStochastic hW hr hin) n)

-- The first-step equation: the fixation probability is harmonic for the transition matrix.
theorem fixationProbFrom_eq_sum (hW : ∀ u v, 0 ≤ W u v) (hr : 0 < r)
    (hin : ∀ v, ∃ u, 0 < W u v) (S : Finset V) :
    fixationProbFrom W r S = ∑ T, transitionMatrix W r S T * fixationProbFrom W r T := by
  have h1 := (tendsto_fixationProbFrom hW hr hin S).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => (transitionMatrix W r ^ (n + 1)) S univ) atTop
      (𝓝 (∑ T, transitionMatrix W r S T * fixationProbFrom W r T)) := by
    simp_rw [pow_succ', Matrix.mul_apply]
    exact tendsto_finsetSum _ fun T _ => (tendsto_fixationProbFrom hW hr hin T).const_mul _
  exact tendsto_nhds_unique h1 h2

theorem fixationProbFrom_univ (hW : ∀ u v, 0 ≤ W u v) (hr : 0 < r)
    (hin : ∀ v, ∃ u, 0 < W u v) : fixationProbFrom W r univ = 1 := by
  simp_rw [fixationProbFrom, pow_apply_univ_of_closed hW hr hin replace_univ]
  exact tendsto_const_nhds.limUnder_eq

theorem fixationProbFrom_empty (hW : ∀ u v, 0 ≤ W u v) (hr : 0 < r)
    (hin : ∀ v, ∃ u, 0 < W u v) : fixationProbFrom W r ∅ = 0 := by
  simp_rw [fixationProbFrom, pow_apply_univ_of_closed hW hr hin replace_empty,
    univ_nonempty.ne_empty.symm]
  exact tendsto_const_nhds.limUnder_eq

-- The fixation probability of a uniformly placed single mutant is a probability.
theorem fixationProb_nonneg (hW : ∀ u v, 0 ≤ W u v) (hr : 0 < r) (hin : ∀ v, ∃ u, 0 < W u v) :
    0 ≤ fixationProb W r :=
  div_nonneg (sum_nonneg fun v _ => fixationProbFrom_nonneg hW hr hin {v}) (Nat.cast_nonneg _)

theorem fixationProb_le_one (hW : ∀ u v, 0 ≤ W u v) (hr : 0 < r) (hin : ∀ v, ∃ u, 0 < W u v) :
    fixationProb W r ≤ 1 := by
  rw [fixationProb, div_le_one (Nat.cast_pos.2 Fintype.card_pos)]
  calc ∑ v, fixationProbFrom W r {v} ≤ ∑ _v : V, (1 : ℝ) :=
        sum_le_sum fun v _ => fixationProbFrom_le_one hW hr hin {v}
    _ = Fintype.card V := by simp

end Absorption

/-! ### A single mutant -/

section SingleMutant

variable {W : Matrix V V ℝ} {r : ℝ} [Nonempty V]

-- The first step from the single mutant at `v`, given that the vertex `x` dies: `v` fills the
-- vacancy with probability `w_vx r / ∑_u w_ux f(u)`, and otherwise a resident does.
theorem sum_mul_fixationProbFrom_replace_singleton (hW : ∀ u v, 0 ≤ W u v) (hr : 0 < r)
    (hin : ∀ v, ∃ u, 0 < W u v) (hloop : ∀ v, W v v = 0) (v x : V) :
    ∑ u, W u x * fitness r {v} u / (∑ u', W u' x * fitness r {v} u') *
        fixationProbFrom W r (replace {v} u x) =
      W v x * r / (∑ u', W u' x * fitness r {v} u') * fixationProbFrom W r (insert x {v}) +
        (1 - W v x * r / (∑ u', W u' x * fitness r {v} u')) * fixationProbFrom W r {v} -
        if x = v then fixationProbFrom W r {v} else 0 := by
  set F := ∑ u', W u' x * fitness r {v} u' with hF
  have hFpos : 0 < F := sum_mul_fitness_pos hW hr (hin x) {v}
  have hw1 : ∑ u, W u x * fitness r {v} u / F = 1 := by
    rw [← Finset.sum_div, div_self hFpos.ne']
  have hrest : ∑ u ∈ univ.erase v, W u x * fitness r {v} u / F = 1 - W v x * r / F := by
    rw [← hw1, ← add_sum_erase _ _ (mem_univ v)]
    simp [fitness]
  have hrep : ∀ u ∈ univ.erase v, W u x * fitness r {v} u / F *
      fixationProbFrom W r (replace {v} u x) =
        W u x * fitness r {v} u / F * fixationProbFrom W r (({v} : Finset V).erase x) := by
    intro u hu
    have hu' : u ∉ ({v} : Finset V) := by simpa using (mem_erase.1 hu).1
    simp [replace, hu']
  rw [← add_sum_erase _ _ (mem_univ v), sum_congr rfl hrep, ← sum_mul, hrest]
  simp only [fitness, replace, mem_singleton, ite_true]
  by_cases hx : x = v
  · subst hx
    simp [hloop, fixationProbFrom_empty hW hr hin]
  · simp [hx]

-- From the single mutant at `v`, the mutants go extinct when `v` dies before it reproduces:
-- `(1 + Q) ρ({v}) ≤ Q`, with `Q = ∑_x w_vx r / ∑_u w_ux f(u)`.
theorem fixationProbFrom_singleton_le (hW : ∀ u v, 0 ≤ W u v) (hr : 0 < r)
    (hin : ∀ v, ∃ u, 0 < W u v) (hloop : ∀ v, W v v = 0) (v : V) :
    fixationProbFrom W r {v} ≤ (∑ x, W v x * r / ∑ u, W u x * fitness r {v} u) /
      (1 + ∑ x, W v x * r / ∑ u, W u x * fitness r {v} u) := by
  set q : V → ℝ := fun x => W v x * r / ∑ u, W u x * fitness r {v} u with hq
  have hq0 (x : V) : 0 ≤ q x :=
    div_nonneg (mul_nonneg (hW v x) hr.le) (sum_mul_fitness_pos hW hr (hin x) {v}).le
  have h := fixationProbFrom_eq_sum hW hr hin {v}
  rw [sum_transitionMatrix_mul] at h
  simp only [sum_mul_fixationProbFrom_replace_singleton hW hr hin hloop v] at h
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [eq_inv_mul_iff_mul_eq₀ hN] at h
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_ite_eq', mem_univ, ite_true,
    sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  have key : (1 + ∑ x, q x) * fixationProbFrom W r {v} =
      ∑ x, q x * fixationProbFrom W r (insert x {v}) := by
    simp only [hq]
    linear_combination h
  rw [le_div_iff₀ (add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun x _ => hq0 x)), mul_comm,
    key]
  exact sum_le_sum fun x _ =>
    mul_le_of_le_one_right (hq0 x) (fixationProbFrom_le_one hW hr hin _)

end SingleMutant

/-! ### Concavity -/

-- The tangent-line bound for the concave function `w ↦ R w / (c w + s)` at `b ≥ 0`.
private theorem tangent_le {R c s w b : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c) (hs : 0 < s) (hw : 0 ≤ w)
    (hb : 0 ≤ b) :
    R * w / (c * w + s) ≤ R * b / (c * b + s) + R * s / (c * b + s) ^ 2 * (w - b) := by
  have hA : 0 < c * w + s := by positivity
  have hB : 0 < c * b + s := by positivity
  have key : R * b / (c * b + s) + R * s / (c * b + s) ^ 2 * (w - b) - R * w / (c * w + s) =
      R * s * c * (w - b) ^ 2 / ((c * w + s) * (c * b + s) ^ 2) := by
    field_simp
    ring
  have : 0 ≤ R * s * c * (w - b) ^ 2 / ((c * w + s) * (c * b + s) ^ 2) := by positivity
  linarith

-- Jensen's inequality for `w ↦ R w / (c w + s)`: the sum over `t` is at most `#t` times the value
-- at the mean `b` of the points.
private theorem sum_div_le_card_mul {ι : Type*} (t : Finset ι) (x : ι → ℝ) {R c s b : ℝ}
    (hR : 0 ≤ R) (hc : 0 ≤ c) (hs : 0 < s) (hx : ∀ i ∈ t, 0 ≤ x i) (hb : 0 ≤ b)
    (hsum : ∑ i ∈ t, x i = #t * b) :
    ∑ i ∈ t, R * x i / (c * x i + s) ≤ #t * (R * b / (c * b + s)) := by
  calc ∑ i ∈ t, R * x i / (c * x i + s)
      ≤ ∑ i ∈ t, (R * b / (c * b + s) + R * s / (c * b + s) ^ 2 * (x i - b)) :=
        sum_le_sum fun i hi => tangent_le hR hc hs (hx i hi) hb
    _ = #t * (R * b / (c * b + s)) + R * s / (c * b + s) ^ 2 * (∑ i ∈ t, x i - #t * b) := by
        rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul,
          nsmul_eq_mul]
    _ = #t * (R * b / (c * b + s)) := by rw [hsum, sub_self, mul_zero, add_zero]

/-! ### The out-degree bound -/

section Bound

variable {W : Matrix V V ℝ} {r : ℝ}

omit [DecidableEq V] in
-- The sum of the in-degrees is the sum of the out-degrees, the number of edges.
theorem sum_card_in_eq_sum_card_out (W : Matrix V V ℝ) :
    ∑ x, (#{u | 0 < W u x} : ℝ) = ∑ u, (#{v | 0 < W u v} : ℝ) := by
  simp only [natCast_card_filter]
  exact sum_comm

-- The competing fitness at `x` when the single mutant is at `v`.
theorem sum_mul_fitness_singleton (W : Matrix V V ℝ) (r : ℝ) (v x : V) :
    ∑ u, W u x * fitness r {v} u = (r - 1) * W v x + ∑ u, W u x := by
  have h (u : V) : W u x * fitness r {v} u = W u x + if u = v then (r - 1) * W u x else 0 := by
    by_cases hu : u = v
    · simp only [fitness, hu, mem_singleton, ite_true]
      ring
    · simp [fitness, hu]
  simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  ring

-- At the vertex `x`, with `k` in-neighbours: the probabilities that the single mutant at `v`
-- fills the vacancy at `x`, summed over `v`, are at most `k r / (k + r - 1)` (Jensen's
-- inequality over the in-neighbours).
theorem sum_div_sum_mul_fitness_le (hW : ∀ u v, 0 ≤ W u v) (hr : 1 < r) {x : V}
    (hin : ∃ u, 0 < W u x) :
    ∑ v, W v x * r / ∑ u, W u x * fitness r {v} u ≤
      (#{u | 0 < W u x} : ℝ) * r / (#{u | 0 < W u x} + (r - 1)) := by
  obtain ⟨s, hs_def⟩ : ∃ s, s = ∑ u, W u x := ⟨_, rfl⟩
  obtain ⟨k, hk_def⟩ : ∃ k : ℝ, k = #{u | 0 < W u x} := ⟨_, rfl⟩
  have hs : 0 < s := by
    obtain ⟨u₀, hu₀⟩ := hin
    rw [hs_def]
    exact sum_pos' (fun u _ => hW u x) ⟨u₀, mem_univ _, hu₀⟩
  have hk : 0 < k := by
    obtain ⟨u₀, hu₀⟩ := hin
    rw [hk_def]
    exact Nat.cast_pos.2 (card_pos.2 ⟨u₀, by simpa using hu₀⟩)
  have hterm (v : V) :
      W v x * r / ∑ u, W u x * fitness r {v} u = r * W v x / ((r - 1) * W v x + s) := by
    rw [sum_mul_fitness_singleton, hs_def, mul_comm (W v x) r]
  have hfilter : ∑ v, r * W v x / ((r - 1) * W v x + s) =
      ∑ v ∈ univ.filter (fun v => 0 < W v x), r * W v x / ((r - 1) * W v x + s) := by
    refine (sum_filter_of_ne fun v _ hv => ?_).symm
    rcases (hW v x).lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [← h]; simp) hv
  have hsupp : ∑ v ∈ univ.filter (fun v => 0 < W v x), W v x = s := by
    rw [hs_def]
    exact sum_filter_of_ne fun v _ hv => (hW v x).lt_of_ne (Ne.symm hv)
  have hcard : (#(univ.filter fun v => 0 < W v x) : ℝ) = k := hk_def.symm
  have hJ := sum_div_le_card_mul (univ.filter fun v => 0 < W v x) (fun v => W v x) (R := r)
    (c := r - 1) (s := s) (b := s / k) (by linarith) (by linarith) hs
    (fun v _ => hW v x) (div_nonneg hs.le hk.le) (by rw [hsupp, hcard]; field_simp)
  rw [← hk_def]
  simp only [hterm]
  rw [hfilter]
  refine hJ.trans (le_of_eq ?_)
  rw [hcard]
  field_simp
  ring

-- The out-degree bound under the hypotheses used by the proof: nonnegative weights, no
-- self-loops, and an in-neighbour of positive weight at every vertex.
theorem fixationProb_le_of_forall_exists_pos (hW : ∀ u v, 0 ≤ W u v) (hloop : ∀ v, W v v = 0)
    (hin : ∀ v, ∃ u, 0 < W u v) (hr : 1 < r) :
    fixationProb W r ≤
      averageOutDegree W * r / (averageOutDegree W * r + averageOutDegree W + r - 1) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [fixationProb, averageOutDegree]
  have hr0 : 0 < r := by linarith
  obtain ⟨N, hN_def⟩ : ∃ N : ℝ, N = Fintype.card V := ⟨_, rfl⟩
  have hN : 0 < N := hN_def ▸ Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨d, hd_def⟩ : ∃ d, d = averageOutDegree W := ⟨_, rfl⟩
  -- `Q v = ∑_x q(v, x)`, where `q(v, x)` is the probability that the single mutant at `v` fills
  -- the vacancy at `x` when `x` dies.
  obtain ⟨Q, hQ_def⟩ : ∃ Q : V → ℝ,
      Q = fun v => ∑ x, W v x * r / ∑ u, W u x * fitness r {v} u := ⟨_, rfl⟩
  -- `k x`: the in-degree of `x`.
  obtain ⟨k, hk_def⟩ : ∃ k : V → ℝ, k = fun x => (#{u | 0 < W u x} : ℝ) := ⟨_, rfl⟩
  have hQ0 (v : V) : 0 ≤ Q v := by
    rw [hQ_def]
    exact sum_nonneg fun x _ => div_nonneg (mul_nonneg (hW v x) hr0.le)
      (sum_mul_fitness_pos hW hr0 (hin x) {v}).le
  have hk0 (x : V) : 0 ≤ k x := by
    rw [hk_def]
    positivity
  have hd0 : 0 ≤ d := by
    rw [hd_def, averageOutDegree]
    positivity
  -- Step 1: the single mutant at `v` fixes with probability at most `Q v / (1 + Q v)`.
  have h1 (v : V) : fixationProbFrom W r {v} ≤ Q v / (1 + Q v) := by
    rw [hQ_def]
    exact fixationProbFrom_singleton_le hW hr0 hin hloop v
  -- Step 2: Jensen's inequality for `t ↦ t / (1 + t)`.
  obtain ⟨Qb, hQb_def⟩ : ∃ Qb, Qb = (∑ v, Q v) / N := ⟨_, rfl⟩
  have hQb0 : 0 ≤ Qb := hQb_def ▸ div_nonneg (sum_nonneg fun v _ => hQ0 v) hN.le
  have h2 : ∑ v, Q v / (1 + Q v) ≤ N * (Qb / (1 + Qb)) := by
    have hJ := sum_div_le_card_mul univ Q (R := 1) (c := 1) (s := 1) (b := Qb) zero_le_one
      zero_le_one one_pos (fun v _ => hQ0 v) hQb0
      (by rw [card_univ, ← hN_def, hQb_def]; field_simp)
    rw [card_univ, ← hN_def] at hJ
    simpa only [one_mul, add_comm _ (1 : ℝ)] using hJ
  -- Step 3: at each vertex, Jensen's inequality over its in-neighbours.
  have h3 (x : V) : ∑ v, W v x * r / ∑ u, W u x * fitness r {v} u ≤ k x * r / (k x + (r - 1)) := by
    rw [hk_def]
    exact sum_div_sum_mul_fitness_le hW hr (hin x)
  -- Step 4: Jensen's inequality for `k ↦ k r / (k + r - 1)` over the in-degrees.
  have hdeg : ∑ x, k x = N * d := by
    rw [hk_def, hd_def, averageOutDegree, sum_card_in_eq_sum_card_out, ← hN_def]
    field_simp
  have h4 : ∑ x, k x * r / (k x + (r - 1)) ≤ N * (d * r / (d + (r - 1))) := by
    have hJ := sum_div_le_card_mul univ k (R := r) (c := 1) (s := r - 1) (b := d) hr0.le
      zero_le_one (by linarith) (fun x _ => hk0 x) hd0 (by rw [card_univ, ← hN_def, hdeg])
    rw [card_univ, ← hN_def] at hJ
    simpa only [one_mul, mul_comm r] using hJ
  have hQb_le : Qb ≤ d * r / (d + (r - 1)) := by
    rw [hQb_def, div_le_iff₀ hN, mul_comm]
    calc ∑ v, Q v = ∑ x, ∑ v, W v x * r / ∑ u, W u x * fitness r {v} u := by
          rw [hQ_def]
          exact sum_comm
      _ ≤ ∑ x, k x * r / (k x + (r - 1)) := sum_le_sum fun x _ => h3 x
      _ ≤ N * (d * r / (d + (r - 1))) := h4
  -- Combine, using that `t ↦ t / (1 + t)` is increasing.
  have hmono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a / (1 + a) ≤ b / (1 + b) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  have hden : 0 < d + (r - 1) := by linarith
  rw [← hd_def]
  calc fixationProb W r = (∑ v, fixationProbFrom W r {v}) / N := by rw [hN_def]; rfl
    _ ≤ (∑ v, Q v / (1 + Q v)) / N := by gcongr with v; exact h1 v
    _ ≤ Qb / (1 + Qb) := by rw [div_le_iff₀ hN, mul_comm]; exact h2
    _ ≤ d * r / (d + (r - 1)) / (1 + d * r / (d + (r - 1))) := hmono hQb0 hQb_le
    _ = d * r / (d * r + d + r - 1) := by
        rw [one_add_div hden.ne', div_div_div_cancel_right₀ hden.ne']
        congr 1
        ring

end Bound

/-! ### Strong connectivity -/

omit [DecidableEq V] [Fintype V] in
-- In an irreducible weight matrix every vertex has an in-neighbour: the last edge of a path of
-- positive length from the vertex to itself.
theorem exists_pos_of_isIrreducible {W : Matrix V V ℝ} (hW : W.IsIrreducible) (x : V) :
    ∃ u, 0 < W u x := by
  let : Quiver V := W.toQuiver
  obtain ⟨p, hp⟩ := hW.connected x x
  obtain ⟨c, p', e, rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons (p := p)).1 hp.ne'
  exact ⟨c, e.down⟩

omit [DecidableEq V] [Fintype V] in
-- An irreducible weight matrix with no self-loops has no single vertex: an in-neighbour of a
-- vertex is another vertex.
theorem nontrivial_of_isIrreducible [Nonempty V] {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    (hloop : ∀ v, W v v = 0) : Nontrivial V := by
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨u, hu⟩ := exists_pos_of_isIrreducible hW x
  exact ⟨⟨u, x, fun h => by rw [h, hloop] at hu; exact lt_irrefl 0 hu⟩⟩

omit [DecidableEq V] in
-- If every vertex has an out-neighbour, the average out-degree is at least `1`.
theorem one_le_averageOutDegree [Nonempty V] {W : Matrix V V ℝ} (hout : ∀ u, ∃ v, 0 < W u v) :
    1 ≤ averageOutDegree W := by
  rw [averageOutDegree, le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos), one_mul]
  calc (Fintype.card V : ℝ) = ∑ _u : V, (1 : ℝ) := by simp
    _ ≤ ∑ u, (#{v | 0 < W u v} : ℝ) := sum_le_sum fun u _ => by
        obtain ⟨v, hv⟩ := hout u
        exact Nat.one_le_cast.2 (card_pos.2 ⟨v, by simpa using hv⟩)

/-- **Fixation bound from the average out-degree for the death-Birth Moran process** (Tkadlec,
Pavlogiannis, Chatterjee and Nowak 2020, Lemma 1). Let `W` be the weight matrix of a population
structure on a finite vertex set `V` of size `N`: the weight `w_uv = W u v` of the edge from `u` to
`v` is nonnegative, there are no self-loops (`w_vv = 0`), and the structure is strongly connected
in the sense of `Matrix.IsIrreducible`: every ordered pair of vertices, a vertex and itself
included, is joined by a directed path of positive length along edges of positive weight. Edges
may be directed, and weights need not be symmetric. Let `d = (1/N) ∑_u #{v | w_uv > 0}` be the
average out-degree (`averageOutDegree`), and `ρ_dB` the probability that a single mutant of
fitness `r`, placed at a uniformly random vertex, reaches fixation under death-Birth updating
(`fixationProb`, `transitionMatrix`). Then for every `r > 1`:

* `ρ_dB ≤ d r / (d r + d + r - 1)`;
* this bound tends to `d / (d + 1)` as `r → ∞`;
* `ρ_dB ≤ d / (d + 1) < 1`, a bound uniform in `r`.

Without self-loops, strong connectivity in this sense excludes a single vertex: the vertex set is
empty or has at least two vertices.

Source: J. Tkadlec, A. Pavlogiannis, K. Chatterjee and M. A. Nowak, "Limits on amplifiers of
natural selection under death-Birth updating", PLoS Comput. Biol. 16 (2020) e1007494, Lemma 1;
proof in S1 Appendix. -/
theorem fixationProb_le_averageOutDegree (W : Matrix V V ℝ) (hW : W.IsIrreducible)
    (hloop : ∀ v, W v v = 0) {r : ℝ} (hr : 1 < r) :
    fixationProb W r ≤
        averageOutDegree W * r / (averageOutDegree W * r + averageOutDegree W + r - 1) ∧
      Tendsto
        (fun s => averageOutDegree W * s / (averageOutDegree W * s + averageOutDegree W + s - 1))
        atTop (𝓝 (averageOutDegree W / (averageOutDegree W + 1))) ∧
      fixationProb W r ≤ averageOutDegree W / (averageOutDegree W + 1) ∧
      averageOutDegree W / (averageOutDegree W + 1) < 1 := by
  have hbound := fixationProb_le_of_forall_exists_pos hW.nonneg hloop
    (exists_pos_of_isIrreducible hW) hr
  obtain ⟨d, hd_def⟩ : ∃ d, d = averageOutDegree W := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by
    rw [hd_def, averageOutDegree]
    positivity
  rw [← hd_def] at hbound ⊢
  refine ⟨hbound, ?_, ?_, ?_⟩
  · have hlim : Tendsto (fun s : ℝ => d / (d + 1 + (d - 1) * s⁻¹)) atTop (𝓝 (d / (d + 1))) := by
      have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (d - 1)).const_add (d + 1)
      rw [mul_zero, add_zero] at h
      exact tendsto_const_nhds.div h (by positivity)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with s hs
    have hs0 : s ≠ 0 := by positivity
    have hden : d + 1 + (d - 1) * s⁻¹ = (d * s + d + s - 1) / s := by
      field_simp
      ring
    rw [hden, div_div_eq_mul_div]
  · rcases isEmpty_or_nonempty V with hV | hV
    · simp [fixationProb, hd_def, averageOutDegree]
    have hout (u : V) : ∃ v, 0 < W u v := by
      simpa using exists_pos_of_isIrreducible hW.transpose u
    have hd1 : 1 ≤ d := hd_def ▸ one_le_averageOutDegree hout
    refine hbound.trans ?_
    rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
    nlinarith
  · rw [div_lt_one (by linarith)]
    linarith

end Domains.Biology.Ecology.DeathBirthMoran
