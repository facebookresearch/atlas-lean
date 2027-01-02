/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.BirthDeathMoran
public import Domains.Biology.Ecology.DeathBirthMoran
public import Domains.Biology.PopulationGenetics.Moran
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import MathlibExt.Combinatorics.SimpleGraph.EdgeBoundary
import MathlibExt.Probability.MarkovChain.AbsorptionProbability
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bd and Db updating of the Moran process on weighted graphs

Each vertex of a weighted graph on a finite vertex set `V` of size `N` holds one individual, a
mutant or a wild type. The graph is given by its weight matrix `W`, with `w_ij = W i j` the weight
of the link from `i` to `j`, and a state of the population is the set `S` of the vertices occupied
by mutants. Mutants have birth parameter `r` and death parameter `t`, wild types have `1`.

* In one step of **Bd updating**, an individual is chosen to reproduce with probability
  proportional to its birth parameter, and its offspring replaces the individual at `j` with
  probability `w_ij / ∑_l w_il`, where `i` is the parent (`bdMatrix W r`).
* In one step of **Db updating**, an individual is chosen to die with probability proportional to
  its death parameter, and it is replaced by the offspring of the individual at `j` with
  probability `w_ij / ∑_l w_il`, where `i` is the vertex of the dying individual (`dbMatrix W t`).

For nonnegative weights with positive row sums, positive parameters and a nonempty `V`, these
are stochastic matrices on the mutant sets, and the all-mutant state `V` is absorbing. For such a
matrix `P`, the fixation probability `fixationProbFrom P S` is the limit of the probability
`Pⁿ(S, V)` that every vertex holds a mutant after `n` steps.

On a finite simple graph `G` without isolated vertices, the birth-death Moran process of
`BirthDeathMoran`, with mutant fitness `r` and resident fitness `1`, is Bd updating on the unit
weights of the edges of `G`.

## Main definitions

* `bdMatrix W r`, `dbMatrix W t`: the transition matrices of Bd and Db updating.
* `fixationProbFrom P S`: the fixation probability from the mutant set `S`.

## Main results

* `fixationProbFrom_bd_db_of_isSymm_of_regular`: **Appendix A.2 of Yagoobi, Sharma and
  Traulsen**. For nonnegative symmetric weights with a common positive row sum `α` and a connected
  support, `r > 0` and `t > 0`, from a mutant set with `n` mutants the mutants fix with probability
  `(1 - r^{-n}) / (1 - r^{-N})` under Bd updating when `r ≠ 1`, and `(1 - t^n) / (1 - t^N)` under
  Db updating when `t ≠ 1`; Db updating with `t = 1/r` and Bd updating have the same fixation
  probability, the fixation probability `moranFixation r N n` of the well-mixed Moran process; and
  two disjoint edges show that connectedness cannot be dropped.
* `fixationProbFrom_birthDeath_eq_moranFixation`: **the birth-death Moran process on a regular
  graph**. On a connected finite simple graph that is regular, with mutant fitness `r > 0` and
  resident fitness `1`, the mutants of `BirthDeathMoran.transitionMatrix` fix from a set of `n`
  mutants with probability `moranFixation r N n`.

## Implementation notes

Both processes are replacement processes (`replacementMatrix p`): in one step an ordered pair
`(u, v)` of vertices is chosen with weight `p S u v`, and the offspring of the individual at `u`
replaces the individual at `v`, so that the state becomes `DeathBirthMoran.replace S u v`
(`bdWeight` and `dbWeight` give the weights; the birth and death parameters are
`DeathBirthMoran.fitness`). For nonnegative weights that sum to `1` over the pairs, the matrix is
stochastic and `∅` and `V` are absorbing; when every state other than `∅` and `V` has a pair of
positive weight that adds a mutant, every nonempty state reaches `V`
(`exists_pow_pos_univ`), and the fixation probability is the unique solution of the first-step
equations with the values `0` at `∅` and `1` at `V` (`fixationProbFrom_replacementMatrix_eq`), by
the maximum principle `Matrix.limUnder_pow_apply_eq_of_harmonic`. The source reads the fixation
probability off the ratio of the probabilities that the mutant count decreases and increases,
which in every state with both types on a connected undirected regular graph is `1 / r` under Bd
and `t` under Db updating; here
`c ^ |S|`, with `c = r⁻¹` under Bd (for `r > 0`) and `c = t` under Db updating, solves the
first-step equations because on an undirected regular graph the weighted changes along the two
moves across each edge leaving `S` cancel
(`sum_replacementMatrix_mul_eq_of_cut`, `bd_cut`, `db_cut`). On a connected support some edge of
positive weight leaves every nonempty proper vertex set
(`SimpleGraph.Preconnected.exists_rel_of_mem_of_notMem`). From a family of states that no pair of
nonzero weight leaves, every power of the matrix has zero entries towards the other states, by
Mathlib's `Matrix.BlockTriangular.pow`.

`sum_replacementMatrix_mul`, `sum_mul_sub_eq_sum_cut` and `sum_replacementMatrix_mul_eq_of_cut`
are adapted from `BirthDeathMoran.sum_transitionMatrix_mul`,
`BirthDeathMoran.sum_mul_sub_eq_sum_cut` and
`BirthDeathMoran.sum_transitionMatrix_mul_eq_of_sum_cut`, which are stated for the weights of the
birth-death process of `BirthDeathMoran`; here they hold for arbitrary pair weights.

On a finite simple graph without isolated vertices, `BirthDeathMoran.transitionMatrix` with mutant
fitness `r` and resident fitness `1` is `bdMatrix` of the adjacency matrix `G.adjMatrix ℝ`: the
offspring of `u` replaces each neighbour with weight `1 / deg u = w_uv / ∑_l w_ul`. On a regular
graph of degree `k > 0` these weights are symmetric with common row sum `k`, and their support is
`G`, so `fixationProbFrom_bd_db_of_isSymm_of_regular` gives
`fixationProbFrom_birthDeath_eq_moranFixation`; a connected graph that is regular of degree `0`
has a single vertex, where every mutant set is `∅` or `V`.

`replacementMatrix`, `bdWeight`, `dbWeight` and `twoEdges` (the weights of the two disjoint edges
of the counterexample) are undocumented parts of the model. Supporting public lemmas:
`sum_replacementMatrix_mul`, `sum_replacementMatrix_mul_const`,
`replacementMatrix_mem_rowStochastic`, `replacementMatrix_empty_empty`,
`replacementMatrix_univ_univ`, `le_replacementMatrix_insert`, `exists_pow_pos_univ`,
`sum_mul_sub_eq_sum_cut`, `sum_replacementMatrix_mul_eq_of_cut`,
`fixationProbFrom_replacementMatrix_eq`, `fixationProbFrom_eq_zero_of_closed`,
`exists_pos_of_connected`, `birthDeath_transitionMatrix_eq_bdMatrix`, and for each process the
nonnegativity, normalisation and positivity of its weights, its stochasticity and the cancellation
along the edges leaving `S`.

## References

* S. Yagoobi, N. Sharma and A. Traulsen, *Categorizing update mechanisms for graph-structured
  metapopulations*, J. R. Soc. Interface 20 (2023), 20220769, Appendix A.1–A.2,
  <https://doi.org/10.1098/rsif.2022.0769>.
-/

@[expose] public section

open Finset Filter Topology

namespace Domains.Biology.Ecology.BdDbMoran

open Domains.Biology.Ecology.DeathBirthMoran (fitness replace fitness_pos replace_empty
  replace_univ)
open MathlibExt.Biology.PopulationGenetics.Moran (moranFixation)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The model -/

-- The transition matrix of a replacement process on mutant sets: in one step the ordered pair
-- `(u, v)` is chosen with weight `p S u v`, and the offspring of the individual at `u` replaces
-- the individual at `v`, so that the mutant set `S` becomes `replace S u v`. The entry at `(S, T)`
-- is the total weight of the pairs that lead from `S` to `T`.
noncomputable def replacementMatrix (p : Finset V → V → V → ℝ) :
    Matrix (Finset V) (Finset V) ℝ :=
  Matrix.of fun S T => ∑ u, ∑ v, p S u v * if replace S u v = T then 1 else 0

/-- **Weight of a replacement under Bd updating.** On the weighted graph $W$, with mutants of birth
parameter $r$ occupying $S$ and wild types of birth parameter $1$, the weight of the pair $(u, v)$
is $\frac{f_S(u)}{\sum_w f_S(w)} \cdot \frac{w_{uv}}{\sum_l w_{ul}}$: the vertex $u$ is chosen to
reproduce with weight $f_S(u) / \sum_w f_S(w)$, where $f_S(u) = r$ for $u \in S$ and $f_S(u) = 1$
otherwise, and the vertex $v$ with weight $w_{uv} / \sum_l w_{ul}$.

As on the page, $W$ is any real matrix and $r$ any real number, with division by $0$ read as $0$.

Source: as defined on the repository page `bd-matrix.md` in the folder
`evolutionary-dynamics-on-graphs/` of
`graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/`
`moran-processes-and-fixation-on-graphs/`, which credits [S. Yagoobi, N. Sharma and A. Traulsen,
*Categorizing update mechanisms for graph-structured metapopulations*][yagoobi2023categorizing]
(Appendix A.1 and Appendix A.2, Eqs. (A.5)–(A.6) (the transition probabilities of the mutant count))
(not read; unverified). -/
noncomputable def bdWeight (W : Matrix V V ℝ) (r : ℝ) (S : Finset V) (u v : V) : ℝ :=
  fitness r S u / (∑ w, fitness r S w) * (W u v / ∑ l, W u l)

/-- **Weight of a replacement under Db updating.** On the weighted graph $W$, with mutants of death
parameter $t$ occupying $S$ and wild types of death parameter $1$, the weight of the pair $(u, v)$
is $\frac{d_S(v)}{\sum_w d_S(w)} \cdot \frac{w_{vu}}{\sum_l w_{vl}}$: the vertex $v$ is chosen to
die with weight $d_S(v) / \sum_w d_S(w)$, where $d_S(v) = t$ for $v \in S$ and $d_S(v) = 1$
otherwise, and the vertex $u$ with weight $w_{vu} / \sum_l w_{vl}$.

As on the page, $W$ is any real matrix and $t$ any real number, with division by $0$ read as $0$.

Source: as defined on the repository page `db-matrix.md` in the folder
`evolutionary-dynamics-on-graphs/` of
`graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/`
`moran-processes-and-fixation-on-graphs/`, which credits [S. Yagoobi, N. Sharma and A. Traulsen,
*Categorizing update mechanisms for graph-structured metapopulations*][yagoobi2023categorizing]
(Appendix A.1 and Appendix A.2, Eqs. (A.7)–(A.8) (the transition probabilities of the mutant count))
(not read; unverified). -/
noncomputable def dbWeight (W : Matrix V V ℝ) (t : ℝ) (S : Finset V) (u v : V) : ℝ :=
  fitness t S v / (∑ w, fitness t S w) * (W v u / ∑ l, W v l)

/-- **Transition matrix of the Moran process with Bd updating on a weighted graph** (Yagoobi,
Sharma and Traulsen 2023, Appendix A.2). The finite vertex set `V` carries the weight matrix `W`,
with `w_uv = W u v` the weight of the link from `u` to `v`. A state is the set `S` of the vertices
occupied by mutants, of birth parameter `r`; the other vertices hold wild types, of birth parameter
`1`. In one step a vertex `u` is chosen to reproduce with weight `f_S(u) / ∑_w f_S(w)`, where
`f_S(u) = r` for `u ∈ S` and `f_S(u) = 1` otherwise, and a vertex `v` with weight
`w_uv / ∑_l w_ul`; the offspring of `u` replaces the individual at `v`, so the next state is
`S ∪ {v}` if `u ∈ S` and `S \ {v}` otherwise. The entry at `(S, T)` is the sum of
`f_S(u) / ∑_w f_S(w) * (w_uv / ∑_l w_ul)` over the pairs `(u, v)` whose next state is `T`. The
formula is defined for every real matrix and every `r`, with Lean's convention `x / 0 = 0`; for
nonnegative weights with positive row sums, `r > 0` and a nonempty `V` the weights are the
probabilities of the source's process.

Source: S. Yagoobi, N. Sharma and A. Traulsen, "Categorizing update mechanisms for
graph-structured metapopulations", J. R. Soc. Interface 20 (2023) 20220769, Appendix A.1 and
Appendix A.2, Eqs. (A.5)–(A.6) (the transition probabilities of the mutant count). -/
noncomputable def bdMatrix (W : Matrix V V ℝ) (r : ℝ) : Matrix (Finset V) (Finset V) ℝ :=
  replacementMatrix (bdWeight W r)

/-- **Transition matrix of the Moran process with Db updating on a weighted graph** (Yagoobi,
Sharma and Traulsen 2023, Appendix A.2). The finite vertex set `V` carries the weight matrix `W`,
with `w_vu = W v u` the weight of the link from `v` to `u`. A state is the set `S` of the vertices
occupied by mutants, of death parameter `t`; the other vertices hold wild types, of death parameter
`1`. In one step a vertex `v` is chosen to die with weight `d_S(v) / ∑_w d_S(w)`, where
`d_S(v) = t` for `v ∈ S` and `d_S(v) = 1` otherwise, and a vertex `u` with weight
`w_vu / ∑_l w_vl`; the offspring of `u` replaces the individual at `v`, so the next state is
`S ∪ {v}` if `u ∈ S` and `S \ {v}` otherwise. The entry at `(S, T)` is the sum of
`d_S(v) / ∑_w d_S(w) * (w_vu / ∑_l w_vl)` over the pairs `(u, v)` whose next state is `T`. The
formula is defined for every real matrix and every `t`, with Lean's convention `x / 0 = 0`; for
nonnegative weights with positive row sums, `t > 0` and a nonempty `V` the weights are the
probabilities of the source's process.

Source: S. Yagoobi, N. Sharma and A. Traulsen, "Categorizing update mechanisms for
graph-structured metapopulations", J. R. Soc. Interface 20 (2023) 20220769, Appendix A.1 and
Appendix A.2, Eqs. (A.7)–(A.8) (the transition probabilities of the mutant count). -/
noncomputable def dbMatrix (W : Matrix V V ℝ) (t : ℝ) : Matrix (Finset V) (Finset V) ℝ :=
  replacementMatrix (dbWeight W t)

/-- **Fixation probability of a Moran process on mutant sets.** For a real matrix `P` indexed by
the mutant sets of the finite vertex set `V`, `fixationProbFrom P S` is the limit as `n → ∞` of
the entry `Pⁿ(S, V)` of the `n`-th power of `P` at the all-mutant state `V`; `limUnder` gives an
unspecified value where the limit does not exist. When `P` is a stochastic matrix and `V` is
absorbing (`P(V, V) = 1`), `Pⁿ(S, V)` is the probability that the process started from `S` has
reached fixation within `n` steps, and the limit is the probability that the mutants started from
`S` fix.

Source: S. Yagoobi, N. Sharma and A. Traulsen, "Categorizing update mechanisms for
graph-structured metapopulations", J. R. Soc. Interface 20 (2023) 20220769, Appendix A.2 (the
fixation probability `ϕ(n)`). -/
noncomputable def fixationProbFrom (P : Matrix (Finset V) (Finset V) ℝ) (S : Finset V) : ℝ :=
  limUnder atTop fun n => (P ^ n) S univ

/-- **Two disjoint unit-weight edges.** The weights of the graph on the vertices $0, 1, 2, 3$ with
the two disjoint unit-weight edges $\{0, 1\}$ and $\{2, 3\}$:
$w_{01} = w_{10} = w_{23} = w_{32} = 1$, and all other weights are $0$.

Source: as defined on the repository page
`birth-death-and-death-birth-fixation-on-regular-weighted-graphs.md` in the folder
`update-mechanisms-on-graph-structured-metapopulations/` of
`graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/`
`moran-processes-and-fixation-on-graphs/evolutionary-dynamics-on-graphs/`, which credits
[S. Yagoobi, N. Sharma and A. Traulsen, *Categorizing update mechanisms for graph-structured
metapopulations*][yagoobi2023categorizing] (not read; unverified). -/
def twoEdges : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

/-! ### Replacement processes -/

section Replacement

variable {p : Finset V → V → V → ℝ}

-- The weighted sum of a function `g` over the next states, for any real weights; for nonnegative
-- weights that sum to `1` over the pairs it is the one-step expectation of `g`.
theorem sum_replacementMatrix_mul (p : Finset V → V → V → ℝ) (S : Finset V)
    (g : Finset V → ℝ) :
    ∑ T, replacementMatrix p S T * g T = ∑ u, ∑ v, p S u v * g (replace S u v) := by
  simp only [replacementMatrix, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

-- For weights that sum to `1` over the pairs, the weighted sum of a constant over the next states
-- is that constant.
theorem sum_replacementMatrix_mul_const (hsum : ∀ S, ∑ u, ∑ v, p S u v = 1) (S : Finset V)
    (c : ℝ) : ∑ T, replacementMatrix p S T * c = c := by
  rw [sum_replacementMatrix_mul]
  simp_rw [← sum_mul]
  rw [hsum S, one_mul]

-- For nonnegative weights that sum to `1` over the pairs, the matrix is stochastic.
theorem replacementMatrix_mem_rowStochastic (hp : ∀ S u v, 0 ≤ p S u v)
    (hsum : ∀ S, ∑ u, ∑ v, p S u v = 1) :
    replacementMatrix p ∈ Matrix.rowStochastic ℝ (Finset V) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun S T => ?_, fun S => ?_⟩
  · simp only [replacementMatrix, Matrix.of_apply]
    exact sum_nonneg fun u _ => sum_nonneg fun v _ =>
      mul_nonneg (hp S u v) (by split_ifs <;> norm_num)
  · simpa using sum_replacementMatrix_mul_const hsum S 1

-- For weights that sum to `1` over the pairs, the states `∅` and `univ` are absorbing.
theorem replacementMatrix_empty_empty (hsum : ∀ S, ∑ u, ∑ v, p S u v = 1) :
    replacementMatrix p ∅ ∅ = 1 := by
  simpa [replacementMatrix, replace_empty] using hsum ∅

theorem replacementMatrix_univ_univ (hsum : ∀ S, ∑ u, ∑ v, p S u v = 1) :
    replacementMatrix p univ univ = 1 := by
  simpa [replacementMatrix, replace_univ] using hsum univ

-- For nonnegative weights, the entry at `(S, S ∪ {v})` is at least the weight of a pair `(u, v)`
-- with `u ∈ S`.
theorem le_replacementMatrix_insert (hp : ∀ S u v, 0 ≤ p S u v) {S : Finset V} {u : V}
    (hu : u ∈ S) (v : V) : p S u v ≤ replacementMatrix p S (insert v S) := by
  have hterm (u' v' : V) :
      0 ≤ p S u' v' * if replace S u' v' = insert v S then (1 : ℝ) else 0 :=
    mul_nonneg (hp S u' v') (by split_ifs <;> norm_num)
  simp only [replacementMatrix, Matrix.of_apply]
  refine le_trans ?_ (single_le_sum (f := fun u' => ∑ v', p S u' v' *
    if replace S u' v' = insert v S then (1 : ℝ) else 0)
    (fun u' _ => sum_nonneg fun v' _ => hterm u' v') (mem_univ u))
  refine le_trans ?_ (single_le_sum (f := fun v' => p S u v' *
    if replace S u v' = insert v S then (1 : ℝ) else 0) (fun v' _ => hterm u v') (mem_univ v))
  simp [replace, hu]

-- For nonnegative weights that sum to `1` over the pairs, if from every state other than `∅`
-- and `univ` some pair `(u, v)` with `u ∈ S` and `v ∉ S` has positive weight, then every
-- nonempty state reaches `univ` with positive probability.
theorem exists_pow_pos_univ (hp : ∀ S u v, 0 ≤ p S u v) (hsum : ∀ S, ∑ u, ∑ v, p S u v = 1)
    (hstep : ∀ S : Finset V, S ≠ ∅ → S ≠ univ → ∃ u ∈ S, ∃ v ∉ S, 0 < p S u v)
    {S : Finset V} (hS : S ≠ ∅) : ∃ n, 0 < (replacementMatrix p ^ n) S univ := by
  have hP := replacementMatrix_mem_rowStochastic hp hsum
  suffices key : ∀ k, ∀ S : Finset V, #(univ \ S) = k → S ≠ ∅ →
      ∃ n, 0 < (replacementMatrix p ^ n) S univ from key _ S rfl hS
  intro k
  induction k with
  | zero =>
    intro S hk _
    have hSU : S = univ := by
      rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hk
      exact univ_subset_iff.mp hk
    exact ⟨0, by simp [hSU]⟩
  | succ k ih =>
    intro S hk hS0
    have hSU : S ≠ univ := by
      rintro rfl
      simp at hk
    obtain ⟨u, hu, v, hv, hpos⟩ := hstep S hS0 hSU
    have hk' : #(univ \ insert v S) = k := by
      rw [sdiff_insert, card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ v, hv⟩), hk,
        Nat.add_sub_cancel]
    obtain ⟨n, hn⟩ := ih (insert v S) hk' (insert_nonempty v S).ne_empty
    refine ⟨n + 1, ?_⟩
    rw [pow_succ', Matrix.mul_apply]
    calc 0 < replacementMatrix p S (insert v S) * (replacementMatrix p ^ n) (insert v S) univ :=
          mul_pos (hpos.trans_le (le_replacementMatrix_insert hp hu v)) hn
      _ ≤ ∑ T, replacementMatrix p S T * (replacementMatrix p ^ n) T univ :=
          single_le_sum (f := fun T => replacementMatrix p S T * (replacementMatrix p ^ n) T univ)
            (fun T _ => mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hP)
              (Matrix.nonneg_of_mem_rowStochastic (pow_mem hP n))) (mem_univ _)

-- For any real weights, the weighted sum of the one-step changes of a function `g` of the mutant
-- set, as a sum over the ordered pairs `(u, v)` with `u ∈ S` and `v ∉ S`: the offspring of `u`
-- replaces `v`, or the offspring of `v` replaces `u`; the pairs with both vertices on the same side
-- leave the state unchanged.
theorem sum_mul_sub_eq_sum_cut (p : Finset V → V → V → ℝ) (S : Finset V) (g : Finset V → ℝ) :
    ∑ u, ∑ v, p S u v * (g (replace S u v) - g S) =
      ∑ u ∈ S, ∑ v ∈ univ \ S, (p S u v * (g (insert v S) - g S) +
        p S v u * (g (S.erase u) - g S)) := by
  have hsplit (u v : V) : p S u v * (g (replace S u v) - g S) =
      (if u ∈ S ∧ v ∉ S then p S u v * (g (insert v S) - g S) else 0) +
        (if u ∉ S ∧ v ∈ S then p S u v * (g (S.erase v) - g S) else 0) := by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simp [replace, hu, hv, insert_eq_of_mem hv]
    · simp [replace, hu, hv]
    · simp [replace, hu, hv]
    · simp [replace, hu, hv]
  simp_rw [hsplit, sum_add_distrib]
  rw [Finset.sum_comm (f := fun u v =>
    if u ∉ S ∧ v ∈ S then p S u v * (g (S.erase v) - g S) else 0)]
  rw [← sum_add_distrib]
  simp_rw [← sum_add_distrib]
  rw [← sum_filter_add_sum_filter_not univ (· ∈ S)]
  have hout : ∑ u ∈ univ.filter (fun u => u ∉ S), ∑ v,
      ((if u ∈ S ∧ v ∉ S then p S u v * (g (insert v S) - g S) else 0) +
        (if v ∉ S ∧ u ∈ S then p S v u * (g (S.erase u) - g S) else 0)) = 0 := by
    refine sum_eq_zero fun u hu => sum_eq_zero fun v _ => ?_
    have hu' : u ∉ S := (mem_filter.mp hu).2
    simp [hu']
  rw [hout, add_zero, filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun u hu => ?_
  rw [← sum_filter_add_sum_filter_not univ (· ∈ S)]
  have hin : ∑ v ∈ univ.filter (fun v => v ∈ S),
      ((if u ∈ S ∧ v ∉ S then p S u v * (g (insert v S) - g S) else 0) +
        (if v ∉ S ∧ u ∈ S then p S v u * (g (S.erase u) - g S) else 0)) = 0 := by
    refine sum_eq_zero fun v hv => ?_
    have hv' : v ∈ S := (mem_filter.mp hv).2
    simp [hv']
  rw [hin, zero_add, ← sdiff_eq_filter]
  refine sum_congr rfl fun v hv => ?_
  have hv' : v ∉ S := (mem_sdiff.mp hv).2
  simp [hu, hv']

-- For weights that sum to `1` over the pairs, a function `g` of the mutant set solves the
-- first-step equation at `S` when, for every `u ∈ S` and `v ∉ S`, the weighted changes of `g`
-- along the pairs `(u, v)` and `(v, u)` cancel.
theorem sum_replacementMatrix_mul_eq_of_cut (hsum : ∀ S, ∑ u, ∑ v, p S u v = 1) (S : Finset V)
    {g : Finset V → ℝ} (h : ∀ u ∈ S, ∀ v ∉ S,
      p S u v * (g (insert v S) - g S) + p S v u * (g (S.erase u) - g S) = 0) :
    ∑ T, replacementMatrix p S T * g T = g S := by
  have hcut := sum_mul_sub_eq_sum_cut p S g
  rw [sum_eq_zero fun u hu => sum_eq_zero fun v hv => h u hu v (mem_sdiff.mp hv).2] at hcut
  have hsplit : ∑ u, ∑ v, p S u v * g (replace S u v) =
      ∑ u, ∑ v, p S u v * (g (replace S u v) - g S) + (∑ u, ∑ v, p S u v) * g S := by
    simp only [mul_sub, sum_sub_distrib, sum_mul]
    ring
  rw [sum_replacementMatrix_mul, hsplit, hcut, hsum S, zero_add, one_mul]

-- The fixation probability of a replacement process: for nonnegative weights that sum to `1`
-- over the pairs, if from every state other than `∅` and `univ` some pair `(u, v)` with `u ∈ S`
-- and `v ∉ S` has positive weight, then every solution of the first-step equations at the states
-- other than `∅` and `univ`, with the values `0` at `∅` and `1` at `univ`, is the fixation
-- probability.
theorem fixationProbFrom_replacementMatrix_eq (hp : ∀ S u v, 0 ≤ p S u v)
    (hsum : ∀ S, ∑ u, ∑ v, p S u v = 1)
    (hstep : ∀ S : Finset V, S ≠ ∅ → S ≠ univ → ∃ u ∈ S, ∃ v ∉ S, 0 < p S u v)
    {φ : Finset V → ℝ} (h0 : φ ∅ = 0) (h1 : φ univ = 1)
    (hφ : ∀ S, S ≠ ∅ → S ≠ univ → φ S = ∑ T, replacementMatrix p S T * φ T) (S : Finset V) :
    fixationProbFrom (replacementMatrix p) S = φ S := by
  have hP := replacementMatrix_mem_rowStochastic hp hsum
  refine Matrix.limUnder_pow_apply_eq_of_harmonic hP (B := {∅, univ}) ?_ ?_ (by simp) ?_ h1 ?_ S
  · rintro b (rfl | rfl)
    · exact replacementMatrix_empty_empty hsum
    · exact replacementMatrix_univ_univ hsum
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    obtain ⟨n, hn⟩ := exists_pow_pos_univ hp hsum hstep hx.1
    exact ⟨n, univ, by simp, hn⟩
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    exact hφ x hx.1 hx.2
  · rintro b (rfl | rfl) hb
    · exact h0
    · exact absurd rfl hb

-- From a family of mutant sets that no pair of nonzero weight leaves, and that misses `univ`, the
-- limit `fixationProbFrom` is `0`.
theorem fixationProbFrom_eq_zero_of_closed {C : Set (Finset V)}
    (hC : ∀ S ∈ C, ∀ u v, p S u v ≠ 0 → replace S u v ∈ C) (hU : univ ∉ C) {S : Finset V}
    (hS : S ∈ C) : fixationProbFrom (replacementMatrix p) S = 0 := by
  have hclosed : ∀ S ∈ C, ∀ T ∉ C, replacementMatrix p S T = 0 := by
    intro S hS T hT
    simp only [replacementMatrix, Matrix.of_apply]
    refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
    by_cases huv : p S u v = 0
    · rw [huv, zero_mul]
    · have hne : replace S u v ≠ T := fun h => hT (h ▸ hC S hS u v huv)
      simp [hne]
  classical
  -- `C` and its complement are the blocks of a block-triangular matrix (`false < true`)
  have hBT : (replacementMatrix p).BlockTriangular fun T => decide (T ∈ C) := by
    intro T T' hlt
    by_cases hT : T ∈ C
    · by_cases hT' : T' ∈ C
      · simp [hT, hT'] at hlt
      · exact hclosed T hT T' hT'
    · simp only [decide_eq_false hT] at hlt
      exact absurd hlt (by cases decide (T' ∈ C) <;> decide)
  have h : (fun n => (replacementMatrix p ^ n) S univ) = fun _ => 0 :=
    funext fun n => hBT.pow n (by simp [hS, hU])
  rw [fixationProbFrom, h]
  exact tendsto_const_nhds.limUnder_eq

end Replacement

/-! ### Edges leaving a set of vertices -/

-- On a connected support, symmetric weights give an edge of positive weight leaving every
-- nonempty proper set of vertices.
omit [DecidableEq V] in
theorem exists_pos_of_connected {W : Matrix V V ℝ} (hsymm : W.IsSymm)
    (hconn : (SimpleGraph.fromRel fun i j => 0 < W i j).Connected) {S : Finset V}
    (hS0 : S ≠ ∅) (hSU : S ≠ univ) : ∃ u ∈ S, ∃ v ∉ S, 0 < W u v := by
  obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr hS0
  obtain ⟨z, hz⟩ : ∃ z, z ∉ S := by
    by_contra! h
    exact hSU (eq_univ_of_forall h)
  obtain ⟨u, hu, v, hv, h | h⟩ := hconn.preconnected.exists_rel_of_mem_of_notMem
    (s := (S : Set V)) (mem_coe.mpr hw) (fun h => hz (mem_coe.mp h))
  · exact ⟨u, mem_coe.mp hu, v, fun h' => hv (mem_coe.mpr h'), h⟩
  · exact ⟨u, mem_coe.mp hu, v, fun h' => hv (mem_coe.mpr h'), hsymm.apply u v ▸ h⟩

/-! ### Bd updating -/

section Bd

variable {W : Matrix V V ℝ} {r : ℝ}

-- Under Bd updating, the weights of the pairs are nonnegative for nonnegative weights `W` and
-- `r > 0`; they sum to `1` for positive row sums and a nonempty vertex set; and a pair joined
-- by an edge of positive weight has positive weight.
theorem bdWeight_nonneg (hW : ∀ i j, 0 ≤ W i j) (hr : 0 < r) (S : Finset V) (u v : V) :
    0 ≤ bdWeight W r S u v :=
  mul_nonneg (div_nonneg (fitness_pos hr S u).le (sum_nonneg fun w _ => (fitness_pos hr S w).le))
    (div_nonneg (hW u v) (sum_nonneg fun l _ => hW u l))

theorem sum_bdWeight [Nonempty V] (hr : 0 < r) (hpos : ∀ i, 0 < ∑ l, W i l) (S : Finset V) :
    ∑ u, ∑ v, bdWeight W r S u v = 1 := by
  have hW1 (u : V) : (∑ v, W u v) / (∑ l, W u l) = 1 := div_self (hpos u).ne'
  simp only [bdWeight]
  simp_rw [← mul_sum, ← sum_div, hW1, mul_one, ← sum_div]
  exact div_self (sum_pos (fun w _ => fitness_pos hr S w) univ_nonempty).ne'

theorem bdWeight_pos [Nonempty V] (hW : ∀ i j, 0 ≤ W i j) (hr : 0 < r) (S : Finset V)
    {u v : V} (huv : 0 < W u v) : 0 < bdWeight W r S u v :=
  mul_pos (div_pos (fitness_pos hr S u) (sum_pos (fun w _ => fitness_pos hr S w) univ_nonempty))
    (div_pos huv (huv.trans_le (single_le_sum (fun l _ => hW u l) (mem_univ v))))

-- For nonnegative weights with positive row sums, `r > 0` and a nonempty vertex set, the matrix
-- of Bd updating is stochastic.
theorem bdMatrix_mem_rowStochastic [Nonempty V] (hW : ∀ i j, 0 ≤ W i j) (hr : 0 < r)
    (hpos : ∀ i, 0 < ∑ l, W i l) : bdMatrix W r ∈ Matrix.rowStochastic ℝ (Finset V) :=
  replacementMatrix_mem_rowStochastic (bdWeight_nonneg hW hr) (sum_bdWeight hr hpos)

-- For symmetric weights with a common row sum, the weighted changes of `S ↦ c ^ |S|`, with
-- `c = r⁻¹` and `r > 0`, along the two moves of Bd updating across an edge leaving `S` cancel; so
-- do those of `S ↦ |S|` when `r = 1`.
theorem bd_cut (hsymm : W.IsSymm) {α : ℝ} (hrow : ∀ i, ∑ j, W i j = α) (hr : 0 < r)
    {S : Finset V} {u v : V} (hu : u ∈ S) (hv : v ∉ S) :
    bdWeight W r S u v * (r⁻¹ ^ #(insert v S) - r⁻¹ ^ #S) +
      bdWeight W r S v u * (r⁻¹ ^ #(S.erase u) - r⁻¹ ^ #S) = 0 := by
  have hrx : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  have hfu : fitness r S u = r := by simp [fitness, hu]
  have hfv : fitness r S v = 1 := by simp [fitness, hv]
  rw [card_insert_of_notMem hv, ← card_erase_add_one hu]
  simp only [bdWeight, hfu, hfv, hrow, hsymm.apply u v]
  linear_combination (W u v / ((∑ w, fitness r S w) * α)) * r⁻¹ ^ #(S.erase u) * (r⁻¹ - 1) * hrx

theorem bd_cut_card (hsymm : W.IsSymm) {α : ℝ} (hrow : ∀ i, ∑ j, W i j = α) {S : Finset V}
    {u v : V} (hu : u ∈ S) (hv : v ∉ S) :
    bdWeight W 1 S u v * ((#(insert v S) : ℝ) - #S) +
      bdWeight W 1 S v u * ((#(S.erase u) : ℝ) - #S) = 0 := by
  rw [card_insert_of_notMem hv, ← card_erase_add_one hu]
  simp only [bdWeight, fitness, ite_self, hrow, hsymm.apply u v]
  push_cast
  ring

end Bd

/-! ### Db updating -/

section Db

variable {W : Matrix V V ℝ} {t : ℝ}

-- Under Db updating, the weights of the pairs are nonnegative for nonnegative weights `W` and
-- `t > 0`; they sum to `1` for positive row sums and a nonempty vertex set; and a pair joined
-- by an edge of positive weight from the dying vertex has positive weight.
theorem dbWeight_nonneg (hW : ∀ i j, 0 ≤ W i j) (ht : 0 < t) (S : Finset V) (u v : V) :
    0 ≤ dbWeight W t S u v :=
  mul_nonneg (div_nonneg (fitness_pos ht S v).le (sum_nonneg fun w _ => (fitness_pos ht S w).le))
    (div_nonneg (hW v u) (sum_nonneg fun l _ => hW v l))

theorem sum_dbWeight [Nonempty V] (ht : 0 < t) (hpos : ∀ i, 0 < ∑ l, W i l) (S : Finset V) :
    ∑ u, ∑ v, dbWeight W t S u v = 1 := by
  have hW1 (v : V) : (∑ u, W v u) / (∑ l, W v l) = 1 := div_self (hpos v).ne'
  simp only [dbWeight]
  rw [Finset.sum_comm]
  simp_rw [← mul_sum, ← sum_div, hW1, mul_one, ← sum_div]
  exact div_self (sum_pos (fun w _ => fitness_pos ht S w) univ_nonempty).ne'

theorem dbWeight_pos [Nonempty V] (hW : ∀ i j, 0 ≤ W i j) (ht : 0 < t) (S : Finset V)
    {u v : V} (hvu : 0 < W v u) : 0 < dbWeight W t S u v :=
  mul_pos (div_pos (fitness_pos ht S v) (sum_pos (fun w _ => fitness_pos ht S w) univ_nonempty))
    (div_pos hvu (hvu.trans_le (single_le_sum (fun l _ => hW v l) (mem_univ u))))

-- For nonnegative weights with positive row sums, `t > 0` and a nonempty vertex set, the matrix
-- of Db updating is stochastic.
theorem dbMatrix_mem_rowStochastic [Nonempty V] (hW : ∀ i j, 0 ≤ W i j) (ht : 0 < t)
    (hpos : ∀ i, 0 < ∑ l, W i l) : dbMatrix W t ∈ Matrix.rowStochastic ℝ (Finset V) :=
  replacementMatrix_mem_rowStochastic (dbWeight_nonneg hW ht) (sum_dbWeight ht hpos)

-- For symmetric weights with a common row sum, the weighted changes of `S ↦ t ^ |S|` along the
-- two moves of Db updating across an edge leaving `S` cancel; so do those of `S ↦ |S|` when
-- `t = 1`.
theorem db_cut (hsymm : W.IsSymm) {α : ℝ} (hrow : ∀ i, ∑ j, W i j = α) {S : Finset V}
    {u v : V} (hu : u ∈ S) (hv : v ∉ S) :
    dbWeight W t S u v * (t ^ #(insert v S) - t ^ #S) +
      dbWeight W t S v u * (t ^ #(S.erase u) - t ^ #S) = 0 := by
  have hfu : fitness t S u = t := by simp [fitness, hu]
  have hfv : fitness t S v = 1 := by simp [fitness, hv]
  rw [card_insert_of_notMem hv, ← card_erase_add_one hu]
  simp only [dbWeight, hfu, hfv, hrow, hsymm.apply u v]
  ring

theorem db_cut_card (hsymm : W.IsSymm) {α : ℝ} (hrow : ∀ i, ∑ j, W i j = α) {S : Finset V}
    {u v : V} (hu : u ∈ S) (hv : v ∉ S) :
    dbWeight W 1 S u v * ((#(insert v S) : ℝ) - #S) +
      dbWeight W 1 S v u * ((#(S.erase u) : ℝ) - #S) = 0 := by
  rw [card_insert_of_notMem hv, ← card_erase_add_one hu]
  simp only [dbWeight, fitness, ite_self, hrow, hsymm.apply u v]
  push_cast
  ring

end Db

/-! ### Fixation probabilities from the cancellation along the cut -/

section Formula

variable {p : Finset V → V → V → ℝ}

-- For a replacement process whose weights are nonnegative, sum to `1` over the pairs and give
-- every state other than `∅` and `univ` a pair of positive weight that adds a mutant: if the
-- weighted changes of `S ↦ c ^ |S|` across each pair `(u, v)` with `u ∈ S`, `v ∉ S` cancel, and
-- `c ^ N ≠ 1`, then the fixation probability from `S` is `(1 - c ^ |S|) / (1 - c ^ N)`.
theorem fixationProbFrom_eq_of_cut_pow (hp : ∀ S u v, 0 ≤ p S u v)
    (hsum : ∀ S, ∑ u, ∑ v, p S u v = 1)
    (hstep : ∀ S : Finset V, S ≠ ∅ → S ≠ univ → ∃ u ∈ S, ∃ v ∉ S, 0 < p S u v) {c : ℝ}
    (hc : c ^ Fintype.card V ≠ 1)
    (hcut : ∀ S : Finset V, ∀ u ∈ S, ∀ v ∉ S,
      p S u v * (c ^ #(insert v S) - c ^ #S) + p S v u * (c ^ #(S.erase u) - c ^ #S) = 0)
    (S : Finset V) :
    fixationProbFrom (replacementMatrix p) S = (1 - c ^ #S) / (1 - c ^ Fintype.card V) := by
  have hd : 1 - c ^ Fintype.card V ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
  refine fixationProbFrom_replacementMatrix_eq hp hsum hstep
    (φ := fun T => (1 - c ^ #T) / (1 - c ^ Fintype.card V)) (by simp)
    (by rw [card_univ, div_self hd]) (fun T _ _ => ?_) S
  have hg := sum_replacementMatrix_mul_eq_of_cut hsum T (g := fun T' => c ^ #T') (hcut T)
  have hsplit : ∑ T', replacementMatrix p T T' * ((1 - c ^ #T') / (1 - c ^ Fintype.card V)) =
      (∑ T', replacementMatrix p T T' * 1 - ∑ T', replacementMatrix p T T' * c ^ #T') /
        (1 - c ^ Fintype.card V) := by
    rw [sub_div, sum_div, sum_div, ← sum_sub_distrib]
    exact sum_congr rfl fun T' _ => by ring
  rw [hsplit, sum_replacementMatrix_mul_const hsum T 1, hg]

-- Under the same hypotheses on the weights, on a nonempty vertex set: if the weighted changes of
-- `S ↦ |S|` across each pair `(u, v)` with `u ∈ S`, `v ∉ S` cancel, then the fixation probability
-- from `S` is `|S| / N`.
theorem fixationProbFrom_eq_of_cut_card [Nonempty V] (hp : ∀ S u v, 0 ≤ p S u v)
    (hsum : ∀ S, ∑ u, ∑ v, p S u v = 1)
    (hstep : ∀ S : Finset V, S ≠ ∅ → S ≠ univ → ∃ u ∈ S, ∃ v ∉ S, 0 < p S u v)
    (hcut : ∀ S : Finset V, ∀ u ∈ S, ∀ v ∉ S,
      p S u v * ((#(insert v S) : ℝ) - #S) + p S v u * ((#(S.erase u) : ℝ) - #S) = 0)
    (S : Finset V) :
    fixationProbFrom (replacementMatrix p) S = #S / Fintype.card V := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine fixationProbFrom_replacementMatrix_eq hp hsum hstep
    (φ := fun T => (#T : ℝ) / Fintype.card V) (by simp) (by rw [card_univ, div_self hN])
    (fun T _ _ => ?_) S
  have hg := sum_replacementMatrix_mul_eq_of_cut hsum T (g := fun T' => (#T' : ℝ)) (hcut T)
  have hsplit : ∑ T', replacementMatrix p T T' * ((#T' : ℝ) / Fintype.card V) =
      (∑ T', replacementMatrix p T T' * (#T' : ℝ)) / Fintype.card V := by
    rw [sum_div]
    exact sum_congr rfl fun T' _ => by ring
  rw [hsplit, hg]

end Formula

/-! ### Two disjoint edges -/

-- Under the weights `twoEdges`, an edge of nonzero weight joins two vertices on the same side of
-- `{0, 1}`.
theorem mem_pair_iff_of_twoEdges_ne_zero {u v : Fin 4} (h : twoEdges u v ≠ 0) :
    u ∈ ({0, 1} : Finset (Fin 4)) ↔ v ∈ ({0, 1} : Finset (Fin 4)) := by
  fin_cases u <;> fin_cases v <;> simp_all [twoEdges]

-- For a replacement process on `Fin 4` whose pairs of nonzero weight join two vertices on the same
-- side of `{0, 1}`, the limit `fixationProbFrom` from `{0, 1}` is `0`.
theorem fixationProbFrom_pair_eq_zero {p : Finset (Fin 4) → Fin 4 → Fin 4 → ℝ}
    (hp : ∀ T u v, p T u v ≠ 0 →
      (u ∈ ({0, 1} : Finset (Fin 4)) ↔ v ∈ ({0, 1} : Finset (Fin 4)))) :
    fixationProbFrom (replacementMatrix p) {0, 1} = 0 := by
  refine fixationProbFrom_eq_zero_of_closed (C := {T | T ⊆ {0, 1}}) (fun T hT u v huv => ?_)
    (fun h => ?_) (by simp)
  · have hb := hp T u v huv
    simp only [Set.mem_ofPred_eq] at hT ⊢
    unfold replace
    split_ifs with hu
    · exact insert_subset (hb.mp (hT hu)) hT
    · exact (erase_subset v T).trans hT
  · have h2 := (Set.mem_ofPred_eq ▸ h) (mem_univ 2)
    simp at h2

/-! ### Fixation on undirected regular graphs -/

/-- **Fixation under Bd and Db updating on an undirected regular weighted graph** (Yagoobi, Sharma
and Traulsen 2023, Appendix A.2). Let `W` be a real matrix indexed by the finite vertex set `V` of
size `N`, with nonnegative symmetric weights `w_ij = W i j = w_ji ≥ 0`, a common positive row sum
`∑_l w_il = α > 0` for every `i` (the graph is regular), and a connected support: the simple graph
on `V` with an edge `{i, j}` whenever `i ≠ j` and `w_ij > 0` is connected. Let `r > 0` and
`t > 0`, and let `S` be a mutant set with `n = |S|` mutants. Write `ρ_Bd(S)` and `ρ_Db(S)` for
`fixationProbFrom (bdMatrix W r) S` and `fixationProbFrom (dbMatrix W t) S`. Then:

1. the matrices `bdMatrix W r` and `dbMatrix W t` are stochastic and the all-mutant state `V` is
   absorbing for both, and the probability `Pᵏ(S, V)` of fixation within `k` steps converges to
   `ρ_Bd(S)` and to `ρ_Db(S)` as `k → ∞`, so these are the probabilities that the mutants started
   from `S` fix under Bd and under Db updating;
2. if `r ≠ 1`, then `ρ_Bd(S) = (1 - r⁻¹ ^ n) / (1 - r⁻¹ ^ N)`;
3. if `t ≠ 1`, then `ρ_Db(S) = (1 - t ^ n) / (1 - t ^ N)`;
4. Db updating with death parameter `1 / r` has the same fixation probability from `S` as Bd
   updating with birth parameter `r`, and it equals `moranFixation r N n`, the fixation
   probability of the well-mixed Moran process started from `n` mutants (for every `r > 0`; it is
   `n / N` when `r = 1`);
5. connectedness cannot be dropped: the weights `twoEdges` of the graph on `{0, 1, 2, 3}` with the
   two disjoint unit-weight edges `{0, 1}` and `{2, 3}` are nonnegative and symmetric with every
   row sum `1`, their support is not connected, and for every `r' > 0` and `t' > 0` the matrices
   `bdMatrix twoEdges r'` and `dbMatrix twoEdges t'` are stochastic with `V` absorbing, and the
   mutants that fill the edge `{0, 1}` fix with probability `0` under both updates, while the
   formula of item 2 with `N = 4`, `n = 2` and `r = 2` gives
   `(1 - 2⁻¹ ^ 2) / (1 - 2⁻¹ ^ 4) = 4 / 5`.

Source: S. Yagoobi, N. Sharma and A. Traulsen, "Categorizing update mechanisms for
graph-structured metapopulations", J. R. Soc. Interface 20 (2023) 20220769, Appendix A.2 (items 2,
3 and 4 for `r ≠ 1`); items 1 and 5, and item 4 for `r = 1`, are derived here. -/
theorem fixationProbFrom_bd_db_of_isSymm_of_regular {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (hsymm : W.IsSymm) {α : ℝ} (hα : 0 < α) (hrow : ∀ i, ∑ j, W i j = α)
    (hconn : (SimpleGraph.fromRel fun i j => 0 < W i j).Connected) {r t : ℝ} (hr : 0 < r)
    (ht : 0 < t) (S : Finset V) :
    (bdMatrix W r ∈ Matrix.rowStochastic ℝ (Finset V) ∧ bdMatrix W r univ univ = 1 ∧
      dbMatrix W t ∈ Matrix.rowStochastic ℝ (Finset V) ∧ dbMatrix W t univ univ = 1 ∧
      Tendsto (fun k => (bdMatrix W r ^ k) S univ) atTop
        (𝓝 (fixationProbFrom (bdMatrix W r) S)) ∧
      Tendsto (fun k => (dbMatrix W t ^ k) S univ) atTop
        (𝓝 (fixationProbFrom (dbMatrix W t) S))) ∧
    (r ≠ 1 → fixationProbFrom (bdMatrix W r) S =
      (1 - r⁻¹ ^ #S) / (1 - r⁻¹ ^ Fintype.card V)) ∧
    (t ≠ 1 → fixationProbFrom (dbMatrix W t) S = (1 - t ^ #S) / (1 - t ^ Fintype.card V)) ∧
    (fixationProbFrom (dbMatrix W r⁻¹) S = fixationProbFrom (bdMatrix W r) S ∧
      fixationProbFrom (bdMatrix W r) S = moranFixation r (Fintype.card V) #S) ∧
    ((∀ i j, 0 ≤ twoEdges i j) ∧ twoEdges.IsSymm ∧ (∀ i, ∑ j, twoEdges i j = 1) ∧
      ¬(SimpleGraph.fromRel fun i j => 0 < twoEdges i j).Connected ∧
      (∀ r' : ℝ, 0 < r' → bdMatrix twoEdges r' ∈ Matrix.rowStochastic ℝ (Finset (Fin 4)) ∧
        bdMatrix twoEdges r' univ univ = 1 ∧ fixationProbFrom (bdMatrix twoEdges r') {0, 1} = 0) ∧
      (∀ t' : ℝ, 0 < t' → dbMatrix twoEdges t' ∈ Matrix.rowStochastic ℝ (Finset (Fin 4)) ∧
        dbMatrix twoEdges t' univ univ = 1 ∧ fixationProbFrom (dbMatrix twoEdges t') {0, 1} = 0) ∧
      (1 - (2 : ℝ)⁻¹ ^ #({0, 1} : Finset (Fin 4))) / (1 - (2 : ℝ)⁻¹ ^ Fintype.card (Fin 4)) =
        4 / 5) := by
  have : Nonempty V := hconn.nonempty
  have hpos (i : V) : 0 < ∑ l, W i l := by rw [hrow i]; exact hα
  have hN : Fintype.card V ≠ 0 := Fintype.card_ne_zero
  have hbd_step {r : ℝ} (hr : 0 < r) (S : Finset V) (h0 : S ≠ ∅) (hU : S ≠ univ) :
      ∃ u ∈ S, ∃ v ∉ S, 0 < bdWeight W r S u v := by
    obtain ⟨u, hu, v, hv, huv⟩ := exists_pos_of_connected hsymm hconn h0 hU
    exact ⟨u, hu, v, hv, bdWeight_pos hW hr S huv⟩
  have hdb_step {t : ℝ} (ht : 0 < t) (S : Finset V) (h0 : S ≠ ∅) (hU : S ≠ univ) :
      ∃ u ∈ S, ∃ v ∉ S, 0 < dbWeight W t S u v := by
    obtain ⟨u, hu, v, hv, huv⟩ := exists_pos_of_connected hsymm hconn h0 hU
    exact ⟨u, hu, v, hv, dbWeight_pos hW ht S (by rw [hsymm.apply u v]; exact huv)⟩
  have hpow {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≠ 1) : c ^ Fintype.card V ≠ 1 := fun h =>
    hc1 ((pow_eq_one_iff_of_nonneg hc0 hN).mp h)
  have hbd {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) (S : Finset V) :
      fixationProbFrom (bdMatrix W r) S = (1 - r⁻¹ ^ #S) / (1 - r⁻¹ ^ Fintype.card V) :=
    fixationProbFrom_eq_of_cut_pow (bdWeight_nonneg hW hr) (sum_bdWeight hr hpos) (hbd_step hr)
      (hpow (inv_nonneg.mpr hr.le) (fun h => hr1 (inv_eq_one.mp h)))
      (fun _ _ hu _ hv => bd_cut hsymm hrow hr hu hv) S
  have hdb {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) (S : Finset V) :
      fixationProbFrom (dbMatrix W t) S = (1 - t ^ #S) / (1 - t ^ Fintype.card V) :=
    fixationProbFrom_eq_of_cut_pow (dbWeight_nonneg hW ht) (sum_dbWeight ht hpos) (hdb_step ht)
      (hpow ht.le ht1) (fun _ _ hu _ hv => db_cut hsymm hrow hu hv) S
  have hbdU := replacementMatrix_univ_univ (sum_bdWeight (W := W) hr hpos)
  have hdbU := replacementMatrix_univ_univ (sum_dbWeight (W := W) ht hpos)
  refine ⟨⟨bdMatrix_mem_rowStochastic hW hr hpos, hbdU, dbMatrix_mem_rowStochastic hW ht hpos,
    hdbU, Matrix.tendsto_pow_apply_of_absorbing (bdMatrix_mem_rowStochastic hW hr hpos) hbdU S,
    Matrix.tendsto_pow_apply_of_absorbing (dbMatrix_mem_rowStochastic hW ht hpos) hdbU S⟩,
    fun hr1 => hbd hr hr1 S, fun ht1 => hdb ht ht1 S, ?_, ?_⟩
  · by_cases hr1 : r = 1
    · subst hr1
      have hbd1 : fixationProbFrom (bdMatrix W 1) S = #S / Fintype.card V :=
        fixationProbFrom_eq_of_cut_card (bdWeight_nonneg hW one_pos) (sum_bdWeight one_pos hpos)
          (hbd_step one_pos) (fun _ _ hu _ hv => bd_cut_card hsymm hrow hu hv) S
      have hdb1 : fixationProbFrom (dbMatrix W 1) S = #S / Fintype.card V :=
        fixationProbFrom_eq_of_cut_card (dbWeight_nonneg hW one_pos) (sum_dbWeight one_pos hpos)
          (hdb_step one_pos) (fun _ _ hu _ hv => db_cut_card hsymm hrow hu hv) S
      rw [inv_one, hbd1, hdb1]
      simp [moranFixation]
    · have hr1' : r⁻¹ ≠ 1 := fun h => hr1 (inv_eq_one.mp h)
      rw [hdb (inv_pos.mpr hr) hr1' S, hbd hr hr1 S]
      simp [moranFixation, hr1]
  · have hrow2 (i : Fin 4) : ∑ j, twoEdges i j = 1 := by
      fin_cases i <;> simp [twoEdges, Fin.sum_univ_four]
    have hW2 (i j : Fin 4) : 0 ≤ twoEdges i j := by
      fin_cases i <;> fin_cases j <;> simp [twoEdges]
    have hpos2 (i : Fin 4) : 0 < ∑ l, twoEdges i l := by rw [hrow2 i]; exact one_pos
    refine ⟨hW2, Matrix.IsSymm.ext fun i j => ?_, hrow2, fun hconn' => ?_,
      fun r' hr' => ⟨bdMatrix_mem_rowStochastic hW2 hr' hpos2,
        replacementMatrix_univ_univ (sum_bdWeight hr' hpos2), ?_⟩,
      fun t' ht' => ⟨dbMatrix_mem_rowStochastic hW2 ht' hpos2,
        replacementMatrix_univ_univ (sum_dbWeight ht' hpos2), ?_⟩, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [twoEdges]
    · obtain ⟨x, hx, y, hy, hxy⟩ := hconn'.preconnected.exists_adj_of_mem_of_notMem
        (s := ({0, 1} : Set (Fin 4))) (u := 0) (v := 2) (by simp) (by simp)
      rw [SimpleGraph.fromRel_adj] at hxy
      fin_cases x <;> fin_cases y <;> simp_all [twoEdges]
    · refine fixationProbFrom_pair_eq_zero fun T u v h => mem_pair_iff_of_twoEdges_ne_zero ?_
      intro hW0
      exact h (by simp [bdWeight, hW0])
    · refine fixationProbFrom_pair_eq_zero fun T u v h =>
        (mem_pair_iff_of_twoEdges_ne_zero (u := v) (v := u) ?_).symm
      intro hW0
      exact h (by simp [dbWeight, hW0])
    · rw [show #({0, 1} : Finset (Fin 4)) = 2 by decide, Fintype.card_fin]
      norm_num

/-! ### The birth-death Moran process on a regular graph -/

section BirthDeath

-- On a graph without isolated vertices, the birth-death Moran process of `BirthDeathMoran` with
-- mutant fitness `r` and resident fitness `1` is Bd updating on the unit weights of the edges.
theorem birthDeath_transitionMatrix_eq_bdMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≠ 0) (r : ℝ) :
    BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1) =
      bdMatrix (G.adjMatrix ℝ) r := by
  ext S T
  simp only [BirthDeathMoran.transitionMatrix, bdMatrix, replacementMatrix, bdWeight,
    Matrix.of_apply]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have hrow : ∑ l, G.adjMatrix ℝ u l = G.degree u := by
    simp [SimpleGraph.adjMatrix_apply, Finset.sum_boole, ← SimpleGraph.neighborFinset_eq_filter]
  rw [hrow]
  congr 2
  simp only [BirthDeathMoran.dispersal, hdeg u, ite_false, SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

/-- **Birth-death Moran fixation on a connected regular graph** (Yagoobi, Sharma and Traulsen
2023, Appendix A.2). Let `G` be a connected finite simple graph on a vertex set `V` of `N`
vertices, regular of degree `k`: every vertex has `k` neighbours. In the birth-death Moran process
on `G` (`BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1)`), mutants have fitness
`r > 0` and residents fitness `1`; in each step an individual is chosen to reproduce with
probability proportional to its fitness, and its offspring replaces a uniformly random neighbour.
For every mutant set `S` with `n = |S|` mutants, write `ρ(S)` for
`BirthDeathMoran.fixationProbFrom G (fun _ => r) (fun _ => 1) S`, the limit as `m → ∞` of the
entry `Pᵐ(S, V)` of the powers of the transition matrix `P`. As `V` is nonempty and `r > 0`,
`Pᵐ(S, V)` is the probability that the mutants started from `S` have taken over `G` within `m`
steps (`BirthDeathMoran.fixationProbFrom_spec`), and `ρ(S)` is the probability that they take over
`G`. Then `ρ(S) = moranFixation r N n`, the fixation probability of the well-mixed Moran process
with `N` individuals started from `n` mutants: `(1 - r⁻¹ ^ n) / (1 - r⁻¹ ^ N)` if `r ≠ 1`, and
`n / N` if `r = 1`.

Source: S. Yagoobi, N. Sharma and A. Traulsen, "Categorizing update mechanisms for
graph-structured metapopulations", J. R. Soc. Interface 20 (2023) 20220769, Appendix A.2 (Bd
updating on undirected regular graphs, for `r ≠ 1`); the identification of the birth-death process
with Bd updating on the unit weights of the edges, and the case `r = 1`, are derived here. -/
theorem fixationProbFrom_birthDeath_eq_moranFixation {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {k : ℕ} (hk : G.IsRegularOfDegree k) {r : ℝ} (hr : 0 < r)
    (S : Finset V) :
    BirthDeathMoran.fixationProbFrom G (fun _ => r) (fun _ => 1) S =
      moranFixation r (Fintype.card V) #S := by
  have : Nonempty V := hG.nonempty
  rcases subsingleton_or_nontrivial V with hV | hV
  · -- a single vertex: the mutant set is empty or the whole vertex set
    rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · rw [BirthDeathMoran.fixationProbFrom_empty (fun _ => hr) (fun _ => one_pos), card_empty,
        MathlibExt.Biology.PopulationGenetics.Moran.moranFixation_zero]
    · obtain rfl : S = univ := eq_univ_of_forall fun x => by rwa [Subsingleton.elim x v]
      rw [BirthDeathMoran.fixationProbFrom_univ (fun _ => hr) (fun _ => one_pos), card_univ,
        MathlibExt.Biology.PopulationGenetics.Moran.moranFixation_self hr Fintype.card_ne_zero]
  -- at least two vertices: the common degree is positive
  obtain ⟨v⟩ := this
  obtain ⟨w, hvw⟩ := hG.preconnected.exists_adj_of_nontrivial v
  have hk0 : k ≠ 0 := by
    rw [← hk.degree_eq v]
    exact ((G.degree_pos_iff_exists_adj v).mpr ⟨w, hvw⟩).ne'
  have hdeg (u : V) : G.degree u ≠ 0 := by
    rw [hk.degree_eq u]
    exact hk0
  have hW (i j : V) : 0 ≤ G.adjMatrix ℝ i j := by
    rw [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  have hrow (i : V) : ∑ j, G.adjMatrix ℝ i j = k := by
    simp [SimpleGraph.adjMatrix_apply, Finset.sum_boole, ← SimpleGraph.neighborFinset_eq_filter,
      hk.degree_eq i]
  -- the support of the unit weights is `G`
  have hrel : SimpleGraph.fromRel (fun i j => 0 < G.adjMatrix ℝ i j) = G := by
    ext x y
    simp only [SimpleGraph.fromRel_adj, SimpleGraph.adjMatrix_apply]
    constructor
    · rintro ⟨-, h | h⟩
      · split_ifs at h with hxy
        · exact hxy
        · exact absurd h (lt_irrefl 0)
      · split_ifs at h with hxy
        · exact hxy.symm
        · exact absurd h (lt_irrefl 0)
    · intro h
      exact ⟨h.ne, Or.inl (by simp [h])⟩
  rw [BirthDeathMoran.fixationProbFrom, birthDeath_transitionMatrix_eq_bdMatrix G hdeg r]
  exact ((fixationProbFrom_bd_db_of_isSymm_of_regular hW G.isSymm_adjMatrix
    (by exact_mod_cast Nat.pos_of_ne_zero hk0) hrow (by rw [hrel]; exact hG) hr hr S).2.2.2.1).2

end BirthDeath

end Domains.Biology.Ecology.BdDbMoran
