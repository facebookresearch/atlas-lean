/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.DeathBirthMoran
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
import MathlibExt.Combinatorics.SimpleGraph.EdgeBoundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The birth-death Moran process on a graph with node-dependent fitness

Each vertex of a finite simple graph `G` holds one individual, a mutant or a resident, and an
individual's fitness depends on its type and on its vertex: `a u` for a mutant at `u` and `b u`
for a resident at `u`. In one step of the birth-death Moran process an individual is chosen to
reproduce with probability proportional to its fitness, and its offspring replaces the individual
at a uniformly random neighbour. On a nonempty vertex set, with positive fitness values, the
process is the Markov chain on mutant sets `S ⊆ V` whose transition matrix is
`transitionMatrix G a b`, and `fixationProb G a b` is then the fixation probability of a single
mutant placed at a uniformly random vertex (`fixationProbFrom_spec`).

## Main definitions

* `transitionMatrix G a b`: the transition matrix of the process on mutant sets.
* `fixationProb G a b`: the average over the vertices `v` of `fixationProbFrom G a b {v}`, the
  limit of the `n`-step transition weight from `{v}` to the all-mutant state.

## Main results

* `fixationProbFrom_spec`: for a nonempty vertex set and positive fitness values, the transition
  matrix is stochastic, the states `∅` and `V` are absorbing, the probability `Pⁿ(S, V)` of
  fixation within `n` steps increases to `fixationProbFrom G a b S`, and these fixation
  probabilities solve the first-step equations, with the values `0` at `∅` and `1` at `V`.
* `fixationProbFrom_eq_of_harmonic`: for a connected graph and positive fitness values, every
  function that solves the first-step equations at the states other than `∅` and `V`, with the
  values `0` at `∅` and `1` at `V`, is the fixation probability.

## Implementation notes

The state after the individual at `u` places its offspring on `v` is
`DeathBirthMoran.replace S u v`, the set operation of the death-Birth process. A vertex with no
neighbour places its offspring on itself, which leaves the state unchanged; on a connected graph
this happens only on the graph with one vertex. The absorption lemmas follow those of
`DeathBirthMoran`, for this transition matrix, and the maximum principle behind
`fixationProbFrom_eq_of_harmonic` follows the one in `IsothermalTheorem`, where it is private and
written for constant fitness; it finds an edge leaving a nonempty proper set of vertices with
`SimpleGraph.Preconnected.exists_adj_of_mem_of_notMem`.

`fitness`, `dispersal` and `fixationProbFrom` are undocumented parts of the model. Supporting
public lemmas: `fitness_pos`, `sum_fitness_pos`, `dispersal_nonneg`, `sum_dispersal`,
`dispersal_of_adj`, `dispersal_pos_of_adj`, `dispersal_eq_zero`, `sum_transitionMatrix_mul` (the
one-step expectation), `sum_selection_mul_dispersal`, `sum_transitionMatrix_mul_of_forall`,
`transitionMatrix_mem_rowStochastic`, `monotone_pow_apply_univ`, `tendsto_fixationProbFrom`,
`fixationProbFrom_eq_sum`, `fixationProbFrom_univ`, `fixationProbFrom_empty`,
`fixationProbFrom_nonneg`, `fixationProbFrom_le_one`, `sum_mul_sub_eq_sum_cut`, which splits the
expected one-step change of a function of the state into contributions of the edges that leave
`S`, and `sum_transitionMatrix_mul_eq_of_sum_cut`, which turns that split into the first-step
equation: the form in which the martingale identities of the source's Appendix are checked edge
by edge.

## References

* K. Kaveh, A. McAvoy, K. Chatterjee and M. A. Nowak, *The Moran process on 2-chromatic graphs*,
  PLoS Comput. Biol. 16 (2020) e1008402, Results section and Appendix ("Undirected, unweighted
  graphs", Eq. (22)), <https://doi.org/10.1371/journal.pcbi.1008402>.
-/

@[expose] public section

open Finset Filter Topology

namespace Domains.Biology.Ecology.BirthDeathMoran

open Domains.Biology.Ecology.DeathBirthMoran (replace replace_empty replace_univ)

variable {V : Type*} [DecidableEq V]

/-! ### The model -/

-- The fitness of the individual at `u` when the mutants occupy `S`: `a u` for a mutant and `b u`
-- for a resident.
def fitness (a b : V → ℝ) (S : Finset V) (u : V) : ℝ :=
  if u ∈ S then a u else b u

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- The weight with which the offspring of the individual at `u` is placed on `v`: `1 / deg u` for
-- each neighbour `v` of `u`, and, for a vertex `u` with no neighbour, `1` for `v = u`.
noncomputable def dispersal (u v : V) : ℝ :=
  if G.degree u = 0 then (if u = v then 1 else 0)
  else if G.Adj u v then ((G.degree u : ℕ) : ℝ)⁻¹ else 0

/-- **Transition matrix of the birth-death Moran process with node-dependent fitness** (Kaveh,
McAvoy, Chatterjee and Nowak 2020). A state is the set `S` of the vertices of the finite simple
graph `G` occupied by mutants; the other vertices are occupied by residents. The individual at `u`
has fitness `f_S(u) = a u` if `u ∈ S` and `f_S(u) = b u` otherwise. A step picks a vertex `u`,
with weight `f_S(u) / ∑_w f_S(w)`, and a vertex `v`, with weight `q(u, v)`: `q(u, v) = 1 / deg u`
for each neighbour `v` of `u` and `0` for the other vertices, except that a vertex `u` with no
neighbour has `q(u, u) = 1`. The offspring of `u` replaces the individual at `v`, so the next state
is `S ∪ {v}` if `u ∈ S` and `S \ {v}` otherwise. The entry at `(S, T)` is the sum of
`f_S(u) / ∑_w f_S(w) * q(u, v)` over the pairs `(u, v)` whose next state is `T`, with Lean's
convention `x / 0 = 0`. For positive fitness values these are the weights of the source's process,
in which the individual at `u` is chosen to reproduce with probability proportional to its fitness
and its offspring replaces the individual at a uniformly random neighbour.

Source: K. Kaveh, A. McAvoy, K. Chatterjee and M. A. Nowak, "The Moran process on 2-chromatic
graphs", PLoS Comput. Biol. 16 (2020) e1008402, Results section and Appendix, Eq. (22); the
convention for a vertex with no neighbour, where the source's dispersal probability is not defined,
is added here. -/
noncomputable def transitionMatrix (a b : V → ℝ) : Matrix (Finset V) (Finset V) ℝ :=
  Matrix.of fun S T => ∑ u, ∑ v, fitness a b S u / (∑ w, fitness a b S w) * dispersal G u v *
    if replace S u v = T then 1 else 0

/-- **Fixation probability from a mutant set in the birth-death Moran process with node-dependent
fitness.** For that process on the graph $G$, where $a_u$ and $b_u$ are the fitness values of a
mutant and of a resident at $u$, $\rho(S)$ is the limit as $n \to \infty$ of the entry $P^n(S, V)$
of the $n$-th power of the transition matrix $P$ at the all-mutant state $V$.

Here $a$ and $b$ are any real functions, and where the limit does not exist the value is
unspecified. Allowing this is introduced here; the source's process, which the page describes with
positive fitness values, is the intended one.

Source: as defined on the repository page `fixation-prob-2.md` in the folder
`evolutionary-dynamics-on-graphs/` of
`graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/`
`moran-processes-and-fixation-on-graphs/`, which credits K. Kaveh, A. McAvoy, K. Chatterjee and
M. A. Nowak, "The Moran process on 2-chromatic graphs", PLoS Comput. Biol. 16 (2020) e1008402
(Results section (the fixation probability `ρ_A` of a single, randomly placed mutant)), and gives no
full reference for it (not read; unverified). -/
noncomputable def fixationProbFrom (a b : V → ℝ) (S : Finset V) : ℝ :=
  limUnder atTop fun n => (transitionMatrix G a b ^ n) S univ

/-- **Fixation probability of the birth-death Moran process with node-dependent fitness**
(Kaveh, McAvoy, Chatterjee and Nowak 2020): `(1/N) ∑_v ρ({v})`, where `N` is the number of
vertices of `G`, `ρ(S)` is the limit as `n → ∞` of the entry `Pⁿ(S, V)` of the `n`-th power of
`P = transitionMatrix G a b` at the all-mutant state `V`, and `a u` and `b u` are the fitness
values of a mutant and of a resident at `u`. `limUnder` gives an unspecified value where the limit
does not exist, and Lean's convention `x / 0 = 0` gives `0` for an empty vertex set. The
definition accepts any real fitness values; the source's process has positive ones.

Source: K. Kaveh, A. McAvoy, K. Chatterjee and M. A. Nowak, "The Moran process on 2-chromatic
graphs", PLoS Comput. Biol. 16 (2020) e1008402, Results section (the fixation probability `ρ_A` of
a single, randomly placed mutant). -/
noncomputable def fixationProb (a b : V → ℝ) : ℝ :=
  (∑ v, fixationProbFrom G a b {v}) / Fintype.card V

/-! ### Fitness and dispersal -/

section Basic

variable {G} {a b : V → ℝ}

-- Positive fitness values give positive fitness in every state.
omit [Fintype V] in
theorem fitness_pos (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v) (S : Finset V) (u : V) :
    0 < fitness a b S u := by
  unfold fitness
  split_ifs
  · exact ha u
  · exact hb u

-- On a nonempty vertex set positive fitness values give a positive total fitness.
theorem sum_fitness_pos [Nonempty V] (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v) (S : Finset V) :
    0 < ∑ w, fitness a b S w :=
  sum_pos (fun w _ => fitness_pos ha hb S w) univ_nonempty

-- The dispersal weights are nonnegative and those from every vertex sum to `1`.
theorem dispersal_nonneg (u v : V) : 0 ≤ dispersal G u v := by
  unfold dispersal
  split_ifs <;> positivity

theorem sum_dispersal (u : V) : ∑ v, dispersal G u v = 1 := by
  unfold dispersal
  split_ifs with h
  · simp
  · rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
      ← SimpleGraph.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h)

-- The dispersal weight of an edge from `u` is `1 / deg u`; it vanishes between distinct
-- vertices that are not adjacent.
theorem dispersal_of_adj {u v : V} (h : G.Adj u v) :
    dispersal G u v = ((G.degree u : ℕ) : ℝ)⁻¹ := by
  have hd : G.degree u ≠ 0 := (G.degree_pos_iff_exists_adj u).mpr ⟨v, h⟩ |>.ne'
  simp [dispersal, hd, h]

theorem dispersal_pos_of_adj {u v : V} (h : G.Adj u v) : 0 < dispersal G u v := by
  have hd : 0 < G.degree u := (G.degree_pos_iff_exists_adj u).mpr ⟨v, h⟩
  rw [dispersal_of_adj h]
  positivity

theorem dispersal_eq_zero {u v : V} (huv : u ≠ v) (h : ¬G.Adj u v) : dispersal G u v = 0 := by
  simp [dispersal, huv, h]

end Basic

/-! ### The transition matrix -/

section Transition

variable {G} {a b : V → ℝ}

-- The one-step expectation of a function `g` of the mutant set.
theorem sum_transitionMatrix_mul (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V → ℝ)
    (S : Finset V) (g : Finset V → ℝ) :
    ∑ T, transitionMatrix G a b S T * g T =
      ∑ u, ∑ v, fitness a b S u / (∑ w, fitness a b S w) * dispersal G u v *
        g (replace S u v) := by
  simp only [transitionMatrix, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

-- On a nonempty vertex set, for positive fitness values, the selection and dispersal weights of the
-- pairs `(u, v)` sum to `1`.
theorem sum_selection_mul_dispersal [Nonempty V] (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v)
    (S : Finset V) :
    ∑ u, ∑ v, fitness a b S u / (∑ w, fitness a b S w) * dispersal G u v = 1 := by
  simp_rw [← mul_sum, sum_dispersal, mul_one, ← sum_div]
  exact div_self (sum_fitness_pos ha hb S).ne'

-- On a nonempty vertex set, for positive fitness values, the one-step expectation of a function
-- that takes the value `c` on every mutant set reachable in one step is `c`.
theorem sum_transitionMatrix_mul_of_forall [Nonempty V] (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v)
    (S : Finset V) {g : Finset V → ℝ} {c : ℝ} (hg : ∀ u v, g (replace S u v) = c) :
    ∑ T, transitionMatrix G a b S T * g T = c := by
  rw [sum_transitionMatrix_mul]
  simp_rw [hg, ← sum_mul]
  rw [sum_selection_mul_dispersal ha hb S, one_mul]

-- On a nonempty vertex set, for positive fitness values, the transition matrix is stochastic.
theorem transitionMatrix_mem_rowStochastic [Nonempty V] (ha : ∀ v, 0 < a v)
    (hb : ∀ v, 0 < b v) : transitionMatrix G a b ∈ Matrix.rowStochastic ℝ (Finset V) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun S T => ?_, fun S => ?_⟩
  · simp only [transitionMatrix, Matrix.of_apply]
    refine sum_nonneg fun u _ => sum_nonneg fun v _ => mul_nonneg (mul_nonneg
      (div_nonneg (fitness_pos ha hb S u).le (sum_fitness_pos ha hb S).le)
      (dispersal_nonneg u v)) ?_
    split_ifs <;> norm_num
  · simpa using sum_transitionMatrix_mul_of_forall (G := G) ha hb S (g := fun _ => 1) (c := 1)
      fun _ _ => rfl

-- The expected one-step change of a function `g` of the mutant set, weighted by fitness and
-- dispersal, as a sum over the ordered pairs `(u, v)` with `u ∈ S` and `v ∉ S`: the mutant at `u`
-- places its offspring on `v`, or the resident at `v` places its offspring on `u`.
theorem sum_mul_sub_eq_sum_cut (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V → ℝ)
    (S : Finset V) (g : Finset V → ℝ) :
    ∑ u, ∑ v, fitness a b S u * dispersal G u v * (g (replace S u v) - g S) =
      ∑ u ∈ S, ∑ v ∈ univ \ S, (a u * dispersal G u v * (g (insert v S) - g S) +
        b v * dispersal G v u * (g (S.erase u) - g S)) := by
  -- the terms with `u` and `v` on the same side of the cut vanish
  have hsplit (u v : V) : fitness a b S u * dispersal G u v * (g (replace S u v) - g S) =
      (if u ∈ S ∧ v ∉ S then a u * dispersal G u v * (g (insert v S) - g S) else 0) +
        (if u ∉ S ∧ v ∈ S then b u * dispersal G u v * (g (S.erase v) - g S) else 0) := by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simp [fitness, replace, hu, hv, insert_eq_of_mem hv]
    · simp [fitness, replace, hu, hv]
    · simp [fitness, replace, hu, hv]
    · simp [fitness, replace, hu, hv]
  simp_rw [hsplit, sum_add_distrib]
  rw [Finset.sum_comm (f := fun u v =>
    if u ∉ S ∧ v ∈ S then b u * dispersal G u v * (g (S.erase v) - g S) else 0)]
  rw [← sum_add_distrib]
  simp_rw [← sum_add_distrib]
  rw [← sum_filter_add_sum_filter_not univ (· ∈ S)]
  have hout : ∑ u ∈ univ.filter (fun u => u ∉ S), ∑ v,
      ((if u ∈ S ∧ v ∉ S then a u * dispersal G u v * (g (insert v S) - g S) else 0) +
        (if v ∉ S ∧ u ∈ S then b v * dispersal G v u * (g (S.erase u) - g S) else 0)) = 0 := by
    refine sum_eq_zero fun u hu => sum_eq_zero fun v _ => ?_
    have hu' : u ∉ S := (mem_filter.mp hu).2
    simp [hu']
  rw [hout, add_zero, filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun u hu => ?_
  rw [← sum_filter_add_sum_filter_not univ (· ∈ S)]
  have hin : ∑ v ∈ univ.filter (fun v => v ∈ S),
      ((if u ∈ S ∧ v ∉ S then a u * dispersal G u v * (g (insert v S) - g S) else 0) +
        (if v ∉ S ∧ u ∈ S then b v * dispersal G v u * (g (S.erase u) - g S) else 0)) = 0 := by
    refine sum_eq_zero fun v hv => ?_
    have hv' : v ∈ S := (mem_filter.mp hv).2
    simp [hv']
  rw [hin, zero_add, ← sdiff_eq_filter]
  refine sum_congr rfl fun v hv => ?_
  have hv' : v ∉ S := (mem_sdiff.mp hv).2
  simp [hu, hv']

-- On a nonempty vertex set, for positive fitness values, a function `g` of the mutant set solves
-- the first-step equation at `S` when its expected change along the edges that leave `S`
-- (`sum_mul_sub_eq_sum_cut`) is zero.
theorem sum_transitionMatrix_mul_eq_of_sum_cut [Nonempty V] (ha : ∀ v, 0 < a v)
    (hb : ∀ v, 0 < b v) (S : Finset V) (g : Finset V → ℝ)
    (h : ∑ u ∈ S, ∑ v ∈ univ \ S, (a u * dispersal G u v * (g (insert v S) - g S) +
        b v * dispersal G v u * (g (S.erase u) - g S)) = 0) :
    ∑ T, transitionMatrix G a b S T * g T = g S := by
  have hF := (sum_fitness_pos ha hb S).ne'
  have hcut := sum_mul_sub_eq_sum_cut G a b S g
  rw [h] at hcut
  have hsplit : ∑ u, ∑ v, fitness a b S u / (∑ w, fitness a b S w) * dispersal G u v *
      g (replace S u v) =
      (∑ u, ∑ v, fitness a b S u * dispersal G u v * (g (replace S u v) - g S)) /
          (∑ w, fitness a b S w) +
        (∑ u, ∑ v, fitness a b S u / (∑ w, fitness a b S w) * dispersal G u v) * g S := by
    rw [sum_div, sum_mul]
    simp_rw [sum_div, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    field_simp
    ring
  rw [sum_transitionMatrix_mul, hsplit, hcut, zero_div, zero_add,
    sum_selection_mul_dispersal ha hb S, one_mul]

end Transition

/-! ### Absorption -/

section Absorption

variable {G} {a b : V → ℝ} [Nonempty V]

-- On a nonempty vertex set, for positive fitness values, the probability `Pⁿ(S, univ)` of fixation
-- within `n` steps increases with `n`.
theorem monotone_pow_apply_univ (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v) (S : Finset V) :
    Monotone fun n => (transitionMatrix G a b ^ n) S univ := by
  have hP := transitionMatrix_mem_rowStochastic (G := G) ha hb
  have hU : transitionMatrix G a b univ univ = 1 := by
    simpa using sum_transitionMatrix_mul_of_forall (G := G) ha hb univ
      (g := fun T => if T = univ then 1 else 0) (c := 1) fun u v => by simp [replace_univ]
  refine monotone_nat_of_le_succ fun n => ?_
  rw [pow_succ, Matrix.mul_apply]
  calc (transitionMatrix G a b ^ n) S univ
      = (transitionMatrix G a b ^ n) S univ * transitionMatrix G a b univ univ := by
        rw [hU, mul_one]
    _ ≤ ∑ T, (transitionMatrix G a b ^ n) S T * transitionMatrix G a b T univ :=
        Finset.single_le_sum
          (f := fun T => (transitionMatrix G a b ^ n) S T * transitionMatrix G a b T univ)
          (fun T _ => mul_nonneg (Matrix.nonneg_of_mem_rowStochastic (pow_mem hP n))
            (Matrix.nonneg_of_mem_rowStochastic hP)) (mem_univ univ)

-- On a nonempty vertex set, for positive fitness values, the probability of fixation within `n`
-- steps converges to `fixationProbFrom`.
theorem tendsto_fixationProbFrom (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v) (S : Finset V) :
    Tendsto (fun n => (transitionMatrix G a b ^ n) S univ) atTop
      (𝓝 (fixationProbFrom G a b S)) := by
  have hP := transitionMatrix_mem_rowStochastic (G := G) ha hb
  have h := tendsto_atTop_ciSup (monotone_pow_apply_univ (G := G) ha hb S)
    ⟨1, by rintro _ ⟨n, rfl⟩; exact Matrix.le_one_of_mem_rowStochastic (pow_mem hP n)⟩
  rwa [fixationProbFrom, h.limUnder_eq]

-- On a nonempty vertex set, for positive fitness values, the fixation probabilities lie in
-- `[0, 1]`.
theorem fixationProbFrom_nonneg (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v) (S : Finset V) :
    0 ≤ fixationProbFrom G a b S :=
  ge_of_tendsto' (tendsto_fixationProbFrom ha hb S) fun n =>
    Matrix.nonneg_of_mem_rowStochastic (pow_mem (transitionMatrix_mem_rowStochastic ha hb) n)

theorem fixationProbFrom_le_one (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v) (S : Finset V) :
    fixationProbFrom G a b S ≤ 1 :=
  le_of_tendsto' (tendsto_fixationProbFrom ha hb S) fun n =>
    Matrix.le_one_of_mem_rowStochastic (pow_mem (transitionMatrix_mem_rowStochastic ha hb) n)

-- The first-step equations: on a nonempty vertex set, for positive fitness values, the fixation
-- probability is harmonic for the transition matrix.
theorem fixationProbFrom_eq_sum (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v) (S : Finset V) :
    fixationProbFrom G a b S = ∑ T, transitionMatrix G a b S T * fixationProbFrom G a b T := by
  have h1 := (tendsto_fixationProbFrom (G := G) ha hb S).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => (transitionMatrix G a b ^ (n + 1)) S univ) atTop
      (𝓝 (∑ T, transitionMatrix G a b S T * fixationProbFrom G a b T)) := by
    simp_rw [pow_succ', Matrix.mul_apply]
    exact tendsto_finsetSum _ fun T _ => (tendsto_fixationProbFrom ha hb T).const_mul _
  exact tendsto_nhds_unique h1 h2

-- On a nonempty vertex set, for positive fitness values, the fixation probability is `1` from
-- `univ` and `0` from `∅`.
theorem fixationProbFrom_univ (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v) :
    fixationProbFrom G a b univ = 1 := by
  have h (n : ℕ) : (transitionMatrix G a b ^ n) univ univ = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Matrix.mul_apply]
      exact sum_transitionMatrix_mul_of_forall ha hb univ
        (g := fun T => (transitionMatrix G a b ^ n) T univ) fun u v => by
          simp only [replace_univ, ih]
  refine tendsto_nhds_unique (tendsto_fixationProbFrom ha hb univ) ?_
  simp_rw [h]
  exact tendsto_const_nhds

theorem fixationProbFrom_empty (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v) :
    fixationProbFrom G a b ∅ = 0 := by
  have h (n : ℕ) : (transitionMatrix G a b ^ n) ∅ univ = 0 := by
    induction n with
    | zero => rw [pow_zero, Matrix.one_apply_ne univ_nonempty.ne_empty.symm]
    | succ n ih =>
      rw [pow_succ', Matrix.mul_apply]
      exact sum_transitionMatrix_mul_of_forall ha hb ∅
        (g := fun T => (transitionMatrix G a b ^ n) T univ) fun u v => by
          simp only [replace_empty, ih]
  refine tendsto_nhds_unique (tendsto_fixationProbFrom ha hb ∅) ?_
  simp_rw [h]
  exact tendsto_const_nhds

/-- **Absorption in the birth-death Moran process with node-dependent fitness.** Let `G` be a
finite simple graph on a nonempty vertex set `V`, and let the fitness values `a u` of a mutant and
`b u` of a resident be positive at every vertex `u`. Then `P = transitionMatrix G a b` is a
stochastic matrix, the states `∅` and `V` are absorbing (`P(∅, ∅) = P(V, V) = 1`), and for every
mutant set `S` the entry `Pⁿ(S, V)` increases with `n` to `ρ(S) = fixationProbFrom G a b S`. As
`V` is absorbing, `Pⁿ(S, V)` is the probability that the process started from `S` has fixed by
step `n`, and `ρ(S)` is the probability that it fixes. These fixation probabilities solve the
first-step equations `ρ(S) = ∑_T P(S, T) ρ(T)` for every `S`, with `ρ(∅) = 0` and `ρ(V) = 1`.

Source: K. Kaveh, A. McAvoy, K. Chatterjee and M. A. Nowak, "The Moran process on 2-chromatic
graphs", PLoS Comput. Biol. 16 (2020) e1008402, Appendix, Eqs. (15)–(16) (the fixation
probability `ρ_A(x)` from a configuration `x`); the statement is derived here. -/
theorem fixationProbFrom_spec (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v) :
    transitionMatrix G a b ∈ Matrix.rowStochastic ℝ (Finset V) ∧
      transitionMatrix G a b ∅ ∅ = 1 ∧ transitionMatrix G a b univ univ = 1 ∧
      (∀ S, Monotone (fun n => (transitionMatrix G a b ^ n) S univ) ∧
        Tendsto (fun n => (transitionMatrix G a b ^ n) S univ) atTop
          (𝓝 (fixationProbFrom G a b S))) ∧
      (∀ S, fixationProbFrom G a b S =
        ∑ T, transitionMatrix G a b S T * fixationProbFrom G a b T) ∧
      fixationProbFrom G a b ∅ = 0 ∧ fixationProbFrom G a b univ = 1 := by
  refine ⟨transitionMatrix_mem_rowStochastic ha hb, ?_, ?_,
    fun S => ⟨monotone_pow_apply_univ ha hb S, tendsto_fixationProbFrom ha hb S⟩,
    fixationProbFrom_eq_sum ha hb, fixationProbFrom_empty ha hb, fixationProbFrom_univ ha hb⟩
  · simpa using sum_transitionMatrix_mul_of_forall (G := G) ha hb ∅
      (g := fun T => if T = ∅ then 1 else 0) (c := 1) fun u v => by simp [replace_empty]
  · simpa using sum_transitionMatrix_mul_of_forall (G := G) ha hb univ
      (g := fun T => if T = univ then 1 else 0) (c := 1) fun u v => by simp [replace_univ]

end Absorption

/-! ### Uniqueness on a connected graph -/

section Uniqueness

variable {G} {a b : V → ℝ}

-- Maximum principle: on a connected graph, with positive fitness values, a function that is
-- harmonic at every state other than `∅` and `univ` and nonpositive at those two states is
-- nonpositive.
private theorem le_zero_of_harmonic (hG : G.Connected) (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v)
    {d : Finset V → ℝ} (h0 : d ∅ ≤ 0) (h1 : d univ ≤ 0)
    (hd : ∀ S, S ≠ ∅ → S ≠ univ → d S = ∑ T, transitionMatrix G a b S T * d T) (S : Finset V) :
    d S ≤ 0 := by
  have : Nonempty V := hG.nonempty
  obtain ⟨A, -, hA⟩ := exists_max_image (univ : Finset (Finset V)) d univ_nonempty
  set K := (univ : Finset (Finset V)).filter (fun T => d T = d A) with hKdef
  have hK : K.Nonempty := ⟨A, by simp [K]⟩
  obtain ⟨B, hB, hcard⟩ := exists_max_image K Finset.card hK
  have heq : d B = d A := (mem_filter.mp hB).2
  have hmax (T : Finset V) : d T ≤ d B := heq ▸ hA T (mem_univ T)
  refine (hmax S).trans ?_
  by_contra! hpos
  have hB0 : B ≠ ∅ := by
    rintro rfl
    linarith
  have hBU : B ≠ univ := by
    rintro rfl
    linarith
  -- an edge leaves `B`, which contains a vertex and misses another
  obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr hB0
  obtain ⟨z, hz⟩ : ∃ z, z ∉ B := by
    by_contra! h
    exact hBU (eq_univ_of_forall h)
  obtain ⟨u, hu, v, hv, huv⟩ := hG.preconnected.exists_adj_of_mem_of_notMem (s := (B : Set V))
    (mem_coe.mpr hw) (fun h => hz (mem_coe.mp h))
  rw [mem_coe] at hu hv
  set p : V → V → ℝ := fun x y => fitness a b B x / (∑ w, fitness a b B w) * dispersal G x y
    with hpdef
  have hp (x y : V) : 0 ≤ p x y :=
    mul_nonneg (div_nonneg (fitness_pos ha hb B x).le (sum_fitness_pos ha hb B).le)
      (dispersal_nonneg x y)
  have hs : ∑ x, ∑ y, p x y = 1 := sum_selection_mul_dispersal ha hb B
  have hh : d B = ∑ x, ∑ y, p x y * d (replace B x y) := by
    rw [hd B hB0 hBU, sum_transitionMatrix_mul]
  have hn (x y : V) : 0 ≤ p x y * (d B - d (replace B x y)) :=
    mul_nonneg (hp x y) (sub_nonneg.mpr (hmax _))
  have hz : ∑ x, ∑ y, p x y * (d B - d (replace B x y)) = 0 := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [hs, one_mul, ← hh, sub_self]
  have hzu : ∑ y, p u y * (d B - d (replace B u y)) = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun x _ => sum_nonneg fun y _ => hn x y)).mp hz u (mem_univ u)
  have hzuv : p u v * (d B - d (replace B u v)) = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun y _ => hn u y)).mp hzu v (mem_univ v)
  have hpuv : 0 < p u v :=
    mul_pos (div_pos (fitness_pos ha hb B u) (sum_fitness_pos ha hb B)) (dispersal_pos_of_adj huv)
  have he : d (insert v B) = d B := by
    have h := (mul_eq_zero.mp hzuv).resolve_left hpuv.ne'
    simpa [replace, hu] using (sub_eq_zero.mp h).symm
  have hm : insert v B ∈ K := by simp [K, he, heq]
  have hc := hcard (insert v B) hm
  rw [card_insert_of_notMem hv] at hc
  omega

/-- **Uniqueness of the birth-death Moran fixation probabilities on a connected graph.** Let `G`
be a connected finite simple graph, and let the fitness values `a u` of a mutant and `b u` of a
resident be positive at every vertex `u`. If a function `φ` of the mutant sets satisfies
`φ(∅) = 0`, `φ(V) = 1` and the first-step equations `φ(S) = ∑_T P(S, T) φ(T)` of
`P = transitionMatrix G a b` at every state `S` other than `∅` and `V`, then `φ(S)` is the fixation
probability `fixationProbFrom G a b S` for every mutant set `S`.

Source: K. Kaveh, A. McAvoy, K. Chatterjee and M. A. Nowak, "The Moran process on 2-chromatic
graphs", PLoS Comput. Biol. 16 (2020) e1008402, Appendix, Eqs. (15)–(16), where the fixation
probability is computed from a martingale; the uniqueness statement and its proof by the maximum
principle are derived here. -/
theorem fixationProbFrom_eq_of_harmonic (hG : G.Connected) (ha : ∀ v, 0 < a v)
    (hb : ∀ v, 0 < b v) {φ : Finset V → ℝ} (h0 : φ ∅ = 0) (h1 : φ univ = 1)
    (hφ : ∀ S, S ≠ ∅ → S ≠ univ → φ S = ∑ T, transitionMatrix G a b S T * φ T)
    (S : Finset V) : fixationProbFrom G a b S = φ S := by
  have : Nonempty V := hG.nonempty
  have hρ := fixationProbFrom_eq_sum (G := G) ha hb
  have hle := le_zero_of_harmonic hG ha hb (d := fun T => fixationProbFrom G a b T - φ T)
    (by simp [fixationProbFrom_empty ha hb, h0]) (by simp [fixationProbFrom_univ ha hb, h1])
    (fun T hT0 hTU => by
      simp only [mul_sub, sum_sub_distrib]
      rw [← hρ T, ← hφ T hT0 hTU]) S
  have hge := le_zero_of_harmonic hG ha hb (d := fun T => φ T - fixationProbFrom G a b T)
    (by simp [fixationProbFrom_empty ha hb, h0]) (by simp [fixationProbFrom_univ ha hb, h1])
    (fun T hT0 hTU => by
      simp only [mul_sub, sum_sub_distrib]
      rw [← hρ T, ← hφ T hT0 hTU]) S
  linarith

end Uniqueness

end Domains.Biology.Ecology.BirthDeathMoran
