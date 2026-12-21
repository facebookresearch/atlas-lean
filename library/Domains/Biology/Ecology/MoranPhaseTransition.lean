/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.BirthDeathMoran
public import Domains.Biology.PopulationGenetics.Moran
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Domains.Biology.Ecology.BdDbMoran
import MathlibExt.Combinatorics.SimpleGraph.EdgeBoundary
import MathlibExt.Probability.MarkovChain.AbsorptionComparison
import MathlibExt.Probability.MarkovChain.AbsorptionProbability
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree potential, neutral fixation and the phase transition of the birth-death Moran process

Each vertex of a finite simple graph `G` on `n` vertices holds a mutant, of fitness `r`, or a
resident, of fitness `1`. In each step of the birth-death Moran process
(`BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1)`) an individual is chosen to
reproduce with probability proportional to its fitness, and its offspring replaces the individual
at a uniformly random neighbour. The potential of a mutant set `S` is
`φ(S) = ∑_{v ∈ S} 1 / deg v` (`potential G S`), and the drift between vertex sets `A` and `B` is
`Dr(A, B) = ∑ 1 / (deg x · deg y)` over the ordered pairs of adjacent vertices `x ∈ A`, `y ∈ B`
(`drift G A B`). On a nonempty vertex set with `r > 0`, the expected change of `φ` in one step from
`S` is `(r - 1) / W(S) · Dr(S, V \ S)`, where `W(S) = n + (r - 1) |S|` is the total fitness; it
is nonnegative for `r ≥ 1` and nonpositive for `r ≤ 1`. Comparing `φ(S) / φ(V)` with the fixation
probability `ρ(S) = BirthDeathMoran.fixationProbFrom G (fun _ => r) (fun _ => 1) S` on a connected
graph with at least two vertices gives the neutral fixation probability and bounds on either side
of it. Of the phase transition at `r = 1` of Goldberg, Lapinskas and Richerby, the extinction and
fixation bounds of their Theorems 42 and 43, on all connected graphs, imply the trichotomy of
their Theorem 2. On a connected regular graph, for `r > 0`, the fixation probability of a single
mutant is that of the well-mixed Moran process, and the phase transition holds in the form of
their Theorems 42, 43 and 2.

## Main results

* `sum_transitionMatrix_mul_potential`: **the expected change of the potential**. On a nonempty
  vertex set, for `r > 0`, the expected change of `φ` in one step from `S` is
  `(r - 1) / (n + (r - 1) |S|) · Dr(S, V \ S)`.
* `sub_one_div_mul_drift_le`: **Lemma 8 of Goldberg, Lapinskas and Richerby**. On a nonempty
  vertex set, for `r ≥ 1`, the expected change of `φ` in one step from `S` is at least
  `(r - 1) / (r n) · Dr(S, V \ S)`.
* `fixationProbFrom_one`, `fixationProb_one`: **the neutral fixation probability**. On a connected
  graph with at least two vertices, mutants of fitness `1` started from `S` fix with probability
  `φ(S) / φ(V)`; on a connected graph with `n` vertices, a single mutant of fitness `1` placed at
  a uniformly random vertex fixes with probability `1 / n`.
* `inv_card_le_fixationProb` and `fixationProb_le_inv_card`: on a connected graph with `n`
  vertices, a single mutant of fitness `r` placed at a uniformly random vertex fixes with
  probability at least `1 / n` if `r ≥ 1`, and at most `1 / n` if `0 < r ≤ 1`.
* `fixationProb_trichotomy_of_bounds`: **parts 1 and 2 of the phase transition imply part 3**.
  If the extinction bound of Theorem 42 and the fixation bound of Theorem 43 of Goldberg,
  Lapinskas and Richerby hold on all connected graphs, then so does their Theorem 2: for all
  `C, r > 0`, on every connected graph with `n` vertices, `n` large enough, `f_{G,r} < 1 / n^C`
  if `r < 1`, `f_{G,r} = 1 / n` if `r = 1`, and `f_{G,r} > (log n)^C / n` if `r > 1`.
* `fixationProb_phase_transition_of_isRegular`: **the phase transition on connected regular
  graphs**. For every `0 < r' < 1` there is `C > 0` such that, on every connected regular graph
  with `n` vertices, `n` large enough, at most one initial mutant of fitness `r'` dies out with
  probability at least `1 - exp (-exp (C (log n)^{1/3}))`; for every `r > 1` there is `C > 0` such
  that, on every such graph with `n` large enough, a single mutant of fitness `r` placed at a
  uniformly random vertex fixes with probability `f_{G,r} ≥ exp (C (log n)^{1/3}) / n`; and for all
  `C, r > 0`, on every such graph with `n` large enough, `f_{G,r} < 1 / n^C` if `r < 1`,
  `f_{G,r} = 1 / n` if `r = 1`, and `f_{G,r} > (log n)^C / n` if `r > 1`.

## Implementation notes

`potential`, `drift` and `extinctionProbFrom` are undocumented parts of the model. A vertex with
no neighbour contributes `0` to the potential, with 1/0 read as 0; on a connected
graph this happens only on the graph with one vertex, where the single mutant has fixed already.

The expected change of a function of the mutant set is the sum of
`BirthDeathMoran.sum_mul_sub_eq_sum_cut` over the edges that leave `S`, divided by the total
fitness (`sum_transitionMatrix_mul_sub`); for `φ` the two moves across an edge `{x, y}` with
`x ∈ S` and `y ∉ S` contribute `r / (deg x · deg y)` and `-1 / (deg x · deg y)`. For `r = 1` the
function `S ↦ φ(S) / φ(V)` therefore solves the first-step equations, and on a connected graph
with at least two vertices it takes the values `0` at `∅` and `1` at `V`, so
`BirthDeathMoran.fixationProbFrom_eq_of_harmonic` identifies it with the fixation probability
(`fixationProbFrom_one`). For `r ≥ 1` it is a subsolution and for `0 < r ≤ 1` a supersolution, and
the maximum principle `Matrix.nonpos_of_subharmonic` compares it with `ρ`
(`le_fixationProbFrom_of_subharmonic`, `fixationProbFrom_le_of_superharmonic`); its hypothesis,
that every state other than `∅` and `V` reaches one of them, holds on a connected graph with
positive fitness values, as every nonempty state reaches `V` (`exists_pow_pos_univ`, from
`BdDbMoran.exists_pow_pos_univ`).

`extinctionProbFrom G a b S` is the limit of the entry `Pⁿ(S, ∅)` of the powers of the transition
matrix `P`. On a nonempty vertex set with positive fitness values, `∅` is absorbing, so `Pⁿ(S, ∅)`
is the probability that the mutants started from `S` have died out within `n` steps, and it
converges to `extinctionProbFrom G a b S` (`tendsto_extinctionProbFrom`), which lies in `[0, 1]`
and is `1` from `∅` and `0` from `V`; on a connected graph the mutants fix or die out with
probability `1` (`extinctionProbFrom_add_fixationProbFrom`, from
`Matrix.sum_limUnder_pow_apply_eq_one` with the absorbing states `∅` and `V`).

In `fixationProb_trichotomy_of_bounds`, write `y = (log n)^{1/3}`, so that `y ^ 3 = log n`. For
`r < 1`, part 1 bounds the fixation probability `1 - extinctionProbFrom` from every vertex by
`exp (-exp (c y))`, which is less than `1 / n^C = exp (-C y ^ 3)` once `C y ^ 3 < exp (c y)`; for
`r > 1`, part 2 gives `f_{G,r} ≥ exp (c y) / n`, which exceeds `(log n)^C / n = y ^ (3 C) / n` once
`y ^ (3 C) < exp (c y)`. Both hold for large `n` by `isLittleO_rpow_exp_pos_mul_atTop`, and the
case `r = 1` is `fixationProb_one`.

On a connected regular graph, for `r > 0`,
`BdDbMoran.fixationProbFrom_birthDeath_eq_moranFixation` gives the fixation probability
`moranFixation r n 1` of a single mutant, which is `(1 - r⁻¹) / (1 - r⁻¹ ^ n)` for `r ≠ 1`
(`fixationProb_of_isRegular`). For `0 < r < 1` it is at most `r ^ (n - 1)`, and for `r > 1` at
least `1 - r⁻¹` (`Moran.moranFixation_le_pow` and `Moran.one_sub_inv_pow_le_moranFixation`). With
`C = 1/2`, `exp (C (log n)^{1/3}) ≤ √n` once `log n ≥ 1`, `log n ≤ 2 √n` by
`Real.log_le_rpow_div`, and the bounds follow for `n` beyond explicit thresholds; the bound
`(log n)^C / n` tends to `0` by `isLittleO_log_rpow_rpow_atTop`.

Supporting public lemmas: `potential_empty`, `potential_insert`, `potential_erase`,
`sum_potential_singleton`, `drift_nonneg`, `potential_univ_pos`, `sum_fitness`,
`sum_transitionMatrix_mul_sub`, `sum_transitionMatrix_mul_potential_one`, `exists_pow_pos_univ`,
`le_fixationProbFrom_of_subharmonic`, `fixationProbFrom_le_of_superharmonic`,
`potential_div_le_fixationProbFrom`, `fixationProbFrom_le_potential_div`,
`tendsto_extinctionProbFrom`, `extinctionProbFrom_nonneg`, `extinctionProbFrom_le_one`,
`extinctionProbFrom_empty`, `extinctionProbFrom_univ`, `extinctionProbFrom_add_fixationProbFrom`
and `fixationProb_of_isRegular`.

## References

* L. A. Goldberg, J. Lapinskas and D. Richerby, *Phase transitions of the Moran process and
  algorithmic consequences*, Random Structures Algorithms 56 (2020) 597–647,
  <https://doi.org/10.1002/rsa.20890>; arXiv:1804.02293v4, Sections 1.2 and 1.4, Definitions 6
  and 7, Lemma 8 and Theorems 2, 42 and 43.
-/

@[expose] public section

open Finset Filter Topology

namespace Domains.Biology.Ecology.MoranPhaseTransition

open BirthDeathMoran (transitionMatrix fixationProbFrom fixationProb fitness dispersal)
open DeathBirthMoran (replace)

universe u

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### The potential, the drift and the extinction probability -/

-- `φ(S) = ∑_{v ∈ S} 1 / deg v`, with 1/0 read as 0 for a vertex with no
-- neighbour.
noncomputable def potential (S : Finset V) : ℝ :=
  ∑ v ∈ S, ((G.degree v : ℕ) : ℝ)⁻¹

-- `Dr(A, B) = ∑ 1 / (deg x · deg y)`, the sum over the ordered pairs `(x, y) ∈ A × B` of adjacent
-- vertices.
noncomputable def drift (A B : Finset V) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then (((G.degree x : ℕ) : ℝ) * (G.degree y : ℕ))⁻¹ else 0

-- The limit as `n → ∞` of the entry `Pⁿ(S, ∅)` of the `n`-th power of
-- `P = transitionMatrix G a b`, for any real fitness values (`limUnder` gives an unspecified
-- value where the limit does not exist).
noncomputable def extinctionProbFrom (a b : V → ℝ) (S : Finset V) : ℝ :=
  limUnder atTop fun n => (transitionMatrix G a b ^ n) S ∅

/-! ### The potential and the drift -/

section Potential

variable {G}

omit [DecidableEq V] in
theorem potential_empty : potential G ∅ = 0 := by
  simp [potential]

-- Adding a vertex `v ∉ S` adds `1 / deg v` to the potential; removing a vertex `u ∈ S` subtracts
-- `1 / deg u`.
theorem potential_insert {S : Finset V} {v : V} (hv : v ∉ S) :
    potential G (insert v S) = ((G.degree v : ℕ) : ℝ)⁻¹ + potential G S := by
  simp [potential, sum_insert hv]

theorem potential_erase {S : Finset V} {u : V} (hu : u ∈ S) :
    potential G (S.erase u) = potential G S - ((G.degree u : ℕ) : ℝ)⁻¹ := by
  simp [potential, sum_erase_eq_sub hu]

omit [DecidableEq V] in
theorem sum_potential_singleton : ∑ v, potential G {v} = potential G univ := by
  simp [potential]

omit [DecidableEq V] in
theorem drift_nonneg (A B : Finset V) : 0 ≤ drift G A B :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => by split_ifs <;> positivity

-- On a connected graph with at least two vertices every vertex has a neighbour, so the potential
-- of the whole vertex set is positive.
omit [DecidableEq V] in
theorem potential_univ_pos [Nontrivial V] (hG : G.Connected) : 0 < potential G univ :=
  sum_pos (fun v _ => by have := hG.preconnected.degree_pos_of_nontrivial v; positivity)
    univ_nonempty

end Potential

/-! ### The expected change of the potential in one step -/

section Drift

variable {G}

-- The total fitness `W(S) = n + (r - 1) |S|` when the mutants, of fitness `r`, occupy `S` and the
-- residents have fitness `1`.
theorem sum_fitness (r : ℝ) (S : Finset V) :
    ∑ w, fitness (fun _ => r) (fun _ => (1 : ℝ)) S w = Fintype.card V + (r - 1) * #S := by
  have h (w : V) : fitness (fun _ => r) (fun _ => (1 : ℝ)) S w =
      1 + (r - 1) * (if w ∈ S then 1 else 0) := by
    unfold fitness
    split_ifs <;> ring
  simp only [h, sum_add_distrib, ← mul_sum, sum_boole]
  simp

-- On a nonempty vertex set, for positive fitness values, the expected one-step change
-- `∑_T P(S, T) g(T) - g(S)` of a function `g` of the mutant set is the sum of
-- `BirthDeathMoran.sum_mul_sub_eq_sum_cut` over the ordered pairs `(u, v)` with `u ∈ S` and
-- `v ∉ S`, divided by the total fitness.
theorem sum_transitionMatrix_mul_sub [Nonempty V] {a b : V → ℝ} (ha : ∀ v, 0 < a v)
    (hb : ∀ v, 0 < b v) (S : Finset V) (g : Finset V → ℝ) :
    ∑ T, transitionMatrix G a b S T * g T - g S =
      (∑ u ∈ S, ∑ v ∈ univ \ S, (a u * dispersal G u v * (g (insert v S) - g S) +
        b v * dispersal G v u * (g (S.erase u) - g S))) / ∑ w, fitness a b S w := by
  have h1 := BirthDeathMoran.sum_selection_mul_dispersal (G := G) ha hb S
  have hgS : g S = ∑ u, ∑ v, fitness a b S u / (∑ w, fitness a b S w) * dispersal G u v * g S := by
    simp_rw [← sum_mul, h1, one_mul]
  rw [BirthDeathMoran.sum_transitionMatrix_mul, ← BirthDeathMoran.sum_mul_sub_eq_sum_cut]
  conv_lhs => rw [hgS]
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  ring

/-- **Expected one-step change of the degree potential in the birth-death Moran process.** Let
`G` be a finite simple graph on a nonempty vertex set `V` of `n` vertices, and let mutants have
fitness `r > 0` and residents fitness `1`. For a mutant set `S`, let `φ(S) = ∑_{v ∈ S} 1 / deg v`
(`potential G S`, with 1/0 read as 0), and let `Dr(S, V \ S)` (`drift G S (univ \ S)`) be the sum
of `1 / (deg x · deg y)` over the ordered pairs of adjacent vertices `x ∈ S` and `y ∉ S`. Then, for
the transition matrix `P = BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1)`, the
expected change of `φ` in one step from `S` is
`∑_T P(S, T) φ(T) - φ(S) = (r - 1) / (n + (r - 1) |S|) · Dr(S, V \ S)`, where
`n + (r - 1) |S|` is the total fitness.

Source: L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of the Moran process
and algorithmic consequences", Random Structures Algorithms 56 (2020) 597–647, arXiv:1804.02293v4,
Definitions 6 and 7 and the proof of Lemma 8. The source's version: the same identity for
`r > 1` on a connected graph with at least two vertices. The identity for `0 < r ≤ 1` and on
every graph with a nonempty vertex set is derived here. -/
theorem sum_transitionMatrix_mul_potential [Nonempty V] {r : ℝ} (hr : 0 < r) (S : Finset V) :
    ∑ T, transitionMatrix G (fun _ => r) (fun _ => 1) S T * potential G T - potential G S =
      (r - 1) / (Fintype.card V + (r - 1) * #S) * drift G S (univ \ S) := by
  rw [sum_transitionMatrix_mul_sub (fun _ => hr) (fun _ => one_pos), sum_fitness,
    div_mul_eq_mul_div, drift, mul_sum]
  congr 1
  refine sum_congr rfl fun u hu => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v hv => ?_
  have hv' : v ∉ S := (mem_sdiff.mp hv).2
  have huv : u ≠ v := fun h => hv' (h ▸ hu)
  rw [potential_insert hv', potential_erase hu]
  by_cases hadj : G.Adj u v
  · rw [BirthDeathMoran.dispersal_of_adj hadj, BirthDeathMoran.dispersal_of_adj hadj.symm,
      ite_eq_left hadj]
    ring
  · rw [BirthDeathMoran.dispersal_eq_zero huv hadj,
      BirthDeathMoran.dispersal_eq_zero huv.symm (fun h => hadj h.symm), ite_eq_right hadj]
    ring

/-- **Drift of the degree potential in the birth-death Moran process for `r ≥ 1`.** Let `G` be a
finite simple graph on a nonempty vertex set `V` of `n` vertices, and let mutants have fitness
`r ≥ 1` and residents fitness `1`. For a mutant set `S`, let `φ(S) = ∑_{v ∈ S} 1 / deg v`
(`potential G S`, with 1/0 read as 0), and let `Dr(S, V \ S)` (`drift G S (univ \ S)`) be the sum
of `1 / (deg x · deg y)` over the ordered pairs of adjacent vertices `x ∈ S` and `y ∉ S`. Then, for
the transition matrix `P = BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1)`, the
expected change of `φ` in one step from `S` is at least `(r - 1) / (r n)` times the drift:
`(r - 1) / (r n) · Dr(S, V \ S) ≤ ∑_T P(S, T) φ(T) - φ(S)`.

Source: L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of the Moran process
and algorithmic consequences", Random Structures Algorithms 56 (2020) 597–647, arXiv:1804.02293v4,
Lemma 8. The source's version: the same bound for `r > 1` on a connected graph with at least two
vertices. The statement for `r ≥ 1` on every graph with a nonempty vertex set is derived here. -/
theorem sub_one_div_mul_drift_le [Nonempty V] {r : ℝ} (hr : 1 ≤ r) (S : Finset V) :
    (r - 1) / (r * Fintype.card V) * drift G S (univ \ S) ≤
      ∑ T, transitionMatrix G (fun _ => r) (fun _ => 1) S T * potential G T - potential G S := by
  rw [sum_transitionMatrix_mul_potential (by linarith) S]
  refine mul_le_mul_of_nonneg_right ?_ (drift_nonneg S _)
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hS : (#S : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ S
  have hr1 : 0 ≤ r - 1 := by linarith
  have hW : 0 < (Fintype.card V : ℝ) + (r - 1) * #S := by positivity
  exact div_le_div_of_nonneg_left hr1 hW (by nlinarith)

end Drift

/-! ### Neutral fixation -/

section Neutral

variable {G}

-- On a nonempty vertex set, for `r = 1`, the potential solves the first-step equations.
theorem sum_transitionMatrix_mul_potential_one [Nonempty V] (S : Finset V) :
    ∑ T, transitionMatrix G (fun _ => 1) (fun _ => 1) S T * potential G T = potential G S := by
  have h := sum_transitionMatrix_mul_potential (G := G) one_pos S
  rwa [sub_self, zero_div, zero_mul, sub_eq_zero] at h

/-- **Neutral fixation probability of the birth-death Moran process from a mutant set.** Let `G`
be a connected finite simple graph on a vertex set `V` with at least two vertices. In the
birth-death Moran process on `G` in which mutants and residents both have fitness `1`, the mutants
started from a mutant set `S` fix with probability `φ(S) / φ(V)`, where
`φ(S) = ∑_{v ∈ S} 1 / deg v` (`potential G S`):
`BirthDeathMoran.fixationProbFrom G (fun _ => 1) (fun _ => 1) S = φ(S) / φ(V)`.

Source: derived here: `S ↦ φ(S) / φ(V)` solves the first-step equations
(`sum_transitionMatrix_mul_potential` with `r = 1`) and takes the values `0` at `∅` and `1` at
`V`, and `BirthDeathMoran.fixationProbFrom_eq_of_harmonic` applies; L. A. Goldberg,
J. Lapinskas and D. Richerby, "Phase transitions of the Moran process and algorithmic
consequences", Random Structures Algorithms 56 (2020) 597–647, arXiv:1804.02293v4, Definition 6
(the potential). -/
theorem fixationProbFrom_one [Nontrivial V] (hG : G.Connected) (S : Finset V) :
    fixationProbFrom G (fun _ => 1) (fun _ => 1) S = potential G S / potential G univ := by
  have hpos := (potential_univ_pos hG).ne'
  refine BirthDeathMoran.fixationProbFrom_eq_of_harmonic hG (fun _ => one_pos) (fun _ => one_pos)
    (φ := fun T => potential G T / potential G univ) (by simp [potential_empty]) (div_self hpos)
    (fun T _ _ => ?_) S
  simp_rw [mul_div_assoc', ← sum_div]
  rw [sum_transitionMatrix_mul_potential_one]

/-- **Neutral fixation probability of the birth-death Moran process on a connected graph.** Let
`G` be a connected finite simple graph on a vertex set `V` of `n` vertices. In the birth-death
Moran process on `G` in which mutants and residents both have fitness `1`, a single mutant placed
at a uniformly random vertex fixes with probability `1 / n`:
`BirthDeathMoran.fixationProb G (fun _ => 1) (fun _ => 1) = 1 / n`.

Source: L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of the Moran process
and algorithmic consequences", Random Structures Algorithms 56 (2020) 597–647, arXiv:1804.02293v4,
Theorem 2 (the case `r = 1`) and Section 1.4. -/
theorem fixationProb_one (hG : G.Connected) :
    fixationProb G (fun _ => 1) (fun _ => 1) = 1 / Fintype.card V := by
  have : Nonempty V := hG.nonempty
  rcases subsingleton_or_nontrivial V with hV | hV
  · obtain ⟨v⟩ := hG.nonempty
    have hu : ({v} : Finset V) = univ := eq_univ_of_forall fun x => by simp [Subsingleton.elim x v]
    have hc : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr ⟨v, fun x => Subsingleton.elim x v⟩
    simp only [fixationProb, hc]
    rw [Fintype.sum_subsingleton _ v, hu,
      BirthDeathMoran.fixationProbFrom_univ (fun _ => one_pos) (fun _ => one_pos)]
  · simp only [fixationProb, fixationProbFrom_one hG]
    rw [← sum_div, sum_potential_singleton, div_self (potential_univ_pos hG).ne']

end Neutral

/-! ### Comparison with sub- and supersolutions -/

section Comparison

variable {G} {a b : V → ℝ}

-- On a connected graph, for positive fitness values, every nonempty mutant set reaches `univ`
-- with positive probability.
theorem exists_pow_pos_univ (hG : G.Connected) (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v)
    {S : Finset V} (hS : S ≠ ∅) : ∃ n, 0 < (transitionMatrix G a b ^ n) S univ := by
  have : Nonempty V := hG.nonempty
  refine BdDbMoran.exists_pow_pos_univ
    (p := fun S u v => fitness a b S u / (∑ w, fitness a b S w) * dispersal G u v)
    (fun S u v => mul_nonneg (div_nonneg (BirthDeathMoran.fitness_pos ha hb S u).le
      (BirthDeathMoran.sum_fitness_pos ha hb S).le) (BirthDeathMoran.dispersal_nonneg u v))
    (fun S => BirthDeathMoran.sum_selection_mul_dispersal ha hb S) (fun T h0 h1 => ?_) hS
  obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr h0
  obtain ⟨z, hz⟩ : ∃ z, z ∉ T := by
    by_contra! h
    exact h1 (eq_univ_of_forall h)
  obtain ⟨u, hu, v, hv, huv⟩ := hG.preconnected.exists_adj_of_mem_of_notMem (s := (T : Set V))
    (mem_coe.mpr hw) (fun h => hz (mem_coe.mp h))
  exact ⟨u, mem_coe.mp hu, v, fun h => hv (mem_coe.mpr h),
    mul_pos (div_pos (BirthDeathMoran.fitness_pos ha hb T u)
      (BirthDeathMoran.sum_fitness_pos ha hb T)) (BirthDeathMoran.dispersal_pos_of_adj huv)⟩

-- Comparison principle: on a connected graph, with positive fitness values, a function `h` of the
-- mutant set with `h(∅) ≤ 0` and `h(V) ≤ 1` that satisfies `h(S) ≤ ∑_T P(S, T) h(T)` at every
-- state other than `∅` and `V` is at most the fixation probability.
theorem le_fixationProbFrom_of_subharmonic (hG : G.Connected) (ha : ∀ v, 0 < a v)
    (hb : ∀ v, 0 < b v) {h : Finset V → ℝ} (h0 : h ∅ ≤ 0) (h1 : h univ ≤ 1)
    (hh : ∀ S, S ≠ ∅ → S ≠ univ → h S ≤ ∑ T, transitionMatrix G a b S T * h T)
    (S : Finset V) : h S ≤ fixationProbFrom G a b S := by
  have : Nonempty V := hG.nonempty
  have hρ := BirthDeathMoran.fixationProbFrom_eq_sum (G := G) ha hb
  suffices key : h S - fixationProbFrom G a b S ≤ 0 by linarith
  refine Matrix.nonpos_of_subharmonic
    (BirthDeathMoran.transitionMatrix_mem_rowStochastic (G := G) ha hb)
    (B := {∅, univ}) (d := fun T => h T - fixationProbFrom G a b T) (fun T hT => ?_)
    (fun T hT => ?_) (fun T hT => ?_) S
  · have hT0 : T ≠ ∅ := fun h => hT (by simp [h])
    obtain ⟨n, hn⟩ := exists_pow_pos_univ hG ha hb hT0
    exact ⟨n, univ, by simp, hn⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hT
    simp only [mul_sub, sum_sub_distrib]
    rw [← hρ T]
    linarith [hh T hT.1 hT.2]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT
    rcases hT with rfl | rfl
    · simp [BirthDeathMoran.fixationProbFrom_empty ha hb, h0]
    · simp [BirthDeathMoran.fixationProbFrom_univ ha hb, h1]

-- Comparison principle: on a connected graph, with positive fitness values, a function `h` of the
-- mutant set with `h(∅) ≥ 0` and `h(V) ≥ 1` that satisfies `∑_T P(S, T) h(T) ≤ h(S)` at every
-- state other than `∅` and `V` is at least the fixation probability.
theorem fixationProbFrom_le_of_superharmonic (hG : G.Connected) (ha : ∀ v, 0 < a v)
    (hb : ∀ v, 0 < b v) {h : Finset V → ℝ} (h0 : 0 ≤ h ∅) (h1 : 1 ≤ h univ)
    (hh : ∀ S, S ≠ ∅ → S ≠ univ → ∑ T, transitionMatrix G a b S T * h T ≤ h S)
    (S : Finset V) : fixationProbFrom G a b S ≤ h S := by
  have : Nonempty V := hG.nonempty
  have hρ := BirthDeathMoran.fixationProbFrom_eq_sum (G := G) ha hb
  suffices key : fixationProbFrom G a b S - h S ≤ 0 by linarith
  refine Matrix.nonpos_of_subharmonic
    (BirthDeathMoran.transitionMatrix_mem_rowStochastic (G := G) ha hb)
    (B := {∅, univ}) (d := fun T => fixationProbFrom G a b T - h T) (fun T hT => ?_)
    (fun T hT => ?_) (fun T hT => ?_) S
  · have hT0 : T ≠ ∅ := fun h => hT (by simp [h])
    obtain ⟨n, hn⟩ := exists_pow_pos_univ hG ha hb hT0
    exact ⟨n, univ, by simp, hn⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hT
    simp only [mul_sub, sum_sub_distrib]
    rw [← hρ T]
    linarith [hh T hT.1 hT.2]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT
    rcases hT with rfl | rfl
    · simp [BirthDeathMoran.fixationProbFrom_empty ha hb, h0]
    · simp [BirthDeathMoran.fixationProbFrom_univ ha hb, h1]

-- On a connected graph with at least two vertices, for `r ≥ 1`, the mutants started from `S` fix
-- with probability at least `φ(S) / φ(V)`.
theorem potential_div_le_fixationProbFrom [Nontrivial V] (hG : G.Connected) {r : ℝ}
    (hr : 1 ≤ r) (S : Finset V) :
    potential G S / potential G univ ≤ fixationProbFrom G (fun _ => r) (fun _ => 1) S := by
  have hpos := potential_univ_pos hG
  refine le_fixationProbFrom_of_subharmonic hG (fun _ => by linarith) (fun _ => one_pos)
    (h := fun T => potential G T / potential G univ) (by simp [potential_empty])
    (div_self hpos.ne').le (fun T _ _ => ?_) S
  simp_rw [mul_div_assoc', ← sum_div]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  have h := sub_one_div_mul_drift_le (G := G) hr T
  have : 0 ≤ (r - 1) / (r * Fintype.card V) * drift G T (univ \ T) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hr) (by positivity)) (drift_nonneg T _)
  linarith

-- On a connected graph with at least two vertices, for `0 < r ≤ 1`, the mutants started from `S`
-- fix with probability at most `φ(S) / φ(V)`.
theorem fixationProbFrom_le_potential_div [Nontrivial V] (hG : G.Connected) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 1) (S : Finset V) :
    fixationProbFrom G (fun _ => r) (fun _ => 1) S ≤ potential G S / potential G univ := by
  have hpos := potential_univ_pos hG
  refine fixationProbFrom_le_of_superharmonic hG (fun _ => hr0) (fun _ => one_pos)
    (h := fun T => potential G T / potential G univ) (by simp [potential_empty])
    (div_self hpos.ne').ge (fun T _ _ => ?_) S
  simp_rw [mul_div_assoc', ← sum_div]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  have h := sum_transitionMatrix_mul_potential (G := G) hr0 T
  have hW : 0 < (Fintype.card V : ℝ) + (r - 1) * #T := by
    rw [← sum_fitness]
    exact BirthDeathMoran.sum_fitness_pos (fun _ => hr0) (fun _ => one_pos) T
  have : (r - 1) / (Fintype.card V + (r - 1) * #T) * drift G T (univ \ T) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hW.le)
      (drift_nonneg T _)
  linarith

/-- **Birth-death Moran fixation is at least `1 / n` for `r ≥ 1` on a connected graph.** Let `G`
be a connected finite simple graph on a vertex set `V` of `n` vertices, and let `r ≥ 1`. In the
birth-death Moran process on `G` in which mutants have fitness `r` and residents fitness `1`, a
single mutant placed at a uniformly random vertex fixes with probability at least `1 / n`:
`1 / n ≤ BirthDeathMoran.fixationProb G (fun _ => r) (fun _ => 1)`.

Source: L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of the Moran process
and algorithmic consequences", Random Structures Algorithms 56 (2020) 597–647, arXiv:1804.02293v4,
Section 1.4. The source's version: the same bound for `r > 1`. The case `r = 1` is
`fixationProb_one`. -/
theorem inv_card_le_fixationProb (hG : G.Connected) {r : ℝ} (hr : 1 ≤ r) :
    1 / Fintype.card V ≤ fixationProb G (fun _ => r) (fun _ => 1) := by
  have : Nonempty V := hG.nonempty
  rcases subsingleton_or_nontrivial V with hV | hV
  · obtain ⟨v⟩ := hG.nonempty
    have hu : ({v} : Finset V) = univ := eq_univ_of_forall fun x => by simp [Subsingleton.elim x v]
    have hc : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr ⟨v, fun x => Subsingleton.elim x v⟩
    simp only [fixationProb, hc]
    rw [Fintype.sum_subsingleton _ v, hu,
      BirthDeathMoran.fixationProbFrom_univ (fun _ => by linarith) (fun _ => one_pos)]
  · have hpos := potential_univ_pos hG
    have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    rw [fixationProb]
    refine div_le_div_of_nonneg_right ?_ hn.le
    calc (1 : ℝ) = ∑ v, potential G {v} / potential G univ := by
          rw [← sum_div, sum_potential_singleton, div_self hpos.ne']
      _ ≤ ∑ v, fixationProbFrom G (fun _ => r) (fun _ => 1) {v} :=
          sum_le_sum fun v _ => potential_div_le_fixationProbFrom hG hr {v}

/-- **Birth-death Moran fixation is at most `1 / n` for `r ≤ 1` on a connected graph.** Let `G`
be a connected finite simple graph on a vertex set `V` of `n` vertices, and let `0 < r ≤ 1`. In the
birth-death Moran process on `G` in which mutants have fitness `r` and residents fitness `1`, a
single mutant placed at a uniformly random vertex fixes with probability at most `1 / n`:
`BirthDeathMoran.fixationProb G (fun _ => r) (fun _ => 1) ≤ 1 / n`.

Source: L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of the Moran process
and algorithmic consequences", Random Structures Algorithms 56 (2020) 597–647, arXiv:1804.02293v4,
Section 1.4. The source's version: the same bound for `r < 1`. The case `r = 1` is
`fixationProb_one`. -/
theorem fixationProb_le_inv_card (hG : G.Connected) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) :
    fixationProb G (fun _ => r) (fun _ => 1) ≤ 1 / Fintype.card V := by
  have : Nonempty V := hG.nonempty
  rcases subsingleton_or_nontrivial V with hV | hV
  · obtain ⟨v⟩ := hG.nonempty
    have hu : ({v} : Finset V) = univ := eq_univ_of_forall fun x => by simp [Subsingleton.elim x v]
    have hc : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr ⟨v, fun x => Subsingleton.elim x v⟩
    simp only [fixationProb, hc]
    rw [Fintype.sum_subsingleton _ v, hu,
      BirthDeathMoran.fixationProbFrom_univ (fun _ => hr0) (fun _ => one_pos)]
  · have hpos := potential_univ_pos hG
    have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    rw [fixationProb]
    refine div_le_div_of_nonneg_right ?_ hn.le
    calc ∑ v, fixationProbFrom G (fun _ => r) (fun _ => 1) {v}
        ≤ ∑ v, potential G {v} / potential G univ :=
          sum_le_sum fun v _ => fixationProbFrom_le_potential_div hG hr0 hr {v}
      _ = 1 := by rw [← sum_div, sum_potential_singleton, div_self hpos.ne']

end Comparison

/-! ### Extinction -/

section Extinction

variable {G} {a b : V → ℝ}

-- On a nonempty vertex set, for positive fitness values, the probability `Pⁿ(S, ∅)` that the
-- mutants started from `S` have died out within `n` steps converges to `extinctionProbFrom`.
theorem tendsto_extinctionProbFrom [Nonempty V] (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v)
    (S : Finset V) :
    Tendsto (fun n => (transitionMatrix G a b ^ n) S ∅) atTop
      (𝓝 (extinctionProbFrom G a b S)) :=
  Matrix.tendsto_pow_apply_of_absorbing (BirthDeathMoran.transitionMatrix_mem_rowStochastic ha hb)
    (BirthDeathMoran.fixationProbFrom_spec (G := G) ha hb).2.1 S

-- On a nonempty vertex set, for positive fitness values, the extinction probability lies in
-- `[0, 1]`, and it is `1` from `∅` and `0` from `univ`.
theorem extinctionProbFrom_nonneg [Nonempty V] (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v)
    (S : Finset V) : 0 ≤ extinctionProbFrom G a b S :=
  Matrix.limUnder_pow_apply_nonneg (BirthDeathMoran.transitionMatrix_mem_rowStochastic ha hb)
    (BirthDeathMoran.fixationProbFrom_spec (G := G) ha hb).2.1 S

theorem extinctionProbFrom_le_one [Nonempty V] (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v)
    (S : Finset V) : extinctionProbFrom G a b S ≤ 1 :=
  Matrix.limUnder_pow_apply_le_one (BirthDeathMoran.transitionMatrix_mem_rowStochastic ha hb)
    (BirthDeathMoran.fixationProbFrom_spec (G := G) ha hb).2.1 S

theorem extinctionProbFrom_empty [Nonempty V] (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v) :
    extinctionProbFrom G a b ∅ = 1 :=
  Matrix.limUnder_pow_apply_self_of_absorbing
    (BirthDeathMoran.transitionMatrix_mem_rowStochastic ha hb)
    (BirthDeathMoran.fixationProbFrom_spec (G := G) ha hb).2.1

theorem extinctionProbFrom_univ [Nonempty V] (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v) :
    extinctionProbFrom G a b univ = 0 :=
  Matrix.limUnder_pow_apply_eq_zero_of_absorbing
    (BirthDeathMoran.transitionMatrix_mem_rowStochastic ha hb)
    (BirthDeathMoran.fixationProbFrom_spec (G := G) ha hb).2.2.1 univ_nonempty.ne_empty

-- On a connected graph, for positive fitness values, the mutants fix or die out with probability
-- `1`: the extinction and fixation probabilities from every mutant set sum to `1`.
theorem extinctionProbFrom_add_fixationProbFrom (hG : G.Connected) (ha : ∀ v, 0 < a v)
    (hb : ∀ v, 0 < b v) (S : Finset V) :
    extinctionProbFrom G a b S + fixationProbFrom G a b S = 1 := by
  have : Nonempty V := hG.nonempty
  have hspec := BirthDeathMoran.fixationProbFrom_spec (G := G) ha hb
  have h := Matrix.sum_limUnder_pow_apply_eq_one hspec.1 (B := {∅, univ})
    (fun T hT => by
      rcases mem_insert.mp hT with rfl | hT
      · exact hspec.2.1
      · rw [mem_singleton.mp hT]
        exact hspec.2.2.1)
    (fun T hT => by
      have hT0 : T ≠ ∅ := fun h => hT (by simp [h])
      obtain ⟨n, hn⟩ := exists_pow_pos_univ hG ha hb hT0
      exact ⟨n, univ, by simp, hn⟩) S
  rwa [sum_pair univ_nonempty.ne_empty.symm] at h

end Extinction

/-! ### The trichotomy from the fixation and extinction bounds -/

section Trichotomy

/-- **The fixation and extinction bounds of the birth-death Moran process imply its trichotomy.**
For a finite simple graph `G` on a vertex set `V` of `n` vertices and `r > 0`, write `f_{G,r}` for
`BirthDeathMoran.fixationProb G (fun _ => r) (fun _ => 1)`, the average over the vertices `v` of
the probability that a mutant of fitness `r` placed at `v`, among residents of fitness `1`, takes
over `V`; and, for a mutant set `S`, write `extinctionProbFrom G (fun _ => r) (fun _ => 1) S` for
the limit as `m → ∞` of the probability that no mutant is left after `m` steps from `S`.
Logarithms are natural. Suppose that

1. for every `0 < r' < 1` there are `C > 0` and `N ∈ ℕ` such that, for every connected `G` with
   `n ≥ N` and every mutant set `S` with `|S| ≤ 1`, the mutants of fitness `r'` started from `S`
   die out with probability at least `1 - exp (-exp (C (log n)^{1/3}))`, and
2. for every `r > 1` there are `C > 0` and `N ∈ ℕ` such that
   `f_{G,r} ≥ exp (C (log n)^{1/3}) / n` for every connected `G` with `n ≥ N`.

Then for all `C > 0` and `r > 0` there is `N ∈ ℕ` such that every connected `G` with `n ≥ N` has
`f_{G,r} < 1 / n^C` if `r < 1`, `f_{G,r} = 1 / n` if `r = 1`, and `f_{G,r} > (log n)^C / n` if
`r > 1`.

Source: L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of the Moran process
and algorithmic consequences", Random Structures Algorithms 56 (2020) 597–647, arXiv:1804.02293v4,
Section 4.3, which derives Theorem 2 from Theorems 42 and 43 and the value `f_{G,1} = 1/n`; the
deduction is written out here, with `fixationProb_one` for `r = 1`. -/
theorem fixationProb_trichotomy_of_bounds
    (h1 : ∀ r' : ℝ, 0 < r' → r' < 1 → ∃ C > 0, ∃ N : ℕ, ∀ (V : Type u) [Fintype V]
      [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
      N ≤ Fintype.card V → ∀ S : Finset V, #S ≤ 1 →
        1 - Real.exp (-Real.exp (C * Real.log (Fintype.card V) ^ (1 / 3 : ℝ))) ≤
          extinctionProbFrom G (fun _ => r') (fun _ => 1) S)
    (h2 : ∀ r : ℝ, 1 < r → ∃ C > 0, ∃ N : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → N ≤ Fintype.card V →
        Real.exp (C * Real.log (Fintype.card V) ^ (1 / 3 : ℝ)) / Fintype.card V ≤
          fixationProb G (fun _ => r) (fun _ => 1)) :
    ∀ C : ℝ, 0 < C → ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → N ≤ Fintype.card V →
        (r < 1 → fixationProb G (fun _ => r) (fun _ => 1) < 1 / (Fintype.card V : ℝ) ^ C) ∧
        (r = 1 → fixationProb G (fun _ => r) (fun _ => 1) = 1 / Fintype.card V) ∧
        (1 < r → Real.log (Fintype.card V) ^ C / Fintype.card V <
          fixationProb G (fun _ => r) (fun _ => 1)) := by
  intro C hC r hr
  -- `y = (log n) ^ (1 / 3)` tends to infinity, and every power of it is eventually smaller than
  -- any positive multiple of `exp (c y)`
  have hy : Tendsto (fun n : ℕ => Real.log n ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hsmall (c : ℝ) (hc : 0 < c) (s a : ℝ) (ha : 0 < a) : ∀ᶠ n : ℕ in atTop,
      (Real.log n ^ (1 / 3 : ℝ)) ^ s < a * Real.exp (c * Real.log n ^ (1 / 3 : ℝ)) := by
    have hlim := ((isLittleO_rpow_exp_pos_mul_atTop s hc).tendsto_div_nhds_zero).comp hy
    filter_upwards [hlim.eventually (gt_mem_nhds ha)] with n hn
    rwa [Function.comp_apply, div_lt_iff₀ (Real.exp_pos _)] at hn
  -- `y ^ (3 s) = (log n) ^ s` for `n ≥ 1`
  have hpow (n : ℕ) (hn : 1 ≤ n) (s : ℝ) :
      (Real.log n ^ (1 / 3 : ℝ)) ^ (3 * s) = Real.log n ^ s := by
    rw [← Real.rpow_mul (Real.log_nonneg (by exact_mod_cast hn))]
    ring_nf
  rcases lt_trichotomy r 1 with hr1 | rfl | hr1
  · -- `r < 1`: every single mutant fixes with probability at most `exp (-exp (c y))`
    obtain ⟨c, hc, N₁, hN₁⟩ := h1 r hr hr1
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hsmall c hc 3 C⁻¹ (inv_pos.mpr hC))
    refine ⟨max (max N₁ N₂) 1, fun V _ _ G _ hG hN => ⟨fun _ => ?_, fun h => absurd h hr1.ne,
      fun h => absurd h (not_lt.mpr hr1.le)⟩⟩
    have hn1 : 1 ≤ Fintype.card V := (le_max_right _ _).trans hN
    have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn1
    set ε := Real.exp (-Real.exp (c * Real.log (Fintype.card V) ^ (1 / 3 : ℝ))) with hε
    have hρ (v : V) : fixationProbFrom G (fun _ => r) (fun _ => 1) {v} ≤ ε := by
      have he := hN₁ V G hG (((le_max_left _ _).trans (le_max_left _ _)).trans hN) {v} (by simp)
      have hs := extinctionProbFrom_add_fixationProbFrom hG (fun _ => hr) (fun _ => one_pos) {v}
      linarith
    have hf : fixationProb G (fun _ => r) (fun _ => 1) ≤ ε := by
      rw [fixationProb, div_le_iff₀ hn0]
      calc ∑ v, fixationProbFrom G (fun _ => r) (fun _ => 1) {v} ≤ ∑ _v : V, ε :=
            sum_le_sum fun v _ => hρ v
        _ = ε * Fintype.card V := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    -- `C log n < exp (c y)`, so `ε < exp (-C log n) = 1 / n ^ C`
    have hlt := hN₂ _ (((le_max_right _ _).trans (le_max_left _ _)).trans hN)
    have h3 := hpow _ hn1 1
    rw [mul_one, Real.rpow_one] at h3
    rw [h3] at hlt
    have hCL : C * Real.log (Fintype.card V) <
        Real.exp (c * Real.log (Fintype.card V) ^ (1 / 3 : ℝ)) := by
      have := mul_lt_mul_of_pos_left hlt hC
      rwa [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at this
    refine hf.trans_lt ?_
    rw [hε, Real.rpow_def_of_pos hn0, one_div (Real.exp _), ← Real.exp_neg, Real.exp_lt_exp]
    linarith
  · -- `r = 1`: the neutral value `1 / n`
    exact ⟨0, fun V _ _ G _ hG _ => ⟨fun h => absurd h (lt_irrefl 1),
      fun _ => fixationProb_one hG, fun h => absurd h (lt_irrefl 1)⟩⟩
  · -- `r > 1`: `(log n) ^ C < exp (c y) ≤ n f_{G,r}`
    obtain ⟨c, hc, N₁, hN₁⟩ := h2 r hr1
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hsmall c hc (3 * C) 1 one_pos)
    refine ⟨max (max N₁ N₂) 1, fun V _ _ G _ hG hN => ⟨fun h => absurd h (not_lt.mpr hr1.le),
      fun h => absurd h hr1.ne', fun _ => ?_⟩⟩
    have hn1 : 1 ≤ Fintype.card V := (le_max_right _ _).trans hN
    have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn1
    have hlt := hN₂ _ (((le_max_right _ _).trans (le_max_left _ _)).trans hN)
    rw [hpow _ hn1, one_mul] at hlt
    exact (div_lt_div_of_pos_right hlt hn0).trans_le
      (hN₁ V G hG (((le_max_left _ _).trans (le_max_left _ _)).trans hN))

end Trichotomy

/-! ### Regular graphs -/

section Regular

open MathlibExt.Biology.PopulationGenetics.Moran (moranFixation moranFixation_zero
  moranFixation_le_pow one_sub_inv_pow_le_moranFixation)

-- On a connected regular graph with `n` vertices, for `r > 0`, a single mutant placed at a
-- uniformly random vertex fixes with the probability `moranFixation r n 1` of the well-mixed
-- Moran process.
theorem fixationProb_of_isRegular {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {k : ℕ} (hk : G.IsRegularOfDegree k) {r : ℝ} (hr : 0 < r) :
    fixationProb G (fun _ => r) (fun _ => 1) = moranFixation r (Fintype.card V) 1 := by
  have : Nonempty V := hG.nonempty
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [fixationProb, BdDbMoran.fixationProbFrom_birthDeath_eq_moranFixation hG hk hr,
    card_singleton, sum_const, card_univ, nsmul_eq_mul]
  field_simp

-- For `x ≥ 3`, so that `log x ≥ 1`: `exp ((log x) ^ (1 / 3) / 2) ≤ √x`.
private theorem exp_mul_log_rpow_le_sqrt {x : ℝ} (hx : 3 ≤ x) :
    Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)) ≤ √x := by
  have hlog : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
  have h1 : Real.log x ^ (1 / 3 : ℝ) ≤ Real.log x := by
    calc Real.log x ^ (1 / 3 : ℝ) ≤ Real.log x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlog (by norm_num)
      _ = Real.log x := Real.rpow_one _
  calc Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)) ≤ Real.exp (Real.log x / 2) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = √x := by rw [Real.exp_half, Real.exp_log (by linarith)]

-- If `max 3 ⌈x⌉₊ ≤ n`, then `3 ≤ n` and `x ≤ n`.
private theorem le_of_max_ceil_le {x : ℝ} {n : ℕ} (h : max 3 ⌈x⌉₊ ≤ n) :
    (3 : ℝ) ≤ n ∧ x ≤ n :=
  ⟨by exact_mod_cast (le_max_left _ _).trans h, Nat.le_of_ceil_le ((le_max_right _ _).trans h)⟩

-- If `a > 0`, `b ≥ 0` and `(b / a) ^ 2 ≤ x`, then `b ≤ a √x`.
private theorem le_mul_sqrt {a b x : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (h : (b / a) ^ 2 ≤ x) :
    b ≤ a * √x := by
  have h1 : b / a ≤ √x := (Real.le_sqrt (div_nonneg hb ha.le) ((sq_nonneg _).trans h)).mpr h
  rw [div_le_iff₀ ha] at h1
  linarith

/-- **Phase transition of the birth-death Moran process on connected regular graphs.** For a
finite simple graph `G` on a vertex set `V` of `n` vertices and `r > 0`, write `f_{G,r}` for
`BirthDeathMoran.fixationProb G (fun _ => r) (fun _ => 1)`, the average over the vertices `v` of
the probability that a mutant of fitness `r` placed at `v`, among residents of fitness `1`, takes
over `V`; and, for a mutant set `S`, write `extinctionProbFrom G (fun _ => r) (fun _ => 1) S` for
the limit as `m → ∞` of the probability that no mutant is left after `m` steps from `S`.
Logarithms are natural. Then, on the connected graphs `G` that are regular of some degree `k`:

1. for every `0 < r' < 1` there are `C > 0` and `N ∈ ℕ` such that, whenever `n ≥ N`, the mutants
   of fitness `r'` started from a mutant set `S` with `|S| ≤ 1` die out with probability at least
   `1 - exp (-exp (C (log n)^{1/3}))`;
2. for every `r > 1` there are `C > 0` and `N ∈ ℕ` such that
   `f_{G,r} ≥ exp (C (log n)^{1/3}) / n` whenever `n ≥ N`;
3. for all `C > 0` and `r > 0` there is `N ∈ ℕ` such that, whenever `n ≥ N`, `f_{G,r} < 1 / n^C`
   if `r < 1`, `f_{G,r} = 1 / n` if `r = 1`, and `f_{G,r} > (log n)^C / n` if `r > 1`.

Source: L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of the Moran process
and algorithmic consequences", Random Structures Algorithms 56 (2020) 597–647, arXiv:1804.02293v4,
Section 1.2, where the fixation probability `(1 - 1/r) / (1 - 1/r^n)` of a single mutant on a
connected regular graph gives the three regimes; the bounds in the form of Theorems 42, 43 and 2
are derived here from `BdDbMoran.fixationProbFrom_birthDeath_eq_moranFixation`. -/
theorem fixationProb_phase_transition_of_isRegular :
    (∀ r' : ℝ, 0 < r' → r' < 1 → ∃ C > 0, ∃ N : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), G.Connected → G.IsRegularOfDegree k →
      N ≤ Fintype.card V → ∀ S : Finset V, #S ≤ 1 →
        1 - Real.exp (-Real.exp (C * Real.log (Fintype.card V) ^ (1 / 3 : ℝ))) ≤
          extinctionProbFrom G (fun _ => r') (fun _ => 1) S) ∧
    (∀ r : ℝ, 1 < r → ∃ C > 0, ∃ N : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), G.Connected → G.IsRegularOfDegree k →
      N ≤ Fintype.card V →
        Real.exp (C * Real.log (Fintype.card V) ^ (1 / 3 : ℝ)) / Fintype.card V ≤
          fixationProb G (fun _ => r) (fun _ => 1)) ∧
    ∀ C : ℝ, 0 < C → ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), G.Connected → G.IsRegularOfDegree k →
      N ≤ Fintype.card V →
        (r < 1 → fixationProb G (fun _ => r) (fun _ => 1) < 1 / (Fintype.card V : ℝ) ^ C) ∧
        (r = 1 → fixationProb G (fun _ => r) (fun _ => 1) = 1 / Fintype.card V) ∧
        (1 < r → Real.log (Fintype.card V) ^ C / Fintype.card V <
          fixationProb G (fun _ => r) (fun _ => 1)) := by
  refine ⟨fun r' hr0 hr1 => ?_, fun r hr => ?_, fun C hC r hr => ?_⟩
  · -- extinction from at most one mutant of fitness `r' < 1`: `ρ({v}) ≤ r' ^ (n - 1)`
    set l := -Real.log r' with hl
    have hl0 : 0 < l := by
      have := Real.log_neg hr0 hr1
      linarith
    refine ⟨1 / 2, by norm_num, max 3 ⌈(2 / l) ^ 2⌉₊, fun V _ _ G _ k hG hk hN S hS => ?_⟩
    obtain ⟨hn3, hnl⟩ := le_of_max_ceil_le hN
    set n := Fintype.card V with hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hsq := Real.mul_self_sqrt hn0.le
    have hlsq : 2 ≤ l * √(n : ℝ) := le_mul_sqrt hl0 (by norm_num) hnl
    have hext := extinctionProbFrom_add_fixationProbFrom hG (fun _ => hr0) (fun _ => one_pos) S
    rw [BdDbMoran.fixationProbFrom_birthDeath_eq_moranFixation hG hk hr0] at hext
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h0 | h1
    · rw [h0, moranFixation_zero] at hext
      have := Real.exp_pos (-Real.exp (1 / 2 * Real.log n ^ (1 / 3 : ℝ)))
      linarith
    · rw [h1] at hext
      have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
      have hfix := moranFixation_le_pow hr0 hr1 hn1
      rw [← Real.exp_log hr0, ← Real.exp_nat_mul, Nat.cast_sub hn1, Nat.cast_one,
        Real.exp_log hr0] at hfix
      have hbound := exp_mul_log_rpow_le_sqrt hn3
      have hkey : ((n : ℝ) - 1) * Real.log r' ≤ -Real.exp (1 / 2 * Real.log n ^ (1 / 3 : ℝ)) := by
        have : √(n : ℝ) ≤ ((n : ℝ) - 1) * l := by nlinarith [Real.sqrt_nonneg (n : ℝ)]
        rw [hl] at this
        linarith
      have := Real.exp_le_exp.mpr hkey
      linarith
  · -- fixation of a single mutant of fitness `r > 1`: `f_{G,r} ≥ 1 - r⁻¹`
    set e := 1 - r⁻¹ with he
    have he0 : 0 < e := by
      have := inv_lt_one_of_one_lt₀ hr
      linarith
    refine ⟨1 / 2, by norm_num, max 3 ⌈(1 / e) ^ 2⌉₊, fun V _ _ G _ k hG hk hN => ?_⟩
    obtain ⟨hn3, hne⟩ := le_of_max_ceil_le hN
    set n := Fintype.card V with hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hsq := Real.mul_self_sqrt hn0.le
    have hesq : 1 ≤ e * √(n : ℝ) := le_mul_sqrt he0 (by norm_num) hne
    have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
    rw [fixationProb_of_isRegular hG hk (by linarith)]
    have hlow := one_sub_inv_pow_le_moranFixation hr (Nat.one_le_iff_ne_zero.mp hn1) 1
    rw [pow_one] at hlow
    refine le_trans ?_ hlow
    rw [div_le_iff₀ hn0]
    have hbound := exp_mul_log_rpow_le_sqrt hn3
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  · rcases lt_trichotomy r 1 with hr1 | rfl | hr1
    · -- `r < 1`: `f_{G,r} ≤ r ^ (n - 1)`, smaller than every power of `n`
      set l := -Real.log r with hl
      have hl0 : 0 < l := by
        have := Real.log_neg hr hr1
        linarith
      refine ⟨max 3 ⌈(4 * C / l) ^ 2⌉₊, fun V _ _ G _ k hG hk hN =>
        ⟨fun _ => ?_, fun h => absurd h hr1.ne, fun h => absurd h (not_lt.mpr hr1.le)⟩⟩
      obtain ⟨hn3, hnl⟩ := le_of_max_ceil_le hN
      set n := Fintype.card V with hn
      have hn0 : (0 : ℝ) < n := by linarith
      have hsq := Real.mul_self_sqrt hn0.le
      have hlsq : 4 * C ≤ l * √(n : ℝ) := le_mul_sqrt hl0 (by positivity) hnl
      have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
      have hlog : Real.log n ≤ 2 * √(n : ℝ) := by
        have h := Real.log_le_rpow_div hn0.le (by norm_num : (0 : ℝ) < 1 / 2)
        rw [← Real.sqrt_eq_rpow] at h
        linarith
      rw [fixationProb_of_isRegular hG hk hr]
      refine lt_of_le_of_lt (moranFixation_le_pow hr hr1 hn1) ?_
      rw [← Real.exp_log hr, ← Real.exp_nat_mul, Nat.cast_sub hn1, Nat.cast_one,
        Real.rpow_def_of_pos hn0, one_div, ← Real.exp_neg, Real.exp_lt_exp]
      have h4 : 0 ≤ (l * √(n : ℝ) - 4 * C) * √(n : ℝ) :=
        mul_nonneg (sub_nonneg.mpr hlsq) (Real.sqrt_nonneg _)
      have : 2 * C * √(n : ℝ) < ((n : ℝ) - 1) * l := by nlinarith
      rw [hl] at this
      nlinarith
    · -- `r = 1`: the neutral value `1 / n`
      exact ⟨0, fun V _ _ G _ k hG hk _ => ⟨fun h => absurd h (lt_irrefl 1),
        fun _ => fixationProb_one hG, fun h => absurd h (lt_irrefl 1)⟩⟩
    · -- `r > 1`: `f_{G,r} ≥ 1 - r⁻¹`, while `(log n) ^ C / n → 0`
      set e := 1 - r⁻¹ with he
      have he0 : 0 < e := by
        have := inv_lt_one_of_one_lt₀ hr1
        linarith
      have hlim := ((isLittleO_log_rpow_rpow_atTop C one_pos).tendsto_div_nhds_zero).comp
        tendsto_natCast_atTop_atTop
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds he0))
      refine ⟨max 1 N, fun V _ _ G _ k hG hk hVN =>
        ⟨fun h => absurd h (not_lt.mpr hr1.le), fun h => absurd h hr1.ne', fun _ => ?_⟩⟩
      have hn1 : 1 ≤ Fintype.card V := (le_max_left _ _).trans hVN
      have h := hN _ ((le_max_right _ _).trans hVN)
      simp only [Function.comp_apply, Real.rpow_one] at h
      rw [fixationProb_of_isRegular hG hk hr]
      have hlow := one_sub_inv_pow_le_moranFixation hr1 (Nat.one_le_iff_ne_zero.mp hn1) 1
      rw [pow_one] at hlow
      exact lt_of_lt_of_le h hlow

end Regular

end Domains.Biology.Ecology.MoranPhaseTransition
