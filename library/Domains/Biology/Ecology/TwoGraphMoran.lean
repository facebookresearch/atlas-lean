/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.BdDbMoran
import MathlibExt.Probability.MarkovChain.AbsorptionComparison
import MathlibExt.Probability.MarkovChain.AbsorptionProbability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Moran process with type-specific connection graphs

The Moran process of Melissourgos, Nikoletseas, Raptopoulos and Spirakis in which residents and
mutants reproduce along different weighted directed graphs. Residents use the weight matrix `W_R`
and mutants the weight matrix `W_M`. When both are row-stochastic and `r > 0`, in each step a
vertex is chosen with probability proportional to its fitness, `1` for a resident and `r` for a
mutant, and places an offspring of its own type on a vertex chosen with its type's weights. The
process runs on the sets of vertices that hold mutants, as a replacement process of `BdDbMoran`.

## Main definitions

- `transitionMatrix WR WM r`: the transition matrix on the sets of mutants.
- `fixationFrom WR WM r S`: the limit of the `n`-step weight from `S` to the whole vertex set, the
  probability that mutants take over from `S` when the process is a Markov chain.
- `fixationProb WR WM r`: the average of `fixationFrom` over the single vertices.

## Main results

- `flux_iff_isothermal_conditions`: the conditions of the generalized isothermal theorem give the
  flux condition, and are equivalent to it when one of the weight matrices has a zero diagonal.
- `generalized_isothermal_theorem`: when `W_M` is irreducible, under those conditions, or under
  the flux condition alone, the fixation probability from every set of mutants is the Moran one,
  for every `r > 0`.
- `fixationProb_le`: when `W_R` has a zero diagonal, the fixation probability of a single mutant is
  at most `1 - 1/(r + n)`.
- `fixationFrom_mono`: when `W_M` is irreducible, the fixation probability is monotone in `r` and
  in the set of mutants.
- `fixationFrom_mirror`: exchanging residents and mutants, and `r` with `1/r`.

## Implementation notes

- Fixation probabilities are compared through functions of the state that are sub- or
  superharmonic for the process (`le_fixationFrom_of_subharmonic`,
  `fixationFrom_le_of_superharmonic`), with `sum_transitionMatrix_mul_sub` giving the drift of a
  function of the state as a sum over the edges across the cut.
- Under the flux condition the number of mutants is a birth-death chain with forward bias `r`.
- Monotonicity in `r` uses a coupling of the two processes slowed down to a common clock.

## References

- T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension of the
  Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022) 77–96,
  arXiv:1710.07365.
- J. Díaz, L. A. Goldberg, D. Richerby and M. Serna, "Absorption time of the Moran process",
  Random Structures Algorithms 49 (2016) 137–159.

The theorem numbers are those of arXiv:1710.07365v3, the version read.
-/

@[expose] public section

open Finset Filter Topology

namespace Domains.Biology.Ecology.TwoGraphMoran

open Domains.Biology.Ecology.DeathBirthMoran (fitness replace fitness_pos)
open Domains.Biology.Ecology.BdDbMoran (replacementMatrix fixationProbFrom)
open MathlibExt.Biology.PopulationGenetics.Moran (moranFixation)

variable {V : Type*} [Fintype V] [DecidableEq V]

-- The weight of the pair `(u, v)`: `f_S(u) / ∑_w f_S(w)` times `w^M_{uv}` if `u` is a mutant and
-- `w^R_{uv}` if it is a resident, with `x / 0` read as `0`.
@[nolint docBlame]
noncomputable def weight (WR WM : Matrix V V ℝ) (r : ℝ) (S : Finset V) (u v : V) : ℝ :=
  fitness r S u / (∑ w, fitness r S w) * (if u ∈ S then WM u v else WR u v)

/-- **The Moran process with a resident graph and a mutant graph.** For real matrices $W_R$ and
$W_M$ on a finite vertex set $V$ and a real $r$, the matrix indexed by the sets of vertices whose
entry at $(S, T)$ is the sum of $f_S(u) / \sum_w f_S(w)$ times $w^M_{uv}$ if $u \in S$ and
$w^R_{uv}$ otherwise, over the ordered pairs $(u, v)$ of vertices for which the set
$S \cup \{v\}$ if $u \in S$, and $S \setminus \{v\}$ otherwise, is $T$
(`BdDbMoran.replacementMatrix`). Here $f_S(u)$ is $r$ for $u \in S$ and $1$ otherwise, and
$x / 0$ is read as $0$, which applies when the total fitness is $0$. When $W_R$ and $W_M$ are
row-stochastic, $r > 0$ and $V$ is nonempty, these entries are the probabilities of one step of
the Moran process in which the residents use the weights $W_R$ and the mutants the weights $W_M$:
a vertex $u$ is chosen with probability proportional to its fitness, and it places an offspring
of its own type on the vertex $v$ with probability $w^M_{uv}$ if it is a mutant and $w^R_{uv}$ if
it is a resident.

Source: introduced here, for the two-graph Moran process of T. Melissourgos, S. E. Nikoletseas,
C. L. Raptopoulos and P. G. Spirakis, "An extension of the Moran process using type-specific
connection graphs", J. Comput. System Sci. 124 (2022) 77–96, numbering of arXiv:1710.07365v3 (the
version read), Section 2 (the process) and Section 5, Eq. (1) (its transition probabilities),
which is stated there for the row-stochastic weight matrices of directed graphs and $r > 0$. -/
noncomputable def transitionMatrix (WR WM : Matrix V V ℝ) (r : ℝ) :
    Matrix (Finset V) (Finset V) ℝ :=
  replacementMatrix (weight WR WM r)

/-- **Fixation probability from a set of mutants.** For real matrices $W_R$ and $W_M$ on a finite
vertex set $V$, a real $r$ and a set $S$ of vertices, the limit as $n \to \infty$ of the entry
$P^n(S, V)$ of the power $P^n$ of the matrix $P$ (`transitionMatrix WR WM r`) at the whole vertex
set (`BdDbMoran.fixationProbFrom`), with an unspecified value where the limit does not exist. When
$W_R$ and $W_M$ are row-stochastic, $r > 0$ and $V$ is nonempty, $P$ is a stochastic matrix under
which $V$ is absorbing, $P^n(S, V)$ is the probability that every vertex holds a mutant after $n$
steps, and the limit is the probability that the mutants started from $S$ take over.

Source: introduced here, for the probability $f(S)$ of fixation from the mutant set $S$ of
T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension
of the Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022)
77–96, numbering of arXiv:1710.07365v3 (the version read), Section 2, which is stated there for
the row-stochastic weight matrices of strongly connected directed graphs and $r > 0$. -/
noncomputable def fixationFrom (WR WM : Matrix V V ℝ) (r : ℝ) (S : Finset V) : ℝ :=
  fixationProbFrom (transitionMatrix WR WM r) S

/-- **Fixation probability of a single mutant.** For real matrices $W_R$ and $W_M$ on a finite
vertex set $V$ with $n$ vertices and a real $r$, the average $(1/n) \sum_u \varphi(\{u\})$ over the
vertices $u$, where $\varphi$ is `fixationFrom WR WM r`, with $x / 0$ read as $0$, so that an empty
vertex set gives $0$. When $W_R$ and $W_M$ are row-stochastic, $r > 0$ and $V$ is nonempty, it is
the probability that the mutants take over when the first mutant is placed at a uniformly random
vertex.

Source: introduced here, for the fixation probability $f$ of T. Melissourgos, S. E. Nikoletseas,
C. L. Raptopoulos and P. G. Spirakis, "An extension of the Moran process using type-specific
connection graphs", J. Comput. System Sci. 124 (2022) 77–96, numbering of arXiv:1710.07365v3 (the
version read), Section 2, which is stated there for the row-stochastic weight matrices of strongly
connected directed graphs and $r > 0$. -/
noncomputable def fixationProb (WR WM : Matrix V V ℝ) (r : ℝ) : ℝ :=
  (∑ u, fixationFrom WR WM r {u}) / Fintype.card V

/-! ### The weights -/

section Weights

variable {WR WM : Matrix V V ℝ} {r : ℝ}

theorem sum_fitness_pos [Nonempty V] (hr : 0 < r) (S : Finset V) :
    0 < ∑ w, fitness r S w :=
  sum_pos (fun w _ => fitness_pos hr S w) univ_nonempty

theorem weight_nonneg (hR : WR ∈ Matrix.rowStochastic ℝ V)
    (hM : WM ∈ Matrix.rowStochastic ℝ V) (hr : 0 < r) (S : Finset V) (u v : V) :
    0 ≤ weight WR WM r S u v := by
  unfold weight
  have h1 : 0 ≤ fitness r S u / ∑ w, fitness r S w :=
    div_nonneg (fitness_pos hr S u).le (sum_nonneg fun w _ => (fitness_pos hr S w).le)
  refine mul_nonneg h1 ?_
  split_ifs
  · exact Matrix.nonneg_of_mem_rowStochastic hM
  · exact Matrix.nonneg_of_mem_rowStochastic hR

theorem sum_weight [Nonempty V] (hR : WR ∈ Matrix.rowStochastic ℝ V)
    (hM : WM ∈ Matrix.rowStochastic ℝ V) (hr : 0 < r) (S : Finset V) :
    ∑ u, ∑ v, weight WR WM r S u v = 1 := by
  unfold weight
  have hrow : ∀ u, ∑ v, (if u ∈ S then WM u v else WR u v) = 1 := by
    intro u
    split_ifs
    · exact Matrix.sum_row_of_mem_rowStochastic hM u
    · exact Matrix.sum_row_of_mem_rowStochastic hR u
  simp_rw [← mul_sum, hrow, mul_one, ← sum_div]
  exact div_self (sum_fitness_pos hr S).ne'

-- A mutant set with an edge of the mutant graph leaving it has a pair of positive weight that
-- adds a mutant.
private theorem weight_pos [Nonempty V] (hr : 0 < r) {S : Finset V} {u v : V} (hu : u ∈ S)
    (huv : 0 < WM u v) : 0 < weight WR WM r S u v := by
  unfold weight
  simp only [hu, ↓reduceIte]
  exact mul_pos (div_pos (fitness_pos hr S u) (sum_fitness_pos hr S)) huv

-- An irreducible nonnegative matrix has an entry leaving every nonempty proper subset.
private theorem exists_pos_of_irreducible {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (hirr : ∀ i j, ∃ k : ℕ, 0 < (W ^ k) i j) {S : Finset V} (hS0 : S ≠ ∅) (hSU : S ≠ univ) :
    ∃ u ∈ S, ∃ v ∉ S, 0 < W u v := by
  by_contra! h
  obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hS0
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
    by_contra! h'
    exact hSU (eq_univ_of_forall h')
  obtain ⟨k, hk⟩ := hirr i j
  have hzero : ∀ k : ℕ, ∀ a ∈ S, ∀ b ∉ S, (W ^ k) a b = 0 := by
    intro k
    induction k with
    | zero =>
      intro a ha b hb
      have hab : a ≠ b := fun h => hb (h ▸ ha)
      simp [hab]
    | succ k ih =>
      intro a ha b hb
      rw [pow_succ, Matrix.mul_apply]
      refine sum_eq_zero fun c _ => ?_
      by_cases hc : c ∈ S
      · have : W c b = 0 := le_antisymm (h c hc b hb) (hW c b)
        simp [this]
      · simp [ih a ha c hc]
  linarith [hzero k i hi j hj]

theorem hstep_of_irreducible [Nonempty V] (hM : WM ∈ Matrix.rowStochastic ℝ V)
    (hirr : ∀ i j, ∃ k : ℕ, 0 < (WM ^ k) i j) (hr : 0 < r) :
    ∀ S : Finset V, S ≠ ∅ → S ≠ univ → ∃ u ∈ S, ∃ v ∉ S, 0 < weight WR WM r S u v := by
  intro S hS0 hSU
  obtain ⟨u, hu, v, hv, huv⟩ :=
    exists_pos_of_irreducible (fun _ _ => Matrix.nonneg_of_mem_rowStochastic hM) hirr hS0 hSU
  exact ⟨u, hu, v, hv, weight_pos hr hu huv⟩

end Weights

/-! ### The generalized isothermal theorem -/

section Isothermal

variable {WR WM : Matrix V V ℝ} {r : ℝ}

-- For weights that sum to `1` over the pairs, the one-step average of a function of the mutant
-- set is its value plus the weighted changes across the pairs `(u, v)` with `u ∈ S`, `v ∉ S`.
private theorem sum_replacementMatrix_mul_eq_add {p : Finset V → V → V → ℝ}
    (hsum : ∀ S, ∑ u, ∑ v, p S u v = 1) (S : Finset V) (g : Finset V → ℝ) :
    ∑ T, replacementMatrix p S T * g T = g S + ∑ u ∈ S, ∑ v ∈ univ \ S,
      (p S u v * (g (insert v S) - g S) + p S v u * (g (S.erase u) - g S)) := by
  have hcut := Domains.Biology.Ecology.BdDbMoran.sum_mul_sub_eq_sum_cut p S g
  have hsplit : ∑ u, ∑ v, p S u v * g (replace S u v) =
      ∑ u, ∑ v, p S u v * (g (replace S u v) - g S) + (∑ u, ∑ v, p S u v) * g S := by
    simp only [mul_sub, sum_sub_distrib, sum_mul]
    ring
  rw [Domains.Biology.Ecology.BdDbMoran.sum_replacementMatrix_mul, hsplit, hcut, hsum S, one_mul,
    add_comm]

-- The cut sum of a function of the number of mutants.
private theorem cut_sum_card (φ : ℕ → ℝ) (S : Finset V) :
    ∑ u ∈ S, ∑ v ∈ univ \ S, (weight WR WM r S u v * (φ #(insert v S) - φ #S) +
      weight WR WM r S v u * (φ #(S.erase u) - φ #S)) =
    (r * (∑ u ∈ S, ∑ v ∈ univ \ S, WM u v) * (φ (#S + 1) - φ #S) +
      (∑ u ∈ S, ∑ v ∈ univ \ S, WR v u) * (φ (#S - 1) - φ #S)) / ∑ w, fitness r S w := by
  have h1 : ∀ u ∈ S, ∀ v ∈ univ \ S, weight WR WM r S u v * (φ #(insert v S) - φ #S) +
      weight WR WM r S v u * (φ #(S.erase u) - φ #S) =
      (r * WM u v * (φ (#S + 1) - φ #S) + WR v u * (φ (#S - 1) - φ #S)) /
        ∑ w, fitness r S w := by
    intro u hu v hv
    have hv' : v ∉ S := (mem_sdiff.mp hv).2
    rw [card_insert_of_notMem hv', card_erase_of_mem hu]
    simp only [weight, fitness, hu, hv', ↓reduceIte]
    ring
  rw [sum_congr rfl fun u hu => sum_congr rfl fun v hv => h1 u hu v hv]
  simp only [← sum_div, sum_add_distrib, ← sum_mul, ← mul_sum]

-- One step of the Moran fixation probability: `r (φ(k+1) - φ(k)) + (φ(k-1) - φ(k)) = 0`.
private theorem moranFixation_step (hr : 0 < r) (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    r * (moranFixation r N (k + 1) - moranFixation r N k) +
      (moranFixation r N (k - 1) - moranFixation r N k) = 0 := by
  unfold moranFixation
  split_ifs with h1
  · subst h1
    push_cast [Nat.cast_sub hk]
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hr0 : r ≠ 0 := hr.ne'
    have key : r * (1 - r⁻¹ ^ (j + 1 + 1) - (1 - r⁻¹ ^ (j + 1))) +
        (1 - r⁻¹ ^ j - (1 - r⁻¹ ^ (j + 1))) = 0 := by
      linear_combination (r⁻¹ ^ j * (1 - r⁻¹)) * mul_inv_cancel₀ hr0
    calc _ = (r * (1 - r⁻¹ ^ (j + 1 + 1) - (1 - r⁻¹ ^ (j + 1))) +
          (1 - r⁻¹ ^ j - (1 - r⁻¹ ^ (j + 1)))) / (1 - r⁻¹ ^ N) := by ring
      _ = 0 := by rw [key, zero_div]

-- **The flux form of the generalized isothermal theorem**: fixation probabilities from the
-- equality of the resident flux into and the mutant flux out of every mixed set.
private theorem fixationFrom_eq_of_flux [Nonempty V] (hR : WR ∈ Matrix.rowStochastic ℝ V)
    (hM : WM ∈ Matrix.rowStochastic ℝ V) (hirr : ∀ i j, ∃ k : ℕ, 0 < (WM ^ k) i j) (hr : 0 < r)
    (hflux : ∀ S : Finset V, S ≠ ∅ → S ≠ univ →
      ∑ i ∈ Sᶜ, ∑ j ∈ S, WR i j = ∑ i ∈ Sᶜ, ∑ j ∈ S, WM j i) (S : Finset V) :
    fixationFrom WR WM r S = moranFixation r (Fintype.card V) #S := by
  have hsum := sum_weight (WR := WR) (WM := WM) hR hM hr
  refine Domains.Biology.Ecology.BdDbMoran.fixationProbFrom_replacementMatrix_eq
    (weight_nonneg hR hM hr) hsum (hstep_of_irreducible hM hirr hr)
    (φ := fun T => moranFixation r (Fintype.card V) #T)
    (by simp [MathlibExt.Biology.PopulationGenetics.Moran.moranFixation_zero])
    (by rw [card_univ, MathlibExt.Biology.PopulationGenetics.Moran.moranFixation_self hr
      Fintype.card_ne_zero]) (fun T hT0 hTU => ?_) S
  rw [sum_replacementMatrix_mul_eq_add hsum T, cut_sum_card]
  have hk : 1 ≤ #T := card_pos.mpr (nonempty_iff_ne_empty.mpr hT0)
  have hA : ∑ u ∈ T, ∑ v ∈ univ \ T, WR v u = ∑ u ∈ T, ∑ v ∈ univ \ T, WM u v := by
    have h := hflux T hT0 hTU
    rw [sum_comm, ← compl_eq_univ_sdiff, h]
    exact sum_comm
  rw [hA]
  have hstep := moranFixation_step hr (Fintype.card V) hk
  have : r * (∑ u ∈ T, ∑ v ∈ univ \ T, WM u v) *
      (moranFixation r (Fintype.card V) (#T + 1) - moranFixation r (Fintype.card V) #T) +
      (∑ u ∈ T, ∑ v ∈ univ \ T, WM u v) *
      (moranFixation r (Fintype.card V) (#T - 1) - moranFixation r (Fintype.card V) #T) =
      (∑ u ∈ T, ∑ v ∈ univ \ T, WM u v) *
      (r * (moranFixation r (Fintype.card V) (#T + 1) - moranFixation r (Fintype.card V) #T) +
      (moranFixation r (Fintype.card V) (#T - 1) - moranFixation r (Fintype.card V) #T)) := by
    ring
  rw [this, hstep, mul_zero, zero_div, add_zero]

-- With unit row sums of `W_R` and unit column sums of `W_M`, the flux across a set is the flux
-- condition on the pairs inside its complement.
private theorem flux_iff_inner (hRrow : ∀ i, ∑ j, WR i j = 1) (hMcol : ∀ i, ∑ j, WM j i = 1)
    (S : Finset V) :
    ∑ i ∈ Sᶜ, ∑ j ∈ S, WR i j = ∑ i ∈ Sᶜ, ∑ j ∈ S, WM j i ↔
      ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, WR i j = ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, WM j i := by
  have hR : ∀ i, ∑ j ∈ S, WR i j = 1 - ∑ j ∈ Sᶜ, WR i j := fun i => by
    rw [← hRrow i, ← sum_compl_add_sum S]
    ring
  have hM : ∀ i, ∑ j ∈ S, WM j i = 1 - ∑ j ∈ Sᶜ, WM j i := fun i => by
    rw [← hMcol i, ← sum_compl_add_sum S]
    ring
  simp only [hR, hM, sum_sub_distrib]
  constructor <;> intro h <;> linarith

omit [Fintype V] [DecidableEq V] in
-- Condition 2 gives the flux condition on the pairs inside any set.
private theorem inner_of_sym (hsym : ∀ i j, WR i j + WR j i = WM i j + WM j i) (T : Finset V) :
    ∑ i ∈ T, ∑ j ∈ T, WR i j = ∑ i ∈ T, ∑ j ∈ T, WM j i := by
  have h : ∑ i ∈ T, ∑ j ∈ T, (WR i j + WR j i) = ∑ i ∈ T, ∑ j ∈ T, (WM i j + WM j i) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => hsym i j
  simp only [sum_add_distrib] at h
  rw [sum_comm (f := fun i j => WR j i), sum_comm (f := fun i j => WM i j)] at h
  linarith

/-- **The two conditions of the generalized isothermal theorem as fluxes.** For row-stochastic
weight matrices $W_R$ and $W_M$ on a finite vertex set $V$:
1. if $W_M$ is doubly stochastic and $w^R_{ij} + w^R_{ji} = w^M_{ij} + w^M_{ji}$ for all $i, j$,
   then for every set $S$ the resident flux into $S$ equals the mutant flux out of it:
   $\sum_{i \notin S} \sum_{j \in S} w^R_{ij} = \sum_{i \notin S} \sum_{j \in S} w^M_{ji}$;
2. when one of the two matrices has a zero diagonal ($w^R_{ii} = 0$ for every $i$, or
   $w^M_{ii} = 0$ for every $i$), this flux condition for every $S$ with $\emptyset \ne S \ne V$
   holds exactly when both conditions of the theorem hold: $W_R$ and $W_M$ are doubly
   stochastic, $\sum_{j \ne i} w^R_{ji} = \sum_{j \ne i} w^M_{ji} = 1$ for every $i$, and
   $w^R_{ij} + w^R_{ji} = w^M_{ij} + w^M_{ji}$ for all $i, j$.

Source's version: Melissourgos, Nikoletseas, Raptopoulos and Spirakis state that the two
conditions are equivalent to the flux condition (Lemma 10).

Source: T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension
of the Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022)
77–96, numbering of arXiv:1710.07365v3 (the version read), Section 5, Lemma 10. -/
theorem flux_iff_isothermal_conditions (hR : WR ∈ Matrix.rowStochastic ℝ V)
    (hM : WM ∈ Matrix.rowStochastic ℝ V) :
    (((∀ i, ∑ j, WM j i = 1) → (∀ i j, WR i j + WR j i = WM i j + WM j i) →
      ∀ S : Finset V, ∑ i ∈ Sᶜ, ∑ j ∈ S, WR i j = ∑ i ∈ Sᶜ, ∑ j ∈ S, WM j i)) ∧
    (((∀ i, WR i i = 0) ∨ (∀ i, WM i i = 0)) →
      ((∀ S : Finset V, S ≠ ∅ → S ≠ univ →
          ∑ i ∈ Sᶜ, ∑ j ∈ S, WR i j = ∑ i ∈ Sᶜ, ∑ j ∈ S, WM j i) ↔
        ((∀ i, ∑ j, WR j i = 1) ∧ (∀ i, ∑ j, WM j i = 1) ∧
          (∀ i, ∑ j ∈ univ.erase i, WR j i = 1) ∧ (∀ i, ∑ j ∈ univ.erase i, WM j i = 1) ∧
          ∀ i j, WR i j + WR j i = WM i j + WM j i))) := by
  have hRrow := Matrix.sum_row_of_mem_rowStochastic hR
  have hMrow := Matrix.sum_row_of_mem_rowStochastic hM
  refine ⟨fun hMcol hsym S => (flux_iff_inner hRrow hMcol S).mpr (inner_of_sym hsym Sᶜ),
    fun hd => ⟨fun hflux => ?_, fun ⟨_, hMcol, _, _, hsym⟩ S _ _ =>
      (flux_iff_inner hRrow hMcol S).mpr (inner_of_sym hsym Sᶜ)⟩⟩
  -- the reverse direction
  have hrow_erase : ∀ (W : Matrix V V ℝ), (∀ i, ∑ j, W i j = 1) → (∀ i, W i i = 0) →
      ∀ i, ∑ j ∈ univ.erase i, W i j = 1 := fun W hW hd i => by
    rw [← hW i, ← add_sum_erase univ _ (mem_univ i), hd i, zero_add]
  -- a vertex is not the whole vertex set
  have hsingle : ∀ i : V, ({i} : Finset V) ≠ univ := by
    intro i h
    rcases hd with hdR | hdM
    · have h1 := hRrow i
      rw [← h, sum_singleton, hdR i] at h1
      exact zero_ne_one h1
    · have h1 := hMrow i
      rw [← h, sum_singleton, hdM i] at h1
      exact zero_ne_one h1
  have herase : ∀ i : V, univ.erase i ≠ ∅ := by
    intro i h
    apply hsingle i
    ext k
    simp only [mem_singleton, mem_univ, iff_true]
    by_contra hk
    have : k ∈ univ.erase i := mem_erase.mpr ⟨hk, mem_univ k⟩
    rw [h] at this
    simp at this
  -- the flux condition on the complement of a vertex, and the traces of `W_R` and `W_M` agree
  have hco : ∀ k, ∑ j ∈ univ.erase k, WM j k = 1 - WR k k := by
    intro k
    have h := hflux (univ.erase k) (herase k) (fun h => by
      have hk : k ∈ univ.erase k := by rw [h]; exact mem_univ k
      simp at hk)
    have hc : (univ.erase k)ᶜ = {k} := by
      ext x
      simp [eq_comm]
    rw [hc, sum_singleton, sum_singleton] at h
    have hrowk : ∑ j ∈ univ.erase k, WR k j = 1 - WR k k := by
      rw [← hRrow k, ← add_sum_erase univ _ (mem_univ k)]
      ring
    linarith
  have htrace : ∑ k, WR k k = ∑ k, WM k k := by
    have hsum : ∑ k, ∑ j ∈ univ.erase k, WM j k = ∑ k, (1 - WR k k) :=
      sum_congr rfl fun k _ => hco k
    have hL : ∀ k, ∑ j ∈ univ.erase k, WM j k = ∑ j, WM j k - WM k k := fun k => by
      rw [← add_sum_erase univ _ (mem_univ k)]
      ring
    simp only [hL, sum_sub_distrib] at hsum
    have hcols : ∑ k, ∑ j, WM j k = Fintype.card V := by
      rw [sum_comm]
      simp [hMrow]
    rw [hcols] at hsum
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hsum
    linarith
  -- so both diagonals vanish
  have hzero : ∀ (W : Matrix V V ℝ), W ∈ Matrix.rowStochastic ℝ V → ∑ k, W k k = 0 →
      ∀ i, W i i = 0 := fun W hW h0 i =>
    (sum_eq_zero_iff_of_nonneg fun k _ => Matrix.nonneg_of_mem_rowStochastic hW).mp h0 i
      (mem_univ i)
  obtain ⟨hdR, hdM⟩ : (∀ i, WR i i = 0) ∧ (∀ i, WM i i = 0) := by
    rcases hd with hdR | hdM
    · refine ⟨hdR, hzero WM hM ?_⟩
      rw [← htrace]
      simp [hdR]
    · refine ⟨hzero WR hR ?_, hdM⟩
      rw [htrace]
      simp [hdM]
  have hoffM : ∀ i, ∑ j ∈ univ.erase i, WM j i = 1 := by
    intro i
    have h := hflux (univ.erase i) (herase i) (fun h => by
      have hi : i ∈ univ.erase i := by rw [h]; exact mem_univ i
      simp at hi)
    have hc : (univ.erase i)ᶜ = {i} := by
      ext k
      simp [eq_comm]
    rw [hc, sum_singleton, sum_singleton, hrow_erase WR hRrow hdR i] at h
    exact h.symm
  have hoffR : ∀ i, ∑ j ∈ univ.erase i, WR j i = 1 := by
    intro i
    have h := hflux {i} (singleton_ne_empty i) (hsingle i)
    have hc : ({i} : Finset V)ᶜ = univ.erase i := by
      ext k
      simp
    rw [hc] at h
    simp only [sum_singleton] at h
    rw [h]
    exact hrow_erase WM hMrow hdM i
  have hcol : ∀ (W : Matrix V V ℝ), (∀ i, W i i = 0) → (∀ i, ∑ j ∈ univ.erase i, W j i = 1) →
      ∀ i, ∑ j, W j i = 1 := fun W hd ho i => by
    rw [← add_sum_erase univ _ (mem_univ i), hd i, zero_add, ho i]
  have hMcol := hcol WM hdM hoffM
  refine ⟨hcol WR hdR hoffR, hMcol, hoffR, hoffM, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    simp [hdR, hdM]
  by_cases hT : ({i, j} : Finset V) = univ
  · -- two vertices
    have htwo : ∀ (W : Matrix V V ℝ), (∀ i, ∑ j, W i j = 1) → (∀ i, W i i = 0) →
        W i j = 1 ∧ W j i = 1 := fun W hW hd => by
      have h1 := hW i
      have h2 := hW j
      rw [← hT, sum_pair hij, hd i, zero_add] at h1
      rw [← hT, sum_pair hij, hd j, add_zero] at h2
      exact ⟨h1, h2⟩
    obtain ⟨h1, h2⟩ := htwo WR hRrow hdR
    obtain ⟨h3, h4⟩ := htwo WM hMrow hdM
    rw [h1, h2, h3, h4]
  · have hS0 : ({i, j} : Finset V)ᶜ ≠ ∅ := by
      intro h
      apply hT
      rw [← compl_compl ({i, j} : Finset V), h, compl_empty]
    have hSU : ({i, j} : Finset V)ᶜ ≠ univ := by
      intro h
      have : i ∈ ({i, j} : Finset V)ᶜ := h ▸ mem_univ i
      simp at this
    have h := (flux_iff_inner hRrow hMcol _).mp (hflux _ hS0 hSU)
    rw [compl_compl] at h
    simp only [sum_pair hij, hdR, hdM] at h
    linarith

/-- **Generalized isothermal theorem.** Let $W_R$ and $W_M$ be row-stochastic weight matrices on
a finite nonempty vertex set $V$ of size $n$, with $W_M$ irreducible (for all $i, j$ some power has
$(W_M^k)_{ij} > 0$), and let $r > 0$. If
1. $W_R$ and $W_M$ are doubly stochastic and
   $\sum_{j \ne i} w^R_{ji} = \sum_{j \ne i} w^M_{ji} = 1$ for every $i$, and
2. $w^R_{ij} + w^R_{ji} = w^M_{ij} + w^M_{ji}$ for all $i, j$,

or, more generally, if for every set $S$ with $\emptyset \ne S \ne V$ the resident flux into $S$
equals the mutant flux out of it,
$\sum_{i \notin S} \sum_{j \in S} w^R_{ij} = \sum_{i \notin S} \sum_{j \in S} w^M_{ji}$, then the
fixation probability from every mutant set $S$ is the Moran fixation probability from $|S|$
mutants (`Moran.moranFixation` at $r$, $n$ and $|S|$): $(1 - r^{-|S|}) / (1 - r^{-n})$ for
$r \ne 1$ and $|S| / n$ for $r = 1$. In particular the fixation probability of a single mutant
(`fixationProb`) is $(1 - 1/r) / (1 - 1/r^n)$ for $r \ne 1$ and $1/n$ for $r = 1$.

Source's version: Melissourgos, Nikoletseas, Raptopoulos and Spirakis state, under conditions 1
and 2, that the fixation probability is $(1 - 1/r) / (1 - 1/r^n)$ (Theorem 9), and that the two
conditions are equivalent to the flux condition (Lemma 10). The statement for every mutant set $S$
and the case $r = 1$ are derived here.

Source: T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension
of the Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022)
77–96, numbering of arXiv:1710.07365v3 (the version read), Section 5, Theorem 9 and Lemma 10. -/
theorem generalized_isothermal_theorem [Nonempty V] (hR : WR ∈ Matrix.rowStochastic ℝ V)
    (hM : WM ∈ Matrix.rowStochastic ℝ V) (hirr : ∀ i j, ∃ k : ℕ, 0 < (WM ^ k) i j)
    (hr : 0 < r) :
    (((∀ i, ∑ j, WR j i = 1) ∧ (∀ i, ∑ j, WM j i = 1) ∧
        (∀ i, ∑ j ∈ univ.erase i, WR j i = 1) ∧ (∀ i, ∑ j ∈ univ.erase i, WM j i = 1) ∧
        ∀ i j, WR i j + WR j i = WM i j + WM j i) ∨
      ∀ S : Finset V, S ≠ ∅ → S ≠ univ →
        ∑ i ∈ Sᶜ, ∑ j ∈ S, WR i j = ∑ i ∈ Sᶜ, ∑ j ∈ S, WM j i) →
    (∀ S : Finset V, fixationFrom WR WM r S = moranFixation r (Fintype.card V) #S) ∧
      fixationProb WR WM r = moranFixation r (Fintype.card V) 1 := by
  intro h
  have hflux : ∀ S : Finset V, S ≠ ∅ → S ≠ univ →
      ∑ i ∈ Sᶜ, ∑ j ∈ S, WR i j = ∑ i ∈ Sᶜ, ∑ j ∈ S, WM j i := by
    rcases h with ⟨-, hMcol, -, -, hsym⟩ | h
    · exact fun S _ _ => (flux_iff_isothermal_conditions hR hM).1 hMcol hsym S
    · exact h
  have hS := fixationFrom_eq_of_flux hR hM hirr hr hflux
  refine ⟨hS, ?_⟩
  simp only [fixationProb, hS, card_singleton, sum_const, card_univ, nsmul_eq_mul]
  field_simp

end Isothermal

/-! ### Fixation probabilities as absorption probabilities -/

section Absorption

variable {WR WM : Matrix V V ℝ} {r : ℝ}

theorem transitionMatrix_mem_rowStochastic [Nonempty V]
    (hR : WR ∈ Matrix.rowStochastic ℝ V) (hM : WM ∈ Matrix.rowStochastic ℝ V) (hr : 0 < r) :
    transitionMatrix WR WM r ∈ Matrix.rowStochastic ℝ (Finset V) :=
  Domains.Biology.Ecology.BdDbMoran.replacementMatrix_mem_rowStochastic
    (weight_nonneg hR hM hr) (sum_weight hR hM hr)

theorem transitionMatrix_absorbing [Nonempty V] (hR : WR ∈ Matrix.rowStochastic ℝ V)
    (hM : WM ∈ Matrix.rowStochastic ℝ V) (hr : 0 < r) :
    ∀ b ∈ ({∅, univ} : Finset (Finset V)), transitionMatrix WR WM r b b = 1 := by
  intro b hb
  rcases mem_insert.mp hb with rfl | hb
  · exact Domains.Biology.Ecology.BdDbMoran.replacementMatrix_empty_empty (sum_weight hR hM hr)
  · rw [mem_singleton.mp hb]
    exact Domains.Biology.Ecology.BdDbMoran.replacementMatrix_univ_univ (sum_weight hR hM hr)

-- A nonnegative function with the values `0` at `∅` and `1` at `univ` that is superharmonic at
-- the other states lies above the fixation probability.
theorem fixationFrom_le_of_superharmonic [Nonempty V]
    (hR : WR ∈ Matrix.rowStochastic ℝ V) (hM : WM ∈ Matrix.rowStochastic ℝ V) (hr : 0 < r)
    {u : Finset V → ℝ} (hu0 : ∀ S, 0 ≤ u S) (hempty : u ∅ = 0) (huniv : u univ = 1)
    (hu : ∀ S : Finset V, S ≠ ∅ → S ≠ univ →
      ∑ T, transitionMatrix WR WM r S T * u T ≤ u S) (S : Finset V) :
    fixationFrom WR WM r S ≤ u S := by
  have hne : (∅ : Finset V) ≠ univ := (univ_nonempty (α := V)).ne_empty.symm
  have key := Matrix.sum_limUnder_pow_apply_mul_le_of_nonneg
    (transitionMatrix_mem_rowStochastic hR hM hr) (transitionMatrix_absorbing hR hM hr) hu0
    (fun T hT => by
      simp only [mem_insert, mem_singleton, not_or] at hT
      exact hu T hT.1 hT.2) S
  rw [sum_pair hne, hempty, huniv, mul_zero, zero_add, mul_one] at key
  exact key

-- Fixation probabilities are nonnegative.
theorem fixationProb_nonneg [Nonempty V] (hR : WR ∈ Matrix.rowStochastic ℝ V)
    (hM : WM ∈ Matrix.rowStochastic ℝ V) (hr : 0 < r) :
    (∀ S, 0 ≤ fixationFrom WR WM r S) ∧ 0 ≤ fixationProb WR WM r := by
  have h : ∀ S, 0 ≤ fixationFrom WR WM r S := fun S =>
    Matrix.limUnder_pow_apply_nonneg (transitionMatrix_mem_rowStochastic hR hM hr)
      (transitionMatrix_absorbing hR hM hr univ (by simp)) S
  exact ⟨h, div_nonneg (sum_nonneg fun v _ => h {v}) (Nat.cast_nonneg _)⟩

-- When `W_M` is irreducible, a function with the values `0` at `∅` and `1` at `univ` that is
-- subharmonic at the other states lies below the fixation probability.
theorem le_fixationFrom_of_subharmonic [Nonempty V] (hR : WR ∈ Matrix.rowStochastic ℝ V)
    (hM : WM ∈ Matrix.rowStochastic ℝ V) (hirr : ∀ i j, ∃ k : ℕ, 0 < (WM ^ k) i j) (hr : 0 < r)
    {u : Finset V → ℝ} (hempty : u ∅ = 0) (huniv : u univ = 1)
    (hu : ∀ S : Finset V, S ≠ ∅ → S ≠ univ →
      u S ≤ ∑ T, transitionMatrix WR WM r S T * u T) (S : Finset V) :
    u S ≤ fixationFrom WR WM r S := by
  have hne : (∅ : Finset V) ≠ univ := (univ_nonempty (α := V)).ne_empty.symm
  have key := Matrix.le_sum_limUnder_pow_apply_mul_of_subharmonic
    (transitionMatrix_mem_rowStochastic hR hM hr) (transitionMatrix_absorbing hR hM hr)
    (fun T hT => by
      simp only [mem_insert, mem_singleton, not_or] at hT
      obtain ⟨n, hn⟩ := Domains.Biology.Ecology.BdDbMoran.exists_pow_pos_univ
        (weight_nonneg hR hM hr) (sum_weight hR hM hr) (hstep_of_irreducible hM hirr hr) hT.1
      exact ⟨n, univ, by simp, hn⟩)
    (fun T hT => by
      simp only [mem_insert, mem_singleton, not_or] at hT
      exact hu T hT.1 hT.2) S
  rw [sum_pair hne, hempty, huniv, mul_zero, zero_add, mul_one] at key
  exact key

-- The one-step change of a function of the mutant set, as a sum over the pairs `(x, y)` with
-- `x ∈ S` and `y ∉ S`: the mutant at `x` reproduces onto `y`, or the resident at `y` onto `x`.
theorem sum_transitionMatrix_mul_sub [Nonempty V] (hR : WR ∈ Matrix.rowStochastic ℝ V)
    (hM : WM ∈ Matrix.rowStochastic ℝ V) (hr : 0 < r) (S : Finset V) (u : Finset V → ℝ) :
    ∑ T, transitionMatrix WR WM r S T * u T - u S =
      (∑ x ∈ S, ∑ y ∈ Sᶜ, (r * WM x y * (u (insert y S) - u S) +
        WR y x * (u (S.erase x) - u S))) / ∑ w, fitness r S w := by
  have hcut := Domains.Biology.Ecology.BdDbMoran.sum_mul_sub_eq_sum_cut (weight WR WM r) S u
  have h1 : ∑ x, ∑ y, weight WR WM r S x y * (u (replace S x y) - u S) =
      ∑ x, ∑ y, weight WR WM r S x y * u (replace S x y) -
        (∑ x, ∑ y, weight WR WM r S x y) * u S := by
    simp only [mul_sub, sum_sub_distrib, sum_mul]
  rw [sum_weight hR hM hr S, one_mul] at h1
  rw [transitionMatrix, Domains.Biology.Ecology.BdDbMoran.sum_replacementMatrix_mul, ← h1, hcut,
    ← compl_eq_univ_sdiff, sum_div]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_div]
  refine sum_congr rfl fun y hy => ?_
  have hy' : y ∉ S := mem_compl.mp hy
  simp only [weight, hx, hy', ↓reduceIte, fitness]
  ring

end Absorption

/-! ### An upper bound -/

section UpperBound

variable {WR WM : Matrix V V ℝ} {r : ℝ}

-- The one-step average of a function of the mutant set from a single mutant at `v`.
private theorem sum_transitionMatrix_singleton [Nonempty V] (u : Finset V → ℝ) (v : V) :
    ∑ T, transitionMatrix WR WM r {v} T * u T =
      (r * ∑ w, WM v w * u (insert w {v}) +
        ∑ x ∈ univ.erase v, ∑ w, WR x w * u (({v} : Finset V).erase w)) /
        (r + (Fintype.card V - 1)) := by
  have hF : ∑ w, fitness r {v} w = r + (Fintype.card V - 1) := by
    rw [← add_sum_erase univ _ (mem_univ v)]
    simp only [fitness, mem_singleton, ↓reduceIte]
    rw [sum_congr rfl fun x hx => ite_eq_right_iff.mpr fun h => absurd h (ne_of_mem_erase hx),
      sum_const, card_erase_of_mem
      (mem_univ v), card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos]
    simp
  rw [transitionMatrix, Domains.Biology.Ecology.BdDbMoran.sum_replacementMatrix_mul,
    ← add_sum_erase univ _ (mem_univ v)]
  simp only [weight, hF]
  simp only [fitness, mem_singleton, ↓reduceIte, replace]
  rw [add_div, mul_sum, sum_div]
  congr 1
  · exact sum_congr rfl fun w _ => by ring
  · rw [sum_div]
    refine sum_congr rfl fun x hx => ?_
    have hx' : x ≠ v := ne_of_mem_erase hx
    simp only [hx', ↓reduceIte, one_div, sum_div]
    exact sum_congr rfl fun w _ => by ring

-- The bound: `0` on `∅`, `r / (d_v + r)` on `{v}` with `d_v = ∑_i w^R_{iv}`, and `1` on the
-- sets of at least two vertices.
private noncomputable def upperFun (WR : Matrix V V ℝ) (r : ℝ) (S : Finset V) : ℝ :=
  if S = ∅ then 0 else if 2 ≤ #S then 1 else ∑ v ∈ S, r / (∑ i, WR i v + r)

private theorem upperFun_singleton (v : V) :
    upperFun WR r {v} = r / (∑ i, WR i v + r) := by
  simp [upperFun]

private theorem upperFun_of_two_le {S : Finset V} (hS : 2 ≤ #S) : upperFun WR r S = 1 := by
  have hS0 : S ≠ ∅ := by
    rintro rfl
    simp at hS
  simp [upperFun, hS0, hS]

private theorem colSum_nonneg (hR : WR ∈ Matrix.rowStochastic ℝ V) (v : V) :
    0 ≤ ∑ i, WR i v :=
  sum_nonneg fun _ _ => Matrix.nonneg_of_mem_rowStochastic hR

private theorem upperFun_nonneg (hR : WR ∈ Matrix.rowStochastic ℝ V) (hr : 0 < r)
    (S : Finset V) : 0 ≤ upperFun WR r S := by
  unfold upperFun
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact sum_nonneg fun v _ => div_nonneg hr.le (add_nonneg (colSum_nonneg hR v) hr.le)

private theorem upperFun_le_one (hR : WR ∈ Matrix.rowStochastic ℝ V) (hr : 0 < r)
    (S : Finset V) : upperFun WR r S ≤ 1 := by
  unfold upperFun
  split_ifs with h0 h2
  · exact zero_le_one
  · exact le_rfl
  · obtain ⟨v, rfl⟩ : ∃ v, S = {v} := card_eq_one.mp (by
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
      omega)
    rw [sum_singleton, div_le_one (add_pos_of_nonneg_of_pos (colSum_nonneg hR v) hr)]
    linarith [colSum_nonneg hR v]

private theorem upperFun_superharmonic [Nonempty V] (hR : WR ∈ Matrix.rowStochastic ℝ V)
    (hM : WM ∈ Matrix.rowStochastic ℝ V) (hdR : ∀ i, WR i i = 0) (hr : 0 < r) (S : Finset V)
    (hS0 : S ≠ ∅) :
    ∑ T, transitionMatrix WR WM r S T * upperFun WR r T ≤ upperFun WR r S := by
  have hP := transitionMatrix_mem_rowStochastic hR hM hr
  by_cases h2 : 2 ≤ #S
  · rw [upperFun_of_two_le h2]
    calc ∑ T, transitionMatrix WR WM r S T * upperFun WR r T
        ≤ ∑ T, transitionMatrix WR WM r S T * 1 :=
          sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (upperFun_le_one hR hr T)
            (Matrix.nonneg_of_mem_rowStochastic hP)
      _ = 1 := by
          simp only [mul_one]
          exact Matrix.sum_row_of_mem_rowStochastic hP S
  obtain ⟨v, rfl⟩ : ∃ v, S = {v} := card_eq_one.mp (by
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr hS0)
    omega)
  set a := r / (∑ i, WR i v + r) with ha
  set d := ∑ i, WR i v with hd
  have hd0 : 0 ≤ d := colSum_nonneg hR v
  have hdpos : 0 < d + r := by linarith
  rw [sum_transitionMatrix_singleton, upperFun_singleton]
  -- the mutant at `v` reproduces
  have hmut : ∑ w, WM v w * upperFun WR r (insert w {v}) = WM v v * a + (1 - WM v v) := by
    rw [← add_sum_erase univ _ (mem_univ v), insert_eq_of_mem (mem_singleton_self v),
      upperFun_singleton, ← ha]
    have : ∑ w ∈ univ.erase v, WM v w * upperFun WR r (insert w {v}) =
        ∑ w ∈ univ.erase v, WM v w := sum_congr rfl fun w hw => by
      have hw' : w ∉ ({v} : Finset V) := by simpa using ne_of_mem_erase hw
      rw [upperFun_of_two_le (by rw [card_insert_of_notMem hw', card_singleton]), mul_one]
    rw [this, sum_erase_eq_sub (mem_univ v), Matrix.sum_row_of_mem_rowStochastic hM v]
  -- a resident at `x ≠ v` reproduces
  have hres : ∑ x ∈ univ.erase v, ∑ w, WR x w * upperFun WR r (({v} : Finset V).erase w) =
      a * ((Fintype.card V - 1) - d) := by
    have hx : ∀ x ∈ univ.erase v, ∑ w, WR x w * upperFun WR r (({v} : Finset V).erase w) =
        a * (1 - WR x v) := by
      intro x _
      rw [← add_sum_erase univ _ (mem_univ v), erase_singleton]
      have h0 : upperFun WR r ∅ = 0 := by simp [upperFun]
      rw [h0, mul_zero, zero_add]
      have : ∑ w ∈ univ.erase v, WR x w * upperFun WR r (({v} : Finset V).erase w) =
          ∑ w ∈ univ.erase v, WR x w * a := sum_congr rfl fun w hw => by
        rw [erase_eq_of_notMem (by simpa using ne_of_mem_erase hw), upperFun_singleton]
      rw [this, ← sum_mul, sum_erase_eq_sub (mem_univ v), Matrix.sum_row_of_mem_rowStochastic hR x]
      ring
    rw [sum_congr rfl hx, ← mul_sum, sum_sub_distrib, sum_const, card_erase_of_mem (mem_univ v),
      card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    congr 2
    rw [hd, ← add_sum_erase univ _ (mem_univ v), hdR v, zero_add]
  rw [hmut, hres]
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hF : 0 < r + (Fintype.card V - 1) := by linarith
  rw [div_le_iff₀ hF]
  have hm0 : 0 ≤ WM v v := Matrix.nonneg_of_mem_rowStochastic hM
  have hm1 : WM v v ≤ 1 := by
    have := Matrix.sum_row_of_mem_rowStochastic hM v
    rw [← add_sum_erase univ _ (mem_univ v)] at this
    have : 0 ≤ ∑ w ∈ univ.erase v, WM v w :=
      sum_nonneg fun w _ => Matrix.nonneg_of_mem_rowStochastic hM
    linarith
  have hkey : r * (1 - WM v v) ≤ a * (r * (1 - WM v v) + d) := by
    rw [ha, div_mul_eq_mul_div, le_div_iff₀ hdpos]
    nlinarith [mul_nonneg hm0 hd0, mul_nonneg hr.le (mul_nonneg hm0 hd0)]
  nlinarith

/-- **An upper bound on the fixation probability.** Let $W_R$ and $W_M$ be row-stochastic weight
matrices on a finite nonempty vertex set $V$ of size $n$, with $w^R_{ii} = 0$ for every $i$, and
let $r > 0$. Then the fixation probability from a single mutant at $v$ is at most
$r / (d_v + r)$, where $d_v = \sum_i w^R_{iv}$, and the fixation probability of a single mutant
(`fixationProb`) is at most $1 - 1/(r + n)$.

Source's version: Melissourgos, Nikoletseas, Raptopoulos and Spirakis state the bound
$1 - 1/(r + n)$ for any pair of directed graphs (Theorem 8). The bound $r / (d_v + r)$ from a
single vertex is derived here.

Source: T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension
of the Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022)
77–96, numbering of arXiv:1710.07365v3 (the version read), Section 5, Theorem 8. -/
theorem fixationProb_le [Nonempty V] (hR : WR ∈ Matrix.rowStochastic ℝ V)
    (hM : WM ∈ Matrix.rowStochastic ℝ V) (hdR : ∀ i, WR i i = 0) (hr : 0 < r) :
    (∀ v, fixationFrom WR WM r {v} ≤ r / (∑ i, WR i v + r)) ∧
      fixationProb WR WM r ≤ 1 - 1 / (r + Fintype.card V) := by
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have huniv : upperFun WR r univ = 1 := by
    by_cases h2 : 2 ≤ #(univ : Finset V)
    · exact upperFun_of_two_le h2
    · obtain ⟨v, hv⟩ : ∃ v, (univ : Finset V) = {v} := card_eq_one.mp (by
        have := card_pos.mpr (univ_nonempty (α := V))
        omega)
      rw [hv, upperFun_singleton]
      have : ∑ i, WR i v = 0 := by
        rw [← add_sum_erase univ _ (mem_univ v), hdR v, zero_add]
        refine sum_eq_zero fun i hi => ?_
        have : i ∈ ({v} : Finset V) := hv ▸ mem_univ i
        exact absurd (mem_singleton.mp this) (ne_of_mem_erase hi)
      rw [this, zero_add, div_self hr.ne']
  have hv : ∀ v, fixationFrom WR WM r {v} ≤ r / (∑ i, WR i v + r) := by
    intro v
    have := fixationFrom_le_of_superharmonic hR hM hr (upperFun_nonneg hR hr)
      (by simp [upperFun]) huniv
      (fun S hS0 _ => upperFun_superharmonic hR hM hdR hr S hS0) {v}
    rwa [upperFun_singleton] at this
  refine ⟨hv, ?_⟩
  -- the column sums add up to `n`
  have hD : ∑ v, ∑ i, WR i v = Fintype.card V := by
    rw [sum_comm]
    simp [Matrix.sum_row_of_mem_rowStochastic hR]
  have hbound : ∀ v, r / (∑ i, WR i v + r) ≤ 1 - (∑ i, WR i v) / (Fintype.card V + r) := by
    intro v
    have hd0 := colSum_nonneg hR v
    have hdn : ∑ i, WR i v ≤ Fintype.card V := by
      rw [← hD]
      exact single_le_sum (fun v _ => colSum_nonneg hR v) (mem_univ v)
    rw [div_le_iff₀ (by linarith), sub_mul, one_mul]
    have : (∑ i, WR i v) / (Fintype.card V + r) * (∑ i, WR i v + r) ≤ ∑ i, WR i v := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hsum : ∑ v, fixationFrom WR WM r {v} ≤
      Fintype.card V - Fintype.card V / (Fintype.card V + r) := by
    calc ∑ v, fixationFrom WR WM r {v}
        ≤ ∑ v, (1 - (∑ i, WR i v) / (Fintype.card V + r)) :=
          sum_le_sum fun v _ => (hv v).trans (hbound v)
      _ = Fintype.card V - Fintype.card V / (Fintype.card V + r) := by
          rw [sum_sub_distrib, ← sum_div, hD]
          simp
  unfold fixationProb
  rw [div_le_iff₀ (by linarith)]
  have : (1 - 1 / (r + Fintype.card V)) * Fintype.card V =
      Fintype.card V - Fintype.card V / (Fintype.card V + r) := by
    field_simp
    ring
  linarith

end UpperBound

/-! ### Monotonicity -/

section Monotone

variable {WR WM : Matrix V V ℝ}

omit [Fintype V] in
private theorem replace_self (S : Finset V) (u : V) : replace S u u = S := by
  unfold replace
  split_ifs with h
  · exact insert_eq_of_mem h
  · exact erase_eq_of_notMem h

-- The lazy process: a uniformly random vertex `u` is chosen, and with probability `f_S(u) / K` it
-- reproduces as in the process; otherwise nothing happens.
private noncomputable def lazyWeight (WR WM : Matrix V V ℝ) (K ρ : ℝ) (S : Finset V)
    (u v : V) : ℝ :=
  (fitness ρ S u / K * (if u ∈ S then WM u v else WR u v) +
    (if u = v then 1 - fitness ρ S u / K else 0)) / Fintype.card V

omit [Fintype V] in
private theorem fitness_div_le_one {K ρ : ℝ} (hK1 : 1 ≤ K) (hρK : ρ ≤ K)
    (S : Finset V) (u : V) : fitness ρ S u / K ≤ 1 := by
  have hK : 0 < K := by linarith
  rw [div_le_one hK]
  unfold fitness
  split_ifs <;> linarith

private theorem lazyWeight_nonneg (hR : WR ∈ Matrix.rowStochastic ℝ V)
    (hM : WM ∈ Matrix.rowStochastic ℝ V) {K ρ : ℝ} (hρ : 0 < ρ) (hK1 : 1 ≤ K) (hρK : ρ ≤ K)
    (S : Finset V) (u v : V) : 0 ≤ lazyWeight WR WM K ρ S u v := by
  have hK : 0 < K := by linarith
  unfold lazyWeight
  refine div_nonneg (add_nonneg (mul_nonneg (div_nonneg (fitness_pos hρ S u).le hK.le) ?_) ?_)
    (Nat.cast_nonneg _)
  · split_ifs
    · exact Matrix.nonneg_of_mem_rowStochastic hM
    · exact Matrix.nonneg_of_mem_rowStochastic hR
  · split_ifs
    · linarith [fitness_div_le_one hK1 hρK S u]
    · exact le_rfl

-- The one-step average from `u` in the lazy process.
private theorem sum_lazyWeight_mul (K ρ : ℝ) (S : Finset V) (u : V) (g : Finset V → ℝ) :
    ∑ v, lazyWeight WR WM K ρ S u v * g (replace S u v) =
      (fitness ρ S u / K * ∑ v, (if u ∈ S then WM u v else WR u v) * g (replace S u v) +
        (1 - fitness ρ S u / K) * g S) / Fintype.card V := by
  unfold lazyWeight
  simp only [div_mul_eq_mul_div, ← sum_div, add_mul, sum_add_distrib, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ↓reduceIte, replace_self, mul_sum, mul_assoc]

private theorem sum_lazyWeight [Nonempty V] (hR : WR ∈ Matrix.rowStochastic ℝ V)
    (hM : WM ∈ Matrix.rowStochastic ℝ V) (K ρ : ℝ) (S : Finset V) :
    ∑ u, ∑ v, lazyWeight WR WM K ρ S u v = 1 := by
  have h := fun u => sum_lazyWeight_mul (WR := WR) (WM := WM) K ρ S u (fun _ => 1)
  simp only [mul_one] at h
  have hrow : ∀ u, ∑ v, (if u ∈ S then WM u v else WR u v) = 1 := by
    intro u
    split_ifs
    · exact Matrix.sum_row_of_mem_rowStochastic hM u
    · exact Matrix.sum_row_of_mem_rowStochastic hR u
  simp only [h, hrow, mul_one, add_sub_cancel, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

-- The fixation probability of the process is the fixation probability of the lazy process.
private theorem fixationFrom_eq_lazy [Nonempty V] (hR : WR ∈ Matrix.rowStochastic ℝ V)
    (hM : WM ∈ Matrix.rowStochastic ℝ V) (hirr : ∀ i j, ∃ k : ℕ, 0 < (WM ^ k) i j) {K ρ : ℝ}
    (hρ : 0 < ρ) (hK1 : 1 ≤ K) (hρK : ρ ≤ K) (S : Finset V) :
    fixationProbFrom (replacementMatrix (lazyWeight WR WM K ρ)) S = fixationFrom WR WM ρ S := by
  have hK : 0 < K := by linarith
  have hN : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hP := transitionMatrix_mem_rowStochastic hR hM hρ
  have habs := transitionMatrix_absorbing hR hM hρ
  have hne : (∅ : Finset V) ≠ univ := (univ_nonempty (α := V)).ne_empty.symm
  refine Domains.Biology.Ecology.BdDbMoran.fixationProbFrom_replacementMatrix_eq
    (lazyWeight_nonneg hR hM hρ hK1 hρK) (sum_lazyWeight hR hM K ρ) ?_ ?_ ?_ ?_ S
  · intro T hT0 hTU
    obtain ⟨u, hu, v, hv, huv⟩ :=
      exists_pos_of_irreducible (fun _ _ => Matrix.nonneg_of_mem_rowStochastic hM) hirr hT0 hTU
    refine ⟨u, hu, v, hv, ?_⟩
    have huv' : u ≠ v := fun h => hv (h ▸ hu)
    unfold lazyWeight
    simp only [hu, huv', ↓reduceIte, add_zero]
    exact div_pos (mul_pos (div_pos (fitness_pos hρ T u) hK) huv) hN
  · exact Matrix.limUnder_pow_apply_eq_zero_of_absorbing hP (habs ∅ (by simp)) hne
  · exact Matrix.limUnder_pow_apply_self_of_absorbing hP (habs univ (by simp))
  · intro T _ _
    -- the fixation probability solves the first-step equations of the process
    have hharm := Matrix.limUnder_pow_apply_eq_sum_of_absorbing hP (habs univ (by simp)) T
    change fixationFrom WR WM ρ T = ∑ T', transitionMatrix WR WM ρ T T' *
      fixationFrom WR WM ρ T' at hharm
    rw [transitionMatrix, Domains.Biology.Ecology.BdDbMoran.sum_replacementMatrix_mul] at hharm
    rw [Domains.Biology.Ecology.BdDbMoran.sum_replacementMatrix_mul]
    simp only [sum_lazyWeight_mul, ← sum_div]
    have hF := sum_fitness_pos (V := V) hρ T
    have hsplit : ∑ u, ∑ v, weight WR WM ρ T u v * fixationFrom WR WM ρ (replace T u v) =
        (∑ u, fitness ρ T u * ∑ v, (if u ∈ T then WM u v else WR u v) *
          fixationFrom WR WM ρ (replace T u v)) / ∑ w, fitness ρ T w := by
      rw [sum_div]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum, sum_div]
      refine sum_congr rfl fun v _ => ?_
      unfold weight
      ring
    rw [hsplit, eq_div_iff hF.ne'] at hharm
    have h2 : ∑ u, (fitness ρ T u / K * ∑ v, (if u ∈ T then WM u v else WR u v) *
        fixationFrom WR WM ρ (replace T u v) + (1 - fitness ρ T u / K) *
          fixationFrom WR WM ρ T) =
        (∑ u, fitness ρ T u * ∑ v, (if u ∈ T then WM u v else WR u v) *
          fixationFrom WR WM ρ (replace T u v)) / K +
        (Fintype.card V - (∑ u, fitness ρ T u) / K) * fixationFrom WR WM ρ T := by
      rw [sum_add_distrib, sum_div]
      congr 1
      · exact sum_congr rfl fun u _ => by ring
      · rw [← sum_mul, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sum_div]
    rw [h2, ← hharm]
    field_simp
    ring

-- One step of the monotone coupling of two lazy processes.
private theorem lazy_step_le (hR : WR ∈ Matrix.rowStochastic ℝ V)
    (hM : WM ∈ Matrix.rowStochastic ℝ V) {K ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ : ρ ≤ ρ') (hK1 : 1 ≤ K)
    (hρK : ρ' ≤ K) {g g' : Finset V → ℝ} (hgg : ∀ S S', S ⊆ S' → g S ≤ g' S')
    (hg' : ∀ S S', S ⊆ S' → g' S ≤ g' S') {S S' : Finset V} (hSS : S ⊆ S') :
    ∑ T, replacementMatrix (lazyWeight WR WM K ρ) S T * g T ≤
      ∑ T, replacementMatrix (lazyWeight WR WM K ρ') S' T * g' T := by
  have hK : 0 < K := by linarith
  have hρ' : 0 < ρ' := lt_of_lt_of_le hρ hρρ
  simp only [Domains.Biology.Ecology.BdDbMoran.sum_replacementMatrix_mul, sum_lazyWeight_mul]
  refine sum_le_sum fun u _ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hrowM := Matrix.sum_row_of_mem_rowStochastic hM u
  have hrowR := Matrix.sum_row_of_mem_rowStochastic hR u
  have hM0 : ∀ v, 0 ≤ WM u v := fun v => Matrix.nonneg_of_mem_rowStochastic hM
  have hR0 : ∀ v, 0 ≤ WR u v := fun v => Matrix.nonneg_of_mem_rowStochastic hR
  -- the mutant reproduction average of `g'` from `S'` is at least `g' S'`
  have hX : g' S' ≤ ∑ v, WM u v * g' (insert v S') := by
    calc g' S' = ∑ v, WM u v * g' S' := by rw [← sum_mul, hrowM, one_mul]
      _ ≤ ∑ v, WM u v * g' (insert v S') :=
          sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hg' _ _ (subset_insert v S')) (hM0 v)
  by_cases hu : u ∈ S
  · have hu' : u ∈ S' := hSS hu
    simp only [fitness, hu, hu', ↓reduceIte, replace]
    have h1 : ∑ v, WM u v * g (insert v S) ≤ ∑ v, WM u v * g' (insert v S') :=
      sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hgg _ _ (insert_subset_insert v hSS))
        (hM0 v)
    have h2 := hgg S S' hSS
    have hc1 : 0 ≤ ρ / K := div_nonneg hρ.le hK.le
    have hc2 : 0 ≤ 1 - ρ / K := by rw [sub_nonneg, div_le_one hK]; linarith
    have hc3 : ρ / K ≤ ρ' / K := div_le_div_of_nonneg_right hρρ hK.le
    nlinarith [mul_le_mul_of_nonneg_left h1 hc1, mul_le_mul_of_nonneg_left h2 hc2]
  by_cases hu' : u ∈ S'
  · simp only [fitness, hu, hu', ↓reduceIte, replace]
    have h1 : ∑ v, WR u v * g (S.erase v) ≤ g' S' := by
      calc ∑ v, WR u v * g (S.erase v) ≤ ∑ v, WR u v * g' S' :=
            sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
              (hgg _ _ ((erase_subset v S).trans hSS)) (hR0 v)
        _ = g' S' := by rw [← sum_mul, hrowR, one_mul]
    have h2 := hgg S S' hSS
    have hc1 : 0 ≤ 1 / K := div_nonneg zero_le_one hK.le
    have hc2 : 0 ≤ 1 - 1 / K := by rw [sub_nonneg, div_le_one hK]; exact hK1
    have hc3 : 0 ≤ ρ' / K := div_nonneg hρ'.le hK.le
    have hc4 : 0 ≤ 1 - ρ' / K := by rw [sub_nonneg, div_le_one hK]; exact hρK
    nlinarith [mul_le_mul_of_nonneg_left h1 hc1, mul_le_mul_of_nonneg_left h2 hc2,
      mul_le_mul_of_nonneg_left hX hc3]
  · simp only [fitness, hu, hu', ↓reduceIte, replace]
    have h1 : ∑ v, WR u v * g (S.erase v) ≤ ∑ v, WR u v * g' (S'.erase v) :=
      sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hgg _ _ (erase_subset_erase v hSS))
        (hR0 v)
    have h2 := hgg S S' hSS
    have hc1 : 0 ≤ 1 / K := div_nonneg zero_le_one hK.le
    have hc2 : 0 ≤ 1 - 1 / K := by rw [sub_nonneg, div_le_one hK]; exact hK1
    nlinarith [mul_le_mul_of_nonneg_left h1 hc1, mul_le_mul_of_nonneg_left h2 hc2]

/-- **Monotonicity of the fixation probability.** Let $W_R$ and $W_M$ be row-stochastic weight
matrices on a finite nonempty vertex set $V$, with $W_M$ irreducible (for all $i, j$ some power has
$(W_M^k)_{ij} > 0$). If $0 < r \le r'$ and $S \subseteq S'$, then the fixation probability from $S$
with mutant fitness $r$ is at most the fixation probability from $S'$ with mutant fitness $r'$. In
particular the fixation probability of a single mutant (`fixationProb`) is monotone in $r$, and
the fixation probability from a set is monotone in the set.

Source's version: Melissourgos, Nikoletseas, Raptopoulos and Spirakis state this for any pair of
digraphs (Theorem 5 and Corollaries 6 and 7), crediting Theorem 6 and Corollaries 7 and 8 of Díaz,
Goldberg, Richerby and Serna, which state it for one graph.

Source: T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension
of the Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022)
77–96, numbering of arXiv:1710.07365v3 (the version read), Section 5, Theorem 5 and Corollaries 6
and 7; J. Díaz, L. A. Goldberg, D. Richerby and M. Serna, "Absorption time of the Moran process",
Random Structures Algorithms 49 (2016) 137–159, Theorem 6. -/
theorem fixationFrom_mono [Nonempty V] (hR : WR ∈ Matrix.rowStochastic ℝ V)
    (hM : WM ∈ Matrix.rowStochastic ℝ V) (hirr : ∀ i j, ∃ k : ℕ, 0 < (WM ^ k) i j) {r r' : ℝ}
    (hr : 0 < r) (hrr : r ≤ r') :
    (∀ S S' : Finset V, S ⊆ S' → fixationFrom WR WM r S ≤ fixationFrom WR WM r' S') ∧
      fixationProb WR WM r ≤ fixationProb WR WM r' := by
  have hr' : 0 < r' := lt_of_lt_of_le hr hrr
  set K := r' + 1
  have hK1 : 1 ≤ K := by linarith
  have hrK : r ≤ K := by linarith
  have hr'K : r' ≤ K := by linarith
  set Q := replacementMatrix (lazyWeight WR WM K r)
  set Q' := replacementMatrix (lazyWeight WR WM K r')
  -- the coupling, step by step
  have hstep : ∀ k : ℕ, (∀ S S' : Finset V, S ⊆ S' → (Q ^ k) S univ ≤ (Q' ^ k) S' univ) ∧
      ∀ S S' : Finset V, S ⊆ S' → (Q' ^ k) S univ ≤ (Q' ^ k) S' univ := by
    intro k
    induction k with
    | zero =>
      have h0 : ∀ (A : Matrix (Finset V) (Finset V) ℝ) (S S' : Finset V), S ⊆ S' →
          (A ^ 0) S univ ≤ (A ^ 0) S' univ := by
        intro A S S' hSS
        simp only [pow_zero, Matrix.one_apply]
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd (eq_univ_of_forall fun x => hSS (h1 ▸ mem_univ x)) h2
        · exact zero_le_one
        · exact le_rfl
      refine ⟨fun S S' hSS => ?_, h0 Q'⟩
      simp only [pow_zero, Matrix.one_apply]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (eq_univ_of_forall fun x => hSS (h1 ▸ mem_univ x)) h2
      · exact zero_le_one
      · exact le_rfl
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨fun S S' hSS => ?_, fun S S' hSS => ?_⟩
      · rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
        exact lazy_step_le hR hM hr hrr hK1 hr'K ih1 ih2 hSS
      · rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply]
        exact lazy_step_le hR hM hr' le_rfl hK1 hr'K ih2 ih2 hSS
  -- passing to the limit
  have hQ := Domains.Biology.Ecology.BdDbMoran.replacementMatrix_mem_rowStochastic
    (lazyWeight_nonneg hR hM hr hK1 hrK) (sum_lazyWeight hR hM K r)
  have hQ' := Domains.Biology.Ecology.BdDbMoran.replacementMatrix_mem_rowStochastic
    (lazyWeight_nonneg hR hM hr' hK1 hr'K) (sum_lazyWeight hR hM K r')
  have hQu := Domains.Biology.Ecology.BdDbMoran.replacementMatrix_univ_univ
    (sum_lazyWeight (WR := WR) (WM := WM) hR hM K r)
  have hQu' := Domains.Biology.Ecology.BdDbMoran.replacementMatrix_univ_univ
    (sum_lazyWeight (WR := WR) (WM := WM) hR hM K r')
  have hmono : ∀ S S' : Finset V, S ⊆ S' → fixationFrom WR WM r S ≤ fixationFrom WR WM r' S' := by
    intro S S' hSS
    rw [← fixationFrom_eq_lazy hR hM hirr hr hK1 hrK, ← fixationFrom_eq_lazy hR hM hirr hr' hK1
      hr'K]
    exact le_of_tendsto_of_tendsto' (Matrix.tendsto_pow_apply_of_absorbing hQ hQu S)
      (Matrix.tendsto_pow_apply_of_absorbing hQ' hQu' S') fun k => (hstep k).1 S S' hSS
  refine ⟨hmono, ?_⟩
  unfold fixationProb
  exact div_le_div_of_nonneg_right (sum_le_sum fun u _ => hmono _ _ subset_rfl)
    (Nat.cast_nonneg _)

end Monotone

/-! ### Exchanging residents and mutants -/

section Mirror

variable {WR WM : Matrix V V ℝ} {r : ℝ}

private theorem weight_compl (hr : 0 < r) (S : Finset V) (u v : V) :
    weight WM WR r⁻¹ Sᶜ u v = weight WR WM r S u v := by
  have hfit : ∀ w, fitness r⁻¹ Sᶜ w = r⁻¹ * fitness r S w := by
    intro w
    by_cases hw : w ∈ S
    · simp [fitness, hw, inv_mul_cancel₀ hr.ne']
    · simp [fitness, hw]
  have hsum : ∑ w, fitness r⁻¹ Sᶜ w = r⁻¹ * ∑ w, fitness r S w := by
    rw [mul_sum]
    exact sum_congr rfl fun w _ => hfit w
  unfold weight
  rw [hfit u, hsum, mul_div_mul_left _ _ (inv_ne_zero hr.ne')]
  by_cases hu : u ∈ S <;> simp [hu]

omit [Fintype V] in
private theorem replace_compl [Fintype V] (S : Finset V) (u v : V) :
    replace Sᶜ u v = (replace S u v)ᶜ := by
  unfold replace
  by_cases hu : u ∈ S
  · simp only [mem_compl, hu, not_true_eq_false, ↓reduceIte]
    ext x
    simp [mem_erase]
  · simp only [mem_compl, hu, not_false_eq_true, ↓reduceIte]
    ext x
    simp only [mem_insert, mem_compl, mem_erase]
    tauto

private theorem transitionMatrix_compl (hr : 0 < r) (S T : Finset V) :
    transitionMatrix WM WR r⁻¹ Sᶜ Tᶜ = transitionMatrix WR WM r S T := by
  simp only [transitionMatrix, replacementMatrix, Matrix.of_apply, weight_compl hr,
    replace_compl, compl_inj_iff]

private theorem pow_transitionMatrix_compl (hr : 0 < r) (k : ℕ) (S T : Finset V) :
    (transitionMatrix WM WR r⁻¹ ^ k) Sᶜ Tᶜ = (transitionMatrix WR WM r ^ k) S T := by
  induction k generalizing S with
  | zero => simp only [pow_zero, Matrix.one_apply, compl_inj_iff]
  | succ k ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    rw [← Equiv.sum_comp (Function.Involutive.toPerm (compl : Finset V → Finset V) compl_compl)]
    refine sum_congr rfl fun U _ => ?_
    change transitionMatrix WM WR r⁻¹ Sᶜ Uᶜ * (transitionMatrix WM WR r⁻¹ ^ k) Uᶜ Tᶜ = _
    rw [transitionMatrix_compl hr, ih]

/-- **Exchanging residents and mutants.** Let $W_R$ and $W_M$ be row-stochastic weight matrices on
a finite nonempty vertex set $V$, with $W_M$ irreducible (for all $i, j$ some power has
$(W_M^k)_{ij} > 0$), and let $r > 0$. Then:
1. for every set $S$, the fixation probability from $S$ with resident graph $W_R$, mutant graph
   $W_M$ and mutant fitness $r$ is $1 - f$, where $f$ is the fixation probability from the
   complement $V \setminus S$ with resident graph $W_M$, mutant graph $W_R$ and mutant fitness
   $1/r$;
2. if $W_R$ is irreducible too and $V$ has at least two vertices, the fixation probabilities of
   a single mutant satisfy $f(W_R, W_M; r) \le 1 - f(W_M, W_R; 1/r)$.

Source's version: Melissourgos, Nikoletseas, Raptopoulos and Spirakis state both for strongly
connected directed graphs (Claim 13 and Lemma 12).

Source: T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension
of the Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022)
77–96, numbering of arXiv:1710.07365v3 (the version read), Section 6, Lemma 12 and Claim 13. -/
theorem fixationFrom_mirror [Nonempty V] (hR : WR ∈ Matrix.rowStochastic ℝ V)
    (hM : WM ∈ Matrix.rowStochastic ℝ V) (hirrM : ∀ i j, ∃ k : ℕ, 0 < (WM ^ k) i j)
    (hr : 0 < r) :
    (∀ S : Finset V, fixationFrom WR WM r S = 1 - fixationFrom WM WR r⁻¹ Sᶜ) ∧
      ((∀ i j, ∃ k : ℕ, 0 < (WR ^ k) i j) → 2 ≤ Fintype.card V →
        fixationProb WR WM r ≤ 1 - fixationProb WM WR r⁻¹) := by
  have hP := transitionMatrix_mem_rowStochastic hR hM hr
  have habs := transitionMatrix_absorbing hR hM hr
  have hne : (∅ : Finset V) ≠ univ := (univ_nonempty (α := V)).ne_empty.symm
  have hclaim : ∀ S : Finset V, fixationFrom WR WM r S = 1 - fixationFrom WM WR r⁻¹ Sᶜ := by
    intro S
    have hsum := Matrix.sum_limUnder_pow_apply_eq_one hP habs (fun T hT => by
      simp only [mem_insert, mem_singleton, not_or] at hT
      obtain ⟨n, hn⟩ := Domains.Biology.Ecology.BdDbMoran.exists_pow_pos_univ
        (weight_nonneg hR hM hr) (sum_weight hR hM hr) (hstep_of_irreducible hM hirrM hr) hT.1
      exact ⟨n, univ, by simp, hn⟩) S
    rw [sum_pair hne] at hsum
    have hcomp : fixationFrom WM WR r⁻¹ Sᶜ =
        limUnder atTop fun n => (transitionMatrix WR WM r ^ n) S ∅ := by
      unfold fixationFrom fixationProbFrom
      congr 1
      funext n
      rw [← compl_empty, pow_transitionMatrix_compl hr]
    rw [hcomp]
    unfold fixationFrom fixationProbFrom
    linarith
  refine ⟨hclaim, fun hirrR hn => ?_⟩
  have hn' : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hrinv : 0 < r⁻¹ := inv_pos.mpr hr
  set g : V → ℝ := fun v => fixationFrom WM WR r⁻¹ {v}
  -- the complement of a vertex dominates every other single vertex
  have hdom : ∀ u, ∀ v ∈ univ.erase u, g v ≤ fixationFrom WM WR r⁻¹ ({u} : Finset V)ᶜ := by
    intro u v hv
    refine (fixationFrom_mono hM hR hirrR hrinv le_rfl).1 _ _ ?_
    intro x hx
    rw [mem_singleton.mp hx, mem_compl, mem_singleton]
    exact ne_of_mem_erase hv
  have havg : ∀ u, (∑ v ∈ univ.erase u, g v) / (Fintype.card V - 1) ≤
      fixationFrom WM WR r⁻¹ ({u} : Finset V)ᶜ := by
    intro u
    rw [div_le_iff₀ (by linarith)]
    calc ∑ v ∈ univ.erase u, g v ≤ ∑ v ∈ univ.erase u, fixationFrom WM WR r⁻¹ ({u} : Finset V)ᶜ :=
          sum_le_sum (hdom u)
      _ = fixationFrom WM WR r⁻¹ ({u} : Finset V)ᶜ * (Fintype.card V - 1) := by
          rw [sum_const, card_erase_of_mem (mem_univ u), card_univ, nsmul_eq_mul,
            Nat.cast_sub (by omega), Nat.cast_one, mul_comm]
  unfold fixationProb
  simp only [hclaim]
  have hdouble : ∑ u, ∑ v ∈ univ.erase u, g v = (Fintype.card V - 1) * ∑ v, g v := by
    simp only [sum_erase_eq_sub (mem_univ _), sum_sub_distrib, sum_const, card_univ,
      nsmul_eq_mul]
    ring
  have hN : (0 : ℝ) < Fintype.card V := by linarith
  have key : ∑ u, (1 - fixationFrom WM WR r⁻¹ ({u} : Finset V)ᶜ) ≤
      Fintype.card V - ∑ v, g v := by
    calc ∑ u, (1 - fixationFrom WM WR r⁻¹ ({u} : Finset V)ᶜ)
        ≤ ∑ u, (1 - (∑ v ∈ univ.erase u, g v) / (Fintype.card V - 1)) :=
          sum_le_sum fun u _ => by linarith [havg u]
      _ = Fintype.card V - ∑ v, g v := by
          rw [sum_sub_distrib, ← sum_div, hdouble]
          simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
          rw [mul_div_cancel_left₀ _ (by linarith)]
  rw [div_le_iff₀ hN, sub_mul, one_mul, div_mul_cancel₀ _ hN.ne']
  exact key

end Mirror

end Domains.Biology.Ecology.TwoGraphMoran
