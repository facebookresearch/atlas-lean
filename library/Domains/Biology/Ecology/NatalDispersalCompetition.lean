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
public import Domains.Biology.Ecology.NatalDispersal

/-!
# Two competing natal dispersal strategies

Cantrell, Cosner, Lou and Schreiber let two species compete on finitely many patches `ι`. The
species are ecologically identical: in patch `i` both have the per-capita offspring rate
`f_i`, the settlement survival `s_i` and the mortality `m_i`, evaluated at the total density
`u_i + v_i` of the patch. They differ only in how their offspring disperse, with the dispersal
matrices `d` and `D` (`d_ij` is the fraction of the offspring of patch `j` that settles in
patch `i`):

  `du_i/dt = s_i(u_i + v_i) ∑_j d_ij f_j(u_j + v_j) u_j - m_i(u_i + v_i) u_i`,
  `dv_i/dt = s_i(u_i + v_i) ∑_j D_ij f_j(u_j + v_j) v_j - m_i(u_i + v_i) v_i`.

The right-hand side is `competitionField d D s f m (u, v)`. A dispersal matrix `d` is ideal free
with respect to the vector `u*` of carrying capacities when every patch receives as many offspring
as it produces, `∑_j d_ij f_j(u_j*) u_j* = f_i(u_i*) u_i*`, and a square matrix is
line-sum-symmetric when each row sum equals the corresponding column sum.

## Main definitions

* `competitionField d D s f m w`: the right-hand side of the competition model at the state
  `w = (u, v)`.
* `IsIdealFreeDispersal d f u`: `∑_j d_ij f_j(u_j) u_j = f_i(u_i) u_i` for every patch `i`.
* `IsLineSumSymmetric A`: every row sum of `A` equals the corresponding column sum.
* `IsDispersalMatrix d`: the source's assumption (A1) in continuous time, that `d` is column
  stochastic and irreducible.
* `DemographicAssumptions s f m`: the source's assumptions (A2)–(A4) for population densities,
  in continuous time.

## Implementation notes

* The definitions concern the source's continuous-time model of population densities, whose
  patch state space is `[0, ∞)`. The functions are defined on all of `ℝ`; the assumptions
  constrain them on `[0, ∞)`. The source also treats a discrete-time model, for which it asks
  more in (A1) and (A3), and occupancy frequencies, with patch state space `[0, 1]`; those
  versions of the assumptions are not encoded here.
* Mathlib's `Matrix.colStochastic` contains the nonnegativity of the entries, and
  `Matrix.IsIrreducible` asks for a directed path of positive length between every ordered pair
  of indices in the graph of the positive entries. For nonnegative matrices with at least two
  rows, this is the source's condition that no permutation makes the matrix block upper
  triangular. A `1 × 1` matrix is irreducible in Mathlib's sense only when its entry is positive,
  as it is for the column-stochastic matrices of (A1).

## References

* [R. S. Cantrell, C. Cosner, Y. Lou and S. J. Schreiber, *Evolution of natal dispersal in
  spatially heterogenous environments* (Section 2: the model (2.1) and the assumptions
  (A1)–(A4); Section 3: the competition models (3.7) and (3.10), equation (3.8), Definition 3.1
  and the line-sum-symmetric matrices before Theorem 2)][cantrell2016evolution]
-/

@[expose] public section

namespace Domains.Biology.Ecology.NatalDispersal

open Filter Topology

variable {ι : Type*} [Fintype ι]

/-- **Natal dispersal: two competing dispersal strategies.** For a finite set of patches `ι`,
real matrices `d D : Matrix ι ι ℝ`, real functions `s f m : ι → ℝ → ℝ` and a state
`w = (u, v)` with `u v : ι → ℝ`, `competitionField d D s f m w` is the pair of vectors whose
entries in patch `i` are

$$
s_i(u_i + v_i) \sum_j d_{ij} f_j(u_j + v_j) u_j - m_i(u_i + v_i) u_i
\quad\text{and}\quad
s_i(u_i + v_i) \sum_j D_{ij} f_j(u_j + v_j) v_j - m_i(u_i + v_i) v_i .
$$

It is the right-hand side of the model in which two ecologically identical species with
densities `u` and `v` differ only in their dispersal matrices `d` and `D`.

Source: [R. S. Cantrell, C. Cosner, Y. Lou and S. J. Schreiber, *Evolution of natal dispersal in
spatially heterogenous environments* (Section 3, the right-hand side of equation (3.7), the model
of the densities of two competing species, with nonnegative column-stochastic dispersal
matrices)][cantrell2016evolution]. -/
def competitionField (d D : Matrix ι ι ℝ) (s f m : ι → ℝ → ℝ) (w : (ι → ℝ) × (ι → ℝ)) :
    (ι → ℝ) × (ι → ℝ) :=
  (fun i => s i (w.1 i + w.2 i) * ∑ j, d i j * f j (w.1 j + w.2 j) * w.1 j -
      m i (w.1 i + w.2 i) * w.1 i,
    fun i => s i (w.1 i + w.2 i) * ∑ j, D i j * f j (w.1 j + w.2 j) * w.2 j -
      m i (w.1 i + w.2 i) * w.2 i)

/-- **Ideal free dispersal strategy.** For a finite set of patches `ι`, a real matrix
`d : Matrix ι ι ℝ`, real functions `f : ι → ℝ → ℝ` and a real vector `u : ι → ℝ`, the dispersal
matrix `d` is ideal free with respect to `u` when every patch receives as many offspring as it
produces:

$$
\sum_j d_{ij} f_j(u_j) u_j = f_i(u_i) u_i \quad \text{for every patch } i .
$$

The source's version: Cantrell, Cosner, Lou and Schreiber define it with respect to the vector
`u*` of carrying capacities, `g_i(u_i*) = 1`, in landscapes where every patch is a source,
`g_i(0) > 1`.

Source: [R. S. Cantrell, C. Cosner, Y. Lou and S. J. Schreiber, *Evolution of natal dispersal in
spatially heterogenous environments* (Definition 3.1 and equation (3.8))][cantrell2016evolution].
-/
def IsIdealFreeDispersal (d : Matrix ι ι ℝ) (f : ι → ℝ → ℝ) (u : ι → ℝ) : Prop :=
  ∀ i, ∑ j, d i j * f j (u j) * u j = f i (u i) * u i

/-- **Line-sum-symmetric matrix.** A square real matrix `A : Matrix ι ι ℝ`, indexed by a finite
set `ι`, is line-sum-symmetric when the sum of the entries of each row equals the sum of the
entries of the corresponding column:

$$
\sum_j A_{ij} = \sum_j A_{ji} \quad \text{for every } i .
$$

Source: [R. S. Cantrell, C. Cosner, Y. Lou and S. J. Schreiber, *Evolution of natal dispersal in
spatially heterogenous environments* (Section 3.1, the definition before
Lemma 3.2)][cantrell2016evolution]. -/
def IsLineSumSymmetric (A : Matrix ι ι ℝ) : Prop :=
  ∀ i, ∑ j, A i j = ∑ j, A j i

/-- **Natal dispersal: dispersal matrix (assumption (A1)).** For a finite set of patches `ι` and
a real matrix `d : Matrix ι ι ℝ`, `d` is a dispersal matrix when it is column stochastic
(nonnegative, with every column summing to `1`) and irreducible (`Matrix.IsIrreducible`).

The source's version: this is (A1) for the source's continuous-time model; for its discrete-time
model the source asks that `d` be primitive instead of irreducible.

Source: [R. S. Cantrell, C. Cosner, Y. Lou and S. J. Schreiber, *Evolution of natal dispersal in
spatially heterogenous environments* (Section 2, assumption (A1))][cantrell2016evolution]. -/
def IsDispersalMatrix [DecidableEq ι] (d : Matrix ι ι ℝ) : Prop :=
  d ∈ Matrix.colStochastic ℝ ι ∧ d.IsIrreducible

/-- **Natal dispersal: demographic assumptions (A2)–(A4) for densities.** For a finite set of
patches `ι` and real functions `s f m : ι → ℝ → ℝ`, write $g_i = s_i f_i / m_i$ for the patch
fitness (`patchFitness s f m i`). The assumptions are:

* (A2) on $[0, \infty)$, every `f_i` and `s_i` is continuous, positive and non-increasing, and
  every `m_i` is continuous, positive and non-decreasing;
* (A3) $x \mapsto x f_i(x)$ is strictly increasing on $[0, \infty)$;
* (A4) every $g_i$ is strictly decreasing on $[0, \infty)$, and
  $\lim_{x \to \infty} g_i(x) < 1$: $g_i$ tends to a limit below `1` as $x \to \infty$.

The source's version: these are (A2)–(A4) for the source's continuous-time model of population
densities, whose patch state space is $[0, \infty)$; for its discrete-time model the source asks
in (A3) also for a stronger condition, and for occupancy frequencies, on $[0, 1]$, it replaces the
limit in (A4) by $g_i(1) < 1$.

Source: [R. S. Cantrell, C. Cosner, Y. Lou and S. J. Schreiber, *Evolution of natal dispersal in
spatially heterogenous environments* (Section 2, assumptions (A2)–(A4))][cantrell2016evolution].
-/
structure DemographicAssumptions (s f m : ι → ℝ → ℝ) : Prop where
  /-- (A2): every `f_i` is continuous on `[0, ∞)`. -/
  continuousOn_f : ∀ i, ContinuousOn (f i) (Set.Ici 0)
  /-- (A2): every `s_i` is continuous on `[0, ∞)`. -/
  continuousOn_s : ∀ i, ContinuousOn (s i) (Set.Ici 0)
  /-- (A2): every `m_i` is continuous on `[0, ∞)`. -/
  continuousOn_m : ∀ i, ContinuousOn (m i) (Set.Ici 0)
  /-- (A2): every `f_i` is positive on `[0, ∞)`. -/
  f_pos : ∀ i, ∀ x, 0 ≤ x → 0 < f i x
  /-- (A2): every `s_i` is positive on `[0, ∞)`. -/
  s_pos : ∀ i, ∀ x, 0 ≤ x → 0 < s i x
  /-- (A2): every `m_i` is positive on `[0, ∞)`. -/
  m_pos : ∀ i, ∀ x, 0 ≤ x → 0 < m i x
  /-- (A2): every `f_i` is non-increasing on `[0, ∞)`. -/
  antitoneOn_f : ∀ i, AntitoneOn (f i) (Set.Ici 0)
  /-- (A2): every `s_i` is non-increasing on `[0, ∞)`. -/
  antitoneOn_s : ∀ i, AntitoneOn (s i) (Set.Ici 0)
  /-- (A2): every `m_i` is non-decreasing on `[0, ∞)`. -/
  monotoneOn_m : ∀ i, MonotoneOn (m i) (Set.Ici 0)
  /-- (A3): `x ↦ x f_i(x)` is strictly increasing on `[0, ∞)`. -/
  strictMonoOn_mul_f : ∀ i, StrictMonoOn (fun x => x * f i x) (Set.Ici 0)
  /-- (A4): every patch fitness `g_i` is strictly decreasing on `[0, ∞)`. -/
  strictAntiOn_patchFitness : ∀ i, StrictAntiOn (patchFitness s f m i) (Set.Ici 0)
  /-- (A4): every patch fitness `g_i` tends to a limit below `1` at infinity. -/
  exists_tendsto_patchFitness_lt_one :
    ∀ i, ∃ c, c < 1 ∧ Tendsto (patchFitness s f m i) atTop (𝓝 c)

end Domains.Biology.Ecology.NatalDispersal
