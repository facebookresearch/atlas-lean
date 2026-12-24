/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.NatalDispersalCompetition
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Dynamics.OmegaLimit

/-!
# Evolutionary stability of ideal free natal dispersal in the continuous-time density model (wanted)

Cantrell, Cosner, Lou and Schreiber let two ecologically identical species compete on finitely
many patches, differing only in their natal dispersal matrices `d` and `D`
(`Domains.Biology.Ecology.NatalDispersal.competitionField`). When every patch is a source, a
dispersal strategy that is ideal free with respect to the carrying capacities `u*` excludes every
strategy that is not ideal free, from nonnegative initial data in which the ideal free population
is present, and two ideal free strategies coexist neutrally on a segment of equilibria. When some
patch is a strict sink, `g_i(0) < 1`, a sedentary population excludes every population with an
irreducible dispersal matrix from strictly positive initial data of both populations. The proofs
rest on a characterization of line-sum-symmetric matrices by an inequality, which the statement
below also records.

The statement concerns the source's continuous-time model, `w' = F(w)` with `F` the right-hand
side, and its forward solutions `MathlibExt.Analysis.ODE.IsForwardSolution`.

## Implementation notes

* A state is a pair `(u, v)` of vectors of densities, and the state space of the pair is the
  nonnegative cone `0 ≤ (u, v)`, the source's state space for densities. The statement
  quantifies over the forward solutions that stay in this cone for all `t ≥ 0`: the
  assumptions constrain `s`, `f` and `m` only on `[0, ∞)`.
* Global asymptotic stability of an equilibrium among a set of initial data is Lyapunov
  stability among those data together with the convergence of every trajectory that starts in
  the set.
* In item 1 the source takes the initial data nonnegative and not identically zero; the
  statement reads this as nonnegative initial data whose first component `u(0)` is not
  identically zero. With `u(0) = 0` the first species stays absent, so `(u*, 0)` cannot attract
  such trajectories.
* The source defines the ω-limit set of a compact set `K` as the closure of
  `⋂_{T ≥ 1} ⋃_{t ≥ T} {(u(t), v(t)) : (u(0), v(0)) ∈ K}`; the statement uses Mathlib's
  `omegaLimit atTop`, the standard ω-limit set `⋂_T closure (⋃_{t ≥ T} …)`. It is taken for every
  map `Φ` with `Φ(0, w) = w` whose orbits from nonnegative states are forward solutions that stay
  in the cone. An attractor is a compact set that is the ω-limit set of one of its compact
  neighbourhoods in the nonnegative cone, and its basin of attraction consists of the
  nonnegative states whose ω-limit set lies in it.
* In item 3, the source numbers the patches so that `1, …, k` are the sources; the statement
  needs no numbering: some patch has `g_i(0) < 1`, `u_i* > 0` solves `g_i(u_i*) = 1` in every
  source patch, and `u_i* = 0` in every other patch.
* The source also states items 1–3 for its discrete-time model; that version is not stated here.

## References

* [R. S. Cantrell, C. Cosner, Y. Lou and S. J. Schreiber, *Evolution of natal dispersal in
  spatially heterogenous environments* (Section 3.1: Definition 3.1 and Theorems 2, 3 and 4;
  Section 3.2: Theorem 5)][cantrell2016evolution]. The arXiv record gives the journal reference
  Math. Biosci. 283 (2017), 136–144.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.NatalDispersalIdealFreeWanted

open Domains.Biology.Ecology.NatalDispersal
open MathlibExt.Analysis.ODE (IsForwardSolution)
open Filter Topology

/-- **Evolutionary stability of ideal free natal dispersal in the continuous-time density model.**
Let `ι` be a finite set of patches.

*Key inequality.* A nonnegative matrix $A = (a_{ij})$ is line-sum-symmetric if and only if

$$
\sum_{i,j} a_{ij} \frac{x_i}{x_j} \ge \sum_{i,j} a_{ij} \quad \text{for all } x_i > 0,
$$

and, when $A$ is moreover irreducible and line-sum-symmetric, equality holds for positive $x$ if
and only if all the $x_i$ coincide.

*Competition model.* For dispersal matrices $d$ and $D$ and functions $s_i, f_i, m_i$, two species
with densities $u_i, v_i \ge 0$ follow

$$
\frac{du_i}{dt} = s_i(u_i + v_i) \sum_j d_{ij} f_j(u_j + v_j) u_j - m_i(u_i + v_i) u_i,
\qquad
\frac{dv_i}{dt} = s_i(u_i + v_i) \sum_j D_{ij} f_j(u_j + v_j) v_j - m_i(u_i + v_i) v_i .
$$

Write $g_i = s_i f_i / m_i$ for the patch fitness. Assume (A1)–(A4) for $d$ and $s, f, m$
(`IsDispersalMatrix`, `DemographicAssumptions`), (A1) for $D$, and in items 1 and 2 that every
patch is a source, $g_i(0) > 1$, with carrying capacities $u_i^* > 0$, $g_i(u_i^*) = 1$. Then,
for the forward solutions that stay in the nonnegative cone:

1. If $d$ is ideal free with respect to $u^*$ and $D$ is not (`IsIdealFreeDispersal`), then
   $(u^*, 0)$ is globally asymptotically stable among the nonnegative initial data whose first
   component is not identically zero: it is Lyapunov stable among them, and every trajectory
   starting in that set converges to $(u^*, 0)$.
2. If $d$ and $D$ are both ideal free with respect to $u^*$, then the nonnegative equilibria are
   $(0, 0)$ and the points of the segment
   $E = \{(\alpha u^*, (1 - \alpha) u^*) : 0 \le \alpha \le 1\}$. If moreover every $f_i$, $s_i$
   and $m_i$ is continuously differentiable on $[0, \infty)$ with
   $f_i'(x) + s_i'(x) - m_i'(x) < 0$ for all $x \ge 0$, then $E$ is an attractor, and the
   trajectory from every point $p$ of its basin of attraction converges to a point $q$ of $E$;
   the ω-limit set of $p$ is $\{q\}$.
3. *(Sinks.)* Assume instead (A2)–(A4) for the sedentary resident (dispersal matrix the
   identity, so that $du_i/dt = s_i f_i u_i - m_i u_i$ at the total density) and (A1) for $D$,
   that some patch has $g_i(0) < 1$, and let $u_i^* > 0$ solve $g_i(u_i^*) = 1$ in every source
   patch ($g_i(0) > 1$) and $u_i^* = 0$ in every other patch. Then $(u^*, 0)$ is globally
   asymptotically stable among the initial data with every component positive.

Here the equilibria are the zeros of `competitionField d D s f m`, and the trajectories are the
forward solutions (`IsForwardSolution`) that stay in the nonnegative cone for all $t \ge 0$. The
ω-limit sets in item 2 are Mathlib's `omegaLimit atTop`, taken for every map $\Phi$ with
$\Phi(0, w) = w$ whose orbits from nonnegative states are such forward solutions; an attractor is
a compact set that is the ω-limit set of one of its compact neighbourhoods in the nonnegative
cone, and its basin of attraction is the set of nonnegative states whose ω-limit set lies in it.

The source's version: Cantrell, Cosner, Lou and Schreiber state the key inequality as their Theorem
2, from Eaves et al. (1985) (not read; unverified), items 1 and 2 as their Theorems 3 and 4, and
item 3 as their Theorem 5, for the competing densities $u_i, v_i$ of their model (3.7), whose state
space they give as $S^{2n}$ with $S = [0, \infty)$ or $S = [0, 1]$ as in their Section 2. They
define the ω-limit set of a compact set $K$ as the closure of $\bigcap_{T \ge 1} \bigcup_{t \ge T}
\{(u(t), v(t)) : (u(0), v(0)) \in K\}$. In item 1 they take the initial data nonnegative and not
identically zero, in item 3 positive, and they number the patches so that the sources come first.
They also state items 1–3 for their discrete-time model; that version is not stated here.

Source: [R. S. Cantrell, C. Cosner, Y. Lou and S. J. Schreiber, *Evolution of natal dispersal in
spatially heterogenous environments* (Theorems 2, 3 and 4, Section 3.1, and Theorem 5,
Section 3.2)][cantrell2016evolution]. -/
theorem_wanted idealFreeDispersal_evolutionarilyStable {ι : Type*} [Fintype ι] [DecidableEq ι] :
    -- Key inequality (the source's Theorem 2).
    (∀ A : Matrix ι ι ℝ, (∀ i j, 0 ≤ A i j) →
      (IsLineSumSymmetric A ↔
        ∀ x : ι → ℝ, (∀ i, 0 < x i) → ∑ i, ∑ j, A i j ≤ ∑ i, ∑ j, A i j * (x i / x j)) ∧
      (A.IsIrreducible → IsLineSumSymmetric A → ∀ x : ι → ℝ, (∀ i, 0 < x i) →
        (∑ i, ∑ j, A i j * (x i / x j) = ∑ i, ∑ j, A i j ↔ ∀ i j, x i = x j))) ∧
    -- Items 1 and 2 (the source's Theorems 3 and 4).
    (∀ (d D : Matrix ι ι ℝ) (s f m : ι → ℝ → ℝ) (u : ι → ℝ),
      IsDispersalMatrix d → DemographicAssumptions s f m → IsDispersalMatrix D →
      (∀ i, 1 < patchFitness s f m i 0) →
      (∀ i, 0 < u i ∧ patchFitness s f m i (u i) = 1) →
      (IsIdealFreeDispersal d f u → ¬ IsIdealFreeDispersal D f u →
        (∀ ε > 0, ∃ δ > 0, ∀ w : ℝ → (ι → ℝ) × (ι → ℝ),
          IsForwardSolution (competitionField d D s f m) w → (∀ t, 0 ≤ t → 0 ≤ w t) →
          (w 0).1 ≠ 0 → dist (w 0) (u, 0) < δ → ∀ t, 0 ≤ t → dist (w t) (u, 0) < ε) ∧
        ∀ w : ℝ → (ι → ℝ) × (ι → ℝ), IsForwardSolution (competitionField d D s f m) w →
          (∀ t, 0 ≤ t → 0 ≤ w t) → (w 0).1 ≠ 0 → Tendsto w atTop (𝓝 (u, 0))) ∧
      (IsIdealFreeDispersal d f u → IsIdealFreeDispersal D f u →
        {w | 0 ≤ w ∧ competitionField d D s f m w = 0} =
          insert 0 ((fun α : ℝ => (α • u, (1 - α) • u)) '' Set.Icc 0 1) ∧
        ((∀ i, ContDiffOn ℝ 1 (f i) (Set.Ici 0) ∧ ContDiffOn ℝ 1 (s i) (Set.Ici 0) ∧
            ContDiffOn ℝ 1 (m i) (Set.Ici 0)) →
          (∀ i, ∀ x, 0 ≤ x → derivWithin (f i) (Set.Ici 0) x + derivWithin (s i) (Set.Ici 0) x -
            derivWithin (m i) (Set.Ici 0) x < 0) →
          ∀ Φ : ℝ → (ι → ℝ) × (ι → ℝ) → (ι → ℝ) × (ι → ℝ),
            (∀ w, 0 ≤ w → Φ 0 w = w ∧
              IsForwardSolution (competitionField d D s f m) (fun t => Φ t w) ∧
              ∀ t, 0 ≤ t → 0 ≤ Φ t w) →
            (∃ K, IsCompact K ∧ K ⊆ Set.Ici 0 ∧
              (∀ p ∈ (fun α : ℝ => (α • u, (1 - α) • u)) '' Set.Icc 0 1, K ∈ 𝓝[Set.Ici 0] p) ∧
              omegaLimit atTop Φ K = (fun α : ℝ => (α • u, (1 - α) • u)) '' Set.Icc 0 1) ∧
            ∀ p, 0 ≤ p →
              omegaLimit atTop Φ {p} ⊆ (fun α : ℝ => (α • u, (1 - α) • u)) '' Set.Icc 0 1 →
              ∃ q ∈ (fun α : ℝ => (α • u, (1 - α) • u)) '' Set.Icc 0 1,
                omegaLimit atTop Φ {p} = {q} ∧ Tendsto (fun t => Φ t p) atTop (𝓝 q)))) ∧
    -- Item 3 (the source's Theorem 5).
    (∀ (D : Matrix ι ι ℝ) (s f m : ι → ℝ → ℝ) (u : ι → ℝ),
      DemographicAssumptions s f m → IsDispersalMatrix D →
      (∃ i, patchFitness s f m i 0 < 1) →
      (∀ i, (1 < patchFitness s f m i 0 → 0 < u i ∧ patchFitness s f m i (u i) = 1) ∧
        (¬ 1 < patchFitness s f m i 0 → u i = 0)) →
      (∀ ε > 0, ∃ δ > 0, ∀ w : ℝ → (ι → ℝ) × (ι → ℝ),
        IsForwardSolution (competitionField 1 D s f m) w → (∀ t, 0 ≤ t → 0 ≤ w t) →
        (∀ i, 0 < (w 0).1 i ∧ 0 < (w 0).2 i) →
        dist (w 0) (u, 0) < δ → ∀ t, 0 ≤ t → dist (w t) (u, 0) < ε) ∧
      ∀ w : ℝ → (ι → ℝ) × (ι → ℝ), IsForwardSolution (competitionField 1 D s f m) w →
        (∀ t, 0 ≤ t → 0 ≤ w t) → (∀ i, 0 < (w 0).1 i ∧ 0 < (w 0).2 i) →
        Tendsto w atTop (𝓝 (u, 0)))

end WantedExt.Biology.Ecology.NatalDispersalIdealFreeWanted
