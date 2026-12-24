/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.LotkaVolterraCommunities
public import Domains.Biology.Dynamics.SecantCriterion
public import Mathlib.LinearAlgebra.Matrix.Symmetrizable

/-!
# Exclusion principles and Sperner bound, with saturated equilibria in the Volterra–Lyapunov case

The statement uses the model of `Domains.Biology.Dynamics.LotkaVolterraCommunities`: the
Lotka–Volterra system `p_i' = p_i (a_i - (B p)_i)` on the species of a finite type `ι`, the
communities (supports) of its equilibria, and their internal, `Q`-, strict and internal D-
stability. Volterra–Lyapunov stability of a matrix `A`, a positive diagonal `D` with
`D A + Aᵀ D` negative definite, is
`WantedExt.Biology.Biophysics.SecantCriterionWanted.IsDiagonallyStable`, and a matrix is
Hurwitz (`Matrix.IsHurwitz`) when its eigenvalues have negative real parts.

The statement collects the linear stability facts behind the definitions, two sufficient
conditions for D-stability, the four exclusion principles, the bound from Sperner's lemma on the
number of strictly stable, internally D-stable equilibria, a criterion for a community to be
stable and attracting, and three constructions: systems with exponentially many strictly stable
equilibria, more than `2^(N/2)` of them for `N = 3` and `N ≥ 5` species, and systems in which a
strictly stable community contains a strictly stable community of a single species.

The uniqueness and attraction result for Volterra–Lyapunov stable communities is stated for the
unique `Q`-saturated equilibrium, whose invasion inequalities `a_i - (B q)_i ≤ 0` are non-strict,
as in Remark 3.6 of the source (not read; unverified); a `Q`-stable equilibrium has them strict,
`a_i - (B q)_i < 0`. Every `Q`-stable equilibrium is `Q`-saturated, and a `Q`-saturated
equilibrium is `Q`-stable exactly when it is internally stable and its invasion inequalities are
strict.

D-symmetrizability of `B` as in Section 2.3.1 of the source (not read; unverified), `D₁ B D₂`
symmetric for positive diagonal `D₁` and `D₂`, is Mathlib's `Matrix.IsPosSymmetrizable` (`D B`
symmetric for a positive diagonal `D`, with `D = D₁ D₂⁻¹`).

The multiplicity criterion, Proposition 5.6 of the source (not read; unverified), is stated with
`B_jj > 0` for every `j` and the scaled coefficients `B̂_ij = B_ij a_j / B_jj`, (30) of the source
(not read; unverified).

## References

* [W. E. Hong and R. L. Pego, *Exclusion and multiplicity for stable communities in
  Lotka-Volterra systems*][hong2021exclusion] (not read; unverified)
-/

public section

namespace WantedExt.Biology.LotkaVolterraExclusionWanted

open Matrix Filter Finset
open scoped Topology
open Domains.Biology.Dynamics.LotkaVolterraCommunities
open WantedExt.Biology.Biophysics.SecantCriterionWanted (IsDiagonallyStable)

/-- **Lotka–Volterra exclusion principles and the Sperner bound, with saturated equilibria in the
Volterra–Lyapunov case.** Consider
the Lotka–Volterra system $p_i' = p_i (a_i - (B p)_i)$ on a finite set $\mathcal N$ of $N$
species, with growth rates $a$ and interaction matrix $B$. For an equilibrium
$\bar p \ge 0$ write $\mathcal I$ for its community $\{i : \bar p_i > 0\}$ and $J$ for the
Jacobian $\operatorname{diag}(a - B\bar p) - \operatorname{diag}(\bar p) B$. A real square matrix
$A$ is Hurwitz when all its eigenvalues have negative real part, D-stable when $D A$ is Hurwitz
for every diagonal matrix $D$ with positive diagonal entries, and Volterra–Lyapunov stable when
$D A + A^{\mathsf T} D$ is negative definite for some such $D$; and $B$ is positively
symmetrizable when $\operatorname{diag}(d) B$ is symmetric for some vector $d$ with positive
entries. For a set $\mathcal S$ of species, $B_{\mathcal S\mathcal S}$ is the principal submatrix of
$B$ with rows and columns in $\mathcal S$. The equilibrium $\bar p$ is internally stable when
$-\operatorname{diag}(\bar p_{\mathcal I}) B_{\mathcal I\mathcal I}$ is Hurwitz, internally
D-stable when $-B_{\mathcal I\mathcal I}$ is D-stable, and, for a set
$\mathcal Q \supseteq \mathcal I$ of species, $\mathcal Q$-stable when it is internally stable and
$a_i - (B \bar p)_i < 0$ for every $i \in \mathcal Q \setminus \mathcal I$.

* *Linear stability.* $\bar p$ is strictly stable (internally stable, and
  $a_i - (B \bar p)_i < 0$ for every $i \notin \mathcal I$) if and only if $J$ is Hurwitz, and
  $J$ is Hurwitz if and only if every solution of $q' = J q$ tends to $0$, and also if and only if
  every solution with $q_i(0) \ge 0$ whenever $\bar p_i = 0$ does.
* *D-stability.* A Volterra–Lyapunov stable matrix is D-stable, and $-B$ is D-stable when
  $B_{ii} > \sum_{j \ne i} |B_{ij}|$ for every $i$.

Exclusion:

1. No two strictly stable equilibria have communities that differ by exactly one species.
2. If an equilibrium $\bar q$ with community $\mathcal Q$ is internally D-stable, every
   $\mathcal Q$-stable equilibrium (community inside $\mathcal Q$) equals $\bar q$.
3. If $-B_{\mathcal Q\mathcal Q}$ is Volterra–Lyapunov stable, there is a unique
   $\mathcal Q$-saturated equilibrium $\bar q$ (community inside $\mathcal Q$, and
   $a_i - (B \bar q)_i \le 0$ for the species of $\mathcal Q$ outside it), it is internally stable,
   and it attracts every solution $p(t)$, $t \ge 0$, with $p(0) \ge 0$ and community $\mathcal Q$.
   In particular every $\mathcal Q$-stable equilibrium equals $\bar q$.
4. If $B$ is positively symmetrizable (equivalently, $D_1 B D_2$ is symmetric for some positive
   diagonal $D_1$ and $D_2$, D-symmetrizability as in Section 2.3.1 of the source
   (not read; unverified)), two strictly stable equilibria whose communities are nested are equal.

Sperner bound: two strictly stable, internally D-stable equilibria with nested communities are
equal, so there are finitely many strictly stable, internally D-stable equilibria, at most
$\binom{N}{\lfloor N/2\rfloor}$.

Multiplicity:

* Let $a_i > 0$ and $B_{ij} \ge 0$ for all $i, j$, let $B_{jj} > 0$ for every $j$, and write
  $\hat B_{ij} = B_{ij} a_j / B_{jj}$. Let $0 < \alpha < \frac12$. A set $\mathcal I$ of species
  with $\sum_{j \in \mathcal I, j \ne i} \hat B_{ij} \le \alpha a_i$ for $i \in \mathcal I$ and
  $\sum_{j \in \mathcal I} \hat B_{ij} > a_i / (1 - \alpha)$ for $i \notin \mathcal I$ is the
  community of a strictly stable equilibrium that attracts every solution $p(t)$, $t \ge 0$,
  with $p(0) \ge 0$ and community $\mathcal I$.
* For $m \ge 1$, $n \in \{2, 3, 4\}$ and $N = 3(m-1) + n$ there are growth rates and
  interaction coefficients, all positive, with exactly $n \cdot 3^{m-1}$ strictly stable
  equilibria; and, for $N = 3$ and for every $N \ge 5$, there are such systems with more than
  $2^{N/2}$ strictly stable equilibria.
* For every $N \ge 3$ there are growth rates and interaction coefficients, all positive, with
  two different strictly stable equilibria, one with a single species in its community and that
  species also in the community of the other.

Source: [W. E. Hong and R. L. Pego, *Exclusion and multiplicity for stable communities in
Lotka-Volterra systems* (Proposition 2.2, Lemma 2.5, Section 2.3.1, (10) in Section 3.1,
Theorem 3.1 (stated there for a $\mathcal Q$-stable equilibrium), Remark 3.6, Theorems 3.3 and
3.4, Corollaries 3.2 and 4.3, Section 3.5, Section 5, Proposition 5.3, Example 5.5 and
Proposition 5.6)][hong2021exclusion] (not read; unverified). -/
public theorem_wanted lotkaVolterra_exclusion_sperner_multiplicity {ι : Type*} [Fintype ι]
    [DecidableEq ι] :
    (∀ (a : ι → ℝ) (B : Matrix ι ι ℝ) (p : ι → ℝ), IsEquilibrium a B p →
      (IsStrictlyStable a B p ↔ (jacobian a B p).IsHurwitz) ∧
      ((jacobian a B p).IsHurwitz ↔ IsLinearlyAttracting (jacobian a B p) Set.univ) ∧
      ((jacobian a B p).IsHurwitz ↔
        IsLinearlyAttracting (jacobian a B p) {v | ∀ i, p i = 0 → 0 ≤ v i})) ∧
    (∀ A : Matrix ι ι ℝ, IsDiagonallyStable A → IsDStable A) ∧
    (∀ B : Matrix ι ι ℝ, (∀ i, ∑ j ∈ univ.erase i, |B i j| < B i i) → IsDStable (-B)) ∧
    (∀ (a : ι → ℝ) (B : Matrix ι ι ℝ) (p q : ι → ℝ), IsStrictlyStable a B p →
      IsStrictlyStable a B q → ∀ x ∉ community p, community q ≠ insert x (community p)) ∧
    (∀ (a : ι → ℝ) (B : Matrix ι ι ℝ) (q : ι → ℝ), IsInternallyDStable a B q →
      ∀ p, IsQStable a B (community q) p → p = q) ∧
    (∀ (a : ι → ℝ) (B : Matrix ι ι ℝ) (Q : Finset ι),
      IsDiagonallyStable (-(B.submatrix ((↑) : Q → ι) (↑))) →
      ∃ q, IsQSaturated a B Q q ∧ IsInternallyStable a B q ∧
        (∀ q', IsQSaturated a B Q q' → q' = q) ∧
        ∀ x : ℝ → ι → ℝ, IsSolution a B x → (∀ i, 0 ≤ x 0 i) → community (x 0) = Q →
          Tendsto x atTop (𝓝 q)) ∧
    (∀ (a : ι → ℝ) (B : Matrix ι ι ℝ), B.IsPosSymmetrizable → ∀ p q, IsStrictlyStable a B p →
      IsStrictlyStable a B q → (community p ⊆ community q ∨ community q ⊆ community p) →
        p = q) ∧
    (∀ (a : ι → ℝ) (B : Matrix ι ι ℝ),
      (∀ p q, IsStrictlyStable a B p → IsInternallyDStable a B p → IsStrictlyStable a B q →
        IsInternallyDStable a B q → community p ⊆ community q → p = q) ∧
      {p | IsStrictlyStable a B p ∧ IsInternallyDStable a B p}.Finite ∧
      {p | IsStrictlyStable a B p ∧ IsInternallyDStable a B p}.ncard ≤
        (Fintype.card ι).choose (Fintype.card ι / 2)) ∧
    (∀ (a : ι → ℝ) (B : Matrix ι ι ℝ), (∀ i, 0 < a i) → (∀ i j, 0 ≤ B i j) →
      (∀ i, 0 < B i i) → ∀ α : ℝ, 0 < α → α < 1 / 2 → ∀ I : Finset ι,
        (∀ i ∈ I, ∑ j ∈ I.erase i, B i j * a j / B j j ≤ α * a i) →
        (∀ i ∉ I, a i / (1 - α) < ∑ j ∈ I, B i j * a j / B j j) →
        ∃ p, IsStrictlyStable a B p ∧ community p = I ∧
          ∀ x : ℝ → ι → ℝ, IsSolution a B x → (∀ i, 0 ≤ x 0 i) → community (x 0) = I →
            Tendsto x atTop (𝓝 p)) ∧
    (∀ m n : ℕ, 1 ≤ m → 2 ≤ n → n ≤ 4 →
      ∃ (a : Fin (3 * (m - 1) + n) → ℝ)
        (B : Matrix (Fin (3 * (m - 1) + n)) (Fin (3 * (m - 1) + n)) ℝ),
        (∀ i, 0 < a i) ∧ (∀ i j, 0 < B i j) ∧
          {p | IsStrictlyStable a B p}.ncard = n * 3 ^ (m - 1)) ∧
    (∀ N : ℕ, N = 3 ∨ 5 ≤ N → ∃ (a : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ),
      (∀ i, 0 < a i) ∧ (∀ i j, 0 < B i j) ∧ 2 ^ N < {p | IsStrictlyStable a B p}.ncard ^ 2) ∧
    ∀ N : ℕ, 3 ≤ N → ∃ (a : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N → ℝ),
      (∀ i, 0 < a i) ∧ (∀ i j, 0 < B i j) ∧ IsStrictlyStable a B p ∧ IsStrictlyStable a B q ∧
        p ≠ q ∧ (∃ i, community p = {i}) ∧ community p ⊆ community q

end WantedExt.Biology.LotkaVolterraExclusionWanted
