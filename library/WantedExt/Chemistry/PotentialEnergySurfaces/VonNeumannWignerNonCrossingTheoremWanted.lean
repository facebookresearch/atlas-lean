/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Roots
public import Domains.Chemistry.PotentialEnergySurfaces.PESModels

/-! # Von Neumann–Wigner non-crossing theorem -/

@[expose] public section

open Domains.Chemistry.PotentialEnergySurfaces

namespace WantedExt.Chemistry.PotentialEnergySurfaces

/-- **Von Neumann–Wigner non-crossing theorem.** As stated by von Neumann and Wigner (1929, reprint
p. 294), the target statement to prove here: let $n\ge2$, identify the real symmetric $n\times n$
matrices with their entries $(a_{ij})_{i\le j}$ with the supremum norm, and let $\Sigma$ be the set
of those with a repeated eigenvalue. Consider curves $\gamma$ from $\mathbb R$ to this coordinate
space that are of class $C^1$ on $[0,1]$.

* Openness: if $\gamma$ avoids $\Sigma$ on $[0,1]$, then for some $\varepsilon>0$ every such
  curve $\gamma'$ with $\|\gamma'(t)-\gamma(t)\|<\varepsilon$ and
  $\|\dot\gamma'(t)-\dot\gamma(t)\|<\varepsilon$ for all $t\in[0,1]$ also avoids $\Sigma$ on
  $[0,1]$.
* Density: for every such curve $\gamma$ and every $\varepsilon>0$ there is such a curve
  $\gamma'$ avoiding $\Sigma$ on $[0,1]$ with $\|\gamma'(t)-\gamma(t)\|<\varepsilon$ and
  $\|\dot\gamma'(t)-\dot\gamma(t)\|<\varepsilon$ for all $t\in[0,1]$.

Here $\dot\gamma$ is the derivative of $\gamma$ within $[0,1]$, one-sided at the endpoints.

Source: P. Breiding, K. Kozhasov and A. Lerario, *On the Geometry of the Set of Symmetric Matrices
with Repeated Eigenvalues*, Arnold Mathematical Journal 4 (2018), §1, p. 424, for the codimension
$2$ of $\Sigma$, <https://doi.org/10.1007/s40598-018-0095-0>; J. Rawlinson, *Eigenvalue crossings in
equivariant families of matrices*, arXiv:2410.18068v1 (2024), abstract (p. 1) and §1 (p. 2), which
derives from the codimension $2$ of $\Sigma$ that a generic one-parameter family of real symmetric
matrices avoids degeneracies, crediting J. von Neumann and E. P. Wigner, *Über das Verhalten von
Eigenwerten bei adiabatischen Prozessen*, Physikalische Zeitschrift 30 (1929), reprinted in *The
Collected Works of Eugene Paul Wigner*, Springer (1993), p. 294 (not read; unverified),
<https://doi.org/10.1007/978-3-662-02781-3_20>. -/
public theorem_wanted nonCrossing_open_dense (n : ℕ) (hn : 2 ≤ n) :
    let D : Set (SymCoords n) := {a | HasRepeatedEigenvalue (symMatrixOfCoords a)}
    (∀ γ : ℝ → SymCoords n, ContDiffOn ℝ 1 γ (Set.Icc 0 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ D) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ γ' : ℝ → SymCoords n, ContDiffOn ℝ 1 γ' (Set.Icc 0 1) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ' t - γ t‖ < ε ∧
          ‖derivWithin γ' (Set.Icc 0 1) t - derivWithin γ (Set.Icc 0 1) t‖ < ε) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, γ' t ∉ D) ∧
    ∀ γ : ℝ → SymCoords n, ContDiffOn ℝ 1 γ (Set.Icc 0 1) → ∀ ε : ℝ, 0 < ε →
      ∃ γ' : ℝ → SymCoords n, ContDiffOn ℝ 1 γ' (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ' t - γ t‖ < ε ∧
          ‖derivWithin γ' (Set.Icc 0 1) t - derivWithin γ (Set.Icc 0 1) t‖ < ε) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, γ' t ∉ D

end WantedExt.Chemistry.PotentialEnergySurfaces
