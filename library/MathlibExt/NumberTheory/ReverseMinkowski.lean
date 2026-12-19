/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# A reverse Minkowski theorem

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
the statements `ρ`, `B`, `determinant` and `theorem_1_2` are taken from leanprover/lean-eval at
commit 38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.NumberTheory.ReverseMinkowski` —
annals_reverse_minkowski (manifest `manifests/problems/annals_reverse_minkowski.toml`, rev 1,
submitter Katerina Hristova, status active) — distributed under the Apache License, Version 2.0.
lean-eval ships no `NOTICE` file. Changes made: placed the declarations in the
`MathlibExt.NumberTheory.ReverseMinkowskiWanted` namespace, turned the evaluation problem into a
theorem, proved it, and added source citations and the conventions for the boundary cases to the
docstrings. Mathematical statements are unchanged. Source: O. Regev and N. Stephens-Davidowitz,
*A reverse Minkowski theorem*, Annals of Mathematics 199 (2024);
arXiv:1611.05979v6, Theorem 1.2 (not read; unverified). Statement taken from
https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14),
AnnalsChallenge/AnnalsOfMathematics/2024-199-1-ReverseMinkowski.lean
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.NumberTheory.ReverseMinkowski.StableCase
import MathlibExt.NumberTheory.ReverseMinkowski.LatticeDet
import MathlibExt.NumberTheory.ReverseMinkowski.Sublattice

/-!
# A reverse Minkowski theorem

This file proves the reverse Minkowski theorem of O. Regev and N. Stephens-Davidowitz,
*A reverse Minkowski theorem*, Annals of Mathematics 199 (2024); arXiv:1611.05979v6,
Theorem 1.2 (not read; unverified): if every sublattice of a full-rank lattice `ℒ ⊆ ℝⁿ` has
determinant at least `1`, then `ρ_{1/t}(ℒ) ≤ 3/2` for `t = 10 (log n + 2)`. The Lean statement
also covers `n = 0`, through the convention `log 0 = 0`: then `t = 20` and `ℒ = {0}` has mass `1`.

The proof is assembled in `MathlibExt.GeometryOfNumbers.latticeMass_le_three_halves`, which uses
the `ℓℓ*` theorem `MathlibExt.ConvexGeometry.exists_ellNorm_mul_ellNorm_innerPolar_le`; this file
states the result for `ℝⁿ = EuclideanSpace ℝ (Fin n)` with the explicit basis-matrix
determinant.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ReverseMinkowskiWanted

set_option autoImplicit false

namespace ReverseMinkowski

open Module Real Matrix

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- **Gaussian mass of a lattice.** For a real number $s$ and a $\mathbb{Z}$-submodule
$\mathcal{L} \subseteq \mathbb{R}^n$, the Gaussian mass of $\mathcal{L}$ at parameter $s$ is
$\rho_s(\mathcal{L}) = \sum_{y \in \mathcal{L}} e^{-\pi \|y\|^2 / s^2}$, where $\|y\|$ is the
Euclidean norm.

The sum is taken to be $0$ when the series is not summable. For $s = 0$ the quotient
$\|y\|^2 / s^2$ is read as $0$, so every term equals $1$: then $\rho_0(\mathcal{L}) = 1$ for
$\mathcal{L} = \{0\}$ and $\rho_0(\mathcal{L}) = 0$ otherwise.

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Section 2.1, the Gaussian mass for $s > 0$ (not read; unverified).
The value at $s = 0$ is a convention of this definition. -/
noncomputable def ρ (s : ℝ) (ℒ : Submodule ℤ ℝⁿ) : ℝ := ∑' y : ℒ, rexp (- π * ‖y‖ ^ 2 / s ^ 2)

/-- **Basis matrix of a lattice.** Let $\mathcal{L} \subseteq \mathbb{R}^n$ be a discrete
$\mathbb{Z}$-submodule of rank $m$. Its basis matrix $B(\mathcal{L})$ is the real
$n \times m$ matrix whose $j$-th column is the $j$-th vector of a fixed, arbitrarily chosen
$\mathbb{Z}$-basis of $\mathcal{L}$.

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Section 2.1, the basis of a lattice (not read; unverified).
-/
noncomputable def B (ℒ : Submodule ℤ ℝⁿ) [DiscreteTopology ℒ] :
    Matrix (Fin n) (Fin (finrank ℤ ℒ)) ℝ := (of fun i ↦ (finBasis ℤ ℒ) i).transpose

/-- **Determinant of a lattice.** For a discrete $\mathbb{Z}$-submodule
$\mathcal{L} \subseteq \mathbb{R}^n$ with basis matrix $B = B(\mathcal{L})$ (the real matrix whose
columns form a fixed $\mathbb{Z}$-basis of $\mathcal{L}$), the determinant of $\mathcal{L}$ is
$\det(\mathcal{L}) = \sqrt{\det(B^{T} B)}$.

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Section 2.1, the determinant of a lattice (not read; unverified).
-/
noncomputable def determinant (ℒ : Submodule ℤ ℝⁿ) [DiscreteTopology ℒ] : ℝ :=
  √ ((B ℒ).transpose * B ℒ).det

/--
**Reverse Minkowski theorem.** Let $\mathcal{L} \subseteq \mathbb{R}^n$ be a full-rank lattice, that
is, a discrete subgroup of $\mathbb{R}^n$ that spans $\mathbb{R}^n$, such that every subgroup
$\mathcal{L}' \subseteq \mathcal{L}$ (a lattice of possibly lower rank) has determinant
$\det(\mathcal{L}') \ge 1$. Let $t = 10(\log n + 2)$, where $\log$ is the natural logarithm, with
the convention $\log 0 = 0$. Then the Gaussian mass of $\mathcal{L}$ at parameter $1/t$ satisfies
$\rho_{1/t}(\mathcal{L}) = \sum_{y \in \mathcal{L}} e^{-\pi t^2 \|y\|^2} \le 3/2$, where
$\|y\|$ is the Euclidean norm.

The parameter $1/t$ is positive for every $n$. For $n = 0$ the convention gives $t = 20$, and the
only lattice, $\mathcal{L} = \{0\}$, has mass $\rho_{1/20}(\{0\}) = 1$.

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Theorem 1.2 (not read; unverified). The case $n = 0$ is covered
here through the convention $\log 0 = 0$. The Lean statement is taken from
https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14),
file AnnalsChallenge/AnnalsOfMathematics/2024-199-1-ReverseMinkowski.lean, via leanprover/lean-eval
at commit 38361be, problem annals_reverse_minkowski.
-/
public theorem theorem_1_2 (ℒ : Submodule ℤ ℝⁿ) [DiscreteTopology ℒ] (hℒ : IsZLattice ℝ ℒ)
    (h : ∀ ℒ' (_hℒℒ' : ℒ' ≤ ℒ) [DiscreteTopology ℒ'], determinant ℒ' ≥ 1) :
    let t : ℝ := 10 * (log n + 2)
    ρ (1 / t) ℒ ≤ 3 / 2 := by
  intro t
  have h' : ∀ L' : Submodule ℤ ℝⁿ, L' ≤ ℒ → 1 ≤ GeometryOfNumbers.latticeDet L' := by
    intro L' hle
    have := GeometryOfNumbers.discreteTopology_of_le hle
    have hd := h L' hle
    rwa [show determinant L' = GeometryOfNumbers.latticeDet L' from
      GeometryOfNumbers.sqrt_det_transpose_mul_eq_latticeDet L'] at hd
  exact GeometryOfNumbers.latticeMass_le_three_halves n ℝⁿ (finrank_euclideanSpace_fin) ℒ h'

end ReverseMinkowski

end MathlibExt.NumberTheory.ReverseMinkowskiWanted
