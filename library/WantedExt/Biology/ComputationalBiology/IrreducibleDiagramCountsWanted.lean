/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.TopologicalRNAStructures
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures (IsStructure)
open Filter MetaMathlibExt
open scoped BigOperators Topology

namespace WantedExt.Biology.ComputationalBiology.IrreducibleDiagramCounts

/-- No `k` arcs have their left and right endpoints in the order
`l₀ < ⋯ < lₖ₋₁ < r₀ < ⋯ < rₖ₋₁`, with the `i`th arc joining `lᵢ` to `rᵢ`.

Source: Jin and Reidys, arXiv:0902.3783v1, §1, p. 5 (definition of a `k`-crossing). -/
def IsKNoncrossing {n : ℕ} (k : ℕ) (D : PartialChordDiagram n) : Prop :=
  ¬ ∃ l r : Fin k → Fin n, StrictMono l ∧ StrictMono r ∧
    (∀ i j, l i < r j) ∧ ∀ i, D.1 (l i) = r i

/-- The cut before vertex `t` is not crossed by an arc: the involution preserves the vertices
strictly to its left. Vertices are numbered from zero.

Source: Derived here from the gaps and subdiagrams of Jin and Reidys, arXiv:0902.3783v1, §1,
p. 5, and the description of empty tableau shapes in §3, p. 14. -/
def IsCut {n : ℕ} (D : PartialChordDiagram n) (t : ℕ) : Prop :=
  ∀ i : Fin n, (i : ℕ) < t → (D.1 i : ℕ) < t

/-- The nontrivial blocks in the decomposition at the uncrossed cuts. A block ends at `i`
when an arc ends there and the following cut is uncrossed. Single isolated vertices do not count,
and a block with crossing arcs still counts only once.

Source: Jin and Reidys, arXiv:0902.3783v1, §1, pp. 5–6, and §3, p. 15. The cut-based
implementation is derived here from the decomposition into gaps and irreducible subdiagrams. -/
noncomputable def irreducibleCount {n : ℕ} (D : PartialChordDiagram n) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n => D.1 i < i ∧ IsCut D (i.val + 1)).card

/-- The finite diagrams of size `n` with no `k`-crossing, minimum arc length four, and
minimum maximal-stack length `σ`.

Source: Jin and Reidys, arXiv:0902.3783v1, §1, pp. 5–6, and §2.2, p. 10. -/
noncomputable def diagrams (k σ n : ℕ) : Finset (PartialChordDiagram n) := by
  classical
  exact Finset.univ.filter fun D => IsKNoncrossing k D ∧ IsStructure 4 σ D

/-- The total number of such diagrams, including the all-isolated diagram.

Source: Jin and Reidys, arXiv:0902.3783v1, §§1–2.2, pp. 6 and 10, and §3, p. 15 (`δₙ`). -/
noncomputable def totalCount (k σ n : ℕ) : ℕ := (diagrams k σ n).card

/-- The number of such diagrams with exactly `j` nontrivial irreducible blocks.

Source: Jin and Reidys, arXiv:0902.3783v1, Eq. (3.1) and its preceding definitions, p. 15. -/
noncomputable def countByBlocks (k σ n j : ℕ) : ℕ := by
  classical
  exact ((diagrams k σ n).filter fun D => irreducibleCount D = j).card

/-- The number of such diagrams that are one irreducible block, with no exterior isolated
vertices. Requiring more than one vertex excludes the empty diagram and the isolated atom.

Source: Jin and Reidys, arXiv:0902.3783v1, §3, pp. 14–15, for irreducible tableaux and `R`.
The exclusion of sizes zero and one is derived here from Eq. (3.5). -/
noncomputable def irreducibleDiagramCount (k σ n : ℕ) : ℕ := by
  classical
  exact ((diagrams k σ n).filter fun D => 1 < n ∧ ∀ t : ℕ, 0 < t → t < n → ¬ IsCut D t).card

/-- The size generating series `T(z)`, with its coefficients viewed as constant polynomials
in the block marker `u`.

Source: Jin and Reidys, arXiv:0902.3783v1, §3, p. 15 (definition of `T`). -/
noncomputable def totalSeries (k σ : ℕ) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => Polynomial.C (totalCount k σ n : ℚ)

/-- The size generating series `R(z)` for a single irreducible block without exterior gaps.

Source: Jin and Reidys, arXiv:0902.3783v1, §3, pp. 14–15 (irreducible tableaux and `R`);
its terms in degrees zero and one vanish by the convention derived from Eq. (3.5). -/
noncomputable def irreducibleSeries (k σ : ℕ) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => Polynomial.C (irreducibleDiagramCount k σ n : ℚ)

/-- The bivariate generating series `U(z,u)`: coefficient of `z^n` is the polynomial in `u`
whose `u^j` coefficient counts diagrams of size `n` with `j` irreducible blocks.

Source: Jin and Reidys, arXiv:0902.3783v1, Eq. (3.1), p. 15. -/
noncomputable def blockSeries (k σ : ℕ) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n =>
    ∑ j ∈ Finset.range (n + 1), Polynomial.C (countByBlocks k σ n j : ℚ) * Polynomial.X ^ j

/-- The `n`th term of the counting series at a real argument `x`.

Source: Derived here by evaluating the `n`th monomial of `T` from Jin and Reidys,
arXiv:0902.3783v1, §3, p. 15. -/
noncomputable def totalTerm (k σ : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  (totalCount k σ n : ℝ) * x ^ n

/-- The limiting mass at `j` for the discrete gamma law of shape two and parameter `τ`,
where `0 < τ < 1`. This is supported on the positive integers, not a continuous gamma law.

Source: Jin and Reidys, arXiv:0902.3783v1, Theorem 6, p. 16, Eq. (3.8). -/
noncomputable def limitMass (τ : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else (1 - τ) ^ 2 * (j : ℝ) * τ ^ (j - 1)

/-- The bivariate generating function and discrete gamma limit law for the number of irreducible
blocks, for `2 ≤ k` and `3 ≤ σ`. The two formal series identities of Lemma 2 express
`U = 1 / (1 - z - u R)` and `R = 1 - z - 1 / T`; they also give the factored form with the
factor `1 / (1 - z)`.

In Theorem 6, `α` is the radius of convergence of `T`, characterized here along the nonnegative
real axis, and `T(α)` is the sum at the boundary. Derived here: `α < 1` follows from summability
at `α` because the all-isolated diagram gives a nonzero count at every size.
Set `τ = 1 - 1 / ((1 - α) * T(α))`.
At every positive `j` the uniform probability `countByBlocks k σ n j / totalCount k σ n`
converges to `limitMass τ j`. The probability generating function for real `|u| < 1` is
`u * (1 - τ)^2 / (1 - τ * u)^2`. The separate enumeration estimate (2.6), stated for
`2 ≤ k ≤ 9`, is not asserted here.

Source: E. Y. Jin and C. M. Reidys, *On the decomposition of k-noncrossing RNA structures*,
arXiv:0902.3783v1 (2009), §1 and Theorem 2 (diagram class), Lemma 2 and Eqs. (3.2)–(3.7)
(generating functions), and Theorem 6, Eqs. (3.8), (3.15)–(3.16) (limit law). -/
theorem_wanted discreteGammaLimit (k σ : ℕ) (hk : 2 ≤ k) (hσ : 3 ≤ σ) :
    let z : PowerSeries (Polynomial ℚ) := PowerSeries.X
    let u : PowerSeries (Polynomial ℚ) := PowerSeries.C Polynomial.X
    let T := totalSeries k σ
    let R := irreducibleSeries k σ
    let U := blockSeries k σ
    (1 - z - u * R) * U = 1 ∧ (1 - z - R) * T = 1 ∧
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      (∀ x : ℝ, 0 ≤ x → x < α → Summable (totalTerm k σ x)) ∧
      (∀ x : ℝ, α < x → ¬ Summable (totalTerm k σ x)) ∧ Summable (totalTerm k σ α) ∧
      let τ : ℝ := 1 - 1 / ((1 - α) * ∑' n : ℕ, totalTerm k σ α n)
      0 < τ ∧ τ < 1 ∧
      (∀ j : ℕ, 1 ≤ j →
        Tendsto (fun n : ℕ => (countByBlocks k σ n j : ℝ) / totalCount k σ n) atTop
          (𝓝 (limitMass τ j))) ∧
      ∀ v : ℝ, |v| < 1 →
        Summable (fun j : ℕ => limitMass τ j * v ^ j) ∧
          (∑' j : ℕ, limitMass τ j * v ^ j) = v * (1 - τ) ^ 2 / (1 - τ * v) ^ 2

end WantedExt.Biology.ComputationalBiology.IrreducibleDiagramCounts
