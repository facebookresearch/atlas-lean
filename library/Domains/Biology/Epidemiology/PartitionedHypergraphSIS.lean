/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.RCLike.Basic

/-!
# Mean-field SIS epidemic on a hypergraph with categories of hyperedges

A hypergraph on a finite node type `V` is a finite set `E` of hyperedges, each a finite set of
nodes. Its hyperedges are split into `K` disjoint categories by a map `c : Finset V → Fin K`:
hyperedge `h ∈ E` has category `c h` (`category`). For each category `k`:

* `incidence E c k` is the incidence matrix `I⁽ᵏ⁾`, with rows indexed by the nodes and columns
  by the hyperedges of category `k`: `I⁽ᵏ⁾ᵢₕ = 1` if node `i` lies in `h` and `0` otherwise;
* `coMembership E c k` is `W⁽ᵏ⁾ = I⁽ᵏ⁾ I⁽ᵏ⁾ᵀ`; by `coMembership_apply`, `W⁽ᵏ⁾ᵢⱼ` is the number
  of hyperedges of category `k` containing both `i` and `j`.

For weights `d k`, `weightedCoMembership E c d` is `∑ₖ d k • W⁽ᵏ⁾`; it is symmetric
(`isHermitian_weightedCoMembership`), so it has real eigenvalues.

With an infection function `f k` for each category, an infection rate `β` and a recovery rate
`δ`, `field E c f β δ` is the mean-field SIS vector field
`ṗᵢ = β ∑ₖ ∑ₕ I⁽ᵏ⁾ᵢₕ fₖ(∑ⱼ pⱼ I⁽ᵏ⁾ⱼₕ) (1 - pᵢ) - δ pᵢ`, where `pᵢ` approximates the probability
that node `i` is infected. If every `f k` vanishes at `0`, the disease-free state `p = 0` is an
equilibrium (`field_zero`).

The repository's pages on SIS epidemics on hypergraphs credit this model to D. J. Higham and
H.-L. de Kergorlay, *Epidemics on hypergraphs: spectral thresholds for extinction*, Proceedings of
the Royal Society A 477 (2021) 20210232 (Eqs. (3.1), (3.2), (4.1)),
https://doi.org/10.1098/rspa.2021.0232.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.PartitionedHypergraphSIS

open Matrix

/-- **Hyperedges of one category.** The hyperedges `h ∈ E` with `c h = k`. -/
def category {V : Type*} {K : ℕ} (E : Finset (Finset V)) (c : Finset V → Fin K) (k : Fin K) :
    Finset (Finset V) :=
  E.filter fun h => c h = k

/-- **Incidence matrix of one category of hyperedges.** `I⁽ᵏ⁾`, with rows indexed by the nodes
and columns by the hyperedges of category `k`: the entry at `(i, h)` is `1` if node `i` lies in
`h` and `0` otherwise. -/
def incidence {V : Type*} [DecidableEq V] {K : ℕ} (E : Finset (Finset V))
    (c : Finset V → Fin K) (k : Fin K) : Matrix V (category E c k) ℝ :=
  Matrix.of fun i h => if i ∈ (h : Finset V) then 1 else 0

/-- **Entries of the incidence matrix.** -/
@[simp]
theorem incidence_apply {V : Type*} [DecidableEq V] {K : ℕ} (E : Finset (Finset V))
    (c : Finset V → Fin K) (k : Fin K) (i : V) (h : category E c k) :
    incidence E c k i h = if i ∈ (h : Finset V) then 1 else 0 :=
  rfl

/-- **Co-membership matrix of one category of hyperedges.** `W⁽ᵏ⁾ = I⁽ᵏ⁾ I⁽ᵏ⁾ᵀ`, where `I⁽ᵏ⁾`
is `incidence E c k`; its entry at `(i, j)` counts the hyperedges of category `k` containing both
`i` and `j` (`coMembership_apply`). -/
def coMembership {V : Type*} [DecidableEq V] {K : ℕ} (E : Finset (Finset V))
    (c : Finset V → Fin K) (k : Fin K) : Matrix V V ℝ :=
  incidence E c k * (incidence E c k)ᵀ

/-- **Weighted sum of the co-membership matrices.** `∑ₖ d k • W⁽ᵏ⁾`, with `W⁽ᵏ⁾` the
co-membership matrix `coMembership E c k` of category `k`. -/
def weightedCoMembership {V : Type*} [DecidableEq V] {K : ℕ} (E : Finset (Finset V))
    (c : Finset V → Fin K) (d : Fin K → ℝ) : Matrix V V ℝ :=
  ∑ k, d k • coMembership E c k

/-- **Mean-field SIS vector field on a hypergraph with categories of hyperedges.** With
infection functions `f k`, infection rate `β` and recovery rate `δ`, the `i`-th coordinate at the
state `p` is `β ∑ₖ ∑ₕ I⁽ᵏ⁾ᵢₕ fₖ(∑ⱼ pⱼ I⁽ᵏ⁾ⱼₕ) (1 - pᵢ) - δ pᵢ`, where `I⁽ᵏ⁾` is
`incidence E c k` and `h` runs over the hyperedges of category `k`. -/
def field {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ} (E : Finset (Finset V))
    (c : Finset V → Fin K) (f : Fin K → ℝ → ℝ) (β δ : ℝ) (p : V → ℝ) : V → ℝ :=
  fun i => β * (∑ k, ∑ h, incidence E c k i h * f k (∑ j, p j * incidence E c k j h)) *
    (1 - p i) - δ * p i

/-- **Co-membership counts.** The entry of `W⁽ᵏ⁾ = coMembership E c k` at `(i, j)` is the
number of hyperedges of category `k` containing both `i` and `j`. -/
theorem coMembership_apply {V : Type*} [DecidableEq V] {K : ℕ} (E : Finset (Finset V))
    (c : Finset V → Fin K) (k : Fin K) (i j : V) :
    coMembership E c k i j = ((category E c k).filter fun h => i ∈ h ∧ j ∈ h).card := by
  simp only [coMembership]
  rw [Finset.natCast_card_filter, ← Finset.sum_coe_sort (category E c k)]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hi : i ∈ (h : Finset V) <;> by_cases hj : j ∈ (h : Finset V) <;>
    simp [incidence_apply, hi, hj]

/-- **Co-membership matrices are symmetric.** -/
theorem isHermitian_coMembership {V : Type*} [DecidableEq V] {K : ℕ} (E : Finset (Finset V))
    (c : Finset V → Fin K) (k : Fin K) : (coMembership E c k).IsHermitian := by
  have h := isHermitian_mul_conjTranspose_self (incidence E c k)
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h

/-- **Weighted sums of co-membership matrices are symmetric.** For all real weights `d k`,
`∑ₖ d k • W⁽ᵏ⁾` is symmetric, so it has real eigenvalues. -/
theorem isHermitian_weightedCoMembership {V : Type*} [DecidableEq V] {K : ℕ}
    (E : Finset (Finset V)) (c : Finset V → Fin K) (d : Fin K → ℝ) :
    (weightedCoMembership E c d).IsHermitian := by
  refine IsHermitian.ext fun i j => ?_
  rw [star_trivial]
  unfold weightedCoMembership
  rw [Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, ← (isHermitian_coMembership E c k).apply i j,
    star_trivial]

/-- **The disease-free state is an equilibrium.** If every infection function vanishes at `0`,
the mean-field SIS vector field vanishes at `p = 0`. -/
theorem field_zero {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ} (E : Finset (Finset V))
    (c : Finset V → Fin K) {f : Fin K → ℝ → ℝ} (hf0 : ∀ k, f k 0 = 0) (β δ : ℝ) :
    field E c f β δ 0 = 0 := by
  funext i
  simp [field, hf0]

end Domains.Biology.Epidemiology.PartitionedHypergraphSIS
