/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.Matrix
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.EventJumpHold
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHold
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Topology.Order.MonotoneConvergence
import MathlibExt.Analysis.ODE.CooperativeComparison
import MathlibExt.Analysis.ODE.ForwardLinear
import MathlibExt.Analysis.ODE.RectangularInvariant
import MathlibExt.Analysis.ODE.ScalarAutonomous
import MathlibExt.Analysis.ODE.TimeVaryingVariationOfConstants
import MathlibExt.Analysis.Normed.Algebra.MatrixExponentialIntertwining

/-!
# Extinction and lineage-count equations of Markovian binary trees

A Markovian binary tree with phases $1, \dots, n$ (the elements of `Fin n`) has phase-change rates
$(D_0)_{ij}$, extinction rates $d_i$ and speciation rates $B_{i,jk}$: a branch in phase $i$ changes
to phase $j \ne i$ at rate $(D_0)_{ij}$, goes extinct at rate $d_i$, and speciates at rate
$B_{i,jk}$, after which it continues in phase $k$ and its daughter branch starts in phase $j$. The
rates are valid when the off-diagonal entries of $D_0$, the $d_i$ and the $B_{i,jk}$ are nonnegative
and every row is conservative, $\sum_j (D_0)_{ij} + d_i + \sum_{j,k} B_{i,jk} = 0$. For vectors
$\mathbf x, \mathbf y$ indexed by the phases, $\mathbf B(\mathbf x \otimes \mathbf y)$ is the vector
with entries $\sum_{j,k} B_{i,jk} x_k y_j$: the first vector is read at the continuing phase $k$ and
the second at the daughter's phase $j$.

All equations below are on $[0, \infty)$, with one-sided derivatives at $0$; values at negative
times are not constrained.

## Main results

* `extinction_and_lineage_equations` collects the results below for valid rates.
* `exists_isExtinctionSolution`, `IsExtinctionSolution.eqOn`: for valid rates the extinction
  equation $\mathbf E' = \mathbf d + D_0 \mathbf E + \mathbf B(\mathbf E \otimes \mathbf E)$,
  $\mathbf E(0) = \mathbf 0$, has a solution with values in $[0, 1]^n$ on $[0, \infty)$; for any
  rates two solutions agree.
* `IsExtinctionSolution.mem_Icc`, `IsExtinctionSolution.monotoneOn`,
  `IsExtinctionSolution.le_of_extinctionField_eq_zero`: for valid rates every solution has values in
  $[0, 1]^n$ on $[0, \infty)$, is nondecreasing there, and lies there below every nonnegative zero
  of the right-hand side.
* `IsExtinctionSolution.exists_tendsto_isLeast`,
  `IsExtinctionSolution.exists_tendsto_isLeast_fixedPoint`: for valid rates every solution converges
  to the least nonnegative zero of the right-hand side; when $-D_0$ is moreover invertible, this
  limit is the least nonnegative solution of
  $\mathbf E = (-D_0)^{-1} \mathbf d + (-D_0)^{-1} \mathbf B(\mathbf E \otimes \mathbf E)$.
* `IsExtinctionSolution.oneLineage_iff`: for any rates, a solution $\mathbf E$ and a function
  $\mathbf D$ continuous on $[0, \infty)$, $\mathbf D$ solves the one-lineage equation with
  $\mathbf D(0) = \mathbf 1$ if and only if it satisfies its variation-of-constants form.
* `IsExtinctionSolution.exists_isLineageSolution`, `IsLineageSolution.eqOn`: for any rates, the
  lineage-count equations for $\mathbf D^{(m)}$, $m \ge 1$, built on a solution $\mathbf E$ of the
  extinction equation have a solution family, and two solution families agree at every level.
* `IsLineageSolution.exists_isLeftSolution`, `IsLeftSolution.eqOn`: for any rates and a solution
  family of the lineage-count equations, each left-subtree equation has a solution, and two
  solutions agree.

## Main definitions

* `Rates`, `Rates.IsValid`: the rates of a Markovian binary tree and the conditions under which they
  are rates.
* `Rates.speciation`, `Rates.extinctionField`, `Rates.lineageField`: the term
  $\mathbf B(\mathbf x \otimes \mathbf y)$ and the right-hand sides of the equations.
* `Rates.IsExtinctionSolution`, `Rates.IsLineageSolution`, `Rates.IsLeftSolution`: solutions of the
  extinction, lineage-count and left-subtree equations.
* `Rates.extinctionJacobian`, `Rates.meanMatrix`, `Rates.newtonIterate`: the Jacobian matrix of the
  extinction field, the mean matrix $(-D_0)^{-1} \mathbf B(\mathbf 1 \oplus \mathbf 1)$ and Newton's
  iteration for the extinction field from $\mathbf 0$. Its convergence, for valid rates with $-D_0$
  invertible and an irreducible mean matrix, is stated in
  `WantedExt.Biology.Phylogenetics.MarkovianBinaryTreeWanted`.
* `ReconstructedTree`, `Rates.treeProcess`, `Rates.lineageProb`, `Rates.leftLineageProb`: the
  reconstructed tree process of the model, built by the jump-hold construction, and the
  probabilities of its numbers of tips. Their equations are stated in
  `WantedExt.Biology.Phylogenetics.MarkovianBinaryTreeWanted`.

## Implementation notes

* The source writes $\mathbf B(\mathbf x \otimes \mathbf y)$ for an $n \times n^2$ matrix
  $\mathbf B$ and Kronecker products of vectors; its identities (16) and (17) (p. 10) pair the first
  factor with the continuing phase $k$ and the second with the daughter's phase $j$, and
  `Rates.speciation` writes this pairing as an explicit double sum. The extinction, one-lineage and
  lineage-count equations use only symmetric combinations of the two factors. The last term of a
  left-subtree equation is not symmetric: its first factor belongs to the continuing branch, whose
  subtree is the left subtree of the source's (26) (p. 12).
* `ReconstructedTree` is a planar binary tree with labelled tips, as
  `MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree` is, together with an empty tree: the state
  of the process once every lineage has gone extinct. The type also contains nodes with an empty
  subtree, such as `node empty empty`.
* The rates record $D_0$, $\mathbf d$ and $B$ directly. The source builds $B$ from a matrix $D_1$
  and conditional probabilities, $B_{i,jk} = (D_1)_{ik} P_{j,ik}$ (§2, p. 4), and its initial phase
  distribution enters none of the equations here.
* Not stated: the source's statements about the largest eigenvalue of
  $(-D_0)^{-1} \mathbf B(\mathbf 1 \oplus \mathbf 1)$ (p. 9).

## References

* [A. C. Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene
  trees, and their reconciliation* (not read; unverified)][soewongsono2023matrix]
-/

public section

namespace Domains.Biology.Phylogenetics.MarkovianBinaryTree

open Set Filter Topology Matrix

variable {n : ℕ}

/-- **Rates of a Markovian binary tree.** For phases $1, \dots, n$ (the elements of `Fin n`), a real
matrix $D_0 = ((D_0)_{ij})$, a real vector $\mathbf d = (d_i)$ and a real array $B = (B_{i,jk})$. In
the model a branch in phase $i$ changes to phase $j \ne i$ at rate $(D_0)_{ij}$, goes extinct at
rate $d_i$, and speciates at rate $B_{i,jk}$, after which it continues in phase $k$ while its
daughter branch starts in phase $j$. The structure records the numbers only; signs and conservation
are a separate condition.

Source: introduced here, for the rates of a Markovian binary tree of [A. C. Soewongsono et al.,
*Matrix-analytic methods for the evolution of species trees, gene trees, and their reconciliation*
(§2, the parameters $\mathbf d$, $D_0$, $D_1$, $P$ and $\mathbf B$, p. 4) (not read;
unverified)][soewongsono2023matrix], which are given there by $\mathbf d$, $D_0$, a matrix $D_1$ of
speciation rates and conditional probabilities $P_{j,ik}$ of the daughter's phase, with
$B_{i,jk} = (D_1)_{ik} P_{j,ik}$. -/
structure Rates (n : ℕ) where
  /-- The phase-change rates $(D_0)_{ij}$, $i \ne j$; the diagonal entries are not rates. -/
  D₀ : Matrix (Fin n) (Fin n) ℝ
  /-- The extinction rates $d_i$. -/
  d : Fin n → ℝ
  /-- The speciation rates $B_{i,jk}$: the branch, in phase $i$, continues in phase $k$ and its
  daughter starts in phase $j$. -/
  B : Fin n → Fin n → Fin n → ℝ

namespace Rates

/-- **Valid rates of a Markovian binary tree.** Rates $D_0$, $\mathbf d$, $B$ for the phases
$1, \dots, n$ are valid when every off-diagonal entry $(D_0)_{ij}$, $i \ne j$, every $d_i$ and every
$B_{i,jk}$ is nonnegative, and every row is conservative:
$\sum_j (D_0)_{ij} + d_i + \sum_{j,k} B_{i,jk} = 0$ for each phase $i$.

Source: introduced here, for the rates of [A. C. Soewongsono et al., *Matrix-analytic methods for
the evolution of species trees, gene trees, and their reconciliation* (§2, the generator (1), p. 4)
(not read; unverified)][soewongsono2023matrix], which are there the transition rates of a generator
of an absorbing continuous-time Markov chain with transient phases $1, \dots, n$ and absorbing
states for speciation and extinction, with $B_{i,jk} = (D_1)_{ik} P_{j,ik}$ for conditional
probabilities $P_{j,ik}$. -/
structure IsValid (M : Rates n) : Prop where
  /-- $(D_0)_{ij} \ge 0$ for $i \ne j$. -/
  offDiag_nonneg : ∀ i j, i ≠ j → 0 ≤ M.D₀ i j
  /-- $d_i \ge 0$. -/
  d_nonneg : ∀ i, 0 ≤ M.d i
  /-- $B_{i,jk} \ge 0$. -/
  B_nonneg : ∀ i j k, 0 ≤ M.B i j k
  /-- $\sum_j (D_0)_{ij} + d_i + \sum_{j,k} B_{i,jk} = 0$. -/
  rowSum_eq_zero : ∀ i, ∑ j, M.D₀ i j + M.d i + ∑ j, ∑ k, M.B i j k = 0

/-- **Speciation term of a Markovian binary tree.** For speciation rates $B_{i,jk}$ and vectors
$\mathbf x, \mathbf y$ indexed by the phases, the vector $\mathbf B(\mathbf x \otimes \mathbf y)$
with entries $\sum_{j,k} B_{i,jk} x_k y_j$: the first vector is read at the phase $k$ in which the
speciating branch continues and the second at the phase $j$ in which its daughter starts.

Source: [A. C. Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene
trees, and their reconciliation* (§3, (16) and (17), p. 10) (not read;
unverified)][soewongsono2023matrix], which write these sums as
$\mathbf B(\mathbf x \otimes \mathbf y)$. -/
def speciation (M : Rates n) (x y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, ∑ k, M.B i j k * x k * y j

-- Unfolds `speciation`.
theorem speciation_apply (M : Rates n) (x y : Fin n → ℝ) (i : Fin n) :
    M.speciation x y i = ∑ j, ∑ k, M.B i j k * x k * y j := by
  unfold speciation; rfl

/-- **Extinction field of a Markovian binary tree.** For rates $D_0$, $\mathbf d$, $B$ and a vector
$\mathbf x$ indexed by the phases, the vector
$\mathbf d + D_0 \mathbf x + \mathbf B(\mathbf x \otimes \mathbf x)$, with entries
$d_i + \sum_j (D_0)_{ij} x_j + \sum_{j,k} B_{i,jk} x_k x_j$.

Source: [A. C. Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene
trees, and their reconciliation* (§3, the right-hand side of (9), p. 9) (not read;
unverified)][soewongsono2023matrix]. -/
def extinctionField (M : Rates n) (x : Fin n → ℝ) : Fin n → ℝ :=
  M.d + M.D₀ *ᵥ x + M.speciation x x

-- Unfolds `extinctionField`.
theorem extinctionField_def (M : Rates n) (x : Fin n → ℝ) :
    M.extinctionField x = M.d + M.D₀ *ᵥ x + M.speciation x x := by
  unfold extinctionField; rfl

/-- **Solution of the extinction equation of a Markovian binary tree.** For rates $D_0$,
$\mathbf d$, $B$, a function $\mathbf E : \mathbb R \to \mathbb R^n$ solves the extinction equation
on $[0, \infty)$ when $\mathbf E(0) = \mathbf 0$ and, at every $t \ge 0$, $\mathbf E$ has derivative
$\mathbf d + D_0 \mathbf E(t) + \mathbf B(\mathbf E(t) \otimes \mathbf E(t))$ within $[0, \infty)$,
with $\mathbf B(\mathbf x \otimes \mathbf x)_i = \sum_{j,k} B_{i,jk} x_k x_j$; the derivative at $0$
is one-sided, and values at negative times are not constrained.

Source: [A. C. Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene
trees, and their reconciliation* (§3, (9) with $\mathbf E(0) = \mathbf 0$, p. 9) (not read;
unverified)][soewongsono2023matrix]. -/
def IsExtinctionSolution (M : Rates n) (E : ℝ → Fin n → ℝ) : Prop :=
  E 0 = 0 ∧ IsIntegralCurveOn E (fun _ => M.extinctionField) (Ici 0)

-- Unfolds `IsExtinctionSolution`.
theorem isExtinctionSolution_iff (M : Rates n) (E : ℝ → Fin n → ℝ) :
    M.IsExtinctionSolution E ↔
      E 0 = 0 ∧ IsIntegralCurveOn E (fun _ => M.extinctionField) (Ici 0) := by
  unfold IsExtinctionSolution; rfl

variable {M : Rates n}

private theorem contDiff_extinctionField : ContDiff ℝ 1 M.extinctionField := by
  unfold extinctionField speciation
  refine (contDiff_const.add ?_).add ?_
  · exact (Matrix.mulVecLin M.D₀).toContinuousLinearMap.contDiff
  · have hp (j : Fin n) : ContDiff ℝ 1 fun x : Fin n → ℝ => x j :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).contDiff
    exact contDiff_pi.2 fun i => ContDiff.sum fun j _ => ContDiff.sum fun k _ =>
      ((contDiff_const.mul (hp k)).mul (hp j))

-- The extinction field is locally Lipschitz.
private theorem locallyLipschitz_extinctionField : LocallyLipschitz M.extinctionField :=
  contDiff_extinctionField.locallyLipschitz

-- The extinction field is continuous.
private theorem continuous_extinctionField : Continuous M.extinctionField :=
  contDiff_extinctionField.continuous

-- For valid rates, the speciation term of vectors with nonnegative entries is nonnegative.
theorem speciation_nonneg (hM : M.IsValid) {x y : Fin n → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ M.speciation x y := fun i =>
  Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (hM.B_nonneg i j k) (hx k)) (hy j)

/-- The secant matrix of the extinction field between `z` and `y`. -/
private def secant (M : Rates n) (z y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i l => M.D₀ i l + ∑ j, M.B i j l * z j + ∑ k, M.B i l k * y k

private theorem extinctionField_sub (z y : Fin n → ℝ) :
    M.extinctionField z - M.extinctionField y = M.secant z y *ᵥ (z - y) := by
  funext i
  simp only [extinctionField, speciation, secant, Pi.sub_apply, Pi.add_apply, mulVec,
    dotProduct, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun l j => M.B i j l * z j * (z l - y l))]
  have h1 : ∀ j k, M.B i j k * z k * z j - M.B i j k * y k * y j =
      M.B i j k * z j * (z k - y k) + M.B i j k * y k * (z j - y j) := fun j k => by ring
  have h2 : ∑ j, ∑ k, M.B i j k * z k * z j - ∑ j, ∑ k, M.B i j k * y k * y j =
      ∑ j, ∑ k, M.B i j k * z j * (z k - y k) + ∑ j, ∑ k, M.B i j k * y k * (z j - y j) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => h1 j k
  have h3 : ∑ l, M.D₀ i l * z l - ∑ l, M.D₀ i l * y l = ∑ l, M.D₀ i l * (z l - y l) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h4 : ∑ k, ∑ j, M.B i k j * y j * (z k - y k) =
      ∑ j, ∑ k, M.B i j k * y k * (z j - y j) := rfl
  linear_combination h2 + h3 + h4

private theorem extinctionField_nonneg_of_eq_zero (hM : M.IsValid) {y : Fin n → ℝ}
    (hy : y ∈ Icc 0 1) {i : Fin n} (hi : y i = 0) : 0 ≤ M.extinctionField y i := by
  have h1 : 0 ≤ ∑ j, M.D₀ i j * y j := Finset.sum_nonneg fun j _ => by
    by_cases hj : i = j
    · subst hj; simp [hi]
    · exact mul_nonneg (hM.offDiag_nonneg i j hj) (hy.1 j)
  have h2 := speciation_nonneg hM hy.1 hy.1 i
  simp only [extinctionField, Pi.add_apply, Pi.zero_apply, mulVec, dotProduct] at h2 ⊢
  linarith [hM.d_nonneg i]

private theorem extinctionField_nonpos_of_eq_one (hM : M.IsValid) {y : Fin n → ℝ}
    (hy : y ∈ Icc 0 1) {i : Fin n} (hi : y i = 1) : M.extinctionField y i ≤ 0 := by
  have h1 : ∑ j, M.D₀ i j * y j ≤ ∑ j, M.D₀ i j := Finset.sum_le_sum fun j _ => by
    by_cases hj : i = j
    · subst hj; simp [hi]
    · exact mul_le_of_le_one_right (hM.offDiag_nonneg i j hj) (hy.2 j)
  have h2 : ∑ j, ∑ k, M.B i j k * y k * y j ≤ ∑ j, ∑ k, M.B i j k :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
      (mul_le_of_le_one_right (mul_nonneg (hM.B_nonneg i j k) (hy.1 k)) (hy.2 j)).trans
        (mul_le_of_le_one_right (hM.B_nonneg i j k) (hy.2 k))
  simp only [extinctionField, speciation, Pi.add_apply, mulVec, dotProduct]
  linarith [hM.rowSum_eq_zero i]

/-- **Existence for the extinction equation of a Markovian binary tree.** For valid rates $D_0$,
$\mathbf d$, $B$ (nonnegative off-diagonal $(D_0)_{ij}$, $d_i$ and $B_{i,jk}$, conservative rows),
the extinction equation
$\mathbf E' = \mathbf d + D_0 \mathbf E + \mathbf B(\mathbf E \otimes \mathbf E)$,
$\mathbf E(0) = \mathbf 0$, has a solution on $[0, \infty)$ with every entry of $\mathbf E(t)$ in
$[0, 1]$ for every $t \ge 0$. Here
$\mathbf B(\mathbf x \otimes \mathbf x)_i = \sum_{j,k} B_{i,jk} x_k x_j$.

Source: [A. C. Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene
trees, and their reconciliation* (§3, (9), p. 9) (not read; unverified)][soewongsono2023matrix],
which states that the vector of extinction probabilities solves (9); the source does not prove that
a solution exists, and the proof is derived here. -/
theorem exists_isExtinctionSolution (hM : M.IsValid) :
    ∃ E, M.IsExtinctionSolution E ∧ ∀ t ∈ Ici (0 : ℝ), E t ∈ Icc 0 1 := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc (0 : Fin n → ℝ) 1))
    locallyLipschitz_extinctionField.locallyLipschitzOn
  obtain ⟨E, hE0, hEmem, hEd⟩ := MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc
    zero_le_one hK (fun y hy i => ⟨fun h => extinctionField_nonneg_of_eq_zero hM hy h,
      fun h => extinctionField_nonpos_of_eq_one hM hy h⟩) 0 (x₀ := 0) ⟨le_rfl, zero_le_one⟩
  exact ⟨E, ⟨hE0, fun t ht => (hEd t ht).hasDerivWithinAt⟩, hEmem⟩

/-- **Uniqueness for the extinction equation of a Markovian binary tree.** For any rates $D_0$,
$\mathbf d$, $B$ (no sign or conservation condition), two solutions of the extinction equation
$\mathbf E' = \mathbf d + D_0 \mathbf E + \mathbf B(\mathbf E \otimes \mathbf E)$,
$\mathbf E(0) = \mathbf 0$, on $[0, \infty)$ agree at every $t \ge 0$. Here
$\mathbf B(\mathbf x \otimes \mathbf x)_i = \sum_{j,k} B_{i,jk} x_k x_j$.

It is a corollary of `MathlibExt.Analysis.ODE.eqOn_Ici_of_isIntegralCurveOn`.

Source: [A. C. Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene
trees, and their reconciliation* (§3, (9), p. 9) (not read; unverified)][soewongsono2023matrix],
which calls the extinction probabilities the solution of (9); the source does not prove uniqueness,
and the proof is derived here. -/
theorem IsExtinctionSolution.eqOn {E E' : ℝ → Fin n → ℝ} (hE : M.IsExtinctionSolution E)
    (hE' : M.IsExtinctionSolution E') : EqOn E E' (Ici 0) :=
  MathlibExt.Analysis.ODE.eqOn_Ici_of_isIntegralCurveOn locallyLipschitz_extinctionField hE.2
    hE'.2 (hE.1.trans hE'.1.symm)

/-- **Extinction solutions of a Markovian binary tree stay in the unit box.** For valid rates
(nonnegative off-diagonal $(D_0)_{ij}$, $d_i$ and $B_{i,jk}$, conservative rows), every solution
$\mathbf E$ of the extinction equation on $[0, \infty)$ has $0 \le E_i(t) \le 1$ for every phase $i$
and every $t \ge 0$.

Source: derived here, for the extinction equation (9) of [A. C. Soewongsono et al., *Matrix-analytic
methods for the evolution of species trees, gene trees, and their reconciliation* (§3, p. 9) (not
read; unverified)][soewongsono2023matrix], whose solution is there the vector (8) of extinction
probabilities. -/
theorem IsExtinctionSolution.mem_Icc (hM : M.IsValid) {E : ℝ → Fin n → ℝ}
    (hE : M.IsExtinctionSolution E) {t : ℝ} (ht : 0 ≤ t) : E t ∈ Icc 0 1 := by
  obtain ⟨E', hE', hmem⟩ := exists_isExtinctionSolution hM
  rw [hE.eqOn hE' ht]
  exact hmem t ht

/-- Comparison of two solutions of `x' = F(x)` with values in a box `[0, R]ⁿ`. -/
private theorem le_of_isIntegralCurveOn (hM : M.IsValid) {y z : ℝ → Fin n → ℝ} {R : ℝ}
    (hy : IsIntegralCurveOn y (fun _ => M.extinctionField) (Ici 0))
    (hz : IsIntegralCurveOn z (fun _ => M.extinctionField) (Ici 0))
    (hyb : ∀ t ∈ Ici (0 : ℝ), y t ∈ Icc 0 (fun _ => R))
    (hzb : ∀ t ∈ Ici (0 : ℝ), z t ∈ Icc 0 (fun _ => R)) (h0 : y 0 ≤ z 0) {t : ℝ}
    (ht : 0 ≤ t) : y t ≤ z t := by
  have hcont (w : ℝ → Fin n → ℝ) (hw : IsIntegralCurveOn w (fun _ => M.extinctionField) (Ici 0))
      (i : Fin n) : ContinuousOn (fun s => w s i) (Icc 0 t) :=
    ((continuous_apply i).comp_continuousOn hw.continuousOn).mono Icc_subset_Ici_self
  have hder (w : ℝ → Fin n → ℝ) (hw : IsIntegralCurveOn w (fun _ => M.extinctionField) (Ici 0))
      (s : ℝ) (hs : s ∈ Ioc 0 t) (i : Fin n) :
      HasDerivAt (fun r => w r i) (M.extinctionField (w s) i) s :=
    hasDerivAt_pi.1 ((hw s (le_of_lt hs.1)).hasDerivAt (Ici_mem_nhds hs.1)) i
  have key := CooperativeComparison.nonneg_of_mulVec_le_deriv (b := t)
    (C := ∑ i, |∑ l, |M.D₀ i l| + 2 * R * ∑ j, ∑ k, M.B i j k|)
    (fun s => M.secant (z s) (y s)) (fun s => z s - y s)
    (fun s => M.extinctionField (z s) - M.extinctionField (y s))
    (fun i => (hcont z hz i).sub (hcont y hy i))
    (fun s hs i => (hder z hz s hs i).sub (hder y hy s hs i))
    (sub_nonneg.2 h0)
    (fun s _ => (extinctionField_sub (z s) (y s)).ge)
    (fun s hs i j hij => ?_) (fun s hs i => ?_)
  · exact sub_nonneg.1 (key t ⟨ht, le_rfl⟩)
  · have hs0 : s ∈ Ici (0 : ℝ) := le_of_lt hs.1
    exact add_nonneg (add_nonneg (hM.offDiag_nonneg i j hij)
      (Finset.sum_nonneg fun l _ => mul_nonneg (hM.B_nonneg i l j) ((hzb s hs0).1 l)))
      (Finset.sum_nonneg fun k _ => mul_nonneg (hM.B_nonneg i j k) ((hyb s hs0).1 k))
  · have hs0 : s ∈ Ici (0 : ℝ) := le_of_lt hs.1
    have h1 : ∑ j, M.D₀ i j ≤ ∑ l, |M.D₀ i l| := Finset.sum_le_sum fun j _ => le_abs_self _
    have h2 : ∑ j, ∑ l, M.B i l j * z s l ≤ R * ∑ j, ∑ k, M.B i j k := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_comm R]
      exact mul_le_mul_of_nonneg_left ((hzb s hs0).2 l) (hM.B_nonneg i l j)
    have h3 : ∑ j, ∑ k, M.B i j k * y s k ≤ R * ∑ j, ∑ k, M.B i j k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [mul_comm R]
      exact mul_le_mul_of_nonneg_left ((hyb s hs0).2 k) (hM.B_nonneg i j k)
    have hrow : ∑ j, M.secant (z s) (y s) i j = ∑ j, M.D₀ i j +
        ∑ j, ∑ l, M.B i l j * z s l + ∑ j, ∑ k, M.B i j k * y s k := by
      simp only [secant, Finset.sum_add_distrib]
    calc ∑ j, M.secant (z s) (y s) i j
        ≤ ∑ l, |M.D₀ i l| + 2 * R * ∑ j, ∑ k, M.B i j k := by rw [hrow]; linarith
      _ ≤ |∑ l, |M.D₀ i l| + 2 * R * ∑ j, ∑ k, M.B i j k| := le_abs_self _
      _ ≤ _ := Finset.single_le_sum (f := fun i => |∑ l, |M.D₀ i l| + 2 * R * ∑ j, ∑ k, M.B i j k|)
          (fun i _ => abs_nonneg _) (Finset.mem_univ i)

/-- **Extinction solutions of a Markovian binary tree are nondecreasing.** For valid rates
(nonnegative off-diagonal $(D_0)_{ij}$, $d_i$ and $B_{i,jk}$, conservative rows), every solution
$\mathbf E$ of the extinction equation on $[0, \infty)$ satisfies $\mathbf E(s) \le \mathbf E(t)$,
entry by entry, whenever $0 \le s \le t$.

Source: derived here, for the extinction equation (9) of [A. C. Soewongsono et al., *Matrix-analytic
methods for the evolution of species trees, gene trees, and their reconciliation* (§3, p. 9) (not
read; unverified)][soewongsono2023matrix]. -/
theorem IsExtinctionSolution.monotoneOn (hM : M.IsValid) {E : ℝ → Fin n → ℝ}
    (hE : M.IsExtinctionSolution E) : MonotoneOn E (Ici 0) := by
  intro s hs t ht hst
  have hc : (0 : ℝ) ≤ t - s := sub_nonneg.2 hst
  have hshift : IsIntegralCurveOn (fun r => E (r + (t - s))) (fun _ => M.extinctionField)
      (Ici 0) := by
    intro r hr
    have hr' : r + (t - s) ∈ Ici (0 : ℝ) := add_nonneg hr hc
    have h := (hE.2 _ hr').scomp r
      (((hasDerivAt_id' r).add_const (t - s)).hasDerivWithinAt (s := Ici 0))
      (fun u hu => add_nonneg (mem_Ici.1 hu) hc)
    simpa only [Function.comp_def, one_smul] using h
  have := le_of_isIntegralCurveOn hM (R := 1) hE.2 hshift (fun r hr => hE.mem_Icc hM hr)
    (fun r hr => hE.mem_Icc hM (add_nonneg hr hc))
    (by simpa only [hE.1, zero_add] using (hE.mem_Icc hM hc).1) hs
  rwa [show s + (t - s) = t by ring] at this

/-- **Extinction solutions of a Markovian binary tree lie below nonnegative equilibria.** For valid
rates (nonnegative off-diagonal $(D_0)_{ij}$, $d_i$ and $B_{i,jk}$, conservative rows), every
solution $\mathbf E$ of the extinction equation on $[0, \infty)$ and every vector $\mathbf x$ with
nonnegative entries and
$\mathbf d + D_0 \mathbf x + \mathbf B(\mathbf x \otimes \mathbf x) = \mathbf 0$ satisfy
$\mathbf E(t) \le \mathbf x$, entry by entry, for every $t \ge 0$. Here
$\mathbf B(\mathbf x \otimes \mathbf x)_i = \sum_{j,k} B_{i,jk} x_k x_j$.

Source: derived here, for the extinction equation (9) of [A. C. Soewongsono et al., *Matrix-analytic
methods for the evolution of species trees, gene trees, and their reconciliation* (§3, p. 9) (not
read; unverified)][soewongsono2023matrix]. -/
theorem IsExtinctionSolution.le_of_extinctionField_eq_zero (hM : M.IsValid)
    {E : ℝ → Fin n → ℝ} (hE : M.IsExtinctionSolution E) {x : Fin n → ℝ} (hx0 : 0 ≤ x)
    (hx : M.extinctionField x = 0) {t : ℝ} (ht : 0 ≤ t) : E t ≤ x := by
  have hconst : IsIntegralCurveOn (fun _ => x) (fun _ => M.extinctionField) (Ici 0) :=
    fun r _ => by simpa only [hx] using hasDerivWithinAt_const r (Ici (0 : ℝ)) x
  have hxR (i : Fin n) : x i ≤ max 1 (∑ j, x j) :=
    (Finset.single_le_sum (fun j _ => hx0 j) (Finset.mem_univ i)).trans (le_max_right _ _)
  exact le_of_isIntegralCurveOn hM (R := max 1 (∑ j, x j)) hE.2 hconst
    (fun r hr => ⟨(hE.mem_Icc hM hr).1, fun i => ((hE.mem_Icc hM hr).2 i).trans
      (le_max_left _ _)⟩) (fun _ _ => ⟨hx0, hxR⟩) (by rw [hE.1]; exact hx0) ht

/-- **Limit of an extinction solution of a Markovian binary tree.** For valid rates (nonnegative
off-diagonal $(D_0)_{ij}$, $d_i$ and $B_{i,jk}$, conservative rows), every solution $\mathbf E$ of
the extinction equation on $[0, \infty)$ converges, as $t \to \infty$, to a vector
$\mathbf E_\infty$ that is the least nonnegative solution of
$\mathbf d + D_0 \mathbf x + \mathbf B(\mathbf x \otimes \mathbf x) = \mathbf 0$: the entries of
$\mathbf E_\infty$ are nonnegative, $\mathbf E_\infty$ solves it, and
$\mathbf E_\infty \le \mathbf x$, entry by entry, for every solution $\mathbf x$ with nonnegative
entries. Here $\mathbf B(\mathbf x \otimes \mathbf x)_i = \sum_{j,k} B_{i,jk} x_k x_j$.

Source: [A. C. Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene
trees, and their reconciliation* (§3, (10), p. 9) (not read; unverified)][soewongsono2023matrix],
which states the minimality for the form (10) of this equation, which involves $(-D_0)^{-1}$, citing
an earlier work; the source does not prove it, and the proof is derived here. -/
theorem IsExtinctionSolution.exists_tendsto_isLeast (hM : M.IsValid) {E : ℝ → Fin n → ℝ}
    (hE : M.IsExtinctionSolution E) :
    ∃ L, Tendsto E atTop (𝓝 L) ∧ IsLeast {x | 0 ≤ x ∧ M.extinctionField x = 0} L := by
  set f : ℝ → Fin n → ℝ := fun t => E (max t 0)
  have hf : Monotone f := fun s t hst =>
    hE.monotoneOn hM (le_max_right s 0) (le_max_right t 0) (max_le_max hst le_rfl)
  have hbdd : BddAbove (range f) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; exact (hE.mem_Icc hM (le_max_right t 0)).2⟩
  have hEf : f =ᶠ[atTop] E := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [f, max_eq_left ht]
  have hEL : Tendsto E atTop (𝓝 (⨆ t, f t)) := (tendsto_atTop_ciSup hf hbdd).congr' hEf
  refine ⟨_, hEL, ⟨⟨ge_of_tendsto hEL ?_, ?_⟩, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hE.mem_Icc hM ht).1
  · exact MathlibExt.Analysis.ODE.apply_eq_zero_of_tendsto hE.2
      continuous_extinctionField.continuousAt hEL
  · rintro x ⟨hx0, hx⟩
    refine le_of_tendsto hEL ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact hE.le_of_extinctionField_eq_zero hM hx0 hx ht

private theorem eq_fixedPoint_iff (hD : IsUnit (-M.D₀)) (x : Fin n → ℝ) :
    x = (-M.D₀)⁻¹ *ᵥ M.d + (-M.D₀)⁻¹ *ᵥ M.speciation x x ↔ M.extinctionField x = 0 := by
  have hdet : IsUnit (-M.D₀).det := (Matrix.isUnit_iff_isUnit_det _).1 hD
  rw [← Matrix.mulVec_add]
  constructor
  · intro h
    have h' : (-M.D₀) *ᵥ x = M.d + M.speciation x x := by
      conv_lhs => rw [h]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    rw [Matrix.neg_mulVec] at h'
    simp only [extinctionField]
    linear_combination -h'
  · intro h
    have h' : (-M.D₀) *ᵥ x = M.d + M.speciation x x := by
      rw [Matrix.neg_mulVec]
      simp only [extinctionField] at h
      linear_combination -h
    rw [← h', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- **Ultimate extinction vector of a Markovian binary tree as a least fixed point.** For valid
rates (nonnegative off-diagonal $(D_0)_{ij}$, $d_i$ and $B_{i,jk}$, conservative rows) with $-D_0$
invertible, every solution $\mathbf E$ of the extinction equation on $[0, \infty)$ converges, as
$t \to \infty$, to the least solution with nonnegative entries of
$\mathbf x = (-D_0)^{-1} \mathbf d + (-D_0)^{-1} \mathbf B(\mathbf x \otimes \mathbf x)$, least
entry by entry. Here $\mathbf B(\mathbf x \otimes \mathbf x)_i = \sum_{j,k} B_{i,jk} x_k x_j$.

Invertibility of $-D_0$ is assumed because the fixed-point equation is written with $(-D_0)^{-1}$.

Source: [A. C. Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene
trees, and their reconciliation* (§3, (10), p. 9) (not read; unverified)][soewongsono2023matrix],
which states it citing an earlier work; the source does not prove it, and the proof is derived
here. -/
theorem IsExtinctionSolution.exists_tendsto_isLeast_fixedPoint (hM : M.IsValid)
    {E : ℝ → Fin n → ℝ} (hE : M.IsExtinctionSolution E) (hD : IsUnit (-M.D₀)) :
    ∃ L, Tendsto E atTop (𝓝 L) ∧
      IsLeast {x | 0 ≤ x ∧ x = (-M.D₀)⁻¹ *ᵥ M.d + (-M.D₀)⁻¹ *ᵥ M.speciation x x} L := by
  obtain ⟨L, hL, hleast⟩ := hE.exists_tendsto_isLeast hM
  refine ⟨L, hL, ?_⟩
  have hset : {x | 0 ≤ x ∧ x = (-M.D₀)⁻¹ *ᵥ M.d + (-M.D₀)⁻¹ *ᵥ M.speciation x x} =
      {x | 0 ≤ x ∧ M.extinctionField x = 0} := by
    ext x
    simp only [mem_ofPred_eq, eq_fixedPoint_iff hD]
  rw [hset]
  exact hleast

/-- **Jacobian matrix of the extinction field of a Markovian binary tree.** For rates $D_0$,
$\mathbf d$, $B$ and a vector $\mathbf x$ indexed by the phases, the matrix with entries
$(D_0)_{il} + \sum_j B_{i,jl} x_j + \sum_k B_{i,lk} x_k$, the derivative at $\mathbf x$ of
$\mathbf y \mapsto \mathbf d + D_0 \mathbf y + \mathbf B(\mathbf y \otimes \mathbf y)$, where
$\mathbf B(\mathbf y \otimes \mathbf y)_i = \sum_{j,k} B_{i,jk} y_k y_j$.

Source: introduced here, for the extinction equation (9) of [A. C. Soewongsono et al.,
*Matrix-analytic methods for the evolution of species trees, gene trees, and their reconciliation*
(§3, p. 9) (not read; unverified)][soewongsono2023matrix]. -/
def extinctionJacobian (M : Rates n) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i l => M.D₀ i l + ∑ j, M.B i j l * x j + ∑ k, M.B i l k * x k

-- Unfolds `extinctionJacobian`.
theorem extinctionJacobian_apply (M : Rates n) (x : Fin n → ℝ) (i l : Fin n) :
    M.extinctionJacobian x i l = M.D₀ i l + ∑ j, M.B i j l * x j + ∑ k, M.B i l k * x k := by
  unfold extinctionJacobian; rfl

/-- **Mean matrix of a Markovian binary tree.** For rates $D_0$, $\mathbf d$, $B$, the matrix
$(-D_0)^{-1} \mathbf B(\mathbf 1 \oplus \mathbf 1)$, where $\mathbf B(\mathbf 1 \oplus \mathbf 1)$
is the matrix with entries $\sum_j B_{i,jl} + \sum_k B_{i,lk}$ and the inverse of a singular matrix
is read as $0$.

Source: [A. C. Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene
trees, and their reconciliation* (§3, the matrix
$(-D_0)^{-1} \mathbf B(\mathbf 1 \oplus \mathbf 1)$, p. 9) (not read;
unverified)][soewongsono2023matrix]. -/
noncomputable def meanMatrix (M : Rates n) : Matrix (Fin n) (Fin n) ℝ :=
  (-M.D₀)⁻¹ * Matrix.of fun i l => ∑ j, M.B i j l + ∑ k, M.B i l k

-- Unfolds `meanMatrix`.
theorem meanMatrix_def (M : Rates n) :
    M.meanMatrix = (-M.D₀)⁻¹ * Matrix.of fun i l => ∑ j, M.B i j l + ∑ k, M.B i l k := by
  unfold meanMatrix; rfl

/-- **Newton iterates for the extinction equation of a Markovian binary tree.** For rates $D_0$,
$\mathbf d$, $B$, the sequence of vectors $\mathbf E_k$ with $\mathbf E_0 = \mathbf 0$ and

$$\mathbf E_{k+1} = \mathbf E_k - J(\mathbf E_k)^{-1} (\mathbf d + D_0 \mathbf E_k +
\mathbf B(\mathbf E_k \otimes \mathbf E_k)),$$

where $J(\mathbf x)$ is the Jacobian matrix of the extinction field at $\mathbf x$,
$\mathbf B(\mathbf x \otimes \mathbf x)_i = \sum_{j,k} B_{i,jk} x_k x_j$, and the inverse of a
singular matrix is read as $0$, so that a singular Jacobian leaves the iterate unchanged.

Source: introduced here, for Newton's method from $\mathbf E_0 = \mathbf 0$ for (10) in [A. C.
Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene trees, and
their reconciliation* (§3, p. 9) (not read; unverified)][soewongsono2023matrix]. -/
noncomputable def newtonIterate (M : Rates n) : ℕ → Fin n → ℝ
  | 0 => 0
  | k + 1 => newtonIterate M k -
      (M.extinctionJacobian (newtonIterate M k))⁻¹ *ᵥ M.extinctionField (newtonIterate M k)

-- The Newton iteration starts at `0`.
theorem newtonIterate_zero (M : Rates n) : M.newtonIterate 0 = 0 := by
  simp only [newtonIterate]

-- One Newton step.
theorem newtonIterate_succ (M : Rates n) (k : ℕ) :
    M.newtonIterate (k + 1) = M.newtonIterate k -
      (M.extinctionJacobian (M.newtonIterate k))⁻¹ *ᵥ M.extinctionField (M.newtonIterate k) := by
  simp only [newtonIterate]

/-! ### The lineage-count systems -/

/-- **Right-hand side of the lineage-count equations of a Markovian binary tree.** For rates $D_0$,
$\mathbf d$, $B$, vectors $\mathbf D^{(0)}, \mathbf D^{(1)}, \dots$ indexed by the phases and
$m \in \mathbb N$, the vector

$$D_0 \mathbf D^{(m)} + \mathbf B(\mathbf D^{(0)} \otimes \mathbf D^{(m)} +
\mathbf D^{(m)} \otimes \mathbf D^{(0)}) +
\sum_{l=1}^{m-1} \mathbf B(\mathbf D^{(l)} \otimes \mathbf D^{(m-l)}),$$

with $\mathbf B(\mathbf x \otimes \mathbf y)_i = \sum_{j,k} B_{i,jk} x_k y_j$; the sum is empty for
$m \le 1$.

Source: [A. C. Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene
trees, and their reconciliation* (§3, the right-hand sides of (13) in Lemma 1, p. 10, for $m = 1$,
and of (25) in Lemma 2, p. 12) (not read; unverified)][soewongsono2023matrix]. -/
def lineageField (M : Rates n) (D : ℕ → Fin n → ℝ) (m : ℕ) : Fin n → ℝ :=
  M.D₀ *ᵥ D m + (M.speciation (D 0) (D m) + M.speciation (D m) (D 0)) +
    ∑ l ∈ Finset.Ioo 0 m, M.speciation (D l) (D (m - l))

-- Unfolds `lineageField`.
theorem lineageField_def (M : Rates n) (D : ℕ → Fin n → ℝ) (m : ℕ) :
    M.lineageField D m = M.D₀ *ᵥ D m + (M.speciation (D 0) (D m) + M.speciation (D m) (D 0)) +
      ∑ l ∈ Finset.Ioo 0 m, M.speciation (D l) (D (m - l)) := by
  unfold lineageField; rfl

/-- **Solution of the lineage-count equations of a Markovian binary tree.** For rates $D_0$,
$\mathbf d$, $B$, a family $(\mathbf D^{(m)})_{m \in \mathbb N}$ of functions
$\mathbb R \to \mathbb R^n$ solves the lineage-count equations on $[0, \infty)$ when
$\mathbf D^{(0)}$ solves the extinction equation
$\mathbf E' = \mathbf d + D_0 \mathbf E + \mathbf B(\mathbf E \otimes \mathbf E)$,
$\mathbf E(0) = \mathbf 0$, on $[0, \infty)$ and, for every $m \ge 1$, $\mathbf D^{(m)}(0)$ is the
all-ones vector $\mathbf 1$ for $m = 1$ and $\mathbf 0$ otherwise, and at every $t \ge 0$ the
function $\mathbf D^{(m)}$ has derivative

$$D_0 \mathbf D^{(m)}(t) + \mathbf B(\mathbf D^{(0)}(t) \otimes \mathbf D^{(m)}(t) +
\mathbf D^{(m)}(t) \otimes \mathbf D^{(0)}(t)) +
\sum_{l=1}^{m-1} \mathbf B(\mathbf D^{(l)}(t) \otimes \mathbf D^{(m-l)}(t))$$

within $[0, \infty)$, with $\mathbf B(\mathbf x \otimes \mathbf y)_i = \sum_{j,k} B_{i,jk} x_k y_j$.
Derivatives at $0$ are one-sided, and values at negative times are not constrained.

Source: [A. C. Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene
trees, and their reconciliation* (§3, (9), p. 9, with $\mathbf D^{(0)} = \mathbf E$ as on p. 11;
Lemma 1, (13) with $\mathbf D^{(1)}(0) = \mathbf 1$, p. 10; Lemma 2, (25) with its initial
condition, p. 12) (not read; unverified)][soewongsono2023matrix]. -/
def IsLineageSolution (M : Rates n) (D : ℕ → ℝ → Fin n → ℝ) : Prop :=
  M.IsExtinctionSolution (D 0) ∧ ∀ m, 1 ≤ m → D m 0 = (if m = 1 then 1 else 0) ∧
    ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (D m) (M.lineageField (fun l => D l t) m) (Ici 0) t

-- Unfolds `IsLineageSolution`.
theorem isLineageSolution_iff (M : Rates n) (D : ℕ → ℝ → Fin n → ℝ) :
    M.IsLineageSolution D ↔ M.IsExtinctionSolution (D 0) ∧ ∀ m, 1 ≤ m →
      D m 0 = (if m = 1 then 1 else 0) ∧
        ∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt (D m) (M.lineageField (fun l => D l t) m) (Ici 0) t := by
  unfold IsLineageSolution; rfl

/-- **Solution of a left-subtree equation of a Markovian binary tree.** For rates $D_0$,
$\mathbf d$, $B$, a family $(\mathbf D^{(m)})_{m \in \mathbb N}$ of functions
$\mathbb R \to \mathbb R^n$ and $n_L, m \in \mathbb N$, a function
$\mathbf L : \mathbb R \to \mathbb R^n$ solves the left-subtree equation of $(n_L, m)$ on
$[0, \infty)$ when $\mathbf L(0) = \mathbf 0$ and at every $t \ge 0$ the function $\mathbf L$ has
derivative

$$D_0 \mathbf L(t) + \mathbf B(\mathbf D^{(0)}(t) \otimes \mathbf L(t) +
\mathbf L(t) \otimes \mathbf D^{(0)}(t)) +
\mathbf B(\mathbf D^{(n_L)}(t) \otimes \mathbf D^{(m - n_L)}(t))$$

within $[0, \infty)$, with $\mathbf B(\mathbf x \otimes \mathbf y)_i = \sum_{j,k} B_{i,jk} x_k y_j$
and $m - n_L$ read as $0$ when $n_L > m$. The derivative at $0$ is one-sided, and values at negative
times are not constrained.

Source: [A. C. Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene
trees, and their reconciliation* (§3, Lemma 2, (26) with $\mathbf D^{(n_L, n)}(0) = \mathbf 0$,
p. 12) (not read; unverified)][soewongsono2023matrix], stated there for $n \ge 2$ lineages (the $m$
here) and $n_L = 1, \dots, n - 1$. -/
def IsLeftSolution (M : Rates n) (D : ℕ → ℝ → Fin n → ℝ) (nL m : ℕ) (L : ℝ → Fin n → ℝ) :
    Prop :=
  L 0 = 0 ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt L (M.D₀ *ᵥ L t +
    (M.speciation (D 0 t) (L t) + M.speciation (L t) (D 0 t)) +
      M.speciation (D nL t) (D (m - nL) t)) (Ici 0) t

-- Unfolds `IsLeftSolution`.
theorem isLeftSolution_iff (M : Rates n) (D : ℕ → ℝ → Fin n → ℝ) (nL m : ℕ) (L : ℝ → Fin n → ℝ) :
    M.IsLeftSolution D nL m L ↔ L 0 = 0 ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt L (M.D₀ *ᵥ L t +
      (M.speciation (D 0 t) (L t) + M.speciation (L t) (D 0 t)) +
        M.speciation (D nL t) (D (m - nL) t)) (Ici 0) t := by
  unfold IsLeftSolution; rfl

private theorem secant_mulVec (e y : Fin n → ℝ) :
    M.secant e e *ᵥ y = M.D₀ *ᵥ y + (M.speciation e y + M.speciation y e) := by
  funext i
  simp only [secant, speciation, mulVec, dotProduct, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul]
  rw [add_assoc, add_comm (∑ x, ∑ j, M.B i j x * e j * y x)]
  congr 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private theorem continuousOn_secant {E : ℝ → Fin n → ℝ} (hE : ContinuousOn E (Ici 0)) :
    ContinuousOn (fun t => M.secant (E t) (E t)) (Ici 0) := by
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun l => ?_
  simp only [secant]
  exact (continuousOn_const.add (continuousOn_finsetSum _ fun j _ =>
    continuousOn_const.mul ((continuous_apply j).comp_continuousOn hE))).add
    (continuousOn_finsetSum _ fun k _ =>
      continuousOn_const.mul ((continuous_apply k).comp_continuousOn hE))

private theorem continuousOn_speciation {x y : ℝ → Fin n → ℝ} (hx : ContinuousOn x (Ici 0))
    (hy : ContinuousOn y (Ici 0)) :
    ContinuousOn (fun t => M.speciation (x t) (y t)) (Ici 0) := by
  refine continuousOn_pi.2 fun i => ?_
  simp only [speciation]
  exact continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun k _ =>
    (continuousOn_const.mul ((continuous_apply k).comp_continuousOn hx)).mul
      ((continuous_apply j).comp_continuousOn hy)

private theorem exists_forward_linear (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (g : ℝ → Fin n → ℝ)
    (hA : ContinuousOn A (Ici 0)) (hg : ContinuousOn g (Ici 0)) (y₀ : Fin n → ℝ) :
    ∃ y : ℝ → Fin n → ℝ, y 0 = y₀ ∧
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (A t *ᵥ y t + g t) (Ici 0) t := by
  have hc : Continuous fun t : ℝ => max t 0 := continuous_id.max continuous_const
  have hcm (t : ℝ) : max t 0 ∈ Ici (0 : ℝ) := le_max_right t 0
  obtain ⟨X, -, -, -, sol⟩ :=
    MathlibExt.Analysis.ODE.TimeVaryingVariationOfConstants.exists_variationOfConstants
      (fun t => A (max t 0)) (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (fun t => g (max t 0))
      (hA.comp_continuous hc hcm) continuous_const (hg.comp_continuous hc hcm) 0
  obtain ⟨hy0, hyd, -⟩ := sol y₀
  refine ⟨_, hy0, fun t ht => ?_⟩
  have h := (hyd t).hasDerivWithinAt (s := Ici 0)
  simpa only [max_eq_left (mem_Ici.1 ht), Matrix.one_mulVec] using h

private theorem eqOn_forward_linear {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {g : ℝ → Fin n → ℝ}
    (hA : ContinuousOn A (Ici 0)) (hg : ContinuousOn g (Ici 0)) {y z : ℝ → Fin n → ℝ}
    (hy : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (A t *ᵥ y t + g t) (Ici 0) t)
    (hz : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (A t *ᵥ z t + g t) (Ici 0) t)
    (h0 : y 0 = z 0) : EqOn y z (Ici 0) := by
  intro T hT
  obtain ⟨X, -, -, -, sol⟩ :=
    MathlibExt.Analysis.ODE.TimeVaryingVariationOfConstants.exists_variationOfConstants_on_Icc
      A (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) g (a := 0) (b := T) ⟨le_rfl, hT⟩
      (hA.mono Icc_subset_Ici_self) continuousOn_const (hg.mono Icc_subset_Ici_self)
  obtain ⟨-, -, huniq⟩ := sol (y 0)
  have hT' : T ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  have h1 := huniq y rfl (fun t ht => by
    simpa only [Matrix.one_mulVec] using (hy t ht.1).mono Icc_subset_Ici_self) hT'
  have h2 := huniq z h0.symm (fun t ht => by
    simpa only [Matrix.one_mulVec] using (hz t ht.1).mono Icc_subset_Ici_self) hT'
  exact h1.trans h2.symm

open Classical in
/-- A chosen forward solution of `y' = A(t) y + g(t)` from `y₀`, or `0` for discontinuous data. -/
private noncomputable def solveLinear (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (g : ℝ → Fin n → ℝ)
    (y₀ : Fin n → ℝ) : ℝ → Fin n → ℝ :=
  if h : ContinuousOn A (Ici 0) ∧ ContinuousOn g (Ici 0) then
    (exists_forward_linear A g h.1 h.2 y₀).choose
  else 0

private theorem solveLinear_spec {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {g : ℝ → Fin n → ℝ}
    (hA : ContinuousOn A (Ici 0)) (hg : ContinuousOn g (Ici 0)) (y₀ : Fin n → ℝ) :
    solveLinear A g y₀ 0 = y₀ ∧ ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (solveLinear A g y₀) (A t *ᵥ solveLinear A g y₀ t + g t) (Ici 0) t := by
  rw [solveLinear, dite_eq_left ⟨hA, hg⟩]
  exact (exists_forward_linear A g hA hg y₀).choose_spec

/-- The first `m + 1` lineage-count vectors, built level by level from `E`. -/
private noncomputable def lineageFamily (M : Rates n) (E : ℝ → Fin n → ℝ) :
    ℕ → ℕ → ℝ → Fin n → ℝ
  | 0 => fun _ => E
  | m + 1 => Function.update (lineageFamily M E m) (m + 1)
      (solveLinear (fun t => M.secant (E t) (E t))
        (fun t => ∑ l ∈ Finset.Ioo 0 (m + 1),
          M.speciation (lineageFamily M E m l t) (lineageFamily M E m (m + 1 - l) t))
        (if m + 1 = 1 then 1 else 0))

private theorem lineageFamily_of_le (E : ℝ → Fin n → ℝ) :
    ∀ m l, l ≤ m → lineageFamily M E m l = lineageFamily M E l l
  | 0, l, h => by rw [Nat.le_zero.1 h]
  | m + 1, l, h => by
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · rw [lineageFamily, Function.update_of_ne (Nat.ne_of_lt h),
        lineageFamily_of_le E m l (Nat.lt_succ_iff.1 h)]
    · rfl

/-- **Existence for the lineage-count equations of a Markovian binary tree.** For any rates $D_0$,
$\mathbf d$, $B$ and any solution $\mathbf E$ of the extinction equation on $[0, \infty)$, there is
a family $(\mathbf D^{(m)})_{m \in \mathbb N}$ solving the lineage-count equations on $[0, \infty)$
with $\mathbf D^{(0)} = \mathbf E$.

Source: [A. C. Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene
trees, and their reconciliation* (§3, Lemma 1, (13), p. 10, and Lemma 2, (25), p. 12) (not read;
unverified)][soewongsono2023matrix], which states that the lineage-count probabilities (22) solve
these equations; the source does not prove that solutions exist for arbitrary rates, and the proof
is derived here. -/
theorem IsExtinctionSolution.exists_isLineageSolution {E : ℝ → Fin n → ℝ}
    (hE : M.IsExtinctionSolution E) : ∃ D : ℕ → ℝ → Fin n → ℝ, D 0 = E ∧ M.IsLineageSolution D := by
  set D : ℕ → ℝ → Fin n → ℝ := fun k => lineageFamily M E k k with hDdef
  have hEc : ContinuousOn E (Ici 0) := hE.2.continuousOn
  have hA := continuousOn_secant (M := M) hEc
  have hD0 : D 0 = E := rfl
  have key (k : ℕ) : ContinuousOn (D k) (Ici 0) ∧ (1 ≤ k → D k 0 = (if k = 1 then 1 else 0) ∧
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (D k) (M.lineageField (fun l => D l t) k) (Ici 0) t) := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases k with _ | m
      · exact ⟨hEc, fun h => absurd h (by norm_num)⟩
      · have hlow (l : ℕ) (hl : l ∈ Finset.Ioo 0 (m + 1)) :
            lineageFamily M E m l = D l ∧ lineageFamily M E m (m + 1 - l) = D (m + 1 - l) := by
          obtain ⟨hl0, hl1⟩ := Finset.mem_Ioo.1 hl
          exact ⟨lineageFamily_of_le E m l (by omega), lineageFamily_of_le E m _ (by omega)⟩
        have hg : ContinuousOn (fun t => ∑ l ∈ Finset.Ioo 0 (m + 1),
            M.speciation (lineageFamily M E m l t) (lineageFamily M E m (m + 1 - l) t)) (Ici 0) :=
          continuousOn_finsetSum _ fun l hl => by
            obtain ⟨hl0, hl1⟩ := Finset.mem_Ioo.1 hl
            rw [(hlow l hl).1, (hlow l hl).2]
            exact continuousOn_speciation (ih l hl1).1 (ih _ (by omega)).1
        obtain ⟨h0, hd⟩ := solveLinear_spec hA hg (if m + 1 = 1 then 1 else 0)
        have hDm : D (m + 1) = solveLinear (fun t => M.secant (E t) (E t))
            (fun t => ∑ l ∈ Finset.Ioo 0 (m + 1),
              M.speciation (lineageFamily M E m l t) (lineageFamily M E m (m + 1 - l) t))
            (if m + 1 = 1 then 1 else 0) := by
          simp only [hDdef, lineageFamily, Function.update_self]
        rw [hDm]
        refine ⟨fun t ht => (hd t ht).continuousWithinAt, fun _ => ⟨h0, fun t ht => ?_⟩⟩
        convert hd t ht using 1
        rw [← hDm, secant_mulVec]
        simp only [lineageField, hD0]
        congr 1
        exact Finset.sum_congr rfl fun l hl => by rw [(hlow l hl).1, (hlow l hl).2]
  exact ⟨D, hD0, hE, fun m hm => (key m).2 hm⟩

-- Each level of a solution family of the lineage-count equations is continuous on `[0, ∞)`.
theorem IsLineageSolution.continuousOn {D : ℕ → ℝ → Fin n → ℝ} (hD : M.IsLineageSolution D)
    (k : ℕ) : ContinuousOn (D k) (Ici 0) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact hD.1.2.continuousOn
  · exact fun t ht => ((hD.2 k hk).2 t ht).continuousWithinAt

/-- **Uniqueness for the lineage-count equations of a Markovian binary tree.** For any rates $D_0$,
$\mathbf d$, $B$, two families solving the lineage-count equations on $[0, \infty)$ agree at every
level $m$ and every $t \ge 0$.

Source: [A. C. Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene
trees, and their reconciliation* (§3, Lemma 1, p. 10, and Lemma 2, p. 12) (not read;
unverified)][soewongsono2023matrix], which calls the lineage-count probabilities the solution of
(13) and (25); the source does not prove uniqueness, and the proof is derived here. -/
theorem IsLineageSolution.eqOn {D D' : ℕ → ℝ → Fin n → ℝ} (hD : M.IsLineageSolution D)
    (hD' : M.IsLineageSolution D') (m : ℕ) : EqOn (D m) (D' m) (Ici 0) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact hD.1.eqOn hD'.1
    · obtain ⟨hD0, hDd⟩ := hD.2 m hm
      obtain ⟨hD'0, hD'd⟩ := hD'.2 m hm
      refine eqOn_forward_linear (A := fun t => M.secant (D 0 t) (D 0 t))
        (g := fun t => ∑ l ∈ Finset.Ioo 0 m, M.speciation (D l t) (D (m - l) t))
        (continuousOn_secant (hD.continuousOn 0))
        (continuousOn_finsetSum _ fun l _ =>
          continuousOn_speciation (hD.continuousOn l) (hD.continuousOn (m - l)))
        (fun t ht => ?_) (fun t ht => ?_) (hD0.trans hD'0.symm)
      · convert hDd t ht using 1
        rw [secant_mulVec]
        rfl
      · convert hD'd t ht using 1
        have e0 : D' 0 t = D 0 t := (ih 0 hm ht).symm
        rw [secant_mulVec]
        simp only [lineageField, e0]
        congr 1
        refine Finset.sum_congr rfl fun l hl => ?_
        obtain ⟨hl0, hl1⟩ := Finset.mem_Ioo.1 hl
        rw [ih l hl1 ht, ih (m - l) (by omega) ht]

/-- **Existence for the left-subtree equations of a Markovian binary tree.** For any rates $D_0$,
$\mathbf d$, $B$, any family solving the lineage-count equations on $[0, \infty)$ and any
$n_L, m \in \mathbb N$, the left-subtree equation of $(n_L, m)$ has a solution on $[0, \infty)$.

It is a corollary of
`MathlibExt.Analysis.ODE.TimeVaryingVariationOfConstants.exists_variationOfConstants`.

Source: [A. C. Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene
trees, and their reconciliation* (§3, Lemma 2, (26), p. 12) (not read;
unverified)][soewongsono2023matrix], which states that the left-subtree probabilities (24) solve
(26) for $n \ge 2$ lineages (the $m$ here) and $n_L = 1, \dots, n - 1$; the source does not prove
that solutions exist for arbitrary rates, and the proof is derived here. -/
theorem IsLineageSolution.exists_isLeftSolution {D : ℕ → ℝ → Fin n → ℝ}
    (hD : M.IsLineageSolution D) (nL m : ℕ) : ∃ L, M.IsLeftSolution D nL m L := by
  obtain ⟨L, hL0, hLd⟩ := exists_forward_linear (fun t => M.secant (D 0 t) (D 0 t))
    (fun t => M.speciation (D nL t) (D (m - nL) t)) (continuousOn_secant (hD.continuousOn 0))
    (continuousOn_speciation (hD.continuousOn nL) (hD.continuousOn (m - nL))) 0
  refine ⟨L, hL0, fun t ht => ?_⟩
  convert hLd t ht using 1
  rw [secant_mulVec]

/-- **Uniqueness for the left-subtree equations of a Markovian binary tree.** For any rates $D_0$,
$\mathbf d$, $B$, any family solving the lineage-count equations on $[0, \infty)$ and any
$n_L, m \in \mathbb N$, two solutions of the left-subtree equation of $(n_L, m)$ on $[0, \infty)$
agree at every $t \ge 0$.

It is a corollary of
`MathlibExt.Analysis.ODE.TimeVaryingVariationOfConstants.exists_variationOfConstants_on_Icc`.

Source: [A. C. Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene
trees, and their reconciliation* (§3, Lemma 2, (26), p. 12) (not read;
unverified)][soewongsono2023matrix], which calls the left-subtree probabilities the solution of
(26); the source does not prove uniqueness, and the proof is derived here. -/
theorem IsLeftSolution.eqOn {D : ℕ → ℝ → Fin n → ℝ} {nL m : ℕ} {L L' : ℝ → Fin n → ℝ}
    (hD : M.IsLineageSolution D) (hL : M.IsLeftSolution D nL m L)
    (hL' : M.IsLeftSolution D nL m L') : EqOn L L' (Ici 0) :=
  eqOn_forward_linear (A := fun t => M.secant (D 0 t) (D 0 t))
    (g := fun t => M.speciation (D nL t) (D (m - nL) t))
    (continuousOn_secant (hD.continuousOn 0))
    (continuousOn_speciation (hD.continuousOn nL) (hD.continuousOn (m - nL)))
    (fun t ht => by convert hL.2 t ht using 1; rw [secant_mulVec])
    (fun t ht => by convert hL'.2 t ht using 1; rw [secant_mulVec]) (hL.1.trans hL'.1.symm)

/-- **Variation-of-constants form of the one-lineage equation of a Markovian binary tree.** For any
rates $D_0$, $\mathbf d$, $B$, a solution $\mathbf E$ of the extinction equation on $[0, \infty)$
and a function $\mathbf D : \mathbb R \to \mathbb R^n$ continuous on $[0, \infty)$, the following
are equivalent. First, $\mathbf D(0) = \mathbf 1$ (the all-ones vector) and, at every $t \ge 0$,
$\mathbf D$ has derivative

$$D_0 \mathbf D(t) + \mathbf B(\mathbf E(t) \otimes \mathbf D(t) +
\mathbf D(t) \otimes \mathbf E(t))$$

within $[0, \infty)$, one-sided at $0$. Second, for every $t \ge 0$,

$$\mathbf D(t) = e^{t D_0} \mathbf 1 + \int_0^t e^{(t-u) D_0}
\mathbf B(\mathbf E(u) \otimes \mathbf D(u) + \mathbf D(u) \otimes \mathbf E(u))\, du,$$

where $e^{s D_0}$ is the matrix exponential and
$\mathbf B(\mathbf x \otimes \mathbf y)_i = \sum_{j,k} B_{i,jk} x_k y_j$.

Continuity of $\mathbf D$ on $[0, \infty)$ is assumed so that the integral is that of a continuous
function; every solution of the differential form is continuous there.

Source: [A. C. Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene
trees, and their reconciliation* (§3, Lemma 1, (13) and (14), p. 10) (not read;
unverified)][soewongsono2023matrix], which states (13) and (14) for the one-lineage probabilities;
the source does not prove their equivalence for continuous functions, and the proof is derived
here. -/
theorem IsExtinctionSolution.oneLineage_iff {E y : ℝ → Fin n → ℝ}
    (hE : M.IsExtinctionSolution E) (hy : ContinuousOn y (Ici 0)) :
    (y 0 = 1 ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y
      (M.D₀ *ᵥ y t + (M.speciation (E t) (y t) + M.speciation (y t) (E t))) (Ici 0) t) ↔
    ∀ t ∈ Ici (0 : ℝ), y t = NormedSpace.exp (t • M.D₀) *ᵥ 1 +
      ∫ u in (0 : ℝ)..t, NormedSpace.exp ((t - u) • M.D₀) *ᵥ
        (M.speciation (E u) (y u) + M.speciation (y u) (E u)) := by
  set A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' M.D₀)
  have hA (v : Fin n → ℝ) : A v = M.D₀ *ᵥ v := by
    simp only [A, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
  have hexp (s : ℝ) (v : Fin n → ℝ) :
      NormedSpace.exp (s • A) v = NormedSpace.exp (s • M.D₀) *ᵥ v :=
    Matrix.exp_to_clm M.D₀ s v
  set b : ℝ → Fin n → ℝ := fun u => M.speciation (E u) (y u) + M.speciation (y u) (E u)
    with hbdef
  have hEc : ContinuousOn E (Ici 0) := hE.2.continuousOn
  have hb : ContinuousOn b (Ici 0) :=
    (continuousOn_speciation hEc hy).add (continuousOn_speciation hy hEc)
  constructor
  · rintro ⟨h0, hd⟩ t ht
    have h := MathlibExt.Analysis.ODE.ForwardLinear.forward_duhamel_eqOn A hb 1 h0 hy
      (fun s hs => by simpa only [hA] using (hd s hs).mono (Ici_subset_Ici.2 hs)) ht
    rw [h]
    simp only [hexp]
    rfl
  · intro h
    have hc : Continuous fun t : ℝ => max t 0 := continuous_id.max continuous_const
    obtain ⟨x, hx0, hxf, hxd, -⟩ :=
      MathlibExt.Analysis.ODE.DuhamelWanted.duhamel_variation_of_constants A
        (fun u => b (max u 0)) 0 1 (hb.comp_continuous hc fun u => le_max_right u 0)
    have heq : EqOn y x (Ici 0) := by
      intro t ht
      rw [h t ht, hxf t, sub_zero, hexp]
      congr 1
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le (mem_Ici.1 ht)] at hu
      simp only [max_eq_left hu.1, hexp]
      rfl
    refine ⟨(heq (le_refl (0 : ℝ))).trans hx0, fun t ht => ?_⟩
    have hd := ((hxd t).hasDerivWithinAt (s := Ici 0)).congr (fun s hs => heq hs) (heq ht)
    rwa [← heq ht, hA, max_eq_left (mem_Ici.1 ht)] at hd

/-- **Extinction and lineage-count equations of a Markovian binary tree.** Let $D_0$, $\mathbf d$,
$B$ be valid rates: nonnegative off-diagonal $(D_0)_{ij}$, $d_i$ and $B_{i,jk}$, and conservative
rows $\sum_j (D_0)_{ij} + d_i + \sum_{j,k} B_{i,jk} = 0$. Write
$\mathbf B(\mathbf x \otimes \mathbf y)_i = \sum_{j,k} B_{i,jk} x_k y_j$, let $\mathbf 1$ be the
all-ones vector, and read every equation below on $[0, \infty)$, with one-sided derivatives at $0$.

(1) The extinction equation
$\mathbf E' = \mathbf d + D_0 \mathbf E + \mathbf B(\mathbf E \otimes \mathbf E)$,
$\mathbf E(0) = \mathbf 0$, has a solution, and any two solutions agree at every $t \ge 0$.

(2) Every solution $\mathbf E$ has its entries in $[0, 1]$ at every $t \ge 0$ and is nondecreasing
on $[0, \infty)$. It converges, as $t \to \infty$, to the least solution with nonnegative entries of
$\mathbf d + D_0 \mathbf x + \mathbf B(\mathbf x \otimes \mathbf x) = \mathbf 0$; and if $-D_0$ is
invertible, it converges to the least solution with nonnegative entries of
$\mathbf x = (-D_0)^{-1} \mathbf d + (-D_0)^{-1} \mathbf B(\mathbf x \otimes \mathbf x)$, least
entry by entry.

(3) For every solution $\mathbf E$ and every $\mathbf D : \mathbb R \to \mathbb R^n$ continuous on
$[0, \infty)$, the conditions $\mathbf D(0) = \mathbf 1$ and
$\mathbf D' = D_0 \mathbf D + \mathbf B(\mathbf E \otimes \mathbf D + \mathbf D \otimes \mathbf E)$
hold if and only if, for every $t \ge 0$,

$$\mathbf D(t) = e^{t D_0} \mathbf 1 + \int_0^t e^{(t-u) D_0}
\mathbf B(\mathbf E(u) \otimes \mathbf D(u) + \mathbf D(u) \otimes \mathbf E(u))\, du,$$

with $e^{s D_0}$ the matrix exponential.

(4) The lineage-count equations have a solution family $(\mathbf D^{(m)})_{m \in \mathbb N}$:
$\mathbf D^{(0)}$ solves the extinction equation and, for $m \ge 1$, $\mathbf D^{(m)}(0)$ is
$\mathbf 1$ for $m = 1$ and $\mathbf 0$ otherwise, with

$$\mathbf D^{(m)\prime} = D_0 \mathbf D^{(m)} + \mathbf B(\mathbf D^{(0)} \otimes \mathbf D^{(m)} +
\mathbf D^{(m)} \otimes \mathbf D^{(0)}) +
\sum_{l=1}^{m-1} \mathbf B(\mathbf D^{(l)} \otimes \mathbf D^{(m-l)});$$

any two solution families agree at every level and every $t \ge 0$.

(5) For every solution family $(\mathbf D^{(m)})_m$ and all $n_L, m \in \mathbb N$, the left-subtree
equation

$$\mathbf L' = D_0 \mathbf L + \mathbf B(\mathbf D^{(0)} \otimes \mathbf L +
\mathbf L \otimes \mathbf D^{(0)}) + \mathbf B(\mathbf D^{(n_L)} \otimes \mathbf D^{(m - n_L)}),
\qquad \mathbf L(0) = \mathbf 0,$$

with $m - n_L$ read as $0$ when $n_L > m$, has a solution, and any two solutions agree at every
$t \ge 0$.

The statement is about the equations only: it does not say that their solutions are the extinction,
lineage-count and left-subtree probabilities of the model, and it does not include the computation
of the limit by Newton's method.

Source: [A. C. Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene
trees, and their reconciliation* (§3, (9) and (10), p. 9; Lemma 1, (13) and (14), p. 10; Lemma 2,
(25) and (26), p. 12) (not read; unverified)][soewongsono2023matrix], which states these equations
for the probabilities of the model, (9) and (10) citing an earlier work; the source does not prove
the analytic properties above (existence, uniqueness, bounds, monotonicity, the limit, the
equivalence of (13) and (14) for continuous functions), and their proofs are derived here. -/
theorem extinction_and_lineage_equations (hM : M.IsValid) :
    (∃ E, M.IsExtinctionSolution E) ∧
    (∀ E E', M.IsExtinctionSolution E → M.IsExtinctionSolution E' → EqOn E E' (Ici 0)) ∧
    (∀ E, M.IsExtinctionSolution E →
      (∀ t ∈ Ici (0 : ℝ), E t ∈ Icc 0 1) ∧ MonotoneOn E (Ici 0) ∧
      (∃ L, Tendsto E atTop (𝓝 L) ∧ IsLeast {x | 0 ≤ x ∧ M.extinctionField x = 0} L) ∧
      (IsUnit (-M.D₀) → ∃ L, Tendsto E atTop (𝓝 L) ∧
        IsLeast {x | 0 ≤ x ∧ x = (-M.D₀)⁻¹ *ᵥ M.d + (-M.D₀)⁻¹ *ᵥ M.speciation x x} L) ∧
      ∀ y : ℝ → Fin n → ℝ, ContinuousOn y (Ici 0) →
        ((y 0 = 1 ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y
          (M.D₀ *ᵥ y t + (M.speciation (E t) (y t) + M.speciation (y t) (E t))) (Ici 0) t) ↔
        ∀ t ∈ Ici (0 : ℝ), y t = NormedSpace.exp (t • M.D₀) *ᵥ 1 +
          ∫ u in (0 : ℝ)..t, NormedSpace.exp ((t - u) • M.D₀) *ᵥ
            (M.speciation (E u) (y u) + M.speciation (y u) (E u)))) ∧
    (∃ D, M.IsLineageSolution D) ∧
    (∀ D D', M.IsLineageSolution D → M.IsLineageSolution D' → ∀ m, EqOn (D m) (D' m) (Ici 0)) ∧
    ∀ D, M.IsLineageSolution D → ∀ nL m, (∃ L, M.IsLeftSolution D nL m L) ∧
      ∀ L L', M.IsLeftSolution D nL m L → M.IsLeftSolution D nL m L' → EqOn L L' (Ici 0) := by
  obtain ⟨E, hE, -⟩ := exists_isExtinctionSolution hM
  obtain ⟨D, -, hD⟩ := hE.exists_isLineageSolution
  exact ⟨⟨E, hE⟩, fun E E' hE hE' => hE.eqOn hE', fun E hE => ⟨fun t ht => hE.mem_Icc hM ht,
    hE.monotoneOn hM, hE.exists_tendsto_isLeast hM,
    fun hD => hE.exists_tendsto_isLeast_fixedPoint hM hD, fun y hy => hE.oneLineage_iff hy⟩,
    ⟨D, hD⟩, fun D D' hD hD' m => hD.eqOn hD' m, fun D hD nL m =>
      ⟨hD.exists_isLeftSolution nL m, fun L L' hL hL' => hL.eqOn hD hL'⟩⟩

end Rates

/-! ### The reconstructed tree process -/

/-- **Reconstructed tree of a Markovian binary tree.** A finite planar binary tree whose tips carry
phases in $\{1, \dots, n\}$ (the elements of `Fin n`), or the empty tree. A tip is one extant
lineage in its phase; a node is a speciation, with the tree of the branch that continues the
speciating branch as its left subtree and the tree of the daughter branch as its right subtree. The
type also contains nodes with an empty subtree, such as `node empty empty`.

Source: introduced here, for the reconstructed tree of [A. C. Soewongsono et al., *Matrix-analytic
methods for the evolution of species trees, gene trees, and their reconciliation* (§3, Definition 1
and Figure 2, p. 8) (not read; unverified)][soewongsono2023matrix], in whose (26) (p. 12) the left
subtree is the continuing branch's, the first factor of $\mathbf B(\cdot \otimes \cdot)$ by (16)
(p. 10). -/
inductive ReconstructedTree (n : ℕ) where
  /-- No extant lineage. -/
  | empty
  /-- One extant lineage in phase `i`. -/
  | tip (i : Fin n)
  /-- A speciation with the continuing branch's tree `l` and the daughter's tree `r`. -/
  | node (l r : ReconstructedTree n)

namespace ReconstructedTree

/-- **Tip phases of a reconstructed tree.** The list of the phases of the tips of a reconstructed
tree of a Markovian binary tree, from left to right; empty for the empty tree. Its length is the
number of extant lineages.

Source: introduced here, for the number $N(t)$ of individuals at time $t$ of [A. C. Soewongsono et
al., *Matrix-analytic methods for the evolution of species trees, gene trees, and their
reconciliation* (§3, p. 9) (not read; unverified)][soewongsono2023matrix]. -/
def tips : ReconstructedTree n → List (Fin n)
  | empty => []
  | tip i => [i]
  | node l r => l.tips ++ r.tips

-- The empty tree has no tips.
theorem tips_empty : (empty : ReconstructedTree n).tips = [] := by
  simp only [tips]

-- A tip is its own tip list.
theorem tips_tip (i : Fin n) : (tip i).tips = [i] := by
  simp only [tips]

-- The tips of a node are those of its left subtree followed by those of its right subtree.
theorem tips_node (l r : ReconstructedTree n) : (node l r).tips = l.tips ++ r.tips := by
  simp only [tips]

/-- **Number of tips in the left subtree of a reconstructed tree.** For a reconstructed tree of a
Markovian binary tree that is a node, the number of tips of its left subtree; $0$ for a tip or the
empty tree.

Source: introduced here, for the number $N_L(t)$ of individuals in the left subtree of [A. C.
Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene trees, and
their reconciliation* (§3, p. 12) (not read; unverified)][soewongsono2023matrix]. -/
def leftTips : ReconstructedTree n → ℕ
  | node l _ => l.tips.length
  | _ => 0

-- Unfolds `leftTips` at a node.
theorem leftTips_node (l r : ReconstructedTree n) : (node l r).leftTips = l.tips.length := by
  simp only [leftTips]

-- Unfolds `leftTips` at a tip.
theorem leftTips_tip (i : Fin n) : (tip i).leftTips = 0 := by
  simp only [leftTips]

-- Unfolds `leftTips` at the empty tree.
theorem leftTips_empty : (empty : ReconstructedTree n).leftTips = 0 := by
  simp only [leftTips]

/-- **Replacing a tip of a reconstructed tree.** For a reconstructed tree $T$ of a Markovian binary
tree, $p \in \mathbb N$ and a reconstructed tree $u$: the empty tree stays empty; a tip is replaced
by $u$; and in a node whose left subtree has $k$ tips, the replacement is made at index $p$ in the
left subtree if $p < k$ and at index $p - k$ in the right subtree otherwise, and if that subtree is
empty afterwards, the node is replaced by its other subtree. For $p$ below the number of tips of
$T$, this puts $u$ in place of the tip with index $p$, counting from $0$ and from left to right;
when $u$ is the empty tree and no node of $T$ has an empty subtree, it removes that tip and the node
above it.

Source: introduced here, for the removal of extinct lineages in the reconstructed tree of [A. C.
Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene trees, and
their reconciliation* (§3, Definition 1 and Figure 2, p. 8) (not read;
unverified)][soewongsono2023matrix]. -/
def replaceTip : ReconstructedTree n → ℕ → ReconstructedTree n → ReconstructedTree n
  | empty, _, _ => empty
  | tip _, _, u => u
  | node l r, p, u =>
    if p < l.tips.length then
      match l.replaceTip p u with
      | empty => r
      | l' => node l' r
    else
      match r.replaceTip (p - l.tips.length) u with
      | empty => l
      | r' => node l r'

-- Unfolds `replaceTip` at the empty tree.
theorem replaceTip_empty (p : ℕ) (u : ReconstructedTree n) : empty.replaceTip p u = empty := by
  simp only [replaceTip]

-- Unfolds `replaceTip` at a tip.
theorem replaceTip_tip (i : Fin n) (p : ℕ) (u : ReconstructedTree n) :
    (tip i).replaceTip p u = u := by
  simp only [replaceTip]

-- Unfolds `replaceTip` at a node.
theorem replaceTip_node (l r : ReconstructedTree n) (p : ℕ) (u : ReconstructedTree n) :
    (node l r).replaceTip p u =
      if p < l.tips.length then
        match l.replaceTip p u with
        | empty => r
        | l' => node l' r
      else
        match r.replaceTip (p - l.tips.length) u with
        | empty => l
        | r' => node l r' := by
  rw [replaceTip]
  rfl

-- Every set of reconstructed trees is measurable.
instance instMeasurableSpace : MeasurableSpace (ReconstructedTree n) := ⊤

-- Every set of reconstructed trees is measurable.
theorem measurableSet_reconstructedTree (s : Set (ReconstructedTree n)) : MeasurableSet s := by
  unfold instMeasurableSpace
  exact MeasurableSpace.measurableSet_top

end ReconstructedTree

namespace Rates

open ReconstructedTree MathlibExt.Probability.Process
  MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion MeasureTheory

variable {M : Rates n}

/- The kind of an event at a tip: a phase change to `j` (`inl j`), a speciation with daughter
phase `j` and continuing phase `k` (`inr (inl (j, k))`), or extinction (`inr (inr ())`). -/
local notation "EventKind" n => Fin n ⊕ (Fin n × Fin n) ⊕ Unit

/-- **Event rates of the reconstructed tree process of a Markovian binary tree.** For rates $D_0$,
$\mathbf d$, $B$, a reconstructed tree and an event at one of its tips, of phase $i$: a phase change
of that tip to $j$ has rate $(D_0)_{ij}$ for $j \ne i$ and $0$ for $j = i$; a speciation of that tip
with daughter phase $j$ and continuing phase $k$ has rate $B_{i,jk}$; its extinction has rate $d_i$.

Source: [A. C. Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene
trees, and their reconciliation* (§2, the rates $\mathbf d$, $D_0$ and $\mathbf B$, p. 4) (not read;
unverified)][soewongsono2023matrix]. -/
def eventRate (M : Rates n) (T : ReconstructedTree n) (e : Fin T.tips.length × EventKind n) : ℝ :=
  match e.2 with
  | .inl j => if j = T.tips.get e.1 then 0 else M.D₀ (T.tips.get e.1) j
  | .inr (.inl jk) => M.B (T.tips.get e.1) jk.1 jk.2
  | .inr (.inr _) => M.d (T.tips.get e.1)

-- Unfolds `eventRate` at a phase change.
theorem eventRate_inl (M : Rates n) (T : ReconstructedTree n) (p : Fin T.tips.length)
    (j : Fin n) :
    M.eventRate T (p, .inl j) = if j = T.tips.get p then 0 else M.D₀ (T.tips.get p) j := by
  unfold eventRate; rfl

-- Unfolds `eventRate` at a speciation.
theorem eventRate_speciation (M : Rates n) (T : ReconstructedTree n) (p : Fin T.tips.length)
    (j k : Fin n) : M.eventRate T (p, .inr (.inl (j, k))) = M.B (T.tips.get p) j k := by
  unfold eventRate; rfl

-- Unfolds `eventRate` at an extinction.
theorem eventRate_extinction (M : Rates n) (T : ReconstructedTree n) (p : Fin T.tips.length) :
    M.eventRate T (p, .inr (.inr ())) = M.d (T.tips.get p) := by
  unfold eventRate; rfl

/-- **Event successors of the reconstructed tree process of a Markovian binary tree.** The
reconstructed tree after an event at the tip with index $p$: a phase change to $j$ puts a tip of
phase $j$ in its place; a speciation with daughter phase $j$ and continuing phase $k$ puts in its
place a node with a tip of phase $k$ on the left and a tip of phase $j$ on the right; extinction
removes the tip, and when no node of the tree has an empty subtree the node above it is replaced by
its other subtree (a tree of one tip becomes empty).

Source: introduced here, for the branching process of [A. C. Soewongsono et al., *Matrix-analytic
methods for the evolution of species trees, gene trees, and their reconciliation* (§2, pp. 3–4) (not
read; unverified)][soewongsono2023matrix] and its reconstructed tree (§3, Definition 1, p. 8). -/
def successor (T : ReconstructedTree n) (e : Fin T.tips.length × EventKind n) :
    ReconstructedTree n :=
  match e.2 with
  | .inl j => T.replaceTip e.1 (tip j)
  | .inr (.inl jk) => T.replaceTip e.1 (node (tip jk.2) (tip jk.1))
  | .inr (.inr _) => T.replaceTip e.1 empty

-- Unfolds `successor` at a phase change.
theorem successor_inl (T : ReconstructedTree n) (p : Fin T.tips.length) (j : Fin n) :
    successor T (p, .inl j) = T.replaceTip p (tip j) := by
  unfold successor; rfl

-- Unfolds `successor` at a speciation.
theorem successor_speciation (T : ReconstructedTree n) (p : Fin T.tips.length) (j k : Fin n) :
    successor T (p, .inr (.inl (j, k))) = T.replaceTip p (node (tip k) (tip j)) := by
  unfold successor; rfl

-- Unfolds `successor` at an extinction.
theorem successor_extinction (T : ReconstructedTree n) (p : Fin T.tips.length) :
    successor T (p, .inr (.inr ())) = T.replaceTip p empty := by
  unfold successor; rfl

-- Valid rates give nonnegative event rates.
theorem eventRate_nonneg (hM : M.IsValid) (T : ReconstructedTree n)
    (e : Fin T.tips.length × EventKind n) : 0 ≤ M.eventRate T e := by
  rcases e with ⟨p, j | jk | u⟩
  · simp only [eventRate]
    split_ifs with h
    · exact le_rfl
    · exact hM.offDiag_nonneg _ _ (Ne.symm h)
  · exact hM.B_nonneg _ _ _
  · exact hM.d_nonneg _

/-- **Jump distribution of the reconstructed tree process of a Markovian binary tree.** For valid
rates and a reconstructed tree $T$, the law of the tree after the next event from $T$: each event, a
tip of $T$ with a kind of event, has probability its rate divided by the total rate of all events at
$T$ and leads to its successor; when the total rate is $0$ (for the empty tree, for instance) the
law is the point mass at $T$.

Source: introduced here, for the branching process of [A. C. Soewongsono et al., *Matrix-analytic
methods for the evolution of species trees, gene trees, and their reconciliation* (§2, pp. 3–4) (not
read; unverified)][soewongsono2023matrix], in which the branches evolve independently with these
rates. -/
noncomputable def jumpPMF (M : Rates n) (hM : M.IsValid) (T : ReconstructedTree n) :
    PMF (ReconstructedTree n) :=
  EventJumpHold.jumpPMF (E := Fin T.tips.length × EventKind n) (fun e _ => M.eventRate T e)
    (fun e _ => successor T e) (fun e _ => M.eventRate_nonneg hM T e) T

-- Unfolds `jumpPMF`.
theorem jumpPMF_def (M : Rates n) (hM : M.IsValid) (T : ReconstructedTree n) :
    M.jumpPMF hM T = EventJumpHold.jumpPMF (E := Fin T.tips.length × EventKind n)
      (fun e _ => M.eventRate T e) (fun e _ => successor T e)
      (fun e _ => M.eventRate_nonneg hM T e) T := by
  unfold jumpPMF; rfl

/-- **Holding rate of the reconstructed tree process of a Markovian binary tree.** For rates and a
reconstructed tree $T$, the total rate of all events at the tips of $T$ when it is nonzero, and $1$
when it is $0$.

Source: introduced here, for the branching process of [A. C. Soewongsono et al., *Matrix-analytic
methods for the evolution of species trees, gene trees, and their reconciliation* (§2, pp. 3–4) (not
read; unverified)][soewongsono2023matrix]. -/
noncomputable def holdRate (M : Rates n) (T : ReconstructedTree n) : ℝ :=
  EventJumpHold.holdRate (E := Fin T.tips.length × EventKind n) (fun e _ => M.eventRate T e) T

-- Unfolds `holdRate`.
theorem holdRate_def (M : Rates n) (T : ReconstructedTree n) :
    M.holdRate T =
      EventJumpHold.holdRate (E := Fin T.tips.length × EventKind n)
        (fun e _ => M.eventRate T e) T := by
  unfold holdRate; rfl

/-- **Law of the steps of the reconstructed tree process of a Markovian binary tree.** For valid
rates, the law of an independent sequence of steps, each a random jump map, whose coordinates are
independent and distributed by the jump distribution at each tree, together with an independent
exponential clock of rate $1$.

Source: introduced here, for the branching process of [A. C. Soewongsono et al., *Matrix-analytic
methods for the evolution of species trees, gene trees, and their reconciliation* (§2, pp. 3–4) (not
read; unverified)][soewongsono2023matrix]. -/
noncomputable def stepLaw (M : Rates n) (hM : M.IsValid) :
    Measure (ℕ → (ReconstructedTree n → ReconstructedTree n) × ℝ) :=
  JumpHold.inputMeasure (M.jumpPMF hM)

-- Unfolds `stepLaw`.
theorem stepLaw_def (M : Rates n) (hM : M.IsValid) :
    M.stepLaw hM = JumpHold.inputMeasure (M.jumpPMF hM) := by
  unfold stepLaw; rfl

/-- **Reconstructed tree process of a Markovian binary tree.** For rates, a starting tree $T_0$,
steps $\omega$ and a time $t$, the reconstructed tree at time $t$: the jump chain starts at $T_0$
and applies the jump map of each step in turn; its $k$-th holding time is the clock of step $k$
divided by the holding rate at its $k$-th state; the jump times are the partial sums of the holding
times; and the value at time $t \ge 0$ is the state after the jumps that occur by time $t$, or $T_0$
when no jump time exceeds $t$ (from the explosion time of the steps on). At negative times the value
is $T_0$.

Source: introduced here, for the reconstructed tree of [A. C. Soewongsono et al., *Matrix-analytic
methods for the evolution of species trees, gene trees, and their reconciliation* (§3, Definition 1,
p. 8) (not read; unverified)][soewongsono2023matrix] of the branching process of its §2
(pp. 3–4). -/
noncomputable def treeProcess (M : Rates n) (T₀ : ReconstructedTree n)
    (ω : ℕ → (ReconstructedTree n → ReconstructedTree n) × ℝ) (t : ℝ) : ReconstructedTree n :=
  JumpHold.path M.holdRate T₀ ω t

-- Unfolds `treeProcess`.
theorem treeProcess_def (M : Rates n) (T₀ : ReconstructedTree n)
    (ω : ℕ → (ReconstructedTree n → ReconstructedTree n) × ℝ) (t : ℝ) :
    M.treeProcess T₀ ω t = JumpHold.path M.holdRate T₀ ω t := by
  unfold treeProcess; rfl

/-- **Lineage-count probabilities of a Markovian binary tree.** For valid rates, $m \in \mathbb N$,
$t \in \mathbb R$ and a phase $i$, the probability $D^{(m)}_i(t)$, under the law of the steps, that
the reconstructed tree process started from one tip of phase $i$ has exactly $m$ tips at time $t$ (a
real number, the outer measure of that set of steps). For $m = 0$ it is the probability $E_i(t)$
that the tree is extinct by time $t$.

Source: [A. C. Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene
trees, and their reconciliation* (§3, (8), p. 9, and (22), p. 11) (not read;
unverified)][soewongsono2023matrix]. -/
noncomputable def lineageProb (M : Rates n) (hM : M.IsValid) (m : ℕ) (t : ℝ) (i : Fin n) : ℝ :=
  (M.stepLaw hM).real {ω | (M.treeProcess (tip i) ω t).tips.length = m}

-- Unfolds `lineageProb`.
theorem lineageProb_def (M : Rates n) (hM : M.IsValid) (m : ℕ) (t : ℝ) (i : Fin n) :
    M.lineageProb hM m t i =
      (M.stepLaw hM).real {ω | (M.treeProcess (tip i) ω t).tips.length = m} := by
  unfold lineageProb; rfl

/-- **Left-subtree probabilities of a Markovian binary tree.** For valid rates,
$n_L, m \in \mathbb N$, $t \in \mathbb R$ and a phase $i$, the probability $D^{(n_L, m)}_i(t)$,
under the law of the steps, that the reconstructed tree process started from one tip of phase $i$
has exactly $m$ tips at time $t$, $n_L$ of them in the left subtree (the number of tips in the left
subtree is read as $0$ when the tree is a tip or empty).

Source: [A. C. Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene
trees, and their reconciliation* (§3, (24), p. 12) (not read;
unverified)][soewongsono2023matrix]. -/
noncomputable def leftLineageProb (M : Rates n) (hM : M.IsValid) (nL m : ℕ) (t : ℝ)
    (i : Fin n) : ℝ :=
  (M.stepLaw hM).real {ω | (M.treeProcess (tip i) ω t).leftTips = nL ∧
    (M.treeProcess (tip i) ω t).tips.length = m}

-- Unfolds `leftLineageProb`.
theorem leftLineageProb_def (M : Rates n) (hM : M.IsValid) (nL m : ℕ) (t : ℝ) (i : Fin n) :
    M.leftLineageProb hM nL m t i = (M.stepLaw hM).real
      {ω | (M.treeProcess (tip i) ω t).leftTips = nL ∧
        (M.treeProcess (tip i) ω t).tips.length = m} := by
  unfold leftLineageProb; rfl

end Rates

end Domains.Biology.Phylogenetics.MarkovianBinaryTree
