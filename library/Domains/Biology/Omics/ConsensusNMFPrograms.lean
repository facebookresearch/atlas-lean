/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.ConsensusNMF
import CSLibExt.MachineLearning.Regression.NonnegativeLeastSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalized single-cell gene-expression programs from consensus NMF

The replicate factorizations, nearest-neighbor filter, centroid partitions, midpoint medians,
and both nonnegative least-squares (NNLS) objectives are those of `Omics.ConsensusNMF`.
The key normalization issue is that zero usage can be optimal. If a cell has positive overlap
with a consensus program, a small step along that program improves on zero. Consequently
*every* NNLS usage for that cell has positive mass. The all-gene TPM refit uses the resulting
fractions, not the unnormalized coefficients. Rank assessment uses a separate, unfiltered fit.

Source: D. Kotliar, A. Veres, M. A. Nagy et al., “Identifying gene expression programs of
cell-type identity and cellular activity with single-cell RNA-Seq”, eLife 8 (2019), e43803,
Materials and methods, “Consensus non-negative matrix factorization (cNMF)” and “Choosing the
number of components”. The mathematical guarantees below concern supplied replicates and
partitions, not the convergence of either randomized solver.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.Omics.ConsensusNMFPrograms

open Domains.Biology.Omics.ConsensusNMF
open Cslib.Bioinformatics.MutationalSignatures.ARDNMF (recon)
open Cslib.MachineLearning.Clustering (retained meanSilhouette)
open Cslib.MachineLearning.KMeans (CentroidPartition)
open Cslib.MachineLearning.NMF (objective)
open Convexity.StdSimplex (normalizeWeightsOrZero normalizeWeightsOrZero_nonneg)
open MathlibExt.Probability.FiniteProbability (sampleVarUnbiased)

private theorem neighborBounds {R L : ℕ} (ρ : Set.Ioc (0 : ℝ) 1) (hR : 0 < R)
    (hL : (L : ℝ) = ρ.val * R) : 0 < L ∧ L ≤ R := by
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  have hpos : (0 : ℝ) < L := by
    rw [hL]
    exact mul_pos ρ.property.1 hr
  have hle : (L : ℝ) ≤ R := by
    rw [hL]
    simpa using mul_le_mul_of_nonneg_right ρ.property.2 hr.le
  exact ⟨by exact_mod_cast hpos, by exact_mod_cast hle⟩

private theorem residual_ray {K J : Type*} [Fintype K] [Fintype J] [DecidableEq K]
    (P : K → J → ℝ) (x : J → ℝ) (k : K) (t : ℝ) :
    residual P x (fun l => if l = k then t else 0) = residual P x 0 -
      2 * t * (∑ j, x j * P k j) + t ^ 2 * ∑ j, P k j ^ 2 := by
  have predict (j : J) : (∑ l, (if l = k then t else 0) * P l j) = t * P k j := by
    simp [ite_mul]
  simp only [Domains.Biology.Omics.ConsensusNMF.residual, recon, predict, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, sub_zero, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem fitted_mass_pos {K J : Type*} [Fintype K] [Fintype J] {P : K → J → ℝ}
    {x : J → ℝ} {u : K → ℝ} (hu : 0 ≤ u) (hmin : IsMinOn (residual P x) (Set.Ici 0) u)
    (ho : ∃ k, 0 < ∑ j, x j * P k j) : 0 < ∑ k, u k := by
  classical
  by_contra! hsum
  have hzero : u = 0 := funext fun k => le_antisymm
    ((Finset.single_le_sum (fun l _ => hu l) (Finset.mem_univ k)).trans hsum) (hu k)
  subst u
  obtain ⟨k, hb⟩ := ho
  let b := ∑ j, x j * P k j
  let q := ∑ j, P k j ^ 2
  have hq : 0 ≤ q := Finset.sum_nonneg fun j _ => sq_nonneg (P k j)
  let t := b / (q + 1)
  have hden : 0 < q + 1 := by linarith
  have ht : 0 < t := div_pos hb hden
  have he : t * (q + 1) = b := div_mul_cancel₀ b hden.ne'
  have hv : (fun l => if l = k then t else 0) ∈ Set.Ici (0 : K → ℝ) :=
    fun l => by by_cases h : l = k <;> simp [h, ht.le]
  have htest := isMinOn_iff.mp hmin _ hv
  rw [residual_ray] at htest
  change residual P x 0 ≤ residual P x 0 - 2 * t * b + t ^ 2 * q at htest
  have hstrict : 0 < t * (2 * b - t * q) := mul_pos ht (by linarith [show 0 < b from hb])
  nlinarith only [htest, hstrict]

private theorem cellLeastSquares {K J : Type*} [Fintype K] [Fintype J]
    (P : K → J → ℝ) (x : J → ℝ) :
    ConvexOn ℝ (Set.Ici 0) (residual P x) ∧
      ∃ u, 0 ≤ u ∧ IsMinOn (residual P x) (Set.Ici 0) u := by
  let e := (Fintype.equivFin J).symm
  let D : Matrix (Fin (Fintype.card J)) K ℝ := fun j k => P k (e j)
  have same : Cslib.MachineLearning.LeastSquares.rss D (x ∘ e) = residual P x := by
    funext u
    rw [Cslib.MachineLearning.LeastSquares.rss_eq_sum, Domains.Biology.Omics.ConsensusNMF.residual,
      ← e.sum_comp
      (fun j => (x j - recon (fun _ : Unit => u) P () j) ^ 2)]
    simp only [D, Function.comp_apply, Matrix.mulVec, dotProduct, recon, mul_comm]
  rw [← same]
  exact ⟨(Cslib.MachineLearning.LeastSquares.convexOn_rss D (x ∘ e)).subset
    (Set.subset_univ _) (convex_Ici _), Cslib.MachineLearning.LeastSquares.exists_nnls D (x ∘ e)⟩

/-- Fix a finite set of cNMF spectra indexed by the retained rows of a nearest-centroid
partition, with finitely many genes and program labels. For a real cell-expression row $x$, if
its dot product with some normalized midpoint-median program is positive, then every nonnegative
usage $u$ minimizing the squared residual over the nonnegative orthant has positive total mass.
Its fractions $u_k / \sum_l u_l$ are nonnegative and sum to one.
Source: Kotliar et al. (2019), cNMF cell-wise usage normalization; the sufficient overlap
criterion for every minimizer is derived here. -/
theorem normalizedUsage_of_overlap {P J K : Type*} [Fintype J] [Fintype K]
    {X : P → EuclideanSpace ℝ J} {keep : Finset P} (A : CentroidPartition X keep K)
    {x : J → ℝ} {u : K → ℝ} (hu : 0 ≤ u)
    (hmin : IsMinOn (residual (programs A) x) (Set.Ici 0) u)
    (ho : ∃ k, 0 < ∑ j, x j * programs A k j) :
    0 < ∑ k, u k ∧ 0 ≤ normalizeWeightsOrZero u ∧ ∑ k, normalizeWeightsOrZero u k = 1 := by
  have hpos := fitted_mass_pos hu hmin ho
  exact ⟨hpos, normalizeWeightsOrZero_nonneg hu, Convexity.StdSimplex.sum_normalizeWeightsOrZero
    hpos.ne'⟩

/-- For finite cells, selected genes, programs and all genes, take nonnegative counts and an
injection of the selected genes into those of positive sample SD. For $R > 0$ supplied seeds,
let each seed's replicate have nonnegative factors of the uncentered SD-scaled counts, nonzero
program rows and squared Frobenius error at most its supplied tolerance. Stack the unit-ℓ₂ rows.
For $0 < \rho \le 1$ and integer $L = \rho R$ smaller than the row count, one has $0 < L \le R$.
Retain a row exactly when its mean Euclidean distance to the $L$ nearest other rows is
below $\tau$. Supply a partition of these rows into nonempty clusters by nearest arithmetic
centroid, each with positive total mass in its gene-wise midpoint medians (averaging the two
middle values). If each cell's scaled expression has positive dot product with some
ℓ₁-normalized median program, then the programs are nonnegative and sum to one per row. There
exist nonnegative cell usages minimizing the fixed-program squared residual and nonnegative
all-gene TPM refits with the usage fractions fixed. Each cell objective is convex on the
nonnegative orthant; each fitted usage has positive mass and its nonnegative fractions sum to one.
Source: Kotliar et al. (2019), cNMF preprocessing, consensus and refits. Attainment and the
normalization guarantees under the explicit mass and overlap hypotheses are derived here. -/
theorem exists_normalizedFit {I J K M S : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype M]
    {R L : ℕ} (C : I → M → NNReal)
    (genes : J ↪ {m // 0 < Real.sqrt (sampleVarUnbiased fun i => (C i m : ℝ))})
    {ε : S → ℝ} (seeds : Fin R → S) (nmf : (s : S) → Replicate (K := K)
      (fun i j => scaledCounts (fun i g => (C i g : ℝ)) i (genes j)) (ε s))
    (ρ : Set.Ioc (0 : ℝ) 1) (hR : 0 < R) (hL : (L : ℝ) = ρ.val * R)
    (hrows : L < Fintype.card (Fin R × K)) (τ : ℝ) :
    ∃ bounds : 0 < L ∧ L ≤ R,
    let n : {l : ℕ // 0 < l ∧ l ≤ R ∧ l < Fintype.card (Fin R × K)} :=
      ⟨L, bounds.1, bounds.2, hrows⟩
    let runs := fun r => nmf (seeds r)
    let rows := stacked fun r => (runs r).spectra
    let x := fun i j => scaledCounts (fun i g => (C i g : ℝ)) i (genes j)
    ∀ A : CentroidPartition rows
      (retained rows ⟨n.val, n.property.1, n.property.2.2⟩ (Set.Iio τ)) K,
      (∀ k, 0 < ∑ j, consensus A k j) → (∀ i, ∃ k, 0 < ∑ j, x i j * programs A k j) →
      (∀ k, (∀ j, 0 ≤ programs A k j) ∧ ∑ j, programs A k j = 1) ∧
        ∃ U G, IsConsensusNMF C genes runs n τ A U G ∧ ∀ i,
          ConvexOn ℝ (Set.Ici 0) (residual (programs A) (x i)) ∧ 0 < ∑ k, U i k ∧
            0 ≤ normalizeWeightsOrZero (U i) ∧ ∑ k, normalizeWeightsOrZero (U i) k = 1 := by
  have bounds := neighborBounds ρ hR hL
  refine ⟨bounds, ?_⟩
  dsimp only
  intro A hmass hoverlap
  let runs := fun r => nmf (seeds r)
  let n : {l : ℕ // 0 < l ∧ l ≤ R ∧ l < Fintype.card (Fin R × K)} :=
    ⟨L, bounds.1, bounds.2, hrows⟩
  obtain ⟨hsum, U, G, hfit, _⟩ := exists_consensus_fit C genes runs n τ A hmass
  have hrows' := stacked_nonneg (fun r => (runs r).spectra_nonneg)
  refine ⟨fun k => ⟨normalizeWeightsOrZero_nonneg (consensus_nonneg A hrows' k), hsum k⟩,
    U, G, hfit, fun i => ?_⟩
  obtain ⟨hu, hmin⟩ := hfit.2.1 i
  exact ⟨(cellLeastSquares _ _).1, normalizedUsage_of_overlap A hu hmin (hoverlap i)⟩

/-- At one candidate cNMF rank, take finite cells, genes, programs and replicates of an expression
matrix $X$ (nonnegative factors, nonzero program rows, squared errors bounded by $\varepsilon$).
Supply a nearest-centroid partition of *all* stacked unit-ℓ₂ rows, with nonempty clusters of
positive median mass. A nonnegative cell-wise NNLS fit for its normalized programs exists. Its
rank assessment pairs the mean row silhouette (`none` unless $2 \le k < n$ for $k$ occupied
labels and $n$ rows) with a Frobenius reconstruction error no larger than that from any
nonnegative usage matrix for the same programs. No nonnegativity of $X$, unique fit or automatic
choice of rank is required.
Source: Kotliar et al. (2019), choice of component number for the two diagnostics; existence and
the comparison with every competing usage matrix are derived here. -/
theorem exists_rankAssessment {I J K R : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype R]
    {X : I → J → ℝ} {ε : R → ℝ} (runs : (r : R) → Replicate (K := K) X (ε r))
    (B : {B : CentroidPartition (stacked fun r => (runs r).spectra) Finset.univ K //
      ∀ k, 0 < ∑ j, consensus B k j}) :
    ∃ fit : {U : I → K → ℝ // ∀ i, 0 ≤ U i ∧
        IsMinOn (residual (programs B.val) (X i)) (Set.Ici 0) (U i)},
      (rankDiagnostics runs B fit).1 = meanSilhouette (stacked fun r => (runs r).spectra)
        (fun p => B.val.label ⟨p, Finset.mem_univ p⟩) ∧
      ∀ V : I → K → ℝ, (∀ i, 0 ≤ V i) → (rankDiagnostics runs B fit).2 ≤
        Real.sqrt (objective (Matrix.of X) (Matrix.of V) (Matrix.of (programs B.val))) := by
  choose U hU hm using fun i => (cellLeastSquares (programs B.val) (X i)).2
  refine ⟨⟨U, fun i => ⟨hU i, hm i⟩⟩, rfl, fun V hV => ?_⟩
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun i _ => isMinOn_iff.mp (hm i) (V i) (hV i)

end Domains.Biology.Omics.ConsensusNMFPrograms
