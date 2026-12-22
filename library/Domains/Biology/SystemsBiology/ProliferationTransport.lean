/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.NormalizeWeightsOrZero
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath
public import MathlibExt.Probability.FiniteTransport
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Proliferation-weighted optimal transport loss

* `prolifWeights`: the source weights, proportional to the expected numbers of descendants.
* `uniformTargetWeights`: the uniform target weights.
* `prolifLoss`: the proliferation-weighted optimal transport loss.
* `prolifLoss_eq_rectangular`: the loss as the rectangular linear program of the page.
* `expectedDescendants`, `growthRate`: the birth–death expressions for `n` and `g`.
* `expectedDescendants_eq_mean`: for `b, d, Δt ≥ 0`, `n` is the mean of the linear birth–death
  process started from one cell.
-/

public section

namespace Domains.Biology.SystemsBiology.ProliferationTransport

open MathlibExt.Probability.FiniteTransport
open Convexity.StdSimplex (normalizeWeightsOrZero normalizeWeightsOrZero_eq_div
  normalizeWeightsOrZero_nonneg sum_normalizeWeightsOrZero)

variable {N M k : ℕ}

/-- **Source weights of the proliferation-weighted loss.** Let there be $N$ source cells and $M$
target cells, and let $n_i > 0$ be the expected number of descendants of source cell $i$ over the
interval. The source weights are the normalized descendant numbers on the sources and zero on the
targets: $\alpha_i = n_i / \sum_{i'} n_{i'}$ at the source $i$, and $0$ at every target. They are
a probability vector on the disjoint union of the sources and the targets whenever there is at
least one source, since the $n_i$ are positive, which their type carries. Placing the source
weights on the disjoint union of the sources and the targets, with value $0$ at the targets, and
normalizing them to total mass $1$ are introduced here; the page fixes the source and target
weights only up to a common factor, which scales the loss.

Source: as defined on the repository page [Proliferation-weighted optimal transport
loss](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/potential-landscape-models-of-cell-differentiation/proliferation-weighted-optimal-transport-loss.md),
which credits [G. H. T. Yeo, S. D. Saksena and D. K. Gifford, *Generative modeling of single-cell
time series with PRESCIENT enables prediction of cell trajectories with interventions* (Methods,
Equations (4)-(9))][yeo2021generative] (not read; unverified). -/
noncomputable def prolifWeights (n : Fin N → {x : ℝ // 0 < x}) : Fin N ⊕ Fin M → ℝ :=
  Sum.elim (normalizeWeightsOrZero fun i => (n i).1) (fun _ => 0)

/-- **Target weights of the proliferation-weighted loss.** With $N$ source cells and $M$ target
cells, the target weights are uniform on the targets and zero on the sources: $\beta_j = 1 / M$ at
the target $j$, and $0$ at every source. Placing the target weights on the disjoint union of the
sources and the targets, with value $0$ at the sources, and their total mass $1$ are introduced
here.

Source: as defined on the repository page [Proliferation-weighted optimal transport
loss](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/potential-landscape-models-of-cell-differentiation/proliferation-weighted-optimal-transport-loss.md),
which credits [G. H. T. Yeo, S. D. Saksena and D. K. Gifford, *Generative modeling of single-cell
time series with PRESCIENT enables prediction of cell trajectories with interventions* (Methods,
Equations (4)-(9))][yeo2021generative] (not read; unverified). -/
noncomputable def uniformTargetWeights (N M : ℕ) : Fin N ⊕ Fin M → ℝ :=
  Sum.elim (fun _ => 0) (fun _ => (M : ℝ)⁻¹)

/-- **Squared-distance ground cost of the proliferation-weighted loss.** Let there be $N$ source
cells and $M$ target cells, and let $p$ give each cell its position in a Euclidean space: $x_i$
for the source cell $i$ and $y_j$ for the target cell $j$. For cells $u$ and $v$, sources or
targets, the ground cost is the squared distance of their positions,
$C_{uv} = \lVert p_u - p_v \rVert^2$; for a source $i$ and a target $j$ it is
$\lVert x_i - y_j \rVert^2$. Indexing the positions by the disjoint union of the sources and the
targets, as points of a Euclidean space, is introduced here.

Source: as defined on the repository page [Proliferation-weighted optimal transport
loss](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/potential-landscape-models-of-cell-differentiation/proliferation-weighted-optimal-transport-loss.md),
which credits [G. H. T. Yeo, S. D. Saksena and D. K. Gifford, *Generative modeling of single-cell
time series with PRESCIENT enables prediction of cell trajectories with interventions* (Methods,
Equations (4)-(9))][yeo2021generative] (not read; unverified). -/
noncomputable def squaredCost (p : Fin N ⊕ Fin M → EuclideanSpace ℝ (Fin k)) :
    (Fin N ⊕ Fin M) → (Fin N ⊕ Fin M) → ℝ :=
  fun u v => ‖p u - p v‖ ^ 2

public theorem squaredCost_apply (p : Fin N ⊕ Fin M → EuclideanSpace ℝ (Fin k))
    (u v : Fin N ⊕ Fin M) : squaredCost p u v = ‖p u - p v‖ ^ 2 := by
  rw [squaredCost]

public theorem prolifWeights_inl (n : Fin N → {x : ℝ // 0 < x}) (i : Fin N) :
    prolifWeights (M := M) n (Sum.inl i) = (n i).1 / ∑ i', (n i').1 := by
  rw [prolifWeights, Sum.elim_inl, normalizeWeightsOrZero_eq_div]

public theorem prolifWeights_inr (n : Fin N → {x : ℝ // 0 < x}) (j : Fin M) :
    prolifWeights n (Sum.inr j) = 0 := by
  rw [prolifWeights, Sum.elim_inr]

public theorem uniformTargetWeights_inl (N M : ℕ) (i : Fin N) :
    uniformTargetWeights N M (Sum.inl i) = 0 := by
  rw [uniformTargetWeights]; rfl

public theorem uniformTargetWeights_inr (N M : ℕ) (j : Fin M) :
    uniformTargetWeights N M (Sum.inr j) = (M : ℝ)⁻¹ := by
  rw [uniformTargetWeights]; rfl

public theorem sum_descendantNumbers_pos (n : Fin N → {x : ℝ // 0 < x}) (hN : 0 < N) :
    0 < ∑ i, (n i).1 :=
  Finset.sum_pos (fun i _ => (n i).2) ⟨⟨0, hN⟩, Finset.mem_univ _⟩

public theorem isDist_prolifWeights (hN : 0 < N) (n : Fin N → {x : ℝ // 0 < x}) :
    IsDist (prolifWeights (M := M) n) := by
  refine ⟨fun u => ?_, ?_⟩
  · cases u with
    | inl i =>
      rw [prolifWeights, Sum.elim_inl]
      exact normalizeWeightsOrZero_nonneg (fun i => (n i).2.le) i
    | inr j => rw [prolifWeights_inr]
  · rw [Fintype.sum_sum_type]
    simp only [prolifWeights, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero]
    exact sum_normalizeWeightsOrZero (sum_descendantNumbers_pos n hN).ne'

public theorem isDist_uniformTargetWeights (N : ℕ) (hM : 0 < M) :
    IsDist (uniformTargetWeights N M) := by
  refine ⟨fun u => ?_, ?_⟩
  · cases u with
    | inl i => rw [uniformTargetWeights_inl]
    | inr j => rw [uniformTargetWeights_inr]; positivity
  · rw [Fintype.sum_sum_type]
    simp only [uniformTargetWeights_inl, uniformTargetWeights_inr, Finset.sum_const_zero,
      zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hM.ne')

/-- **Proliferation-weighted optimal transport loss.** Let there be $N \ge 1$ simulated source
cells and $M \ge 1$ observed target cells, let $p$ give each cell its position in a Euclidean
space, $x_i$ for the source cell $i$ and $y_j$ for the target cell $j$, and let $n_i > 0$ be the
expected number of descendants of the source cell $i$ over the interval. The
proliferation-weighted optimal transport loss is the optimal transport value, for the
squared-distance ground cost $C_{uv} = \lVert p_u - p_v \rVert^2$ between cells $u$ and $v$,
between the source weights $\alpha$, proportional to the $n_i$, and the uniform target weights
$\beta$: the infimum of $\sum_{u, v} \pi_{uv} C_{uv}$ over the transport plans $\pi$ with
nonnegative entries, row sums $\alpha$ and column sums $\beta$. Proliferation enters only through
$\alpha$; the loss takes the $n_i$ as given and does not require the birth–death expression for
them. Posing the problem on the disjoint union of the sources and the targets, with both weight
vectors of total mass $1$ and the positions in a Euclidean space, is introduced here; the page
fixes the weights only up to a common factor, which scales the loss.

Source: as defined on the repository page [Proliferation-weighted optimal transport
loss](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/potential-landscape-models-of-cell-differentiation/proliferation-weighted-optimal-transport-loss.md),
which credits [G. H. T. Yeo, S. D. Saksena and D. K. Gifford, *Generative modeling of single-cell
time series with PRESCIENT enables prediction of cell trajectories with interventions* (Methods,
Equations (4)-(9))][yeo2021generative] (not read; unverified). -/
noncomputable def prolifLoss (hN : 0 < N) (hM : 0 < M)
    (p : Fin N ⊕ Fin M → EuclideanSpace ℝ (Fin k)) (n : Fin N → {x : ℝ // 0 < x}) : ℝ :=
  earthmover (squaredCost p) ⟨prolifWeights n, isDist_prolifWeights hN n⟩
    ⟨uniformTargetWeights N M, isDist_uniformTargetWeights N hM⟩

public theorem prolifLoss_eq (hN : 0 < N) (hM : 0 < M)
    (p : Fin N ⊕ Fin M → EuclideanSpace ℝ (Fin k)) (n : Fin N → {x : ℝ // 0 < x}) :
    prolifLoss hN hM p n = earthmover (squaredCost p)
      ⟨prolifWeights n, isDist_prolifWeights hN n⟩
      ⟨uniformTargetWeights N M, isDist_uniformTargetWeights N hM⟩ := by
  rw [prolifLoss]

/-- **Rectangular transport plans of the loss.** Let there be $N$ source cells and $M$ target
cells, and let $n_i > 0$ be the expected number of descendants of the source cell $i$. A
rectangular plan is an $N \times M$ matrix $\pi$ with nonnegative entries whose row sums are the
source weights $\alpha_i = n_i / \sum_{i'} n_{i'}$ and whose column sums are the uniform target
weights $\beta_j = 1 / M$.

Source: as defined on the repository page [Proliferation-weighted optimal transport
loss](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/potential-landscape-models-of-cell-differentiation/proliferation-weighted-optimal-transport-loss.md),
which credits [G. H. T. Yeo, S. D. Saksena and D. K. Gifford, *Generative modeling of single-cell
time series with PRESCIENT enables prediction of cell trajectories with interventions* (Methods,
Equations (4)-(9))][yeo2021generative] (not read; unverified). -/
def IsRectangularPlan (n : Fin N → {x : ℝ // 0 < x}) (π : Fin N → Fin M → ℝ) : Prop :=
  (∀ i j, 0 ≤ π i j) ∧ (∀ i, ∑ j, π i j = (n i).1 / ∑ i', (n i').1) ∧
    (∀ j, ∑ i, π i j = (M : ℝ)⁻¹)

public theorem isRectangularPlan_iff (n : Fin N → {x : ℝ // 0 < x}) (π : Fin N → Fin M → ℝ) :
    IsRectangularPlan n π ↔ (∀ i j, 0 ≤ π i j) ∧
      (∀ i, ∑ j, π i j = (n i).1 / ∑ i', (n i').1) ∧ (∀ j, ∑ i, π i j = (M : ℝ)⁻¹) := by
  rw [IsRectangularPlan]

-- A coupling of the source and target weights vanishes unless it sends a source to a target:
-- the rows at targets and the columns at sources have sum zero and nonnegative entries.
private theorem coupling_eq_zero {n : Fin N → {x : ℝ // 0 < x}} {π : (Fin N ⊕ Fin M) →
    (Fin N ⊕ Fin M) → ℝ} (hπ : IsCoupling (prolifWeights n) (uniformTargetWeights N M) π)
    (u v : Fin N ⊕ Fin M) (h : ¬ (u.isLeft ∧ v.isRight)) : π u v = 0 := by
  obtain ⟨hnn, hrow, hcol⟩ := hπ
  rcases u with i | j
  · rcases v with i' | j'
    · have hzero : ∑ w, π w (Sum.inl i') = 0 := by
        rw [hcol]; exact uniformTargetWeights_inl N M i'
      exact le_antisymm ((Finset.single_le_sum (fun w _ => hnn w (Sum.inl i'))
        (Finset.mem_univ (Sum.inl i))).trans hzero.le) (hnn _ _)
    · exact absurd ⟨rfl, rfl⟩ h
  · have hzero : ∑ w, π (Sum.inr j) w = 0 := by
      rw [hrow]; exact prolifWeights_inr n j
    exact le_antisymm ((Finset.single_le_sum (fun w _ => hnn (Sum.inr j) w)
      (Finset.mem_univ v)).trans hzero.le) (hnn _ _)

-- The cost of a coupling is the cost of its source-to-target block.
private theorem transportCost_eq_rect {n : Fin N → {x : ℝ // 0 < x}}
    {p : Fin N ⊕ Fin M → EuclideanSpace ℝ (Fin k)} {π : (Fin N ⊕ Fin M) → (Fin N ⊕ Fin M) → ℝ}
    (hπ : IsCoupling (prolifWeights n) (uniformTargetWeights N M) π) :
    transportCost (squaredCost p) π =
      ∑ i, ∑ j, π (Sum.inl i) (Sum.inr j) * squaredCost p (Sum.inl i) (Sum.inr j) := by
  rw [transportCost, Fintype.sum_sum_type]
  have hr : ∀ j : Fin M, ∑ v, π (Sum.inr j) v * squaredCost p (Sum.inr j) v = 0 :=
    fun j => Finset.sum_eq_zero fun v _ => by
      rw [coupling_eq_zero hπ _ v (by simp), zero_mul]
  have hl : ∀ i : Fin N, ∑ v, π (Sum.inl i) v * squaredCost p (Sum.inl i) v =
      ∑ j, π (Sum.inl i) (Sum.inr j) * squaredCost p (Sum.inl i) (Sum.inr j) := fun i => by
    rw [Fintype.sum_sum_type]
    have : ∀ i' : Fin N, π (Sum.inl i) (Sum.inl i') * squaredCost p (Sum.inl i) (Sum.inl i') = 0 :=
      fun i' => by rw [coupling_eq_zero hπ _ (Sum.inl i') (by simp), zero_mul]
    rw [Finset.sum_congr rfl fun i' _ => this i', Finset.sum_const_zero, zero_add]
  rw [Finset.sum_congr rfl fun i _ => hl i, Finset.sum_congr rfl fun j _ => hr j,
    Finset.sum_const_zero, add_zero]

/-- **The proliferation-weighted loss is the rectangular linear program of the page.** Let there
be $N \ge 1$ source cells and $M \ge 1$ target cells, let $p$ give each cell its position in a
Euclidean space, $x_i$ for the source cell $i$ and $y_j$ for the target cell $j$, and let
$n_i > 0$ be the expected number of descendants of the source cell $i$. Then the
proliferation-weighted optimal transport loss equals

$$
\inf_{\pi} \sum_{i, j} \pi_{ij} C_{ij}, \qquad \pi_{ij} \ge 0, \quad \sum_j \pi_{ij} = \alpha_i,
\quad \sum_i \pi_{ij} = \beta_j,
$$

the infimum over the $N \times M$ rectangular plans $\pi$, where
$C_{ij} = \lVert x_i - y_j \rVert^2$, $\alpha_i = n_i / \sum_{i'} n_{i'}$ and $\beta_j = 1 / M$.

Source: as stated on the repository page [Proliferation-weighted optimal transport
loss](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/potential-landscape-models-of-cell-differentiation/proliferation-weighted-optimal-transport-loss.md),
which credits [G. H. T. Yeo, S. D. Saksena and D. K. Gifford, *Generative modeling of single-cell
time series with PRESCIENT enables prediction of cell trajectories with interventions* (Methods,
Equations (4)-(9))][yeo2021generative] (not read; unverified). -/
public theorem prolifLoss_eq_rectangular (hN : 0 < N) (hM : 0 < M)
    (p : Fin N ⊕ Fin M → EuclideanSpace ℝ (Fin k)) (n : Fin N → {x : ℝ // 0 < x}) :
    prolifLoss hN hM p n = ⨅ π : {π : Fin N → Fin M → ℝ // IsRectangularPlan n π},
      ∑ i, ∑ j, π.1 i j * ‖p (Sum.inl i) - p (Sum.inr j)‖ ^ 2 := by
  -- A transport plan between the source and target weights vanishes unless it sends a source to a
  -- target (`coupling_eq_zero`), so its cost is that of its source-to-target block.
  have hcost : ∀ (i : Fin N) (j : Fin M), squaredCost p (Sum.inl i) (Sum.inr j) =
      ‖p (Sum.inl i) - p (Sum.inr j)‖ ^ 2 := fun i j => squaredCost_apply p _ _
  -- Both index sets are nonempty: the independent plan couples the two weight vectors.
  have : Nonempty {π : Fin N → Fin M → ℝ // IsRectangularPlan n π} := by
    refine ⟨⟨fun i j => ((n i).1 / ∑ i', (n i').1) * (M : ℝ)⁻¹, fun i j => ?_, fun i => ?_,
      fun j => ?_⟩⟩
    · have := (isDist_prolifWeights (M := M) hN n).1 (Sum.inl i)
      rw [prolifWeights_inl] at this
      positivity
    · rw [← Finset.mul_sum]
      simp [Finset.card_univ, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hM.ne' : (M : ℝ) ≠ 0)]
    · rw [← Finset.sum_mul]
      have h := (isDist_prolifWeights (M := M) hN n).2
      rw [Fintype.sum_sum_type] at h
      simp only [prolifWeights_inl, prolifWeights_inr, Finset.sum_const_zero, add_zero] at h
      rw [h, one_mul]
  have : Nonempty {π // IsCoupling (prolifWeights (M := M) n) (uniformTargetWeights N M) π} :=
    nonempty_couplingSubtype ⟨prolifWeights n, isDist_prolifWeights hN n⟩
      ⟨uniformTargetWeights N M, isDist_uniformTargetWeights N hM⟩
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun q => ?_
    obtain ⟨hnn, hrow, hcol⟩ := q.2
    set π : (Fin N ⊕ Fin M) → (Fin N ⊕ Fin M) → ℝ :=
      fun u v => Sum.elim (fun i => Sum.elim (fun _ => (0 : ℝ)) (fun j => q.1 i j) v)
        (fun _ => (0 : ℝ)) u with hπdef
    have hmem : IsCoupling (prolifWeights n) (uniformTargetWeights N M) π := by
      refine ⟨fun u v => ?_, fun u => ?_, fun v => ?_⟩
      · rcases u with i | j
        · rcases v with i' | j' <;> simp [hπdef, hnn]
        · simp [hπdef]
      · rcases u with i | j
        · rw [Fintype.sum_sum_type]
          simp only [hπdef, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, zero_add]
          rw [hrow i, prolifWeights_inl]
        · simp [hπdef, prolifWeights_inr]
      · rcases v with i' | j'
        · simp [hπdef, uniformTargetWeights_inl]
        · rw [Fintype.sum_sum_type]
          simp only [hπdef, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero]
          rw [hcol j', uniformTargetWeights_inr]
    rw [prolifLoss_eq]
    refine (ciInf_le ⟨0, ?_⟩ (⟨π, hmem⟩ :
      {π // IsCoupling (prolifWeights n) (uniformTargetWeights N M) π})).trans ?_
    · rintro x ⟨σ, rfl⟩
      exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
        mul_nonneg (σ.2.1 u v) (by rw [squaredCost_apply]; positivity)
    · rw [transportCost_eq_rect hmem]
      refine le_of_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
      rw [hcost i j]
      rfl
  · refine le_ciInf fun σ => ?_
    obtain ⟨hnn, hrow, hcol⟩ := σ.2
    have hrect : IsRectangularPlan n (fun i j => σ.1 (Sum.inl i) (Sum.inr j)) := by
      refine ⟨fun i j => hnn _ _, fun i => ?_, fun j => ?_⟩
      · have := hrow (Sum.inl i)
        simp only [Fintype.sum_sum_type, prolifWeights_inl] at this
        rw [← this, Finset.sum_eq_zero (fun i' _ =>
          coupling_eq_zero σ.2 (Sum.inl i) (Sum.inl i') (by simp)), zero_add]
      · have := hcol (Sum.inr j)
        simp only [Fintype.sum_sum_type, uniformTargetWeights_inr] at this
        rw [← this, Finset.sum_eq_zero (fun j' _ =>
          coupling_eq_zero σ.2 (Sum.inr j') (Sum.inr j) (by simp)), add_zero]
    refine (ciInf_le ⟨0, ?_⟩ (⟨_, hrect⟩ :
      {π : Fin N → Fin M → ℝ // IsRectangularPlan n π})).trans ?_
    · rintro x ⟨q, rfl⟩
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (q.2.1 i j) (by positivity)
    · rw [transportCost_eq_rect σ.2]
      refine le_of_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_).symm
      rw [hcost i j]

/-- **Expected number of descendants of one cell.** Under a birth–death process with birth rate
$b$ and death rate $d$, the expected number of descendants of one cell over an interval of length
$\Delta t$ is $n = \exp(\Delta t\,(b - d))$. The definition is this expression and does not
require $b$, $d$ or $\Delta t$ to be nonnegative.

Source: as defined on the repository page [Proliferation-weighted optimal transport
loss](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/potential-landscape-models-of-cell-differentiation/proliferation-weighted-optimal-transport-loss.md),
which credits [G. H. T. Yeo, S. D. Saksena and D. K. Gifford, *Generative modeling of single-cell
time series with PRESCIENT enables prediction of cell trajectories with interventions* (Methods,
Equations (4)-(9))][yeo2021generative] (not read; unverified). -/
noncomputable def expectedDescendants (b d Δt : ℝ) : ℝ := Real.exp (Δt * (b - d))

/-- **Growth rate of the birth–death process.** With birth rate $b$ and death rate $d$ the growth
rate is $g = b - d$, which for a positive interval length $\Delta t$ is $\log n / \Delta t$ for
the expected number of descendants $n$ over that interval.

Source: as defined on the repository page [Proliferation-weighted optimal transport
loss](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/potential-landscape-models-of-cell-differentiation/proliferation-weighted-optimal-transport-loss.md),
which credits [G. H. T. Yeo, S. D. Saksena and D. K. Gifford, *Generative modeling of single-cell
time series with PRESCIENT enables prediction of cell trajectories with interventions* (Methods,
Equations (4)-(9))][yeo2021generative] (not read; unverified). -/
def growthRate (b d : ℝ) : ℝ := b - d

public theorem expectedDescendants_def (b d Δt : ℝ) :
    expectedDescendants b d Δt = Real.exp (Δt * (b - d)) := by
  rw [expectedDescendants]

public theorem growthRate_def (b d : ℝ) : growthRate b d = b - d := by
  rw [growthRate]

/-- **The growth rate is the logarithm of the expected number of descendants per unit time.** For
birth rate $b$, death rate $d$ and an interval of positive length $\Delta t$, the growth rate
$g = b - d$ equals $\log n / \Delta t$, where $n = \exp(\Delta t\,(b - d))$ is the expected number
of descendants of one cell over the interval.

Source: as stated on the repository page [Proliferation-weighted optimal transport
loss](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/potential-landscape-models-of-cell-differentiation/proliferation-weighted-optimal-transport-loss.md),
which credits [G. H. T. Yeo, S. D. Saksena and D. K. Gifford, *Generative modeling of single-cell
time series with PRESCIENT enables prediction of cell trajectories with interventions* (Methods,
Equations (4)-(9))][yeo2021generative] (not read; unverified). -/
public theorem growthRate_eq_log_expectedDescendants (b d : ℝ) {Δt : ℝ} (hΔt : 0 < Δt) :
    growthRate b d = Real.log (expectedDescendants b d Δt) / Δt := by
  rw [growthRate, expectedDescendants, Real.log_exp, mul_comm, mul_div_assoc,
    div_self hΔt.ne', mul_one]

/-- **The expected number of descendants is the mean of the linear birth–death process.** For
birth rate $b \ge 0$, death rate $d \ge 0$ and an interval of length $\Delta t \ge 0$, the number
$n = \exp(\Delta t\,(b - d))$ is the mean population size at time $\Delta t$ of the linear
birth–death process started from one cell: writing $X_{\Delta t}$ for the population size at time
$\Delta t$ of that process, $n$ is the sum of $m \cdot \Pr[X_{\Delta t} = m]$ over the population
sizes $m \ge 0$.

Source: as stated on the repository page [Proliferation-weighted optimal transport
loss](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/potential-landscape-models-of-cell-differentiation/proliferation-weighted-optimal-transport-loss.md),
which credits [G. H. T. Yeo, S. D. Saksena and D. K. Gifford, *Generative modeling of single-cell
time series with PRESCIENT enables prediction of cell trajectories with interventions* (Methods,
Equations (4)-(9))][yeo2021generative] (not read; unverified). -/
public theorem expectedDescendants_eq_mean {b d Δt : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hΔt : 0 ≤ Δt) :
    HasSum (fun m : ℕ => (m : ℝ) * MathlibExt.Probability.LinearBirthDeath.prob b d Δt m)
      (expectedDescendants b d Δt) := by
  rw [expectedDescendants, mul_comm Δt (b - d)]
  exact MathlibExt.Probability.LinearBirthDeath.hasSum_mul_prob hb hd hΔt

end Domains.Biology.SystemsBiology.ProliferationTransport
