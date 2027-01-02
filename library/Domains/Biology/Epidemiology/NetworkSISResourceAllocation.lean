/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Linear cost-to-go bounds and convex sparse resource allocation for network SIS spreading

* `costToGo_bound`: a family of nonnegative row vectors satisfying the stagewise
  dynamic-programming inequalities bounds the discounted risk of every trajectory of the
  discrete-time network SIS model and of its linearization.
* `convex_reformulation`: after the logarithmic change of variables, the positive cost-to-go
  certificates with rates within their bounds form a convex set, cut out by bounds on the
  resource costs and by sums of exponentials of linear functions, and the problems of minimizing
  the certified risk under per-stage budgets and of minimizing the total resource under a risk
  bound have convex feasible sets and convex objectives.
-/

public section

namespace Domains.Biology.Epidemiology.NetworkSISResourceAllocation

open Matrix Finset Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ} [NeZero K]

/-- **Network SIS data.** The setup of the page: a directed graph on a finite set of nodes, given
by its set of edges $(i, j)$ along which node $j$ can infect node $i$, a time step $h > 0$, a
nonnegative row vector $C$ of costs and a discount factor $\alpha \in (0, 1]$. Edges are ordered
pairs, so an undirected graph is the case of a symmetric edge set; this is introduced here. It
does not require the graph to be without loops.

Source: as defined on the repository page [Linear cost-to-go bounds and convex sparse resource
allocation for network SIS spreading](https://github.com/facebookresearch/atlas-lean/blob/3ac9fa9606e236cacdaea3768006b8da15ecbd3e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/spreading-processes-on-networks/sparse-resource-allocation-for-network-spreading-processes/linear-cost-to-go-bounds-and-convex-sparse-allocation-for-network-sis.md),
which credits [Vera L. J. Somers, Ian R. Manchester, *Multi-Stage Sparse Resource Allocation for
Control of Spreading Processes over Networks* (Section 2 (model and problems), Proposition 1,
Proposition 2, Proposition 3)][somers2022multi] (not read; unverified). -/
structure Network (ι : Type*) where
  /-- The edges $(i, j)$: node $j$ can infect node $i$. -/
  edges : Finset (ι × ι)
  /-- The time step $h$. -/
  h : ℝ
  /-- The time step is positive. -/
  h_pos : 0 < h
  /-- The row vector $C$ of costs. -/
  C : ι → ℝ
  /-- The costs are nonnegative. -/
  C_nonneg : ∀ i, 0 ≤ C i
  /-- The discount factor $\alpha$. -/
  α : ℝ
  /-- The discount factor is positive. -/
  α_pos : 0 < α
  /-- The discount factor is at most one. -/
  α_le_one : α ≤ 1

/-- **Spreading matrix.** For a set $E$ of edges $(i, j)$ of a directed graph on a finite set of
nodes and spreading rates $\beta_{ij}$ on the edges, the matrix whose entry $(i, j)$ is
$\beta_{ij}$ for an edge $(i, j)$ and $0$ otherwise. It does not require the rates to be positive.

Source: as defined on the repository page [Linear cost-to-go bounds and convex sparse resource
allocation for network SIS spreading](https://github.com/facebookresearch/atlas-lean/blob/3ac9fa9606e236cacdaea3768006b8da15ecbd3e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/spreading-processes-on-networks/sparse-resource-allocation-for-network-spreading-processes/linear-cost-to-go-bounds-and-convex-sparse-allocation-for-network-sis.md),
which credits [Vera L. J. Somers, Ian R. Manchester, *Multi-Stage Sparse Resource Allocation for
Control of Spreading Processes over Networks* (Section 2 (model and problems), Proposition 1,
Proposition 2, Proposition 3)][somers2022multi] (not read; unverified). -/
def spread (E : Finset (ι × ι)) (β : E → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if hij : (i, j) ∈ E then β ⟨(i, j), hij⟩ else 0

/-- **The discrete-time network SIS step.** For a set $E$ of edges, a time step $h$, spreading
rates $\beta_{ij}$ on the edges and recovery rates $\delta_i$, the state $x$ is sent to
$x_i + h(1 - x_i)\sum_j \beta_{ij} x_j - h\delta_i x_i$, the sum over the edges $(i, j)$. It does
not require $h > 0$ or the rates to be positive.

Source: as defined on the repository page [Linear cost-to-go bounds and convex sparse resource
allocation for network SIS spreading](https://github.com/facebookresearch/atlas-lean/blob/3ac9fa9606e236cacdaea3768006b8da15ecbd3e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/spreading-processes-on-networks/sparse-resource-allocation-for-network-spreading-processes/linear-cost-to-go-bounds-and-convex-sparse-allocation-for-network-sis.md),
which credits [Vera L. J. Somers, Ian R. Manchester, *Multi-Stage Sparse Resource Allocation for
Control of Spreading Processes over Networks* (Section 2 (model and problems), Proposition 1,
Proposition 2, Proposition 3)][somers2022multi] (not read; unverified). -/
def step (E : Finset (ι × ι)) (h : ℝ) (β : E → ℝ) (δ x : ι → ℝ) : ι → ℝ :=
  fun i => x i + h * (1 - x i) * (spread E β *ᵥ x) i - h * δ i * x i

/-- **The linearization at the disease-free state.** For a set $E$ of edges, a time step $h$,
spreading rates $\beta_{ij}$ on the edges and recovery rates $\delta_i$, the matrix $A$ with
$a_{ii} = 1 - h\delta_i + h\beta_{ii}$ and $a_{ij} = h\beta_{ij}$ for $i \ne j$, where
$\beta_{ij} = 0$ when $(i, j)$ is not an edge. On a graph without loops, as on the page,
$a_{ii} = 1 - h\delta_i$. It does not require $h > 0$ or the rates to be positive.

Source: as defined on the repository page [Linear cost-to-go bounds and convex sparse resource
allocation for network SIS spreading](https://github.com/facebookresearch/atlas-lean/blob/3ac9fa9606e236cacdaea3768006b8da15ecbd3e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/spreading-processes-on-networks/sparse-resource-allocation-for-network-spreading-processes/linear-cost-to-go-bounds-and-convex-sparse-allocation-for-network-sis.md),
which credits [Vera L. J. Somers, Ian R. Manchester, *Multi-Stage Sparse Resource Allocation for
Control of Spreading Processes over Networks* (Section 2 (model and problems), Proposition 1,
Proposition 2, Proposition 3)][somers2022multi] (not read; unverified). -/
def linearization (E : Finset (ι × ι)) (h : ℝ) (β : E → ℝ) (δ : ι → ℝ) : Matrix ι ι ℝ :=
  1 - h • Matrix.diagonal δ + h • spread E β

/-- **The stage of a time.** With $K \ge 1$ stages, time $m + 1$ ($m \ge 0$) is in stage
$\min(m + 1, K)$. Reading "the changes persist" as the rates of stage $K$ applying at every time
after stage $K$, and indexing stage $k$ by $k - 1$, are introduced here. It does not require
$K > 1$.

Source: as defined on the repository page [Linear cost-to-go bounds and convex sparse resource
allocation for network SIS spreading](https://github.com/facebookresearch/atlas-lean/blob/3ac9fa9606e236cacdaea3768006b8da15ecbd3e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/spreading-processes-on-networks/sparse-resource-allocation-for-network-spreading-processes/linear-cost-to-go-bounds-and-convex-sparse-allocation-for-network-sis.md),
which credits [Vera L. J. Somers, Ian R. Manchester, *Multi-Stage Sparse Resource Allocation for
Control of Spreading Processes over Networks* (Section 2 (model and problems), Proposition 1,
Proposition 2, Proposition 3)][somers2022multi] (not read; unverified). -/
def stageOf (K : ℕ) [NeZero K] (m : ℕ) : Fin K :=
  ⟨min m (K - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (NeZero.pos K) one_pos)⟩

/-- **The next stage.** With $K \ge 1$ stages, stage $k$ is followed by stage $k + 1$ when
$k < K$, and stage $K$ by itself. It does not require $K > 1$.

Source: as defined on the repository page [Linear cost-to-go bounds and convex sparse resource
allocation for network SIS spreading](https://github.com/facebookresearch/atlas-lean/blob/3ac9fa9606e236cacdaea3768006b8da15ecbd3e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/spreading-processes-on-networks/sparse-resource-allocation-for-network-spreading-processes/linear-cost-to-go-bounds-and-convex-sparse-allocation-for-network-sis.md),
which credits [Vera L. J. Somers, Ian R. Manchester, *Multi-Stage Sparse Resource Allocation for
Control of Spreading Processes over Networks* (Section 2 (model and problems), Proposition 1,
Proposition 2, Proposition 3)][somers2022multi] (not read; unverified). -/
def nextStage (s : Fin K) : Fin K :=
  stageOf K ((s : ℕ) + 1)

/-- **Linear cost-to-go certificates.** For a set $E$ of edges, a time step $h$, a row vector $C$
of costs, a discount factor $\alpha$, $K \ge 1$ stages, and spreading rates $\beta^k_{ij}$ on the
edges and recovery rates $\delta^k_i$ in each stage $k = 1, \dots, K$, the row vectors
$p^1, \dots, p^K$ are elementwise nonnegative and satisfy $p^k \ge C + \alpha\, p^{k+1} A^k$ for
$k < K$ and $p^K \ge C + \alpha\, p^K A^K$, with $A^k$ the linearization of stage $k$. It does not
require $h > 0$, $C \ge 0$ or $0 < \alpha \le 1$.

Source: as defined on the repository page [Linear cost-to-go bounds and convex sparse resource
allocation for network SIS spreading](https://github.com/facebookresearch/atlas-lean/blob/3ac9fa9606e236cacdaea3768006b8da15ecbd3e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/spreading-processes-on-networks/sparse-resource-allocation-for-network-spreading-processes/linear-cost-to-go-bounds-and-convex-sparse-allocation-for-network-sis.md),
which credits [Vera L. J. Somers, Ian R. Manchester, *Multi-Stage Sparse Resource Allocation for
Control of Spreading Processes over Networks* (Section 2 (model and problems), Proposition 1,
Proposition 2, Proposition 3)][somers2022multi] (not read; unverified). -/
def IsCostToGo (E : Finset (ι × ι)) (h : ℝ) (C : ι → ℝ) (α : ℝ) (β : Fin K → E → ℝ)
    (δ : Fin K → ι → ℝ) (p : Fin K → ι → ℝ) : Prop :=
  ∀ s i, 0 ≤ p s i ∧ C i + α * (p (nextStage s) ᵥ* linearization E h (β s) (δ s)) i ≤ p s i

omit [Fintype ι] [DecidableEq ι] in
theorem stageOf_val (m : ℕ) : (stageOf K m : ℕ) = min m (K - 1) := by
  simp [stageOf]

omit [Fintype ι] [DecidableEq ι] in
theorem nextStage_eq (s : Fin K) : nextStage s = stageOf K ((s : ℕ) + 1) := by
  rw [nextStage]

omit [Fintype ι] in
theorem spread_apply (E : Finset (ι × ι)) (β : E → ℝ) (i j : ι) :
    spread E β i j = if hij : (i, j) ∈ E then β ⟨(i, j), hij⟩ else 0 := by
  rw [spread, Matrix.of_apply]

theorem step_apply (E : Finset (ι × ι)) (h : ℝ) (β : E → ℝ) (δ x : ι → ℝ) (i : ι) :
    step E h β δ x i = x i + h * (1 - x i) * (spread E β *ᵥ x) i - h * δ i * x i := by
  rw [step]

omit [Fintype ι] in
theorem linearization_eq (E : Finset (ι × ι)) (h : ℝ) (β : E → ℝ) (δ : ι → ℝ) :
    linearization E h β δ = 1 - h • Matrix.diagonal δ + h • spread E β := by
  rw [linearization]

theorem isCostToGo_iff (E : Finset (ι × ι)) (h : ℝ) (C : ι → ℝ) (α : ℝ) (β : Fin K → E → ℝ)
    (δ : Fin K → ι → ℝ) (p : Fin K → ι → ℝ) :
    IsCostToGo E h C α β δ p ↔ ∀ s i, 0 ≤ p s i ∧
      C i + α * (p (nextStage s) ᵥ* linearization E h (β s) (δ s)) i ≤ p s i := by
  rw [IsCostToGo]

/-! ### The dynamic-programming bound -/

variable {E : Finset (ι × ι)} {h : ℝ}

omit [Fintype ι] in
private theorem spread_nonneg {β : E → ℝ} (hβ : ∀ e, 0 < β e) (i j : ι) :
    0 ≤ spread E β i j := by
  rw [spread_apply]
  split_ifs
  · exact (hβ _).le
  · exact le_rfl

private theorem spread_mulVec_nonneg {β : E → ℝ} (hβ : ∀ e, 0 < β e) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (i : ι) : 0 ≤ (spread E β *ᵥ x) i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (spread_nonneg hβ i j) (hx j)

private theorem linearization_mulVec (β : E → ℝ) (δ x : ι → ℝ) (i : ι) :
    (linearization E h β δ *ᵥ x) i = x i - h * δ i * x i + h * (spread E β *ᵥ x) i := by
  rw [linearization, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
  ring

private theorem step_le (hh : 0 < h) (β : E → ℝ) (δ : ι → ℝ) (hβ : ∀ e, 0 < β e) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (i : ι) : step E h β δ x i ≤ (linearization E h β δ *ᵥ x) i := by
  rw [step_apply, linearization_mulVec]
  nlinarith [mul_nonneg (mul_nonneg hh.le (hx i)) (spread_mulVec_nonneg hβ hx i)]

private theorem step_mem (hh : 0 < h) (β : E → ℝ) (δ : ι → ℝ) (hβ : ∀ e, 0 < β e)
    (hδ : ∀ i, 0 < δ i) (hhβ : ∀ i, h * ∑ j, spread E β i j < 1) {x : ι → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) (hhδ : ∀ i, h * δ i ≤ 1) (i : ι) :
    step E h β δ x i ∈ Set.Icc 0 1 := by
  have hx0 : ∀ j, 0 ≤ x j := fun j => (hx j).1
  have hB := spread_mulVec_nonneg hβ hx0 i
  have hBle : (spread E β *ᵥ x) i ≤ ∑ j, spread E β i j :=
    Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (spread_nonneg hβ i j) (hx j).2
  have h1 := (hx i).1
  have h2 := (hx i).2
  have hd := hδ i
  have hb := hhβ i
  have hdd := hhδ i
  rw [step_apply]
  constructor
  · nlinarith [mul_nonneg (mul_nonneg hh.le (sub_nonneg.2 h2)) hB, mul_nonneg h1 (sub_nonneg.2 hdd)]
  · nlinarith [mul_le_mul_of_nonneg_left hBle (mul_nonneg hh.le (sub_nonneg.2 h2)),
      mul_nonneg (mul_nonneg hh.le hd.le) h1]

omit [Fintype ι] [DecidableEq ι] in
private theorem nextStage_stageOf (m : ℕ) : nextStage (stageOf K m) = stageOf K (m + 1) := by
  ext
  simp only [nextStage, stageOf]
  omega

omit [Fintype ι] [DecidableEq ι] in
private theorem stageOf_zero : stageOf K 0 = ⟨0, NeZero.pos K⟩ := by
  ext
  simp [stageOf]

-- The telescoping argument for a nonnegative trajectory dominated by the linear system.
private theorem bound_of_le {C : ι → ℝ} {α : ℝ} (hC0 : ∀ i, 0 ≤ C i) (hα : 0 < α)
    (hα1 : α ≤ 1) {β : Fin K → E → ℝ} {δ : Fin K → ι → ℝ} {p : Fin K → ι → ℝ}
    (hp : IsCostToGo E h C α β δ p) {x : ℕ → ι → ℝ} (hx : ∀ m i, 0 ≤ x m i)
    (hle : ∀ m i, x (m + 1) i ≤
      (linearization E h (β (stageOf K m)) (δ (stageOf K m)) *ᵥ x m) i) :
    Summable (fun m => α ^ (m + 1) * (C ⬝ᵥ x m)) ∧
      ∑' m, α ^ (m + 1) * (C ⬝ᵥ x m) ≤ p (stageOf K 0) ⬝ᵥ x 0 := by
  have hC : ∀ m, 0 ≤ C ⬝ᵥ x m := fun m =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hC0 i) (hx m i)
  have hpx : ∀ s m, 0 ≤ p s ⬝ᵥ x m := fun s m =>
    Finset.sum_nonneg fun i _ => mul_nonneg ((hp s i).1) (hx m i)
  -- one step of the dynamic-programming inequality
  have hstep : ∀ m, C ⬝ᵥ x m + α * (p (stageOf K (m + 1)) ⬝ᵥ x (m + 1)) ≤
      p (stageOf K m) ⬝ᵥ x m := by
    intro m
    set s := stageOf K m
    have h1 : C ⬝ᵥ x m + α * ((p (nextStage s) ᵥ* linearization E h (β s) (δ s)) ⬝ᵥ x m) ≤
        p s ⬝ᵥ x m := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_right (hp s i).2 (hx m i)
      linarith
    have h2 : p (nextStage s) ⬝ᵥ x (m + 1) ≤
        (p (nextStage s) ᵥ* linearization E h (β s) (δ s)) ⬝ᵥ x m := by
      rw [← Matrix.dotProduct_mulVec]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle m i) ((hp _ i).1)
    rw [← nextStage_stageOf]
    nlinarith [mul_le_mul_of_nonneg_left h2 hα.le]
  -- telescoping
  have htel : ∀ n, ∑ m ∈ range n, α ^ m * (C ⬝ᵥ x m) +
      α ^ n * (p (stageOf K n) ⬝ᵥ x n) ≤ p (stageOf K 0) ⬝ᵥ x 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := mul_le_mul_of_nonneg_left (hstep n) (pow_nonneg hα.le n)
      rw [pow_succ]
      nlinarith
  have hsum : ∀ n, ∑ m ∈ range n, α ^ (m + 1) * (C ⬝ᵥ x m) ≤ p (stageOf K 0) ⬝ᵥ x 0 := by
    intro n
    refine le_trans (Finset.sum_le_sum fun m _ => ?_) ((le_add_of_nonneg_right
      (mul_nonneg (pow_nonneg hα.le n) (hpx _ n))).trans (htel n))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hα.le hα1 (Nat.le_succ m)) (hC m)
  have hnn : ∀ m, 0 ≤ α ^ (m + 1) * (C ⬝ᵥ x m) := fun m =>
    mul_nonneg (pow_nonneg hα.le _) (hC m)
  exact ⟨summable_of_sum_range_le hnn hsum, Real.tsum_le_of_sum_range_le hnn hsum⟩

/-- **Linear cost-to-go functions bound the risk.** For network SIS data on $n$ nodes with edge
set $E$, time step $h > 0$, costs $C \ge 0$ and discount factor $\alpha \in (0, 1]$, let $K \ge 1$,
and in each stage $k = 1, \dots, K$ let the spreading rates $\beta^k_{ij}$ on the edges and the
recovery rates $\delta^k_i$ be positive, with $h\delta^k_i \le 1$ and $h\sum_j \beta^k_{ij} < 1$
(sums over the edges $(i, j)$). Stage $k$ has the SIS step
$F^k(x)_i = x_i + h(1 - x_i)\sum_j \beta^k_{ij} x_j - h\delta^k_i x_i$ and its linearization $A^k$,
with $a^k_{ii} = 1 - h\delta^k_i + h\beta^k_{ii}$ and $a^k_{ij} = h\beta^k_{ij}$ for $i \ne j$
($\beta^k_{ij} = 0$ off the edges); time $m + 1$ is in stage $\min(m + 1, K)$, so after stage $K$
its rates persist. Let $p^1, \dots, p^K$ be elementwise nonnegative row vectors with
$p^k \ge C + \alpha\, p^{k+1} A^k$ for $k < K$ and $p^K \ge C + \alpha\, p^K A^K$. Then for every
trajectory of the network SIS model, $x^{m+1} = F^{\min(m, K)}(x^m)$ with $x^1 \in [0, 1]^n$, and
for every trajectory of its linearization, $x^{m+1} = A^{\min(m, K)} x^m$ with $x^1 \ge 0$, the
risk $J(x^1) = \sum_{m \ge 1} \alpha^m C x^m$ is a convergent series and $J(x^1) \le p^1 x^1$.

Source: derived here from the repository page [Linear cost-to-go bounds and convex sparse resource
allocation for network SIS spreading](https://github.com/facebookresearch/atlas-lean/blob/3ac9fa9606e236cacdaea3768006b8da15ecbd3e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/spreading-processes-on-networks/sparse-resource-allocation-for-network-spreading-processes/linear-cost-to-go-bounds-and-convex-sparse-allocation-for-network-sis.md),
which credits [Vera L. J. Somers, Ian R. Manchester, *Multi-Stage Sparse Resource Allocation for
Control of Spreading Processes over Networks* (Section 2 (model and problems), Proposition 1,
Proposition 2, Proposition 3)][somers2022multi] (not read; unverified). -/
theorem costToGo_bound (N : Network ι) {β : Fin K → N.edges → ℝ} {δ : Fin K → ι → ℝ}
    (hβ : ∀ s e, 0 < β s e) (hδ : ∀ s i, 0 < δ s i) (hhδ : ∀ s i, N.h * δ s i ≤ 1)
    (hhβ : ∀ s i, N.h * ∑ j, spread N.edges (β s) i j < 1) {p : Fin K → ι → ℝ}
    (hp : IsCostToGo N.edges N.h N.C N.α β δ p) :
    (∀ x : ℕ → ι → ℝ, (∀ i, x 0 i ∈ Set.Icc 0 1) →
      (∀ m, x (m + 1) = step N.edges N.h (β (stageOf K m)) (δ (stageOf K m)) (x m)) →
      Summable (fun m => N.α ^ (m + 1) * (N.C ⬝ᵥ x m)) ∧
        ∑' m, N.α ^ (m + 1) * (N.C ⬝ᵥ x m) ≤ p ⟨0, NeZero.pos K⟩ ⬝ᵥ x 0) ∧
    (∀ x : ℕ → ι → ℝ, (∀ i, 0 ≤ x 0 i) →
      (∀ m, x (m + 1) = linearization N.edges N.h (β (stageOf K m)) (δ (stageOf K m)) *ᵥ x m) →
      Summable (fun m => N.α ^ (m + 1) * (N.C ⬝ᵥ x m)) ∧
        ∑' m, N.α ^ (m + 1) * (N.C ⬝ᵥ x m) ≤ p ⟨0, NeZero.pos K⟩ ⬝ᵥ x 0) := by
  rw [← stageOf_zero]
  refine ⟨fun x hx0 hx => ?_, fun x hx0 hx => ?_⟩
  · have hmem : ∀ m i, x m i ∈ Set.Icc 0 1 := by
      intro m
      induction m with
      | zero => exact hx0
      | succ m ih =>
        intro i
        rw [hx m]
        exact step_mem N.h_pos _ _ (hβ _) (hδ _) (hhβ _) ih (hhδ _) i
    refine bound_of_le N.C_nonneg N.α_pos N.α_le_one hp (fun m i => (hmem m i).1)
      fun m i => ?_
    rw [hx m]
    exact step_le N.h_pos _ _ (hβ _) (fun j => (hmem m j).1) i
  · have hnn : ∀ m i, 0 ≤ x m i := by
      intro m
      induction m with
      | zero => exact hx0
      | succ m ih =>
        intro i
        rw [hx m, linearization_mulVec]
        have hh := N.h_pos
        nlinarith [spread_mulVec_nonneg (hβ (stageOf K m)) ih i, ih i, hhδ (stageOf K m) i,
          mul_nonneg (sub_nonneg.2 (hhδ (stageOf K m) i)) (ih i)]
    exact bound_of_le N.C_nonneg N.α_pos N.α_le_one hp hnn fun m i => by rw [hx m]

/-! ### The convex reformulation -/

/-- **Resource-allocation data.** For a set $E$ of edges and $K \ge 1$ stages: in each stage $k$,
bounds $0 < \underline\beta^k_{ij} \le \bar\beta^k_{ij}$ on the spreading rate of each edge
$(i, j)$ and $\underline\delta^k_i \le \bar\delta^k_i < \bar\Delta$ on the recovery rate of each
node $i$, and weights $w_{ij} > 0$ on the edges and $w_{ii} > 0$ on the nodes. It does not
require $\underline\delta^k_i > 0$ or $h\bar\Delta < 1$.

Source: as defined on the repository page [Linear cost-to-go bounds and convex sparse resource
allocation for network SIS spreading](https://github.com/facebookresearch/atlas-lean/blob/3ac9fa9606e236cacdaea3768006b8da15ecbd3e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/spreading-processes-on-networks/sparse-resource-allocation-for-network-spreading-processes/linear-cost-to-go-bounds-and-convex-sparse-allocation-for-network-sis.md),
which credits [Vera L. J. Somers, Ian R. Manchester, *Multi-Stage Sparse Resource Allocation for
Control of Spreading Processes over Networks* (Section 2 (model and problems), Proposition 1,
Proposition 2, Proposition 3)][somers2022multi] (not read; unverified). -/
structure Allocation (E : Finset (ι × ι)) (K : ℕ) where
  /-- The lower bounds $\underline\beta^k_{ij}$ on the spreading rates. -/
  βlow : Fin K → E → ℝ
  /-- The upper bounds $\bar\beta^k_{ij}$ on the spreading rates. -/
  βup : Fin K → E → ℝ
  /-- The lower bounds $\underline\delta^k_i$ on the recovery rates. -/
  δlow : Fin K → ι → ℝ
  /-- The upper bounds $\bar\delta^k_i$ on the recovery rates. -/
  δup : Fin K → ι → ℝ
  /-- The bound $\bar\Delta$ above all recovery rates. -/
  Δ : ℝ
  /-- The weights $w_{ij}$ of the edges. -/
  wE : E → ℝ
  /-- The weights $w_{ii}$ of the nodes. -/
  wN : ι → ℝ
  /-- The lower bounds on the spreading rates are positive. -/
  βlow_pos : ∀ s e, 0 < βlow s e
  /-- The spreading-rate bounds are ordered. -/
  βlow_le : ∀ s e, βlow s e ≤ βup s e
  /-- The recovery-rate bounds are ordered. -/
  δlow_le : ∀ s i, δlow s i ≤ δup s i
  /-- The recovery rates stay below $\bar\Delta$. -/
  δup_lt : ∀ s i, δup s i < Δ
  /-- The edge weights are positive. -/
  wE_pos : ∀ e, 0 < wE e
  /-- The node weights are positive. -/
  wN_pos : ∀ i, 0 < wN i

namespace Allocation

/-- **The transformed feasible set.** For a set $E$ of edges, a time step $h$, costs $C$, a
discount factor $\alpha$, and resource-allocation data with rate bounds
$\underline\beta^k_{ij} \le \bar\beta^k_{ij}$ and
$\underline\delta^k_i \le \bar\delta^k_i < \bar\Delta$ and weights $w_{ij}, w_{ii}$, the points
$(y, u, v)$, with $y^k_i$ for the nodes, $u^k_{ij}$ for the edges and $v^k_i$ for the nodes in each
stage, such that $0 \le u^k_{ij} \le w_{ij}\log(\bar\beta^k_{ij}/\underline\beta^k_{ij})$,
$0 \le v^k_i \le w_{ii}\log\frac{\bar\Delta - \underline\delta^k_i}{\bar\Delta - \bar\delta^k_i}$,
and the row vectors $p^k_i = e^{y^k_i}$ are linear cost-to-go certificates for the spreading rates
$\beta^k_{ij} = \bar\beta^k_{ij} e^{-u^k_{ij}/w_{ij}}$ and the recovery rates
$\delta^k_i = \bar\Delta - (\bar\Delta - \underline\delta^k_i) e^{-v^k_i/w_{ii}}$, the rates whose
costs $u^k_{ij} = w_{ij}\log(\bar\beta^k_{ij}/\beta^k_{ij})$ and
$v^k_i = w_{ii}\log\frac{\bar\Delta - \underline\delta^k_i}{\bar\Delta - \delta^k_i}$ are $u$
and $v$. It does not require $\underline\delta^k_i > 0$, $h > 0$, $C \ge 0$,
$0 < \alpha \le 1$ or $h\bar\Delta < 1$.

Source: as defined on the repository page [Linear cost-to-go bounds and convex sparse resource
allocation for network SIS spreading](https://github.com/facebookresearch/atlas-lean/blob/3ac9fa9606e236cacdaea3768006b8da15ecbd3e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/spreading-processes-on-networks/sparse-resource-allocation-for-network-spreading-processes/linear-cost-to-go-bounds-and-convex-sparse-allocation-for-network-sis.md),
which credits [Vera L. J. Somers, Ian R. Manchester, *Multi-Stage Sparse Resource Allocation for
Control of Spreading Processes over Networks* (Section 2 (model and problems), Proposition 1,
Proposition 2, Proposition 3)][somers2022multi] (not read; unverified). -/
def feasible (A : Allocation E K) (h : ℝ) (C : ι → ℝ) (α : ℝ) :
    Set ((Fin K → ι → ℝ) × (Fin K → E → ℝ) × (Fin K → ι → ℝ)) :=
  {z | (∀ s e, 0 ≤ z.2.1 s e ∧ z.2.1 s e ≤ A.wE e * Real.log (A.βup s e / A.βlow s e)) ∧
    (∀ s i, 0 ≤ z.2.2 s i ∧
      z.2.2 s i ≤ A.wN i * Real.log ((A.Δ - A.δlow s i) / (A.Δ - A.δup s i))) ∧
    IsCostToGo E h C α (fun s e => A.βup s e * Real.exp (-z.2.1 s e / A.wE e))
      (fun s i => A.Δ - (A.Δ - A.δlow s i) * Real.exp (-z.2.2 s i / A.wN i))
      fun s i => Real.exp (z.1 s i)}

theorem mem_feasible (A : Allocation E K) (h : ℝ) (C : ι → ℝ) (α : ℝ)
    (z : (Fin K → ι → ℝ) × (Fin K → E → ℝ) × (Fin K → ι → ℝ)) :
    z ∈ A.feasible h C α ↔
      (∀ s e, 0 ≤ z.2.1 s e ∧ z.2.1 s e ≤ A.wE e * Real.log (A.βup s e / A.βlow s e)) ∧
      (∀ s i, 0 ≤ z.2.2 s i ∧
        z.2.2 s i ≤ A.wN i * Real.log ((A.Δ - A.δlow s i) / (A.Δ - A.δup s i))) ∧
      IsCostToGo E h C α (fun s e => A.βup s e * Real.exp (-z.2.1 s e / A.wE e))
        (fun s i => A.Δ - (A.Δ - A.δlow s i) * Real.exp (-z.2.2 s i / A.wN i))
        fun s i => Real.exp (z.1 s i) := by
  rw [feasible, Set.mem_ofPred_eq]

variable (A : Allocation E K) {C : ι → ℝ} {α : ℝ}

-- The row vector times the linearization.
private theorem vecMul_linearization (β : E → ℝ) (δ q : ι → ℝ) (i : ι) :
    (q ᵥ* linearization E h β δ) i = q i - h * δ i * q i + h * ∑ j, q j * spread E β j i := by
  rw [linearization, Matrix.vecMul_add, Matrix.vecMul_sub, Matrix.vecMul_one,
    Matrix.vecMul_smul, Matrix.vecMul_smul]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul_diagonal]
  simp only [Matrix.vecMul, dotProduct]
  ring

-- The transformed constraint of stage `s` at node `i`.
private noncomputable def G (h : ℝ) (C : ι → ℝ) (α : ℝ)
    (z : (Fin K → ι → ℝ) × (Fin K → E → ℝ) × (Fin K → ι → ℝ)) (s : Fin K) (i : ι) : ℝ :=
  C i * Real.exp (-z.1 s i) +
    α * (1 - h * A.Δ) * Real.exp (z.1 (nextStage s) i - z.1 s i) +
    α * h * (A.Δ - A.δlow s i) * Real.exp (z.1 (nextStage s) i - z.1 s i + -z.2.2 s i / A.wN i) +
    ∑ j, if hj : (j, i) ∈ E then
      α * h * A.βup s ⟨(j, i), hj⟩ *
        Real.exp (z.1 (nextStage s) j - z.1 s i + -z.2.1 s ⟨(j, i), hj⟩ / A.wE ⟨(j, i), hj⟩)
    else 0

private theorem G_mul_exp (z : (Fin K → ι → ℝ) × (Fin K → E → ℝ) × (Fin K → ι → ℝ))
    (s : Fin K) (i : ι) :
    A.G h C α z s i * Real.exp (z.1 s i) = C i + α * ((fun j => Real.exp (z.1 (nextStage s) j)) ᵥ*
      linearization E h (fun e => A.βup s e * Real.exp (-z.2.1 s e / A.wE e))
        (fun j => A.Δ - (A.Δ - A.δlow s j) * Real.exp (-z.2.2 s j / A.wN j))) i := by
  rw [vecMul_linearization]
  have he := Real.exp_pos (z.1 s i)
  have hsum : (∑ j, if hj : (j, i) ∈ E then
      α * h * A.βup s ⟨(j, i), hj⟩ *
        Real.exp (z.1 (nextStage s) j - z.1 s i + -z.2.1 s ⟨(j, i), hj⟩ / A.wE ⟨(j, i), hj⟩)
      else 0) * Real.exp (z.1 s i) = α * h * ∑ j, Real.exp (z.1 (nextStage s) j) *
        spread E (fun e => A.βup s e * Real.exp (-z.2.1 s e / A.wE e)) j i := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [spread_apply]
    split_ifs with hj
    · rw [Real.exp_add, Real.exp_sub]
      field_simp
    · simp
  simp only [G, add_mul]
  rw [hsum]
  simp only [Real.exp_add, Real.exp_sub, Real.exp_neg]
  field_simp
  ring

private theorem cost_iff (z : (Fin K → ι → ℝ) × (Fin K → E → ℝ) × (Fin K → ι → ℝ))
    (s : Fin K) (i : ι) :
    C i + α * ((fun j => Real.exp (z.1 (nextStage s) j)) ᵥ*
      linearization E h (fun e => A.βup s e * Real.exp (-z.2.1 s e / A.wE e))
        (fun j => A.Δ - (A.Δ - A.δlow s j) * Real.exp (-z.2.2 s j / A.wN j))) i ≤
      Real.exp (z.1 s i) ↔ A.G h C α z s i ≤ 1 := by
  rw [← G_mul_exp, mul_le_iff_le_one_left (Real.exp_pos _)]

private theorem G_comb (hh : 0 ≤ h) (hC : ∀ i, 0 ≤ C i) (hα : 0 ≤ α) (hΔ : h * A.Δ < 1)
    (z₁ z₂ : (Fin K → ι → ℝ) × (Fin K → E → ℝ) × (Fin K → ι → ℝ)) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) (s : Fin K) (i : ι) :
    A.G h C α (a • z₁ + b • z₂) s i ≤ a * A.G h C α z₁ s i + b * A.G h C α z₂ s i := by
  have h1 : 0 ≤ α * (1 - h * A.Δ) := mul_nonneg hα (by linarith)
  have h2 : 0 ≤ α * h * (A.Δ - A.δlow s i) :=
    mul_nonneg (mul_nonneg hα hh) (by linarith [A.δlow_le s i, A.δup_lt s i])
  simp only [G, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have t0 : C i * Real.exp (-(a * z₁.1 s i + b * z₂.1 s i)) ≤
      a * (C i * Real.exp (-z₁.1 s i)) + b * (C i * Real.exp (-z₂.1 s i)) := by
    have key := (convexOn_exp.smul (hC i)).2 (Set.mem_univ (-z₁.1 s i))
      (Set.mem_univ (-z₂.1 s i)) ha hb hab
    simp only [smul_eq_mul] at key
    convert key using 3
    ring
  have t1 : α * (1 - h * A.Δ) * Real.exp (a * z₁.1 (nextStage s) i + b * z₂.1 (nextStage s) i -
      (a * z₁.1 s i + b * z₂.1 s i)) ≤
      a * (α * (1 - h * A.Δ) * Real.exp (z₁.1 (nextStage s) i - z₁.1 s i)) +
        b * (α * (1 - h * A.Δ) * Real.exp (z₂.1 (nextStage s) i - z₂.1 s i)) := by
    have key := (convexOn_exp.smul h1).2 (Set.mem_univ (z₁.1 (nextStage s) i - z₁.1 s i))
      (Set.mem_univ (z₂.1 (nextStage s) i - z₂.1 s i)) ha hb hab
    simp only [smul_eq_mul] at key
    convert key using 3
    ring
  have t2 : α * h * (A.Δ - A.δlow s i) * Real.exp (a * z₁.1 (nextStage s) i +
      b * z₂.1 (nextStage s) i - (a * z₁.1 s i + b * z₂.1 s i) +
        -(a * z₁.2.2 s i + b * z₂.2.2 s i) / A.wN i) ≤
      a * (α * h * (A.Δ - A.δlow s i) *
        Real.exp (z₁.1 (nextStage s) i - z₁.1 s i + -z₁.2.2 s i / A.wN i)) +
      b * (α * h * (A.Δ - A.δlow s i) *
        Real.exp (z₂.1 (nextStage s) i - z₂.1 s i + -z₂.2.2 s i / A.wN i)) := by
    have key := (convexOn_exp.smul h2).2
      (Set.mem_univ (z₁.1 (nextStage s) i - z₁.1 s i + -z₁.2.2 s i / A.wN i))
      (Set.mem_univ (z₂.1 (nextStage s) i - z₂.1 s i + -z₂.2.2 s i / A.wN i)) ha hb hab
    simp only [smul_eq_mul] at key
    convert key using 3
    ring
  have t3 : (∑ j, if hj : (j, i) ∈ E then
      α * h * A.βup s ⟨(j, i), hj⟩ *
        Real.exp (a * z₁.1 (nextStage s) j + b * z₂.1 (nextStage s) j - (a * z₁.1 s i +
          b * z₂.1 s i) + -(a * z₁.2.1 s ⟨(j, i), hj⟩ + b * z₂.2.1 s ⟨(j, i), hj⟩) /
            A.wE ⟨(j, i), hj⟩) else 0) ≤
      a * (∑ j, if hj : (j, i) ∈ E then
        α * h * A.βup s ⟨(j, i), hj⟩ *
          Real.exp (z₁.1 (nextStage s) j - z₁.1 s i + -z₁.2.1 s ⟨(j, i), hj⟩ / A.wE ⟨(j, i), hj⟩)
        else 0) +
      b * (∑ j, if hj : (j, i) ∈ E then
        α * h * A.βup s ⟨(j, i), hj⟩ *
          Real.exp (z₂.1 (nextStage s) j - z₂.1 s i + -z₂.2.1 s ⟨(j, i), hj⟩ / A.wE ⟨(j, i), hj⟩)
        else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hj
    · have key := (convexOn_exp.smul (mul_nonneg (mul_nonneg hα hh)
        ((A.βlow_pos s ⟨(j, i), hj⟩).le.trans (A.βlow_le s _)))).2
        (Set.mem_univ (z₁.1 (nextStage s) j - z₁.1 s i +
          -z₁.2.1 s ⟨(j, i), hj⟩ / A.wE ⟨(j, i), hj⟩))
        (Set.mem_univ (z₂.1 (nextStage s) j - z₂.1 s i +
          -z₂.2.1 s ⟨(j, i), hj⟩ / A.wE ⟨(j, i), hj⟩)) ha hb hab
      simp only [smul_eq_mul] at key
      convert key using 3
      ring
    · simp
  linarith

private theorem convex_feasible (hh : 0 ≤ h) (hC : ∀ i, 0 ≤ C i) (hα : 0 ≤ α)
    (hΔ : h * A.Δ < 1) : Convex ℝ (A.feasible h C α) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_feasible, isCostToGo_iff] at hz₁ hz₂ ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  refine ⟨fun s e => ?_, fun s i => ?_, fun s i => ⟨(Real.exp_pos _).le, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hz₁.1 s e
    obtain ⟨h3, h4⟩ := hz₂.1 s e
    constructor
    · positivity
    · nlinarith
  · obtain ⟨h1, h2⟩ := hz₁.2.1 s i
    obtain ⟨h3, h4⟩ := hz₂.2.1 s i
    constructor
    · positivity
    · nlinarith
  · have g1 := (A.cost_iff z₁ s i).1 (hz₁.2.2 s i).2
    have g2 := (A.cost_iff z₂ s i).1 (hz₂.2.2 s i).2
    have hc := A.G_comb hh hC hα hΔ z₁ z₂ ha hb hab s i
    have key := (A.cost_iff (a • z₁ + b • z₂) s i).2 (by nlinarith)
    simpa only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] using key

omit [Fintype ι] [DecidableEq ι] [NeZero K] in
private theorem rate_eq {βu β w : ℝ} (hβ : 0 < β) (hβu : 0 < βu) (hw : 0 < w) :
    βu * Real.exp (-(w * Real.log (βu / β)) / w) = β := by
  rw [show -(w * Real.log (βu / β)) / w = -Real.log (βu / β) by field_simp, Real.exp_neg,
    Real.exp_log (div_pos hβu hβ)]
  field_simp

omit [Fintype ι] [DecidableEq ι] [NeZero K] in
private theorem cost_eq {βu w u : ℝ} (hβu : 0 < βu) (hw : 0 < w) :
    w * Real.log (βu / (βu * Real.exp (-u / w))) = u := by
  have h : βu / (βu * Real.exp (-u / w)) = Real.exp (u / w) := by
    rw [div_eq_iff (mul_pos hβu (Real.exp_pos _)).ne',
      show Real.exp (u / w) * (βu * Real.exp (-u / w)) =
        βu * (Real.exp (u / w) * Real.exp (-u / w)) by ring, ← Real.exp_add,
      show u / w + -u / w = 0 by ring, Real.exp_zero, mul_one]
  rw [h, Real.log_exp]
  field_simp

end Allocation

/-- **The convex reformulation of the allocation problems.** For network SIS data with edge set
$E$, time step $h > 0$, costs $C \ge 0$ and discount factor $\alpha \in (0, 1]$, and
resource-allocation data with rate bounds $0 < \underline\beta^k_{ij} \le \bar\beta^k_{ij}$ and
$\underline\delta^k_i \le \bar\delta^k_i < \bar\Delta$ and weights $w_{ij}, w_{ii} > 0$, assume
$h\bar\Delta < 1$. Positive row vectors $p^1, \dots, p^K$ are certificates for rates $\beta, \delta$
when $p^k \ge C + \alpha\, p^{k+1} A^k$ for $k < K$ and $p^K \ge C + \alpha\, p^K A^K$, with $A^k$
the linearization of stage $k$. Substitute $y^k_i = \log p^k_i$,
$u^k_{ij} = w_{ij}\log(\bar\beta^k_{ij}/\beta^k_{ij})$ and
$v^k_i = w_{ii}\log\frac{\bar\Delta - \underline\delta^k_i}{\bar\Delta - \delta^k_i}$. The
transformed feasible set consists of the points $(y, u, v)$ with
$0 \le u^k_{ij} \le w_{ij}\log(\bar\beta^k_{ij}/\underline\beta^k_{ij})$ and
$0 \le v^k_i \le w_{ii}\log\frac{\bar\Delta - \underline\delta^k_i}{\bar\Delta - \bar\delta^k_i}$
for which $p^k_i = e^{y^k_i}$ are certificates for the rates
$\beta^k_{ij} = \bar\beta^k_{ij} e^{-u^k_{ij}/w_{ij}}$ and
$\delta^k_i = \bar\Delta - (\bar\Delta - \underline\delta^k_i) e^{-v^k_i/w_{ii}}$.

1. A point $(y, u, v)$ lies in the transformed feasible set exactly when $u$ and $v$ satisfy
   these bounds and, for every stage $k$ and node $i$,
   $C_i e^{-y^k_i} + \alpha(1 - h\bar\Delta) e^{y^{k+1}_i - y^k_i} +
   \alpha h(\bar\Delta - \underline\delta^k_i) e^{y^{k+1}_i - y^k_i - v^k_i/w_{ii}} +
   \sum_j \alpha h\bar\beta^k_{ji} e^{y^{k+1}_j - y^k_i - u^k_{ji}/w_{ji}} \le 1$, with the sum
   over the edges $(j, i)$ and $y^{K+1} = y^K$.
2. Positive row vectors $p$ are certificates for rates within the bounds exactly when
   $(y, u, v)$ lies in the transformed feasible set.
3. Every point of the transformed feasible set comes in this way from positive certificates and
   rates within the bounds.
4. The transformed feasible set is convex.
5. Problem 1: under per-stage budgets $\sum_{ij} u^k_{ij} + \sum_i v^k_i \le b^k$ the feasible set
   stays convex, and for positive $\hat x^1$ the certified risk bound
   $\max_i(\log\hat x^1_i + y^1_i)$ is a convex function.
6. Problem 2: under the certified risk bound $\log\hat x^1_i + y^1_i \le \gamma$ the feasible set
   stays convex, and the total resource $\sum_k(\sum_{ij} u^k_{ij} + \sum_i v^k_i)$ is a convex
   function.

Reading a convex program as a convex feasible set with a convex objective, positivity of $p$,
needed for the logarithm, the form of the per-stage budgets, the total resource summed over the
stages, and a given vector $\hat x^1$ of positive initial levels are introduced here.

Source: derived here from the repository page [Linear cost-to-go bounds and convex sparse resource
allocation for network SIS spreading](https://github.com/facebookresearch/atlas-lean/blob/3ac9fa9606e236cacdaea3768006b8da15ecbd3e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/spreading-processes-on-networks/sparse-resource-allocation-for-network-spreading-processes/linear-cost-to-go-bounds-and-convex-sparse-allocation-for-network-sis.md),
which credits [Vera L. J. Somers, Ian R. Manchester, *Multi-Stage Sparse Resource Allocation for
Control of Spreading Processes over Networks* (Section 2 (model and problems), Proposition 1,
Proposition 2, Proposition 3)][somers2022multi] (not read; unverified). -/
theorem convex_reformulation (N : Network ι) (A : Allocation N.edges K) (hΔ : N.h * A.Δ < 1) :
    (∀ z : (Fin K → ι → ℝ) × (Fin K → N.edges → ℝ) × (Fin K → ι → ℝ), z ∈ A.feasible N.h N.C N.α ↔
      (∀ s e, 0 ≤ z.2.1 s e ∧ z.2.1 s e ≤ A.wE e * Real.log (A.βup s e / A.βlow s e)) ∧
      (∀ s i, 0 ≤ z.2.2 s i ∧
        z.2.2 s i ≤ A.wN i * Real.log ((A.Δ - A.δlow s i) / (A.Δ - A.δup s i))) ∧
      ∀ s i, N.C i * Real.exp (-z.1 s i) +
        N.α * (1 - N.h * A.Δ) * Real.exp (z.1 (nextStage s) i - z.1 s i) +
        N.α * N.h * (A.Δ - A.δlow s i) *
          Real.exp (z.1 (nextStage s) i - z.1 s i + -z.2.2 s i / A.wN i) +
        (∑ j, if hj : (j, i) ∈ N.edges then
          N.α * N.h * A.βup s ⟨(j, i), hj⟩ *
            Real.exp (z.1 (nextStage s) j - z.1 s i + -z.2.1 s ⟨(j, i), hj⟩ / A.wE ⟨(j, i), hj⟩)
          else 0) ≤ 1) ∧
    (∀ (p : Fin K → ι → ℝ) (β : Fin K → N.edges → ℝ) (δ : Fin K → ι → ℝ),
      (∀ s i, 0 < p s i) → (∀ s e, A.βlow s e ≤ β s e ∧ β s e ≤ A.βup s e) →
      (∀ s i, A.δlow s i ≤ δ s i ∧ δ s i ≤ A.δup s i) →
      (IsCostToGo N.edges N.h N.C N.α β δ p ↔
        ((fun s i => Real.log (p s i)), (fun s e => A.wE e * Real.log (A.βup s e / β s e)),
          fun s i => A.wN i * Real.log ((A.Δ - A.δlow s i) / (A.Δ - δ s i))) ∈
            A.feasible N.h N.C N.α)) ∧
    (∀ z ∈ A.feasible N.h N.C N.α, ∃ (p : Fin K → ι → ℝ) (β : Fin K → N.edges → ℝ)
      (δ : Fin K → ι → ℝ),
      (∀ s i, 0 < p s i) ∧ (∀ s e, A.βlow s e ≤ β s e ∧ β s e ≤ A.βup s e) ∧
      (∀ s i, A.δlow s i ≤ δ s i ∧ δ s i ≤ A.δup s i) ∧ IsCostToGo N.edges N.h N.C N.α β δ p ∧
      z = ((fun s i => Real.log (p s i)), (fun s e => A.wE e * Real.log (A.βup s e / β s e)),
        fun s i => A.wN i * Real.log ((A.Δ - A.δlow s i) / (A.Δ - δ s i)))) ∧
    Convex ℝ (A.feasible N.h N.C N.α) ∧
    (∀ b : Fin K → ℝ, Convex ℝ (A.feasible N.h N.C N.α ∩
      {z | ∀ s, ∑ e, z.2.1 s e + ∑ i, z.2.2 s i ≤ b s})) ∧
    (∀ (hι : Nonempty ι) (xhat : ι → {r : ℝ // 0 < r}), ConvexOn ℝ Set.univ
      fun z : (Fin K → ι → ℝ) × (Fin K → N.edges → ℝ) × (Fin K → ι → ℝ) =>
        Finset.univ.sup' (Finset.univ_nonempty_iff.2 hι)
          fun i => Real.log (xhat i : ℝ) + z.1 ⟨0, NeZero.pos K⟩ i) ∧
    (∀ (xhat : ι → {r : ℝ // 0 < r}) (γ : ℝ), Convex ℝ (A.feasible N.h N.C N.α ∩
      {z | ∀ i, Real.log (xhat i : ℝ) + z.1 ⟨0, NeZero.pos K⟩ i ≤ γ})) ∧
    ConvexOn ℝ Set.univ fun z : (Fin K → ι → ℝ) × (Fin K → N.edges → ℝ) × (Fin K → ι → ℝ) =>
      ∑ s, (∑ e, z.2.1 s e + ∑ i, z.2.2 s i) := by
  have hβu : ∀ s e, 0 < A.βup s e := fun s e => (A.βlow_pos s e).trans_le (A.βlow_le s e)
  have hΔl : ∀ s i, 0 < A.Δ - A.δlow s i := fun s i => by
    linarith [A.δlow_le s i, A.δup_lt s i]
  have hΔu : ∀ s i, 0 < A.Δ - A.δup s i := fun s i => by linarith [A.δup_lt s i]
  have hconv := A.convex_feasible N.h_pos.le N.C_nonneg N.α_pos.le hΔ
  refine ⟨fun z => ?_, fun p β δ hp hβ hδ => ?_, fun z hz => ?_, hconv, fun b => ?_,
    fun hι xhat => ?_, fun xhat γ => ?_, ?_⟩
  · -- the exponential-cone form
    rw [Allocation.mem_feasible, isCostToGo_iff]
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun s => forall_congr' fun i => ?_))
    rw [and_iff_right (Real.exp_pos _).le, Allocation.cost_iff]
    exact Iff.rfl
  · -- the transform of positive certificates and rates within the bounds
    have hβpos : ∀ s e, 0 < β s e := fun s e => (A.βlow_pos s e).trans_le (hβ s e).1
    have hΔδ : ∀ s i, 0 < A.Δ - δ s i := fun s i => by linarith [(hδ s i).2, A.δup_lt s i]
    have e1 : (fun s i => Real.exp (Real.log (p s i))) = p :=
      funext fun s => funext fun i => Real.exp_log (hp s i)
    have e2 : (fun s e => A.βup s e * Real.exp (-(A.wE e * Real.log (A.βup s e / β s e)) /
        A.wE e)) = β :=
      funext fun s => funext fun e => Allocation.rate_eq (hβpos s e) (hβu s e) (A.wE_pos e)
    have e3 : (fun s i => A.Δ - (A.Δ - A.δlow s i) * Real.exp (-(A.wN i *
        Real.log ((A.Δ - A.δlow s i) / (A.Δ - δ s i))) / A.wN i)) = δ := by
      funext s i
      rw [Allocation.rate_eq (hΔδ s i) (hΔl s i) (A.wN_pos i)]
      ring
    rw [Allocation.mem_feasible]
    simp only
    rw [e1, e2, e3]
    constructor
    · intro h
      refine ⟨fun s e => ⟨?_, ?_⟩, fun s i => ⟨?_, ?_⟩, h⟩
      · exact mul_nonneg (A.wE_pos e).le (Real.log_nonneg ((one_le_div (hβpos s e)).2 (hβ s e).2))
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (hβu s e) (hβpos s e))
          (div_le_div_of_nonneg_left (hβu s e).le (A.βlow_pos s e) (hβ s e).1)) (A.wE_pos e).le
      · exact mul_nonneg (A.wN_pos i).le (Real.log_nonneg ((one_le_div (hΔδ s i)).2
          (by linarith [(hδ s i).1])))
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (hΔl s i) (hΔδ s i))
          (div_le_div_of_nonneg_left (hΔl s i).le (hΔu s i) (by linarith [(hδ s i).2])))
          (A.wN_pos i).le
    · exact fun h => h.2.2
  · -- every feasible point is such a transform
    rw [Allocation.mem_feasible] at hz
    obtain ⟨hu, hv, hc⟩ := hz
    refine ⟨fun s i => Real.exp (z.1 s i), fun s e => A.βup s e * Real.exp (-z.2.1 s e / A.wE e),
      fun s i => A.Δ - (A.Δ - A.δlow s i) * Real.exp (-z.2.2 s i / A.wN i),
      fun s i => Real.exp_pos _, fun s e => ⟨?_, ?_⟩, fun s i => ⟨?_, ?_⟩, hc, ?_⟩
    · have h1 : Real.log (A.βlow s e / A.βup s e) ≤ -z.2.1 s e / A.wE e := by
        rw [Real.log_div (A.βlow_pos s e).ne' (hβu s e).ne', le_div_iff₀ (A.wE_pos e)]
        have := (hu s e).2
        rw [Real.log_div (hβu s e).ne' (A.βlow_pos s e).ne'] at this
        nlinarith
      have h2 := Real.exp_le_exp.2 h1
      rw [Real.exp_log (div_pos (A.βlow_pos s e) (hβu s e)), div_le_iff₀ (hβu s e)] at h2
      linarith
    · have h1 : Real.exp (-z.2.1 s e / A.wE e) ≤ 1 :=
        Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith [(hu s e).1])
          (A.wE_pos e).le)
      nlinarith [hβu s e]
    · have h1 : Real.exp (-z.2.2 s i / A.wN i) ≤ 1 :=
        Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith [(hv s i).1])
          (A.wN_pos i).le)
      nlinarith [hΔl s i]
    · have h1 : Real.log ((A.Δ - A.δup s i) / (A.Δ - A.δlow s i)) ≤ -z.2.2 s i / A.wN i := by
        rw [Real.log_div (hΔu s i).ne' (hΔl s i).ne', le_div_iff₀ (A.wN_pos i)]
        have := (hv s i).2
        rw [Real.log_div (hΔl s i).ne' (hΔu s i).ne'] at this
        nlinarith
      have h2 := Real.exp_le_exp.2 h1
      rw [Real.exp_log (div_pos (hΔu s i) (hΔl s i)), div_le_iff₀ (hΔl s i)] at h2
      linarith
    · refine Prod.ext (funext fun s => funext fun i => (Real.log_exp _).symm)
        (Prod.ext (funext fun s => funext fun e => ?_) (funext fun s => funext fun i => ?_))
      · exact (Allocation.cost_eq (hβu s e) (A.wE_pos e)).symm
      · simp only
        rw [show A.Δ - (A.Δ - (A.Δ - A.δlow s i) * Real.exp (-z.2.2 s i / A.wN i)) =
          (A.Δ - A.δlow s i) * Real.exp (-z.2.2 s i / A.wN i) by ring]
        exact (Allocation.cost_eq (hΔl s i) (A.wN_pos i)).symm
  · refine hconv.inter fun z₁ h₁ z₂ h₂ a c ha hc hac s => ?_
    simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (h₁ s) ha
    have h2 := mul_le_mul_of_nonneg_left (h₂ s) hc
    have h3 : a * b s + c * b s = b s := by rw [← add_mul, hac, one_mul]
    linarith
  · refine ⟨convex_univ, fun z₁ _ z₂ _ a c ha hc hac => Finset.sup'_le _ _ fun i _ => ?_⟩
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h₁ := Finset.le_sup' (fun i => Real.log (xhat i : ℝ) + z₁.1 ⟨0, NeZero.pos K⟩ i)
      (Finset.mem_univ i)
    have h₂ := Finset.le_sup' (fun i => Real.log (xhat i : ℝ) + z₂.1 ⟨0, NeZero.pos K⟩ i)
      (Finset.mem_univ i)
    have h3 : a * Real.log (xhat i : ℝ) + c * Real.log (xhat i : ℝ) = Real.log (xhat i : ℝ) := by
      rw [← add_mul, hac, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hc]
  · refine hconv.inter fun z₁ h₁ z₂ h₂ a c ha hc hac i => ?_
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (h₁ i) ha
    have h2 := mul_le_mul_of_nonneg_left (h₂ i) hc
    have h3 : a * γ + c * γ = γ := by rw [← add_mul, hac, one_mul]
    have h4 : a * Real.log (xhat i : ℝ) + c * Real.log (xhat i : ℝ) = Real.log (xhat i : ℝ) := by
      rw [← add_mul, hac, one_mul]
    linarith
  · refine ⟨convex_univ, fun z₁ _ z₂ _ a c _ _ hac => le_of_eq ?_⟩
    simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

end Domains.Biology.Epidemiology.NetworkSISResourceAllocation
