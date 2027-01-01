/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Scaled kinetic flux profiling model and steady-state identifiability

When cells at metabolic steady state are switched at time $0$ to an isotope-labeled nutrient,
the unlabeled part of each metabolite pool decays to a steady value. In a pathway with constant
fluxes the unlabeled concentrations obey a linear system; in the proportions unlabeled it becomes
a scaled model whose parameters are the turnover rates of the pools and the flux ratios, the
fractions of each pool's inflow that come from each upstream pool and from unlabeled external
input. This module defines the pathway model, both linear systems and the parameters of the scaled
model. It proves that the scaled model has a unique steady state, determined by the flux ratios
alone, so that the turnover rates cannot be recovered from steady-state labeling. For a
tree-shaped pathway it proves the recurrence of the steady state at every metabolite other than
the root that receives no labeled inflow directly, and, when labeled nutrient enters only at the
root, that the steady state determines the flux ratios; without the condition on labeled inflow
both fail.

## Conventions

- Metabolites form a finite type `ι`. A pathway records, for each metabolite `i`, its total
  labeled inflow `ℓ i`, total unlabeled inflow `b i` and total outflow `o i` to the environment,
  the internal fluxes `W i j ≥ 0` from `i` to `j`, and the total concentrations `c i > 0`.
- The total flux through `i` is its inflow `F i = ℓ i + b i + ∑ j, W j i`, equal to its outflow
  `o i + ∑ j, W i j` at metabolic steady state.
- The flux ratios are `B i j = W j i / F i` and `α i = b i / F i`, and the turnover rates are
  `K i = F i / c i`; matrices act on vectors by `Matrix.mulVec`.
- A solution of a system is a map `X : ℝ → ι → ℝ` with the initial value at `0` whose derivative
  within `[0, ∞)` at every `t ≥ 0`, one-sided at `0`, is the system's vector field at `X t`.

## References

* [B. Guppy, C. Mitchell and E. Taylor, *Parameter Estimation and Identifiability in Kinetic Flux
  Profiling Models of Metabolism*][guppy2024parameter] (not read; unverified).
-/

public section

open Matrix

namespace Domains.Biology.SystemsBiology.KineticFluxProfiling

variable (ι : Type*) [Fintype ι]

/-- **Labeling pathway.** A pathway of metabolites $i \in \iota$, for a finite set $\iota$, with
constant fluxes consists of a total labeled inflow $\ell_i \ge 0$, a total unlabeled inflow
$b_i \ge 0$ and a total outflow $o_i \ge 0$ to the environment for each metabolite $i$, internal
fluxes $w_{ij} \ge 0$ from $i$ to $j$, the entries of the weighted adjacency matrix $W$, and total
concentrations $x^{\mathcal T}_i > 0$, the diagonal entries of the matrix $X^{\mathcal T}$. At
metabolic steady state the total inflow of each metabolite equals its total outflow,
$\ell_i + b_i + \sum_j w_{ji} = o_i + \sum_j w_{ij}$, and every metabolite $i$ is reachable from a
labeled input: there are a metabolite $m$ with $\ell_m > 0$ and a path
$m = i_0, i_1, \dots, i_n = i$ with $w_{i_{k-1} i_k} > 0$ for $k = 1, \dots, n$. Recording each
metabolite's total labeled inflow, total unlabeled inflow and total outflow in place of the
individual input and output edges is introduced here, and so is dropping the page's requirement
that the graph be connected, which the results do not use.

Source: as defined on the repository page
[Scaled kinetic flux profiling model and steady-state identifiability](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/identifiability-and-inference/kinetic-flux-profiling/scaled-kinetic-flux-profiling-model-and-steady-state-identifiability.md),
which credits [B. Guppy, C. Mitchell and E. Taylor, *Parameter Estimation and Identifiability in
Kinetic Flux Profiling Models of Metabolism* (Section 2 (scaled model), Theorems 1 and 2 and
Section 3)][guppy2024parameter] (not read; unverified). -/
structure LabelingPathway where
  /-- The total labeled inflow $\ell_i$ of each metabolite. -/
  labeledInflow : ι → ℝ
  /-- The total unlabeled inflow $b_i$ of each metabolite, the vector $\hat b$. -/
  unlabeledInflow : ι → ℝ
  /-- The total outflow $o_i$ of each metabolite to the environment. -/
  outflow : ι → ℝ
  /-- The internal flux $w_{ij}$ from metabolite $i$ to metabolite $j$. -/
  flux : Matrix ι ι ℝ
  /-- The total concentration $x^{\mathcal T}_i$ of each metabolite. -/
  concentration : ι → ℝ
  /-- Labeled inflows are nonnegative. -/
  labeledInflow_nonneg : ∀ i, 0 ≤ labeledInflow i
  /-- Unlabeled inflows are nonnegative. -/
  unlabeledInflow_nonneg : ∀ i, 0 ≤ unlabeledInflow i
  /-- Outflows are nonnegative. -/
  outflow_nonneg : ∀ i, 0 ≤ outflow i
  /-- Internal fluxes are nonnegative. -/
  flux_nonneg : ∀ i j, 0 ≤ flux i j
  /-- Total concentrations are positive. -/
  concentration_pos : ∀ i, 0 < concentration i
  /-- Each metabolite's total inflow equals its total outflow. -/
  inflow_eq_outflow : ∀ i,
    labeledInflow i + unlabeledInflow i + ∑ j, flux j i = outflow i + ∑ j, flux i j
  /-- Every metabolite is reachable from a labeled input along internal fluxes. -/
  reachable : ∀ i, ∃ m, 0 < labeledInflow m ∧ Relation.ReflTransGen (fun a b => 0 < flux a b) m i

namespace LabelingPathway

variable {ι} (P : LabelingPathway ι)

/-- **Total flux through a metabolite.** In a labeling pathway with labeled inflows $\ell_i$,
unlabeled inflows $b_i$ and internal fluxes $w_{ij}$ from $i$ to $j$, the total flux through
metabolite $i$ is its total inflow $F_i = \ell_i + b_i + \sum_j w_{ji}$, which equals its total
outflow; $F$ also denotes the diagonal matrix of these fluxes.

Source: as defined on the repository page
[Scaled kinetic flux profiling model and steady-state identifiability](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/identifiability-and-inference/kinetic-flux-profiling/scaled-kinetic-flux-profiling-model-and-steady-state-identifiability.md),
which credits [B. Guppy, C. Mitchell and E. Taylor, *Parameter Estimation and Identifiability in
Kinetic Flux Profiling Models of Metabolism* (Section 2 (scaled model), Theorems 1 and 2 and
Section 3)][guppy2024parameter] (not read; unverified). -/
def totalFlux (i : ι) : ℝ :=
  P.labeledInflow i + P.unlabeledInflow i + ∑ j, P.flux j i

-- Unfolds the unexposed definition, for computations in the tests.
theorem totalFlux_eq {i : ι} :
    P.totalFlux i = P.labeledInflow i + P.unlabeledInflow i + ∑ j, P.flux j i := by
  rw [totalFlux]

/-- **Unlabeled-concentration system.** In a labeling pathway with unlabeled inflows $b_i$, the
entries of the vector $\hat b$, outflows $o_i$, internal fluxes $w_{ij}$ from $i$ to $j$, the
entries of the matrix $W$, and total concentrations $x^{\mathcal T}_i$, the diagonal entries of the
matrix $X^{\mathcal T}$, the vector field $u \mapsto \hat A u + \hat b$ of the linear system for the
unlabeled concentrations $u$, where
$\hat A = (W^\top - F_{\mathrm{out}})(X^{\mathcal T})^{-1}$ and $F_{\mathrm{out}}$ is the diagonal
matrix of the total outflows $o_i + \sum_j w_{ij}$: its $i$-th coordinate is
$\sum_j w_{ji} u_j / x^{\mathcal T}_j - (o_i + \sum_j w_{ij}) u_i / x^{\mathcal T}_i + b_i$.
Reading the page's matrix $\hat A$, which collects $W^\top (X^{\mathcal T})^{-1}$ minus the
outflow terms, in this way is introduced here.

Source: as defined on the repository page
[Scaled kinetic flux profiling model and steady-state identifiability](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/identifiability-and-inference/kinetic-flux-profiling/scaled-kinetic-flux-profiling-model-and-steady-state-identifiability.md),
which credits [B. Guppy, C. Mitchell and E. Taylor, *Parameter Estimation and Identifiability in
Kinetic Flux Profiling Models of Metabolism* (Section 2 (scaled model), Theorems 1 and 2 and
Section 3)][guppy2024parameter] (not read; unverified). -/
noncomputable def unlabeledField (u : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, P.flux j i * (u j / P.concentration j) -
    (P.outflow i + ∑ j, P.flux i j) * (u i / P.concentration i) + P.unlabeledInflow i

-- Unfolds the unexposed definition, for computations in the tests.
theorem unlabeledField_apply {u : ι → ℝ} {i : ι} :
    P.unlabeledField u i = ∑ j, P.flux j i * (u j / P.concentration j) -
      (P.outflow i + ∑ j, P.flux i j) * (u i / P.concentration i) + P.unlabeledInflow i := by
  rw [unlabeledField]

/-- **Solution of the unlabeled-concentration system.** In a labeling pathway with unlabeled
inflows $b_i$, the entries of the vector $\hat b$, outflows $o_i$, internal fluxes $w_{ij}$ from $i$
to $j$, the entries of the matrix $W$, and total concentrations $x^{\mathcal T}_i$, the diagonal
entries of the matrix $X^{\mathcal T}$, a map $X^{\mathcal U}$ from times to vectors of
concentrations solves the unlabeled-concentration system after the switch to labeled nutrient at
time $0$ when $X^{\mathcal U}(0) = X^{\mathcal T}\mathbf 1$, with $\mathbf 1$ the vector of ones,
so that every pool is unlabeled at the switch, and
$\dot X^{\mathcal U} = \hat A X^{\mathcal U} + \hat b$ at every time $t \ge 0$, the derivative at
$t = 0$ being a right derivative, where
$\hat A = (W^\top - F_{\mathrm{out}})(X^{\mathcal T})^{-1}$ and $F_{\mathrm{out}}$ is the diagonal
matrix of the total outflows $o_i + \sum_j w_{ij}$. Reading the derivative at $t = 0$ as a right
derivative is introduced here.

Source: as defined on the repository page
[Scaled kinetic flux profiling model and steady-state identifiability](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/identifiability-and-inference/kinetic-flux-profiling/scaled-kinetic-flux-profiling-model-and-steady-state-identifiability.md),
which credits [B. Guppy, C. Mitchell and E. Taylor, *Parameter Estimation and Identifiability in
Kinetic Flux Profiling Models of Metabolism* (Section 2 (scaled model), Theorems 1 and 2 and
Section 3)][guppy2024parameter] (not read; unverified). -/
def IsUnlabeledSolution (X : ℝ → ι → ℝ) : Prop :=
  X 0 = P.concentration ∧
    ∀ t, 0 ≤ t → HasDerivWithinAt X (P.unlabeledField (X t)) (Set.Ici 0) t

-- Unfolds the unexposed definition, for computations in the tests.
theorem isUnlabeledSolution_iff {X : ℝ → ι → ℝ} :
    P.IsUnlabeledSolution X ↔ X 0 = P.concentration ∧
      ∀ t, 0 ≤ t → HasDerivWithinAt X (P.unlabeledField (X t)) (Set.Ici 0) t := by
  rw [IsUnlabeledSolution]

/-- **Unlabeled input fraction.** In a labeling pathway with total fluxes $F_i$ and unlabeled
inflows $b_i$, the flux ratio $\alpha_i = b_i / F_i$, the fraction of the flux into metabolite $i$
that comes from unlabeled external input; these form the vector $\alpha = F^{-1}\hat b$, where $F$
is the diagonal matrix of the $F_i$ and $\hat b$ the vector of the $b_i$.

Source: as defined on the repository page
[Scaled kinetic flux profiling model and steady-state identifiability](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/identifiability-and-inference/kinetic-flux-profiling/scaled-kinetic-flux-profiling-model-and-steady-state-identifiability.md),
which credits [B. Guppy, C. Mitchell and E. Taylor, *Parameter Estimation and Identifiability in
Kinetic Flux Profiling Models of Metabolism* (Section 2 (scaled model), Theorems 1 and 2 and
Section 3)][guppy2024parameter] (not read; unverified). -/
noncomputable def unlabeledFraction (i : ι) : ℝ :=
  P.unlabeledInflow i / P.totalFlux i

-- Unfolds the unexposed definition, for computations in the tests.
theorem unlabeledFraction_eq {i : ι} :
    P.unlabeledFraction i = P.unlabeledInflow i / P.totalFlux i := by
  rw [unlabeledFraction]

/-- **Flux-ratio matrix.** In a labeling pathway with total fluxes $F_i$ and internal fluxes
$w_{ij}$ from $i$ to $j$, the matrix $B = F^{-1}W^\top$ of flux ratios $\beta_{ij} = w_{ji}/F_i$,
the fraction of the flux into metabolite $i$ that comes from metabolite $j$, where $F$ is the
diagonal matrix of the $F_i$ and $W$ the matrix of the $w_{ij}$.

Source: as defined on the repository page
[Scaled kinetic flux profiling model and steady-state identifiability](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/identifiability-and-inference/kinetic-flux-profiling/scaled-kinetic-flux-profiling-model-and-steady-state-identifiability.md),
which credits [B. Guppy, C. Mitchell and E. Taylor, *Parameter Estimation and Identifiability in
Kinetic Flux Profiling Models of Metabolism* (Section 2 (scaled model), Theorems 1 and 2 and
Section 3)][guppy2024parameter] (not read; unverified). -/
noncomputable def fluxRatio : Matrix ι ι ℝ :=
  fun i j => P.flux j i / P.totalFlux i

-- Unfolds the unexposed definition, for computations in the tests.
theorem fluxRatio_apply {i j : ι} : P.fluxRatio i j = P.flux j i / P.totalFlux i := by
  rw [fluxRatio]

/-- **Turnover rate.** In a labeling pathway with total fluxes $F_i$ and total concentrations
$x^{\mathcal T}_i$, the turnover rate $k_i = F_i / x^{\mathcal T}_i$ of metabolite $i$; these are
the diagonal entries of the matrix $K = (X^{\mathcal T})^{-1}F$, where $X^{\mathcal T}$ is the
diagonal matrix of the $x^{\mathcal T}_i$ and $F$ that of the $F_i$.

Source: as defined on the repository page
[Scaled kinetic flux profiling model and steady-state identifiability](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/identifiability-and-inference/kinetic-flux-profiling/scaled-kinetic-flux-profiling-model-and-steady-state-identifiability.md),
which credits [B. Guppy, C. Mitchell and E. Taylor, *Parameter Estimation and Identifiability in
Kinetic Flux Profiling Models of Metabolism* (Section 2 (scaled model), Theorems 1 and 2 and
Section 3)][guppy2024parameter] (not read; unverified). -/
noncomputable def turnoverRate (i : ι) : ℝ :=
  P.totalFlux i / P.concentration i

-- Unfolds the unexposed definition, for computations in the tests.
theorem turnoverRate_eq {i : ι} : P.turnoverRate i = P.totalFlux i / P.concentration i := by
  rw [turnoverRate]

/-- **Scaled model.** In a labeling pathway with total fluxes $F_i$, unlabeled inflows $b_i$,
internal fluxes $w_{ij}$ from $i$ to $j$ and total concentrations $x^{\mathcal T}_i$, let
$\alpha_i = b_i / F_i$ be the fraction of the flux into metabolite $i$ that comes from unlabeled
external input, $\beta_{ij} = w_{ji} / F_i$ the fraction that comes from metabolite $j$ and
$k_i = F_i / x^{\mathcal T}_i$ the turnover rate of $i$, with $\alpha$ the vector of the
$\alpha_i$, $B$ the matrix of the $\beta_{ij}$ and $K$ the diagonal matrix of the $k_i$. The scaled
model is the vector field $\bar x \mapsto K(B - I)\bar x + K\alpha$ of the linear system for the
proportions unlabeled $\bar x = (X^{\mathcal T})^{-1}X^{\mathcal U}$, where $I$ is the identity
matrix, $X^{\mathcal T}$ the diagonal matrix of the total concentrations and $X^{\mathcal U}$ the
vector of unlabeled concentrations: its $i$-th coordinate is
$k_i \bigl(\sum_j \beta_{ij}\bar x_j - \bar x_i + \alpha_i\bigr)$.

Source: as defined on the repository page
[Scaled kinetic flux profiling model and steady-state identifiability](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/identifiability-and-inference/kinetic-flux-profiling/scaled-kinetic-flux-profiling-model-and-steady-state-identifiability.md),
which credits [B. Guppy, C. Mitchell and E. Taylor, *Parameter Estimation and Identifiability in
Kinetic Flux Profiling Models of Metabolism* (Section 2 (scaled model), Theorems 1 and 2 and
Section 3)][guppy2024parameter] (not read; unverified). -/
noncomputable def scaledField (x : ι → ℝ) (i : ι) : ℝ :=
  P.turnoverRate i * ((P.fluxRatio *ᵥ x) i - x i + P.unlabeledFraction i)

/-- **Solution of the scaled model.** In a labeling pathway with total fluxes $F_i$, unlabeled
inflows $b_i$, internal fluxes $w_{ij}$ from $i$ to $j$ and total concentrations $x^{\mathcal T}_i$,
let $\alpha$ be the vector of the unlabeled input fractions $\alpha_i = b_i / F_i$, $B$ the
matrix of the flux ratios $\beta_{ij} = w_{ji} / F_i$ and $K$ the diagonal matrix of the turnover
rates $k_i = F_i / x^{\mathcal T}_i$. A map $\bar X$ from times to vectors solves the scaled
model when $\bar X(0) = \mathbf 1$, with $\mathbf 1$ the vector of ones, so that every pool is
entirely unlabeled at the switch, and $\dot{\bar X} = K(B - I)\bar X + K\alpha$ at every time
$t \ge 0$, where $I$ is the identity matrix, the derivative at $t = 0$ being a right derivative.
Reading the derivative at $t = 0$ as a right derivative is introduced here.

Source: as defined on the repository page
[Scaled kinetic flux profiling model and steady-state identifiability](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/identifiability-and-inference/kinetic-flux-profiling/scaled-kinetic-flux-profiling-model-and-steady-state-identifiability.md),
which credits [B. Guppy, C. Mitchell and E. Taylor, *Parameter Estimation and Identifiability in
Kinetic Flux Profiling Models of Metabolism* (Section 2 (scaled model), Theorems 1 and 2 and
Section 3)][guppy2024parameter] (not read; unverified). -/
def IsScaledSolution (X : ℝ → ι → ℝ) : Prop :=
  X 0 = 1 ∧ ∀ t, 0 ≤ t → HasDerivWithinAt X (P.scaledField (X t)) (Set.Ici 0) t

/-- **Tree-shaped pathway.** A labeling pathway with internal fluxes $w_{ij}$ from $i$ to $j$ is
tree-shaped with root $r$ and parent map $p$ when no internal flux enters $r$, $w_{ar} = 0$ for
every metabolite $a$, every other metabolite $i \ne r$ receives internal flux from exactly one
metabolite, its upstream metabolite $p(i)$: $w_{ai} > 0$ if and only if $a = p(i)$, and every
metabolite $i$ is reachable from $r$: there is a path $r = i_0, i_1, \dots, i_n = i$ with
$w_{i_{k-1} i_k} > 0$ for $k = 1, \dots, n$. Encoding the page's arborescence by a root and a
parent map is introduced here.

Source: as defined on the repository page
[Scaled kinetic flux profiling model and steady-state identifiability](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/identifiability-and-inference/kinetic-flux-profiling/scaled-kinetic-flux-profiling-model-and-steady-state-identifiability.md),
which credits [B. Guppy, C. Mitchell and E. Taylor, *Parameter Estimation and Identifiability in
Kinetic Flux Profiling Models of Metabolism* (Section 2 (scaled model), Theorems 1 and 2 and
Section 3)][guppy2024parameter] (not read; unverified). -/
def IsTreeShaped (r : ι) (p : ι → ι) : Prop :=
  (∀ a, P.flux a r = 0) ∧ (∀ i, i ≠ r → ∀ a, (0 < P.flux a i ↔ a = p i)) ∧
    ∀ i, Relation.ReflTransGen (fun a b => 0 < P.flux a b) r i

-- Unfolds the unexposed definition, for computations in the tests.
theorem isTreeShaped_iff {r : ι} {p : ι → ι} :
    P.IsTreeShaped r p ↔ (∀ a, P.flux a r = 0) ∧ (∀ i, i ≠ r → ∀ a, (0 < P.flux a i ↔ a = p i)) ∧
      ∀ i, Relation.ReflTransGen (fun a b => 0 < P.flux a b) r i := by
  rw [IsTreeShaped]

/-! ### Basic properties -/

-- The total flux through every metabolite is positive.
theorem totalFlux_pos (i : ι) : 0 < P.totalFlux i := by
  obtain ⟨m, hm, hmi⟩ := P.reachable i
  have hsum : 0 ≤ ∑ j, P.flux j i := Finset.sum_nonneg fun j _ => P.flux_nonneg j i
  rcases hmi.cases_tail with rfl | ⟨a, -, hai⟩
  · rw [totalFlux]
    linarith [P.unlabeledInflow_nonneg i]
  · have : P.flux a i ≤ ∑ j, P.flux j i :=
      Finset.single_le_sum (fun j _ => P.flux_nonneg j i) (Finset.mem_univ a)
    rw [totalFlux]
    linarith [P.labeledInflow_nonneg i, P.unlabeledInflow_nonneg i]

private theorem fluxRatio_nonneg (i j : ι) : 0 ≤ P.fluxRatio i j :=
  div_nonneg (P.flux_nonneg j i) (P.totalFlux_pos i).le

private theorem unlabeledFraction_nonneg (i : ι) : 0 ≤ P.unlabeledFraction i :=
  div_nonneg (P.unlabeledInflow_nonneg i) (P.totalFlux_pos i).le

-- Each row of the flux-ratio matrix, plus the unlabeled and labeled input fractions, sums to one.
private theorem sum_fluxRatio (i : ι) :
    ∑ j, P.fluxRatio i j =
      1 - P.unlabeledFraction i - P.labeledInflow i / P.totalFlux i := by
  have hF := (P.totalFlux_pos i).ne'
  simp only [fluxRatio, unlabeledFraction, ← Finset.sum_div]
  field_simp
  rw [totalFlux]
  ring

/-! ### The scaled model is the unlabeled system in the proportions unlabeled -/

-- The scaled vector field is the unlabeled one in the proportions unlabeled.
theorem scaledField_apply (x : ι → ℝ) (i : ι) :
    P.scaledField x i =
      P.unlabeledField (fun j => P.concentration j * x j) i / P.concentration i := by
  have hc : ∀ j, P.concentration j ≠ 0 := fun j => (P.concentration_pos j).ne'
  have hF := (P.totalFlux_pos i).ne'
  have hout : P.outflow i + ∑ j, P.flux i j = P.totalFlux i := (P.inflow_eq_outflow i).symm
  have hcx : ∀ j, P.concentration j * x j / P.concentration j = x j := fun j => by
    field_simp [hc j]
  have hsum : ∑ j, P.flux j i / P.totalFlux i * x j = (∑ j, P.flux j i * x j) / P.totalFlux i := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [scaledField, unlabeledField, turnoverRate, fluxRatio, unlabeledFraction, mulVec,
    dotProduct, hout, hcx, hsum]
  field_simp

-- Rescaling a solution of the unlabeled-concentration system by the total concentrations gives a
-- solution of the scaled model.
theorem isScaledSolution_of_isUnlabeledSolution {X : ℝ → ι → ℝ} (hX : P.IsUnlabeledSolution X) :
    P.IsScaledSolution fun t i => X t i / P.concentration i := by
  obtain ⟨h0, hd⟩ := hX
  refine ⟨?_, fun t ht => ?_⟩
  · funext i
    simp [h0, (P.concentration_pos i).ne']
  · rw [hasDerivWithinAt_pi]
    intro i
    have := ((hasDerivWithinAt_pi.1 (hd t ht)) i).div_const (P.concentration i)
    convert this using 1
    rw [scaledField_apply]
    congr 2
    funext j
    field_simp [(P.concentration_pos j).ne']

/-! ### Tree-shaped pathways fed at the root -/

variable {r : ι} {p : ι → ι}

private theorem flux_eq_zero_of_ne_parent (hT : P.IsTreeShaped r p) {i a : ι} (hi : i ≠ r)
    (ha : a ≠ p i) : P.flux a i = 0 :=
  le_antisymm (not_lt.1 fun h => ha ((hT.2.1 i hi a).1 h)) (P.flux_nonneg a i)

private theorem totalFlux_eq_of_ne_root (hT : P.IsTreeShaped r p) {i : ι} (hi : i ≠ r)
    (hℓ : P.labeledInflow i = 0) :
    P.totalFlux i = P.unlabeledInflow i + P.flux (p i) i := by
  rw [totalFlux, hℓ, Finset.sum_eq_single (p i)
    (fun a _ ha => P.flux_eq_zero_of_ne_parent hT hi ha) (fun h => absurd (Finset.mem_univ _) h)]
  ring

private theorem fluxRatio_parent (hT : P.IsTreeShaped r p) {i : ι} (hi : i ≠ r)
    (hℓ : P.labeledInflow i = 0) :
    P.fluxRatio i (p i) = 1 - P.unlabeledFraction i := by
  have hF := (P.totalFlux_pos i).ne'
  rw [fluxRatio, unlabeledFraction, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hF,
    P.totalFlux_eq_of_ne_root hT hi hℓ]
  ring

private theorem fluxRatio_eq_zero (hT : P.IsTreeShaped r p) {i j : ι} (h : i = r ∨ j ≠ p i) :
    P.fluxRatio i j = 0 := by
  rw [fluxRatio]
  rcases h with rfl | h
  · rw [hT.1 j, zero_div]
  · by_cases hi : i = r
    · subst hi
      rw [hT.1 j, zero_div]
    · rw [P.flux_eq_zero_of_ne_parent hT hi h, zero_div]

/-! ### The steady state -/

section SteadyState

variable [DecidableEq ι]

/-- **Steady state of the scaled model.** In a labeling pathway with flux ratios $\alpha$ and $B$,
the vector $\bar x^{ss} = (I - B)^{-1}\alpha$, where $I$ is the identity matrix; the matrix
$I - B$ is invertible for every labeling pathway.

Source: as defined on the repository page
[Scaled kinetic flux profiling model and steady-state identifiability](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/identifiability-and-inference/kinetic-flux-profiling/scaled-kinetic-flux-profiling-model-and-steady-state-identifiability.md),
which credits [B. Guppy, C. Mitchell and E. Taylor, *Parameter Estimation and Identifiability in
Kinetic Flux Profiling Models of Metabolism* (Section 2 (scaled model), Theorems 1 and 2 and
Section 3)][guppy2024parameter] (not read; unverified). -/
noncomputable def steadyState : ι → ℝ :=
  (1 - P.fluxRatio)⁻¹ *ᵥ P.unlabeledFraction

-- The matrix `I - B` has trivial kernel: a vector fixed by `B` vanishes, because its largest
-- entries in absolute value would have to propagate upstream to a labeled input.
private theorem eq_zero_of_mulVec_eq_zero {v : ι → ℝ} (hv : (1 - P.fluxRatio) *ᵥ v = 0) :
    v = 0 := by
  have hfix : ∀ i, v i = ∑ j, P.fluxRatio i j * v j := by
    intro i
    have h := congrFun hv i
    rw [sub_mulVec, one_mulVec] at h
    simp only [Pi.sub_apply, Pi.zero_apply, mulVec, dotProduct] at h
    linarith
  by_contra hne
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
  have : Nonempty ι := ⟨k⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun j => |v j|
  set M := |v i₀| with hM
  have hMpos : 0 < M := lt_of_lt_of_le (abs_pos.2 hk) (hi₀ k)
  have key : ∀ i, |v i| = M → P.labeledInflow i = 0 ∧ ∀ a, 0 < P.flux a i → |v a| = M := by
    intro i hi
    have h1 : |v i| ≤ ∑ j, P.fluxRatio i j * |v j| := by
      rw [hfix i]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [abs_mul, abs_of_nonneg (P.fluxRatio_nonneg i j)]
    have h2 : ∑ j, P.fluxRatio i j * (M - |v j|) =
        M * ∑ j, P.fluxRatio i j - ∑ j, P.fluxRatio i j * |v j| := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h3 : 0 ≤ ∑ j, P.fluxRatio i j * (M - |v j|) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (P.fluxRatio_nonneg i j) (by linarith [hi₀ j])
    have hα := P.unlabeledFraction_nonneg i
    have hlam : 0 ≤ P.labeledInflow i / P.totalFlux i :=
      div_nonneg (P.labeledInflow_nonneg i) (P.totalFlux_pos i).le
    rw [P.sum_fluxRatio i] at h2
    have hle : M * P.unlabeledFraction i + M * (P.labeledInflow i / P.totalFlux i) +
        ∑ j, P.fluxRatio i j * (M - |v j|) ≤ 0 := by
      rw [h2]
      nlinarith
    have hMα : 0 ≤ M * P.unlabeledFraction i := mul_nonneg hMpos.le hα
    have hMlam : 0 ≤ M * (P.labeledInflow i / P.totalFlux i) := mul_nonneg hMpos.le hlam
    have hlam0 : P.labeledInflow i / P.totalFlux i = 0 := by
      have : M * (P.labeledInflow i / P.totalFlux i) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hMpos.ne'
      · exact h
    refine ⟨?_, fun a ha => ?_⟩
    · rcases div_eq_zero_iff.1 hlam0 with h | h
      · exact h
      · exact absurd h (P.totalFlux_pos i).ne'
    · have hT : ∑ j, P.fluxRatio i j * (M - |v j|) = 0 := by linarith
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (P.fluxRatio_nonneg i j) (by linarith [hi₀ j])).1 hT a (Finset.mem_univ a)
      have hBpos : 0 < P.fluxRatio i a := div_pos ha (P.totalFlux_pos i)
      rcases mul_eq_zero.1 hterm with h | h
      · exact absurd h hBpos.ne'
      · linarith
  obtain ⟨m, hm, hmi⟩ := P.reachable i₀
  have hmM : |v m| = M := by
    clear hm
    induction hmi using Relation.ReflTransGen.head_induction_on with
    | refl => exact hM.symm
    | head hac _ ih => exact (key _ ih).2 _ hac
  exact absurd (key m hmM).1 hm.ne'

-- The matrix `I - B` is invertible.
theorem isUnit_det_one_sub_fluxRatio : IsUnit (1 - P.fluxRatio).det := by
  rw [isUnit_iff_ne_zero]
  intro h
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 h
  exact hv0 (P.eq_zero_of_mulVec_eq_zero hv)

-- The scaled model has the unique steady state `(I - B)⁻¹ α`, which does not depend on the
-- turnover rates.
theorem scaledField_eq_zero_iff {x : ι → ℝ} : P.scaledField x = 0 ↔ x = P.steadyState := by
  have hK : ∀ i, P.turnoverRate i ≠ 0 := fun i =>
    (div_pos (P.totalFlux_pos i) (P.concentration_pos i)).ne'
  have h1 : P.scaledField x = 0 ↔ (1 - P.fluxRatio) *ᵥ x = P.unlabeledFraction := by
    constructor
    · intro h
      funext i
      have hi := congrFun h i
      simp only [scaledField, Pi.zero_apply, mul_eq_zero, hK i, false_or] at hi
      simp only [sub_mulVec, one_mulVec, Pi.sub_apply]
      linarith
    · intro h
      funext i
      have hi := congrFun h i
      simp only [sub_mulVec, one_mulVec, Pi.sub_apply] at hi
      simp only [scaledField, Pi.zero_apply]
      rw [show (P.fluxRatio *ᵥ x) i - x i + P.unlabeledFraction i = 0 by linarith, mul_zero]
  have hdet := P.isUnit_det_one_sub_fluxRatio
  rw [h1, steadyState]
  constructor
  · intro h
    rw [← h, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  · intro h
    rw [h, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

-- The steady state satisfies `x̄ = α + B x̄`.
theorem steadyState_apply (i : ι) :
    P.steadyState i = P.unlabeledFraction i + ∑ j, P.fluxRatio i j * P.steadyState j := by
  have hK : P.turnoverRate i ≠ 0 := (div_pos (P.totalFlux_pos i) (P.concentration_pos i)).ne'
  have h := congrFun (P.scaledField_eq_zero_iff.2 rfl) i
  simp only [scaledField, Pi.zero_apply, mul_eq_zero, hK, false_or, mulVec, dotProduct] at h
  linarith

-- A vector is the steady state exactly when it solves `x̄ = α + B x̄`.
theorem steadyState_eq_iff {x : ι → ℝ} :
    P.steadyState = x ↔ ∀ i, x i = P.unlabeledFraction i + ∑ j, P.fluxRatio i j * x j := by
  have hK : ∀ i, P.turnoverRate i ≠ 0 := fun i =>
    (div_pos (P.totalFlux_pos i) (P.concentration_pos i)).ne'
  rw [eq_comm, ← P.scaledField_eq_zero_iff]
  constructor
  · intro h i
    have hi := congrFun h i
    simp only [scaledField, Pi.zero_apply, mul_eq_zero, hK i, false_or, mulVec, dotProduct] at hi
    linarith
  · intro h
    funext i
    simp only [scaledField, Pi.zero_apply, mulVec, dotProduct]
    rw [show ∑ j, P.fluxRatio i j * x j - x i + P.unlabeledFraction i = 0 by linarith [h i],
      mul_zero]

-- Changing the total concentrations, and with them the turnover rates, leaves the steady state
-- unchanged: turnover rates cannot be recovered from steady-state labeling.
theorem exists_steadyState_eq_turnoverRate_ne (i : ι) :
    ∃ Q : LabelingPathway ι,
      Q.steadyState = P.steadyState ∧ Q.turnoverRate i ≠ P.turnoverRate i := by
  refine ⟨{ P with
    concentration := fun j => 2 * P.concentration j
    concentration_pos := fun j => by linarith [P.concentration_pos j] }, rfl, ?_⟩
  have hF := P.totalFlux_pos i
  have hc := P.concentration_pos i
  change P.totalFlux i / (2 * P.concentration i) ≠ P.totalFlux i / P.concentration i
  rw [ne_eq, div_eq_div_iff (by positivity) hc.ne']
  nlinarith

-- At the root the steady state is the root's unlabeled input fraction.
theorem steadyState_root (hT : P.IsTreeShaped r p) : P.steadyState r = P.unlabeledFraction r := by
  rw [P.steadyState_apply r, Finset.sum_eq_zero fun j _ => by
    rw [P.fluxRatio_eq_zero hT (Or.inl rfl), zero_mul], add_zero]

-- In a tree-shaped pathway, the steady state satisfies `x̄ᵢ = 1 - (1 - αᵢ) (1 - x̄_{p(i)})` at
-- every metabolite other than the root that receives no labeled inflow directly.
theorem steadyState_eq_of_ne_root (hT : P.IsTreeShaped r p) {i : ι} (hi : i ≠ r)
    (hℓ : P.labeledInflow i = 0) :
    P.steadyState i = 1 - (1 - P.unlabeledFraction i) * (1 - P.steadyState (p i)) := by
  rw [P.steadyState_apply i, Finset.sum_eq_single (p i)
    (fun j _ hj => by rw [P.fluxRatio_eq_zero hT (Or.inr hj), zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), P.fluxRatio_parent hT hi hℓ]
  ring

-- In a tree-shaped pathway fed with labeled nutrient only at the root, every steady-state
-- proportion unlabeled is below one.
theorem steadyState_lt_one (hT : P.IsTreeShaped r p)
    (hℓ : ∀ i, i ≠ r → P.labeledInflow i = 0) (i : ι) : P.steadyState i < 1 := by
  obtain ⟨m, hm, hmi⟩ := P.reachable i
  have hmr : m = r := by
    by_contra h
    exact hm.ne' (hℓ m h)
  subst hmr
  induction hmi with
  | refl =>
    rw [P.steadyState_root hT, unlabeledFraction, div_lt_one (P.totalFlux_pos m), totalFlux,
      Finset.sum_eq_zero fun j _ => hT.1 j]
    linarith
  | @tail b c _ hbc ih =>
    have hc : c ≠ m := fun h => by
      subst h
      rw [hT.1 b] at hbc
      exact lt_irrefl 0 hbc
    have hb : b = p c := ((hT.2.1 c hc b).1 hbc)
    rw [P.steadyState_eq_of_ne_root hT hc (hℓ c hc), ← hb]
    have h1 : 0 < 1 - P.unlabeledFraction c := by
      rw [← P.fluxRatio_parent hT hc (hℓ c hc), ← hb, fluxRatio]
      exact div_pos hbc (P.totalFlux_pos c)
    nlinarith

-- In tree-shaped pathways with the same root and parent map, fed with labeled nutrient only at
-- the root, the steady state determines the flux ratios.
theorem fluxRatios_eq_of_steadyState_eq {Q : LabelingPathway ι} (hP : P.IsTreeShaped r p)
    (hQ : Q.IsTreeShaped r p) (hPℓ : ∀ i, i ≠ r → P.labeledInflow i = 0)
    (hQℓ : ∀ i, i ≠ r → Q.labeledInflow i = 0) (h : P.steadyState = Q.steadyState) :
    P.unlabeledFraction = Q.unlabeledFraction ∧ P.fluxRatio = Q.fluxRatio := by
  have hα : P.unlabeledFraction = Q.unlabeledFraction := by
    funext i
    by_cases hi : i = r
    · subst hi
      rw [← P.steadyState_root hP, ← Q.steadyState_root hQ, h]
    · have e1 := P.steadyState_eq_of_ne_root hP hi (hPℓ i hi)
      have e2 := Q.steadyState_eq_of_ne_root hQ hi (hQℓ i hi)
      have hlt := Q.steadyState_lt_one hQ hQℓ (p i)
      rw [h] at e1
      have hprod : (P.unlabeledFraction i - Q.unlabeledFraction i) *
          (1 - Q.steadyState (p i)) = 0 := by
        linear_combination e2 - e1
      rcases mul_eq_zero.1 hprod with h1 | h1
      · linarith
      · linarith
  refine ⟨hα, ?_⟩
  funext i j
  by_cases hij : i ≠ r ∧ j = p i
  · obtain ⟨hi, rfl⟩ := hij
    rw [P.fluxRatio_parent hP hi (hPℓ i hi), Q.fluxRatio_parent hQ hi (hQℓ i hi), hα]
  · have h' : i = r ∨ j ≠ p i := by tauto
    rw [P.fluxRatio_eq_zero hP h', Q.fluxRatio_eq_zero hQ h']

end SteadyState

end LabelingPathway

end Domains.Biology.SystemsBiology.KineticFluxProfiling
