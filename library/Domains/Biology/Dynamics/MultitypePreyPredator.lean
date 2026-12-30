/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.LotkaVolterraCommunities
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Multitype Lotka–Volterra prey–predator systems

The Lotka–Volterra system of $d$ prey types and $m$ predator types, with prey competition matrix
$C$, predation matrix $B \ge 0$, conversion efficiency $r > 0$ and predator death rates $D > 0$,
and its uninvadable equilibria: the nonnegative equilibria at which every absent type has negative
invasion fitness.

## Main results

* If $C + C^{T}$ is positive definite and two equilibria at which the same types are present are
  equal, the system has at most one uninvadable equilibrium.
-/

public section

open Matrix

namespace Domains.Biology.Dynamics.MultitypePreyPredator

open Domains.Biology.Dynamics.LotkaVolterraCommunities

-- The system is the Lotka–Volterra system of `Domains.Biology.Dynamics.LotkaVolterraCommunities`
-- on the prey and predator types, whose solutions and equilibria are reused. Its strict stability
-- (`IsStrictlyStable`, Hong–Pego) also requires a Hurwitz community matrix, which the page does
-- not, and the weak form `IsQSaturated` allows absent types of invasion fitness `0`, which the page
-- excludes, so the page's uninvadability condition is stated here.

/-- **Parameters of the multitype Lotka–Volterra prey–predator system.** A community has $d$ prey
types and $m$ predator types. The parameters are the prey birth rates $b_i$ and intrinsic death
rates $d_i$, the prey competition matrix $C = (c_{ij})$, the predation matrix $B = (B_{il})$ with
$B_{il} \ge 0$, the conversion efficiency $r > 0$ and the predator death rates $D_l > 0$. The
densities $n_i$ of prey of type $i$ and $h_l$ of predators of type $l$ evolve by

$$\dot n_i = n_i\Big(b_i - d_i - \sum_j c_{ij} n_j - \sum_l B_{il} h_l\Big), \qquad
\dot h_l = h_l\Big(r \sum_i B_{il} n_i - D_l\Big).$$

Taking the coefficients as numbers with these ranges, rather than as the values $b(x_i)$, $d(x_i)$,
$c(x_i, x_j)$, $B(x_i, y_l)$ and $D(y_l)$ of trait functions, is introduced here.

Source: as defined on the repository page
[Global stability of multitype Lotka–Volterra prey–predator equilibria](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/stochastic-evolutionary-and-interacting-population-models/part-02/prey-predator-phenotypic-coevolution/global-stability-of-multitype-lotka-volterra-prey-predator-equilibria.md),
which credits [Manon Costa, Céline Hauzy, Nicolas Loeuille and Sylvie Méléard, *Stochastic
eco-evolutionary model of a prey-predator community* (Section 2 (model, Proposition 2.2), Section 3
(Proposition 3.1, Theorems 3.3–3.4), Section 4 (Theorem 4.2, Proposition 4.4))][costa2014stochastic]
(not read; unverified). -/
structure Parameters (d m : ℕ) where
  /-- The prey birth rates $b_i$. -/
  birth : Fin d → ℝ
  /-- The prey intrinsic death rates $d_i$. -/
  death : Fin d → ℝ
  /-- The prey competition matrix $C = (c_{ij})$. -/
  C : Matrix (Fin d) (Fin d) ℝ
  /-- The predation matrix $B = (B_{il})$. -/
  B : Matrix (Fin d) (Fin m) ℝ
  /-- The conversion efficiency $r$. -/
  r : ℝ
  /-- The predator death rates $D_l$. -/
  D : Fin m → ℝ
  /-- The predation rates are nonnegative. -/
  B_nonneg : ∀ i l, 0 ≤ B i l
  /-- The conversion efficiency is positive. -/
  r_pos : 0 < r
  /-- The predator death rates are positive. -/
  D_pos : ∀ l, 0 < D l

variable {d m : ℕ}

namespace Parameters

variable (p : Parameters d m)

-- The growth rates `(b_i - d_i, -D_l)` of the prey and predator types.
@[nolint docBlame]
def growth : Fin d ⊕ Fin m → ℝ :=
  Sum.elim (fun i => p.birth i - p.death i) fun l => -p.D l

-- The interaction matrix `[[C, B], [-r Bᵀ, 0]]`, with which the system reads
-- `z_k' = z_k (a_k - (A z)_k)`.
@[nolint docBlame]
def interaction : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ :=
  fromBlocks p.C p.B (-(p.r • p.Bᵀ)) 0

-- The invasion fitnesses `a - A z` of all types at the state `z`.
@[nolint docBlame]
def invasionFitness (z : Fin d ⊕ Fin m → ℝ) : Fin d ⊕ Fin m → ℝ :=
  p.growth - p.interaction *ᵥ z

-- The weights `1` of the prey types and `1 / r` of the predator types in Goh's function.
@[nolint docBlame]
noncomputable def weight : Fin d ⊕ Fin m → ℝ :=
  Sum.elim (fun _ => 1) fun _ => p.r⁻¹

theorem growth_def : p.growth = Sum.elim (fun i => p.birth i - p.death i) fun l => -p.D l := by
  rw [growth]

theorem interaction_def : p.interaction = fromBlocks p.C p.B (-(p.r • p.Bᵀ)) 0 := by
  rw [interaction]

theorem invasionFitness_def (z : Fin d ⊕ Fin m → ℝ) :
    p.invasionFitness z = p.growth - p.interaction *ᵥ z := by
  rw [invasionFitness]

theorem weight_def : p.weight = Sum.elim (fun _ => 1) fun _ => p.r⁻¹ := by
  rw [weight]

@[simp]
theorem weight_inl (i : Fin d) : p.weight (Sum.inl i) = 1 := by
  simp only [weight_def, Sum.elim_inl]

@[simp]
theorem weight_inr (l : Fin m) : p.weight (Sum.inr l) = p.r⁻¹ := by
  simp only [weight_def, Sum.elim_inr]

theorem weight_pos (k : Fin d ⊕ Fin m) : 0 < p.weight k := by
  rcases k with i | l
  · simp
  · simpa using p.r_pos

theorem invasionFitness_inl (z : Fin d ⊕ Fin m → ℝ) (i : Fin d) :
    p.invasionFitness z (Sum.inl i) =
      p.birth i - p.death i - (p.C *ᵥ (z ∘ Sum.inl)) i - (p.B *ᵥ (z ∘ Sum.inr)) i := by
  rw [invasionFitness_def, interaction_def, growth_def, Pi.sub_apply, fromBlocks_mulVec]
  simp only [Sum.elim_inl, Pi.add_apply]
  ring

theorem invasionFitness_inr (z : Fin d ⊕ Fin m → ℝ) (l : Fin m) :
    p.invasionFitness z (Sum.inr l) = p.r * (p.Bᵀ *ᵥ (z ∘ Sum.inl)) l - p.D l := by
  rw [invasionFitness_def, interaction_def, growth_def, Pi.sub_apply, fromBlocks_mulVec]
  simp only [Sum.elim_inr, neg_mulVec, smul_mulVec, zero_mulVec, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul, add_zero]
  ring

-- The invasion fitness is affine: its differences are given by the interaction matrix.
theorem invasionFitness_sub (z z' : Fin d ⊕ Fin m → ℝ) (k : Fin d ⊕ Fin m) :
    p.invasionFitness z k - p.invasionFitness z' k = -(p.interaction *ᵥ (z - z')) k := by
  rw [invasionFitness_def, invasionFitness_def, mulVec_sub]
  simp only [Pi.sub_apply]
  ring

/-- **Uninvadable equilibrium of the multitype Lotka–Volterra prey–predator system.** For parameters
as in the model (prey birth and death rates $b_i$ and $d_i$, competition matrix $C = (c_{ij})$,
predation matrix $B = (B_{il}) \ge 0$, conversion efficiency $r > 0$ and predator death rates
$D_l > 0$), the invasion fitnesses of a prey type $i$ and of a predator type $l$ at a state
$z = (n, h)$ are

$$b_i - d_i - \sum_j c_{ij} n_j - \sum_l B_{il} h_l \qquad \text{and} \qquad
r \sum_i B_{il} n_i - D_l.$$

A state $z^\ast = (n^\ast, h^\ast)$ with nonnegative coordinates is an uninvadable equilibrium when
every type present at $z^\ast$ ($n^\ast_i > 0$ or $h^\ast_l > 0$) has invasion fitness $0$, so that
$z^\ast$ is an equilibrium, and every absent type ($n^\ast_i = 0$ or $h^\ast_l = 0$) has negative
invasion fitness.

The name is introduced here.

Source: as defined on the repository page
[Global stability of multitype Lotka–Volterra prey–predator equilibria](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/stochastic-evolutionary-and-interacting-population-models/part-02/prey-predator-phenotypic-coevolution/global-stability-of-multitype-lotka-volterra-prey-predator-equilibria.md),
which credits [Manon Costa, Céline Hauzy, Nicolas Loeuille and Sylvie Méléard, *Stochastic
eco-evolutionary model of a prey-predator community* (Section 2 (model, Proposition 2.2), Section 3
(Proposition 3.1, Theorems 3.3–3.4), Section 4 (Theorem 4.2, Proposition 4.4))][costa2014stochastic]
(not read; unverified). -/
def IsUninvadableEquilibrium (z : Fin d ⊕ Fin m → ℝ) : Prop :=
  IsEquilibrium p.growth p.interaction z ∧ ∀ k, z k = 0 → p.invasionFitness z k < 0

theorem isUninvadableEquilibrium_def (z : Fin d ⊕ Fin m → ℝ) :
    p.IsUninvadableEquilibrium z ↔
      IsEquilibrium p.growth p.interaction z ∧ ∀ k, z k = 0 → p.invasionFitness z k < 0 := by
  rw [IsUninvadableEquilibrium]

-- Non-degeneracy of a subsystem is read in its dynamical sense: its equilibria with all of its
-- types present are isolated, here unique. The invertibility of every principal submatrix of the
-- interaction matrix, the matrix sense of Hofbauer and Sigmund (*Evolutionary Games and Population
-- Dynamics*, §5.4), fails for every set of predators alone, whose principal submatrix is `0`.

/-- **Non-degenerate subsystems of the multitype Lotka–Volterra prey–predator system.** For
parameters as in the model (prey birth and death rates $b_i$ and $d_i$, competition matrix
$C = (c_{ij})$, predation matrix $B = (B_{il}) \ge 0$, conversion efficiency $r > 0$ and predator
death rates $D_l > 0$), the subsystem of a set $S$ of prey and predator types is the system
restricted to the states at which exactly the types of $S$ are present. Every subsystem is
non-degenerate when every subsystem has at most one equilibrium: two equilibria of the system, with
nonnegative coordinates, at which the same types are present are equal.

Reading the page's non-degeneracy of every subsystem as this uniqueness is introduced here.

Source: as defined on the repository page
[Global stability of multitype Lotka–Volterra prey–predator equilibria](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/stochastic-evolutionary-and-interacting-population-models/part-02/prey-predator-phenotypic-coevolution/global-stability-of-multitype-lotka-volterra-prey-predator-equilibria.md),
which credits [Manon Costa, Céline Hauzy, Nicolas Loeuille and Sylvie Méléard, *Stochastic
eco-evolutionary model of a prey-predator community* (Section 2 (model, Proposition 2.2), Section 3
(Proposition 3.1, Theorems 3.3–3.4), Section 4 (Theorem 4.2, Proposition 4.4))][costa2014stochastic]
(not read; unverified). -/
def HasNondegenerateSubsystems : Prop :=
  ∀ z z' : Fin d ⊕ Fin m → ℝ, IsEquilibrium p.growth p.interaction z →
    IsEquilibrium p.growth p.interaction z' → (∀ k, 0 < z k ↔ 0 < z' k) → z = z'

theorem hasNondegenerateSubsystems_def :
    p.HasNondegenerateSubsystems ↔ ∀ z z' : Fin d ⊕ Fin m → ℝ,
      IsEquilibrium p.growth p.interaction z → IsEquilibrium p.growth p.interaction z' →
        (∀ k, 0 < z k ↔ 0 < z' k) → z = z' := by
  rw [HasNondegenerateSubsystems]

-- Main's stability notions are scalar (`MathlibExt.Dynamics.EquilibriumStability`), planar
-- (`MathlibExt.Analysis.ODE.PlanarFlowStability`), for delay equations
-- (`MathlibExt.Dynamics.DelayEquilibriumStability`) or over every forward solution near the point
-- (`MathlibExt.Analysis.ODE.LocalExponentialStability.IsLyapunovStable`). The relative notion
-- `Domains.Biology.Ecology.SterileInsectRemating.IsGloballyAsymptoticallyStableOn` is for states
-- in `Fin k → ℝ` and two-sided derivatives, while this system's states are indexed by
-- `Fin d ⊕ Fin m` and its solutions have a one-sided derivative at `0`. The page's notion is
-- relative to positive initial states, so it is stated here, as in
-- `Domains.Biology.Dynamics.PrionCompetitiveExclusion`.

/-- **Global asymptotic stability for positive initial conditions in the multitype Lotka–Volterra
prey–predator system.** For parameters as in the model (prey birth and death rates $b_i$ and $d_i$,
competition matrix $C = (c_{ij})$, predation matrix $B = (B_{il}) \ge 0$, conversion efficiency
$r > 0$ and predator death rates $D_l > 0$), a solution is a path $t \mapsto z(t) = (n(t), h(t))$
that satisfies the system at every $t \ge 0$, with a one-sided derivative at $t = 0$. A state
$z^\ast$ is globally asymptotically stable for positive initial conditions when, first, for every
$\varepsilon > 0$ there is $\delta > 0$ such that every solution whose initial state has positive
coordinates and lies within $\delta$ of $z^\ast$ stays within $\varepsilon$ of $z^\ast$ for
$t \ge 0$, and, second, every solution whose initial state has positive coordinates converges to
$z^\ast$. Distances are the largest differences of coordinates.

This formulation, for given solutions on $[0, \infty)$ and in the largest coordinate difference, is
introduced here.

Source: as defined on the repository page
[Global stability of multitype Lotka–Volterra prey–predator equilibria](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/stochastic-evolutionary-and-interacting-population-models/part-02/prey-predator-phenotypic-coevolution/global-stability-of-multitype-lotka-volterra-prey-predator-equilibria.md),
which credits [Manon Costa, Céline Hauzy, Nicolas Loeuille and Sylvie Méléard, *Stochastic
eco-evolutionary model of a prey-predator community* (Section 2 (model, Proposition 2.2), Section 3
(Proposition 3.1, Theorems 3.3–3.4), Section 4 (Theorem 4.2, Proposition 4.4))][costa2014stochastic]
(not read; unverified). -/
def IsGloballyAsymptoticallyStable (z : Fin d ⊕ Fin m → ℝ) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin d ⊕ Fin m → ℝ, IsSolution p.growth p.interaction x →
      (∀ k, 0 < x 0 k) → dist (x 0) z < δ → ∀ t, 0 ≤ t → dist (x t) z < ε) ∧
    ∀ x : ℝ → Fin d ⊕ Fin m → ℝ, IsSolution p.growth p.interaction x →
      (∀ k, 0 < x 0 k) → Filter.Tendsto x Filter.atTop (nhds z)

theorem isGloballyAsymptoticallyStable_def (z : Fin d ⊕ Fin m → ℝ) :
    p.IsGloballyAsymptoticallyStable z ↔
      (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin d ⊕ Fin m → ℝ, IsSolution p.growth p.interaction x →
          (∀ k, 0 < x 0 k) → dist (x 0) z < δ → ∀ t, 0 ≤ t → dist (x t) z < ε) ∧
        ∀ x : ℝ → Fin d ⊕ Fin m → ℝ, IsSolution p.growth p.interaction x →
          (∀ k, 0 < x 0 k) → Filter.Tendsto x Filter.atTop (nhds z) := by
  rw [IsGloballyAsymptoticallyStable]

/-! ### Uninvadable equilibria -/

variable {p}

theorem IsUninvadableEquilibrium.isEquilibrium {z : Fin d ⊕ Fin m → ℝ}
    (hz : p.IsUninvadableEquilibrium z) : IsEquilibrium p.growth p.interaction z :=
  hz.1

theorem IsUninvadableEquilibrium.nonneg {z : Fin d ⊕ Fin m → ℝ}
    (hz : p.IsUninvadableEquilibrium z) (k : Fin d ⊕ Fin m) : 0 ≤ z k :=
  (isEquilibrium_iff.1 hz.1).1 k

theorem IsUninvadableEquilibrium.invasionFitness_eq_zero {z : Fin d ⊕ Fin m → ℝ}
    (hz : p.IsUninvadableEquilibrium z) {k : Fin d ⊕ Fin m} (hk : 0 < z k) :
    p.invasionFitness z k = 0 := by
  rw [invasionFitness_def, Pi.sub_apply, (isEquilibrium_iff.1 hz.1).2 k hk, sub_self]

theorem IsUninvadableEquilibrium.invasionFitness_neg {z : Fin d ⊕ Fin m → ℝ}
    (hz : p.IsUninvadableEquilibrium z) {k : Fin d ⊕ Fin m} (hk : z k = 0) :
    p.invasionFitness z k < 0 :=
  hz.2 k hk

theorem IsUninvadableEquilibrium.invasionFitness_nonpos {z : Fin d ⊕ Fin m → ℝ}
    (hz : p.IsUninvadableEquilibrium z) (k : Fin d ⊕ Fin m) : p.invasionFitness z k ≤ 0 := by
  rcases (hz.nonneg k).eq_or_lt with h | h
  · exact (hz.invasionFitness_neg h.symm).le
  · exact (hz.invasionFitness_eq_zero h).le

theorem IsUninvadableEquilibrium.mul_invasionFitness {z : Fin d ⊕ Fin m → ℝ}
    (hz : p.IsUninvadableEquilibrium z) (k : Fin d ⊕ Fin m) : z k * p.invasionFitness z k = 0 := by
  rcases (hz.nonneg k).eq_or_lt with h | h
  · rw [← h, zero_mul]
  · rw [hz.invasionFitness_eq_zero h, mul_zero]

/-! ### Goh's quadratic identity -/

variable (p)

-- In Goh's weighted quadratic form, the prey–predator terms cancel because the off-diagonal blocks
-- of the weighted interaction matrix are opposite.
theorem sum_weight_mul_mul_interaction (u : Fin d ⊕ Fin m → ℝ) :
    ∑ k, p.weight k * (u k * (p.interaction *ᵥ u) k) =
      (u ∘ Sum.inl) ⬝ᵥ (p.C *ᵥ (u ∘ Sum.inl)) := by
  have hr := p.r_pos.ne'
  have hprey : ∑ i, p.weight (Sum.inl i) * (u (Sum.inl i) * (p.interaction *ᵥ u) (Sum.inl i)) =
      (u ∘ Sum.inl) ⬝ᵥ (p.C *ᵥ (u ∘ Sum.inl)) + (u ∘ Sum.inl) ⬝ᵥ (p.B *ᵥ (u ∘ Sum.inr)) := by
    rw [interaction_def, fromBlocks_mulVec, dotProduct, dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [weight_inl, Sum.elim_inl, Pi.add_apply, Function.comp_apply]
    ring
  have hpred : ∑ l, p.weight (Sum.inr l) * (u (Sum.inr l) * (p.interaction *ᵥ u) (Sum.inr l)) =
      -((u ∘ Sum.inr) ⬝ᵥ (p.Bᵀ *ᵥ (u ∘ Sum.inl))) := by
    rw [interaction_def, fromBlocks_mulVec, dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [weight_inr, Sum.elim_inr, neg_mulVec, smul_mulVec, zero_mulVec, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, add_zero, Function.comp_apply]
    field_simp
  rw [Fintype.sum_sum_type, hprey, hpred, dotProduct_transpose_mulVec]
  ring

theorem sum_weight_mul_sub_mul_sub_invasionFitness (z z' : Fin d ⊕ Fin m → ℝ) :
    ∑ k, p.weight k * ((z k - z' k) * (p.invasionFitness z k - p.invasionFitness z' k)) =
      -(((z - z') ∘ Sum.inl) ⬝ᵥ (p.C *ᵥ ((z - z') ∘ Sum.inl))) := by
  rw [← p.sum_weight_mul_mul_interaction, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [p.invasionFitness_sub]
  simp only [Pi.sub_apply]
  ring

-- For `C + Cᵀ` positive definite, the quadratic form of `C` is positive away from `0`.
theorem dotProduct_mulVec_C_pos (hC : (p.C + p.Cᵀ).PosDef) {v : Fin d → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ (p.C *ᵥ v) := by
  have h := hC.dotProduct_mulVec_pos hv
  rw [star_trivial, add_mulVec, dotProduct_add, dotProduct_transpose_mulVec] at h
  linarith

theorem dotProduct_mulVec_C_nonneg (hC : (p.C + p.Cᵀ).PosDef) (v : Fin d → ℝ) :
    0 ≤ v ⬝ᵥ (p.C *ᵥ v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (p.dotProduct_mulVec_C_pos hC hv).le

/-! ### Non-degenerate subsystems -/

-- With non-degenerate subsystems, the interaction matrix of the types present at an equilibrium is
-- invertible: a kernel vector would move the equilibrium within its subsystem.
theorem det_submatrix_ne_zero (hnd : p.HasNondegenerateSubsystems) {z : Fin d ⊕ Fin m → ℝ}
    (hz : IsEquilibrium p.growth p.interaction z) {S : Finset (Fin d ⊕ Fin m)}
    (hS : S = Finset.univ.filter fun k => 0 < z k) :
    (p.interaction.submatrix ((↑) : S → Fin d ⊕ Fin m) (↑)).det ≠ 0 := by
  have hmem : ∀ k, k ∈ S ↔ 0 < z k := fun k => by simp [hS]
  obtain ⟨hz0, hzA⟩ := isEquilibrium_iff.1 hz
  intro hdet
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 hdet
  set u : Fin d ⊕ Fin m → ℝ := fun k => if h : k ∈ S then v ⟨k, h⟩ else 0 with hu
  have hAu : ∀ k ∈ S, (p.interaction *ᵥ u) k = 0 := by
    intro k hk
    have e := congrFun hv ⟨k, hk⟩
    simp only [mulVec, dotProduct, submatrix_apply, Pi.zero_apply] at e ⊢
    rw [← e, ← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [hu, hj],
      ← Finset.sum_coe_sort S]
    refine Fintype.sum_congr _ _ fun j => ?_
    simp [hu, j.2]
  -- A step `ε` below `z s / (|u s| + 1)` for every type `s` of `S` (nonempty, since `v ≠ 0`).
  have hne : Nonempty S := by
    by_contra hS
    exact hv0 (funext fun s => absurd ⟨s⟩ hS)
  obtain ⟨s₀, hεle⟩ := Finite.exists_min fun s : S => z s / (|u s| + 1)
  set ε := z s₀ / (|u s₀| + 1)
  have hε : 0 < ε := div_pos ((hmem s₀).1 s₀.2) (by positivity)
  set z' := z + ε • u with hz'
  have hpos : ∀ k ∈ S, 0 < z' k := by
    intro k hk
    have h1 := hεle ⟨k, hk⟩
    have hzk := (hmem k).1 hk
    have h2 : ε * |u k| < z k := by
      calc ε * |u k| ≤ z k / (|u k| + 1) * |u k| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ < z k := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [abs_nonneg (u k)]
    simp only [hz', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [neg_abs_le (u k), abs_nonneg (u k)]
  have hout : ∀ k ∉ S, z k = 0 ∧ u k = 0 := fun k hk =>
    ⟨le_antisymm (not_lt.1 fun h => hk ((hmem k).2 h)) (hz0 k), by simp [hu, hk]⟩
  have hsupp : ∀ k, 0 < z k ↔ 0 < z' k := by
    intro k
    by_cases hk : k ∈ S
    · exact ⟨fun _ => hpos k hk, fun _ => (hmem k).1 hk⟩
    · obtain ⟨h1, h2⟩ := hout k hk
      simp [hz', h1, h2]
  have hz'eq : IsEquilibrium p.growth p.interaction z' := by
    refine isEquilibrium_iff.2 ⟨fun k => ?_, fun k hk => ?_⟩
    · by_cases hk : k ∈ S
      · exact (hpos k hk).le
      · obtain ⟨h1, h2⟩ := hout k hk
        simp [hz', h1, h2]
    · have hkS : k ∈ S := (hmem k).2 ((hsupp k).2 hk)
      rw [hz', mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, hAu k hkS, smul_zero,
        add_zero]
      exact hzA k ((hmem k).1 hkS)
  have heq := hnd z z' hz hz'eq hsupp
  apply hv0
  funext s
  have h := congrFun heq s
  simp only [hz', Pi.add_apply, Pi.smul_apply, smul_eq_mul, left_eq_add,
    mul_eq_zero, hε.ne', false_or] at h
  simpa [hu, s.2] using h

/-! ### Uniqueness -/

-- At most one uninvadable equilibrium: the complementarity of two uninvadable equilibria and
-- Goh's identity force equal supports, and then non-degeneracy forces equality.
theorem eq_of_isUninvadableEquilibrium (hC : (p.C + p.Cᵀ).PosDef)
    (hnd : p.HasNondegenerateSubsystems) {z z' : Fin d ⊕ Fin m → ℝ}
    (hz : p.IsUninvadableEquilibrium z) (hz' : p.IsUninvadableEquilibrium z') : z' = z := by
  set T : Fin d ⊕ Fin m → ℝ := fun k =>
    p.weight k * (-(z' k * p.invasionFitness z k) - z k * p.invasionFitness z' k) with hT
  have hexp : ∀ k, p.weight k * ((z' k - z k) * (p.invasionFitness z' k - p.invasionFitness z k)) =
      T k := by
    intro k
    have h1 := hz.mul_invasionFitness k
    have h2 := hz'.mul_invasionFitness k
    simp only [hT]
    linear_combination (p.weight k) * (h2 + h1)
  have hpart : ∀ k, 0 ≤ -(z' k * p.invasionFitness z k) ∧ 0 ≤ -(z k * p.invasionFitness z' k) :=
    fun k => ⟨neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hz'.nonneg k)
        (hz.invasionFitness_nonpos k)),
      neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hz.nonneg k) (hz'.invasionFitness_nonpos k))⟩
  have hT_nonneg : ∀ k, 0 ≤ T k := fun k =>
    mul_nonneg (p.weight_pos k).le (by linarith [(hpart k).1, (hpart k).2])
  have hkey := p.sum_weight_mul_sub_mul_sub_invasionFitness z' z
  simp only [hexp] at hkey
  set v := (z' - z) ∘ Sum.inl with hv_def
  have hv : v = 0 := by
    by_contra hne
    have hpos := p.dotProduct_mulVec_C_pos hC hne
    have hsum := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hT_nonneg k
    linarith
  have hsum_zero : ∑ k, T k = 0 := by
    rw [hkey, hv]
    simp
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hT_nonneg k).1 hsum_zero
  have hboth : ∀ k, z' k * p.invasionFitness z k = 0 ∧ z k * p.invasionFitness z' k = 0 := by
    intro k
    have h := (mul_eq_zero.1 (hzero k (Finset.mem_univ k))).resolve_left (p.weight_pos k).ne'
    constructor <;> linarith [(hpart k).1, (hpart k).2]
  refine (hnd z z' hz.1 hz'.1 fun k => ⟨fun hk => ?_, fun hk => ?_⟩).symm
  · by_contra hk'
    have hz'0 : z' k = 0 := le_antisymm (not_lt.1 hk') (hz'.nonneg k)
    exact hk.ne' ((mul_eq_zero.1 (hboth k).2).resolve_right (hz'.invasionFitness_neg hz'0).ne)
  · by_contra hk'
    have hz0 : z k = 0 := le_antisymm (not_lt.1 hk') (hz.nonneg k)
    exact hk.ne' ((mul_eq_zero.1 (hboth k).1).resolve_right (hz.invasionFitness_neg hz0).ne)

end Parameters

end Domains.Biology.Dynamics.MultitypePreyPredator
