/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoLocusCline.Model
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-! # Neumann eigenmodes and feasible forward solutions -/

open MeasureTheory Filter Set InnerProductSpace
open scoped Laplacian RealInnerProductSpace Topology

@[expose] public section

namespace Domains.Biology.PopulationGenetics.TwoLocusCline

variable {n : ℕ}

/-- Zero normal derivative on the boundary. The gradient of the defining function is
an outward normal without the irrelevant positive normalization factor.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, (2.3b) and (4.10c)](https://arxiv.org/abs/1808.03665v2). -/
def ZeroFlux (H : Habitat n) (f : Space n → ℝ) : Prop :=
  ∀ x ∈ frontier H.region,
    fderivWithin ℝ f (closure H.region) x (gradient H.defining x) = 0

/-- Classical spatial regularity of a Neumann eigenfunction: two derivatives in the open
habitat and one up to its boundary, with no flux.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, equations (3.5) and (4.10)](https://arxiv.org/abs/1808.03665v2). -/
def NeumannProfile (H : Habitat n) (f : Space n → ℝ) : Prop :=
  ContDiffOn ℝ 2 f H.region ∧ ContDiffOn ℝ 1 f (closure H.region) ∧ ZeroFlux H f

/-- The real scalar Neumann eigenproblem `Δφ + lamhφ + μφ = 0`. The function must be
nonzero on the habitat, not merely somewhere in the ambient space.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, (3.5) and (4.11)](https://arxiv.org/abs/1808.03665v2). -/
def ScalarEigen (H : Habitat n) (h : Space n → ℝ) (lam μ : ℝ) : Prop :=
  ∃ f : Space n → ℝ, NeumannProfile H f ∧ (∃ x ∈ H.region, f x ≠ 0) ∧
    ∀ x ∈ H.region, Δ f x + lam * h x * f x + μ * f x = 0

/-- A scalar mode with a constant penalty on the growth operator acquires the opposite
shift in the eigenvalue convention used here. This identity does not require simple roots.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, equations (4.10b) and (4.11)](https://arxiv.org/abs/1808.03665v2).

The shift rule is derived by rearranging the spatial equation. -/
theorem scalar_damping_shift (H : Habitat n) (h : Space n → ℝ) (lam ρ μ : ℝ) :
    (∃ f : Space n → ℝ, NeumannProfile H f ∧ (∃ x ∈ H.region, f x ≠ 0) ∧
      ∀ x ∈ H.region, Δ f x + lam * h x * f x - ρ * f x + μ * f x = 0) ↔
      ScalarEigen H h lam (μ - ρ) := by
  constructor
  · rintro ⟨f, hf, hn, he⟩
    refine ⟨f,hf,hn,fun x hx => ?_⟩
    have hfx := he x hx
    linear_combination hfx
  · rintro ⟨f, hf, hn, he⟩
    refine ⟨f,hf,hn,fun x hx => ?_⟩
    have hfx := he x hx
    linear_combination hfx

/-- The least scalar Neumann eigenvalue, with the paper's sign convention (negative
means growth). Its existence as a least eigenvalue is the separate elliptic result.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, Lemma 3.1 and equation (4.11)](https://arxiv.org/abs/1808.03665v2). -/
noncomputable def principal (H : Habitat n) (h : Space n → ℝ) (lam : ℝ) : ℝ :=
  sInf {μ | ScalarEigen H h lam μ}

/-- All three nonresident spatial modes of the vertex linearization, allowing complex
spectral parameters. Real and imaginary parts are encoded as real profiles. The resident
variation is uniquely recovered by the zero-sum constraint and need not be repeated.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, (3.1), (3.2) and (4.10)](https://arxiv.org/abs/1808.03665v2). -/
def ModeEigen (H : Habitat n) (a b : Space n → ℝ) (lam ρ : ℝ) (j : Gamete) (μ : ℂ) : Prop :=
  ∃ u v : Gamete → Space n → ℝ,
    (∀ k ≠ j, NeumannProfile H (u k) ∧ NeumannProfile H (v k)) ∧
    (∃ k ≠ j, ∃ x ∈ H.region, u k x ≠ 0 ∨ v k x ≠ 0) ∧
    ∀ k ≠ j, ∀ x ∈ H.region,
      Δ (u k) x + linearReaction (a x) (b x) lam ρ j (fun i => u i x) k +
          μ.re * u k x - μ.im * v k x = 0 ∧
      Δ (v k) x + linearReaction (a x) (b x) lam ρ j (fun i => v i x) k +
          μ.re * v k x + μ.im * u k x = 0

private theorem neumann_const (H : Habitat n) (c : ℝ) : NeumannProfile H (fun _ => c) := by
  refine ⟨contDiffOn_const, contDiffOn_const, fun x hx => ?_⟩
  simp

/-- A constant weight has the constant eigenfunction with eigenvalue `−lam*h`.
This is the value before adding any complementary-mode damping.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, (4.11) and Remark 4.3](https://arxiv.org/abs/1808.03665v2).

The constant eigenmode is derived by substitution. -/
theorem scalar_constant_mode (H : Habitat n) (h lam : ℝ) :
    ScalarEigen H (fun _ => h) lam (-lam * h) := by
  obtain ⟨x, hx⟩ := H.connected.nonempty
  refine ⟨fun _ => 1, neumann_const H 1, ⟨x, hx, one_ne_zero⟩, ?_⟩
  intro y hy
  simp [InnerProductSpace.laplacian_const, neg_mul]

/-- A scalar eigenmode supported on a one-allele neighbor is a mode of the full system
for every recombination rate. Its complementary component is zero, so neither of the
recombination terms affects it.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, first case of Lemma 4.1](https://arxiv.org/abs/1808.03665v2).

This inclusion of spectra is proved by putting the scalar mode in its single component. -/
theorem mode_of_neighbor_eigen {H : Habitat n} {a b : Space n → ℝ} {lam ρ μ : ℝ}
    {j k : Gamete} (hk : Neighbor j k)
    (h : ScalarEigen H (fun x => contrast (a x) (b x) k j) lam μ) :
    ModeEigen H a b lam ρ j (μ : ℂ) := by
  obtain ⟨f, hf, ⟨x,hx,hx0⟩, he⟩ := h
  let u : Gamete → Space n → ℝ := fun i => if i = k then f else fun _ => 0
  refine ⟨u, fun _ _ => 0, ?_, ⟨k, hk.1, x, hx, Or.inl (by simpa [u] using hx0)⟩, ?_⟩
  · intro i hi
    refine ⟨?_, neumann_const H 0⟩
    by_cases hik : i = k
    · simpa [u, hik] using hf
    · simpa [u, hik] using neumann_const H 0
  · intro i hi y hy
    have hh := he y hy
    by_cases hik : i = k
    · subst i
      simpa [linearReaction, u, Ne.symm hk.2, InnerProductSpace.laplacian_const] using hh
    · simp [linearReaction, u, hik, Ne.symm hk.2, InnerProductSpace.laplacian_const]

/-- Strict linear stability: every Neumann eigenvalue in the paper's sign convention has
positive real part. Zero real part is not classified as strictly stable.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, Lemma 4.2](https://arxiv.org/abs/1808.03665v2). -/
def LinearlyStable (H : Habitat n) (a b : Space n → ℝ) (lam ρ : ℝ) (j : Gamete) : Prop :=
  ∀ μ, ModeEigen H a b lam ρ j μ → 0 < μ.re

/-- Linear instability: at least one Neumann mode grows, so its `μ` has negative real part.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, Lemma 4.2](https://arxiv.org/abs/1808.03665v2). -/
def LinearlyUnstable (H : Habitat n) (a b : Space n → ℝ) (lam ρ : ℝ) (j : Gamete) : Prop :=
  ∃ μ, ModeEigen H a b lam ρ j μ ∧ μ.re < 0

/-- Global feasible classical forward trajectory of the *unscaled* Neumann system. Initial
profiles are continuous on the closure; no initial compatibility derivative is imposed.
Time and space derivatives are evaluated only at positive time.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, §2.2 and equations (2.3), (2.7)](https://arxiv.org/abs/1808.03665v2). -/
structure IsTrajectory (H : Habitat n) (a b : Space n → ℝ) (d s r : ℝ)
    (u : ℝ → Space n → Frequencies) : Prop where
  /-- Continuity on the closed forward cylinder, including initial data. -/
  continuous : ContinuousOn (fun z : ℝ × Space n => u z.1 z.2)
    (Ici 0 ×ˢ closure H.region)
  /-- Every local frequency vector lies in the simplex, including at the boundary. -/
  simplex : ∀ t ≥ 0, ∀ x ∈ closure H.region,
    (∀ k, 0 ≤ u t x k) ∧ ∑ k, u t x k = 1
  /-- Spatial regularity and reflecting boundary conditions at positive time. -/
  spatial : ∀ t > 0, ∀ k, NeumannProfile H (fun x => u t x k)
  /-- Separate time derivative on the open cylinder. -/
  evolves : ∀ t > 0, ∀ x ∈ H.region, ∀ k,
    HasDerivAt (fun t => u t x k)
      (d * Δ (fun y => u t y k) x + reaction (a x) (b x) s r (u t x) k) t

/-- Every vertex also gives a constant feasible solution of the unscaled PDE, for any
coefficients and rates. Thus the other vertices cannot be part of a global attraction basin.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, §4.1, monomorphic equilibria](https://arxiv.org/abs/1808.03665v2).

The solution is checked using the zero Laplacian, zero flux and the vertex reaction. -/
theorem constant_vertex_trajectory (H : Habitat n) (a b : Space n → ℝ)
    (d s r : ℝ) (j : Gamete) : IsTrajectory H a b d s r (fun _ _ => vertex j) := by
  constructor
  · exact continuousOn_const
  · intro t ht x hx
    refine ⟨fun k => ?_, ?_⟩
    · unfold vertex
      split <;> norm_num
    · simp [vertex]
  · intro t ht k
    refine ⟨contDiffOn_const, contDiffOn_const, fun x hx => ?_⟩
    simp
  · intro t ht x hx k
    simpa [InnerProductSpace.laplacian_const, reaction_vertex] using hasDerivAt_const t (vertex j k)

/-- Stability in the uniform profile topology, relative to feasible forward solutions.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, §2.2 and Theorem 4.6](https://arxiv.org/abs/1808.03665v2). -/
def UniformStable (H : Habitat n) (a b : Space n → ℝ) (d s r : ℝ) (j : Gamete) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ u, IsTrajectory H a b d s r u →
    (∀ x ∈ closure H.region, ∀ k, |u 0 x k - vertex j k| < δ) →
    ∀ t ≥ 0, ∀ x ∈ closure H.region, ∀ k, |u t x k - vertex j k| < ε

/-- Uniform convergence of a cline trajectory to the constant monomorphic profile.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, §2.2 and Theorem 4.6](https://arxiv.org/abs/1808.03665v2). -/
def UniformLimit (H : Habitat n) (u : ℝ → Space n → Frequencies) (j : Gamete) : Prop :=
  ∀ ε > 0, ∀ᶠ t in atTop, ∀ x ∈ closure H.region, ∀ k, |u t x k - vertex j k| < ε

/-- A different constant vertex cannot converge to the chosen one. This is the obstruction
to an attraction claim on the entire closed simplex, for every diffusion rate.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, §4.1 and the basin in (4.17b)](https://arxiv.org/abs/1808.03665v2).

The uniform-topology counterexample is derived here. -/
theorem not_uniformLimit_other_vertex (H : Habitat n) {i j : Gamete} (h : i ≠ j) :
    ¬ UniformLimit H (fun _ _ => vertex j) i := by
  intro hl
  obtain ⟨x, hx⟩ := H.connected.nonempty
  obtain ⟨t, ht⟩ := (hl 1 zero_lt_one).exists
  have hn := ht x (subset_closure (show x ∈ H.region from hx)) i
  norm_num [vertex, h] at hn

end Domains.Biology.PopulationGenetics.TwoLocusCline
