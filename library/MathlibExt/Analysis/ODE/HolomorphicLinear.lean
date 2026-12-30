/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Local fundamental solutions of holomorphic linear differential equations

Let `a` be holomorphic near `z₀ ∈ ℂ`. The linear equation `Φ' = a Φ` has a holomorphic solution
near `z₀` with `Φ z₀ = 1` and invertible values, whose inverse solves the dual equation
`Ψ' = -Ψ a`. This is stated for `a` with values in a complex Banach algebra
(`exists_fundamentalSolution`) and in the square matrices (`exists_fundamentalMatrix`), where it
gives the local fundamental matrices of a holomorphic linear system.
-/

public section

open Filter Metric Set
open scoped Topology

namespace MathlibExt.Analysis.ODE.HolomorphicLinear

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- One Picard step: on a ball where `‖a‖ ≤ M` and `M ρ ≤ 1 / 2`, the primitive of `a u` that
vanishes at the centre is at most half as large as `u`. -/
private lemma exists_picardStep {a u : ℂ → 𝔸} {z₀ : ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (ha : DifferentiableOn ℂ a (ball z₀ ρ)) (haM : ∀ z ∈ ball z₀ ρ, ‖a z‖ ≤ M)
    (hMρ : M * ρ ≤ 1 / 2) (hu : DifferentiableOn ℂ u (ball z₀ ρ)) :
    ∃ v : ℂ → 𝔸, v z₀ = 0 ∧ (∀ z ∈ ball z₀ ρ, HasDerivAt v (a z * u z) z) ∧
      ∀ K, (∀ z ∈ ball z₀ ρ, ‖u z‖ ≤ K) → ∀ z ∈ ball z₀ ρ, ‖v z‖ ≤ K / 2 := by
  obtain ⟨v, hv₀, hv⟩ := (ha.mul hu).isExactOn_ball.with_val_at z₀ 0
  refine ⟨v, hv₀, hv, fun K hK z hz ↦ ?_⟩
  have hz₀ : z₀ ∈ ball z₀ ρ := mem_ball_self hρ
  have hM : 0 ≤ M := (norm_nonneg _).trans (haM z₀ hz₀)
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK z₀ hz₀)
  have h := (convex_ball z₀ ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw ↦ (hv w hw).hasDerivWithinAt) (C := M * K)
    (fun w hw ↦ (norm_mul_le _ _).trans
      (mul_le_mul (haM w hw) (hK w hw) (norm_nonneg _) hM)) hz₀ hz
  rw [hv₀, sub_zero] at h
  refine h.trans ?_
  have hd : ‖z - z₀‖ ≤ ρ := (mem_ball_iff_norm.mp hz).le
  calc M * K * ‖z - z₀‖ ≤ M * K * ρ := by gcongr
    _ = K * (M * ρ) := by ring
    _ ≤ K * (1 / 2) := by gcongr
    _ = K / 2 := by ring

/-- **Local fundamental solution of a holomorphic linear equation.** Let $\mathbb{A}$ be a complex
Banach algebra, let $s$ be a neighbourhood of $z_0 \in \mathbb{C}$, and let
$a : \mathbb{C} \to \mathbb{A}$ be complex differentiable on $s$. Then there are an open disc
$D \subseteq s$ with centre $z_0$ and functions $\Phi, \Psi : \mathbb{C} \to \mathbb{A}$ with
$\Phi(z_0) = 1$ such that at every $z \in D$
$$\Phi'(z) = a(z)\,\Phi(z), \qquad \Psi'(z) = -\Psi(z)\,a(z), \qquad
\Phi(z)\,\Psi(z) = \Psi(z)\,\Phi(z) = 1.$$ -/
theorem exists_fundamentalSolution {a : ℂ → 𝔸} {z₀ : ℂ} {s : Set ℂ} (hs : s ∈ 𝓝 z₀)
    (ha : DifferentiableOn ℂ a s) :
    ∃ ρ > 0, ball z₀ ρ ⊆ s ∧ ∃ Φ Ψ : ℂ → 𝔸, Φ z₀ = 1 ∧ ∀ z ∈ ball z₀ ρ,
      HasDerivAt Φ (a z * Φ z) z ∧ HasDerivAt Ψ (-(Ψ z * a z)) z ∧
        Φ z * Ψ z = 1 ∧ Ψ z * Φ z = 1 := by
  -- Choose a ball where `‖a‖ ≤ M` and `M ρ ≤ 1 / 2`.
  set M : ℝ := ‖a z₀‖ + 1
  have hM : 0 < M := by positivity
  have hcont : ContinuousAt a z₀ := (ha.differentiableAt hs).continuousAt
  have hbound : ∀ᶠ z in 𝓝 z₀, ‖a z‖ ≤ M :=
    (hcont.norm.eventually_lt_const (lt_add_one _)).mono fun _ h ↦ h.le
  obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.mp (hbound.and hs)
  set ρ : ℝ := min r (1 / (2 * M))
  have hρ : 0 < ρ := lt_min hr (by positivity)
  have hρr : ball z₀ ρ ⊆ ball z₀ r := ball_subset_ball (min_le_left _ _)
  have hMρ : M * ρ ≤ 1 / 2 := by
    calc M * ρ ≤ M * (1 / (2 * M)) := by gcongr; exact min_le_right _ _
      _ = 1 / 2 := by field_simp
  have haB : DifferentiableOn ℂ a (ball z₀ ρ) := ha.mono fun z hz ↦ (hrs z (hρr hz)).2
  have haM : ∀ z ∈ ball z₀ ρ, ‖a z‖ ≤ M := fun z hz ↦ (hrs z (hρr hz)).1
  -- The Picard iterates.
  choose step hstep₀ hstep hstepK using fun (u : ℂ → 𝔸) (hu : DifferentiableOn ℂ u (ball z₀ ρ)) ↦
    exists_picardStep hρ haB haM hMρ hu
  have hstepd (u : ℂ → 𝔸) (hu : DifferentiableOn ℂ u (ball z₀ ρ)) :
      DifferentiableOn ℂ (step u hu) (ball z₀ ρ) :=
    fun z hz ↦ (hstep u hu z hz).differentiableAt.differentiableWithinAt
  let U : ℕ → {u : ℂ → 𝔸 // DifferentiableOn ℂ u (ball z₀ ρ)} := fun n ↦
    n.rec ⟨fun _ ↦ 1, differentiableOn_const _⟩ fun _ u ↦ ⟨step u.1 u.2, hstepd u.1 u.2⟩
  have hU (n : ℕ) : ∀ z ∈ ball z₀ ρ, HasDerivAt (U (n + 1)).1 (a z * (U n).1 z) z :=
    hstep (U n).1 (U n).2
  have hU₀ (n : ℕ) : (U (n + 1)).1 z₀ = 0 := hstep₀ (U n).1 (U n).2
  have hUK (n : ℕ) : ∀ z ∈ ball z₀ ρ, ‖(U n).1 z‖ ≤ ‖(1 : 𝔸)‖ * (1 / 2) ^ n := by
    induction n with
    | zero => intro z _; simp [U]
    | succ n ih =>
      intro z hz
      refine (hstepK (U n).1 (U n).2 _ ih z hz).trans (le_of_eq ?_)
      ring
  have hgeom : Summable fun n : ℕ ↦ ‖(1 : 𝔸)‖ * (1 / 2 : ℝ) ^ n :=
    summable_geometric_two.mul_left _
  have hUs : ∀ z ∈ ball z₀ ρ, Summable fun n ↦ (U n).1 z := fun z hz ↦
    .of_norm_bounded hgeom fun n ↦ hUK n z hz
  have hz₀ : z₀ ∈ ball z₀ ρ := mem_ball_self hρ
  -- Their sum solves the equation.
  let Φ : ℂ → 𝔸 := fun z ↦ 1 + ∑' n, (U (n + 1)).1 z
  have hΦ₀ : Φ z₀ = 1 := by simp [Φ, hU₀]
  have hΦ : ∀ z ∈ ball z₀ ρ, HasDerivAt Φ (a z * Φ z) z := by
    intro z hz
    have hsum : HasDerivAt (fun w ↦ ∑' n, (U (n + 1)).1 w) (∑' n, a z * (U n).1 z) z :=
      hasDerivAt_tsum_of_isPreconnected (hgeom.mul_left M) isOpen_ball
        (convex_ball z₀ ρ).isPreconnected hU
        (fun n w hw ↦ (norm_mul_le _ _).trans
          (mul_le_mul (haM w hw) (hUK n w hw) (norm_nonneg _) hM.le))
        hz₀ (by simp [hU₀]) hz
    have hval : ∑' n, a z * (U n).1 z = a z * Φ z := by
      rw [(hUs z hz).tsum_mul_left, (hUs z hz).tsum_eq_zero_add]
      rfl
    exact hval ▸ hsum.const_add 1
  -- Near `z₀`, its values are invertible.
  have hunit : ∀ᶠ z in 𝓝 z₀, IsUnit (Φ z) :=
    (hΦ z₀ hz₀).continuousAt.eventually_mem (Units.isOpen.mem_nhds (by simp [hΦ₀]))
  obtain ⟨ρ', hρ', hρ's⟩ := Metric.eventually_nhds_iff_ball.mp
    (hunit.and (ball_mem_nhds z₀ hρ))
  refine ⟨ρ', hρ', fun z hz ↦ (hrs z (hρr (hρ's z hz).2)).2, Φ, Ring.inverse ∘ Φ, hΦ₀,
    fun z hz ↦ ?_⟩
  obtain ⟨⟨u, hu⟩, hzB⟩ := hρ's z hz
  have hinv : (Ring.inverse ∘ Φ) z = ((u⁻¹ : 𝔸ˣ) : 𝔸) := by
    rw [Function.comp_apply, ← hu, Ring.inverse_unit]
  refine ⟨hΦ z hzB, ?_, by rw [hinv, ← hu, Units.mul_inv], by rw [hinv, ← hu, Units.inv_mul]⟩
  have h := (hu ▸ hasFDerivAt_ringInverse (𝕜 := ℂ) u).comp_hasDerivAt z (hΦ z hzB)
  convert! h using 1
  rw [hinv, ← hu]
  simp [mul_assoc]

/-- **Local fundamental matrices of a holomorphic linear system.** Let $n$ be a finite index set,
let $s$ be a neighbourhood of $z_0 \in \mathbb{C}$, and let $a : \mathbb{C} \to M_n(\mathbb{C})$
have entries that are complex differentiable on $s$. Then there are an open disc $D \subseteq s$
with centre $z_0$ and functions $\Phi, \Psi : \mathbb{C} \to M_n(\mathbb{C})$ with
$\Phi(z_0) = 1$ such that at every $z \in D$
$$\Phi'(z) = a(z)\,\Phi(z), \qquad \Psi'(z) = -\Psi(z)\,a(z), \qquad
\Phi(z)\,\Psi(z) = \Psi(z)\,\Phi(z) = 1.$$
Matrices carry the entrywise topology. -/
theorem exists_fundamentalMatrix {n : Type*} [Fintype n] [DecidableEq n] {a : ℂ → Matrix n n ℂ}
    {z₀ : ℂ} {s : Set ℂ} (hs : s ∈ 𝓝 z₀) (ha : ∀ i j, DifferentiableOn ℂ (fun z ↦ a z i j) s) :
    ∃ ρ > 0, ball z₀ ρ ⊆ s ∧ ∃ Φ Ψ : ℂ → Matrix n n ℂ, Φ z₀ = 1 ∧ ∀ z ∈ ball z₀ ρ,
      HasDerivAt Φ (a z * Φ z) z ∧ HasDerivAt Ψ (-(Ψ z * a z)) z ∧
        Φ z * Ψ z = 1 ∧ Ψ z * Φ z = 1 := by
  open scoped Matrix.Norms.Operator in
  exact exists_fundamentalSolution hs
    (differentiableOn_pi.2 fun i ↦ differentiableOn_pi.2 fun j ↦ ha i j)

end MathlibExt.Analysis.ODE.HolomorphicLinear
