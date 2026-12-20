/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.LinearAlgebra.StdBasis
import MathlibExt.Analysis.ODE.ScalarAutonomous
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.ForwardFlow

/-!
# Planar competitive systems

A planar autonomous system `z' = F(z)`, `z = (z₀, z₁)`, is *competitive* on a set `U` when each
coordinate's rate does not increase with the other coordinate: `∂F₀/∂z₁ ≤ 0` and `∂F₁/∂z₀ ≤ 0`
on `U`. Along a solution `γ`, the velocity `w = (w₀, w₁) = F(γ)` solves the variational equation
`w' = DF(γ) w`, and for a competitive field `(w₀, -w₁)` solves a linear system with nonnegative
off-diagonal coefficients, which keeps the closed positive and negative quadrants. So once
`w₀ w₁ ≤ 0` at some time it stays so, and otherwise `w₀` and `w₁` keep one common strict sign:
either way both coordinates of `γ` are eventually monotone. A forward orbit in a compact subset of
`U` therefore converges, and its limit is a zero of `F`. For competitive fields, the first result
below extends Hirsch's Corollary 2.8 from the positive quadrant to compact subsets of any open set,
and both follow from the eventual monotonicity of his Theorem 2.7, whose quadrant argument the
proof follows.

## Main results

Let `U ⊆ ℝ²` be open and `F : ℝ² → ℝ²` be `C¹` on `U` with `∂F₀/∂z₁ ≤ 0` and `∂F₁/∂z₀ ≤ 0` on `U`,
and let `γ` be an integral curve of `F` on `[0, ∞)`.

* `eventually_monotone_of_competitive`: if `γ` stays in `U` and its derivative at `0` is
  two-sided too, then after some time each coordinate of `γ` is monotone or antitone (Hirsch's
  Theorem 2.7).
* `exists_tendsto_of_competitive`: if `γ` stays in a compact set `K ⊆ U`, then it converges to a
  zero of `F` in `K`.
* `eq_of_periodic_of_competitive`: if `γ` stays in `U` and `γ (t + T) = γ t` for all `t ≥ 0`, for
  some `T > 0`, then `γ` is constant on `[0, ∞)`.

## Implementation notes

States are vectors `z : Fin 2 → ℝ`, with the sup norm. The invariance of the quadrants for the
variational equation is `ProbabilityTheory.IsForwardFlow.nonneg`, the positivity of forward
Kolmogorov flows `p' = p Q(t)` whose matrices `Q(t)` have nonnegative off-diagonal entries. The
limit is a zero of `F` by `MathlibExt.Analysis.ODE.apply_eq_zero_of_tendsto`. The proofs follow
Hirsch's quadrant argument.

## References

* M. W. Hirsch, *Systems of differential equations that are competitive or cooperative II:
  convergence almost everywhere*, SIAM J. Math. Anal. 16 (1985), 423–439, Theorem 2.7 and
  Corollary 2.8.
-/

public section

open Set Filter
open scoped Topology

namespace MathlibExt.Analysis.ODE.PlanarCompetitive

variable {F : (Fin 2 → ℝ) → Fin 2 → ℝ} {U K : Set (Fin 2 → ℝ)} {γ : ℝ → Fin 2 → ℝ}

/-- A function monotone on `[t₀, ∞)` and bounded above there converges at `∞`. -/
private theorem exists_tendsto_of_monotoneOn {f : ℝ → ℝ} {t₀ : ℝ} (hf : MonotoneOn f (Ici t₀))
    {B : ℝ} (hB : ∀ t, t₀ ≤ t → f t ≤ B) : ∃ L, Tendsto f atTop (𝓝 L) := by
  set g : ℝ → ℝ := fun s => f (max s t₀) with hg
  have hgm : Monotone g := fun s s' h =>
    hf (le_max_right s t₀) (le_max_right s' t₀) (max_le_max h le_rfl)
  have hgb : BddAbove (range g) := ⟨B, by rintro _ ⟨s, rfl⟩; exact hB _ (le_max_right s t₀)⟩
  refine ⟨⨆ s, g s, (tendsto_atTop_ciSup hgm hgb).congr' ?_⟩
  filter_upwards [eventually_ge_atTop t₀] with s hs
  simp [hg, max_eq_left hs]

/-- A function monotone or antitone on `[t₀, ∞)` and bounded there converges at `∞`. -/
private theorem exists_tendsto_of_monotoneOn_or_antitoneOn {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : MonotoneOn f (Ici t₀) ∨ AntitoneOn f (Ici t₀)) {B : ℝ}
    (hB : ∀ t, t₀ ≤ t → |f t| ≤ B) : ∃ L, Tendsto f atTop (𝓝 L) := by
  rcases hf with hf | hf
  · exact exists_tendsto_of_monotoneOn hf fun t ht => (le_abs_self _).trans (hB t ht)
  · obtain ⟨L, hL⟩ := exists_tendsto_of_monotoneOn (f := fun t => -f t) hf.neg
      fun t ht => (neg_le_abs _).trans (hB t ht)
    exact ⟨-L, by simpa using hL.neg⟩

/-- **Quadrant invariance for the velocity of a competitive system.** Along a solution in `U`,
if `F₀(γ) ≥ 0 ≥ F₁(γ)` at a time `t₀ ≥ 0`, the same holds at every later time; likewise with
both inequalities reversed. -/
private theorem velocity_sign (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hcomp : ∀ z ∈ U, fderiv ℝ F z (Pi.single 1 1) 0 ≤ 0 ∧ fderiv ℝ F z (Pi.single 0 1) 1 ≤ 0)
    (hγ : ∀ t, 0 ≤ t → HasDerivAt γ (F (γ t)) t) (hγU : ∀ t, 0 ≤ t → γ t ∈ U) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (σ : ℝ)
    (h0 : 0 ≤ σ * F (γ t₀) 0 ∧ 0 ≤ -(σ * F (γ t₀) 1)) :
    ∀ t, t₀ ≤ t → 0 ≤ σ * F (γ t) 0 ∧ 0 ≤ -(σ * F (γ t) 1) := by
  intro t ht
  rcases ht.eq_or_lt with rfl | ht
  · exact h0
  set D : ℝ → (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ := fun s => fderiv ℝ F (γ s) with hD
  -- the coefficient matrix of the variational equation for `(σ w₀, -σ w₁)`
  set Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s =>
    !![D s (Pi.single 0 1) 0, -D s (Pi.single 0 1) 1; -D s (Pi.single 1 1) 0,
      D s (Pi.single 1 1) 1] with hQ
  set p : ℝ → Fin 2 → ℝ := fun s => ![σ * F (γ s) 0, -(σ * F (γ s) 1)] with hp
  have hdiff : ∀ s, 0 ≤ s → HasFDerivAt F (D s) (γ s) := fun s hs =>
    ((hF.differentiableOn one_ne_zero (γ s) (hγU s hs)).differentiableAt
      (hU.mem_nhds (hγU s hs))).hasFDerivAt
  have hvel : ∀ s, 0 ≤ s → HasDerivAt (fun r => F (γ r)) (D s (F (γ s))) s := fun s hs =>
    (hdiff s hs).comp_hasDerivAt s (hγ s hs)
  have hγc : ContinuousOn γ (Icc t₀ t) := fun s hs =>
    (hγ s (ht₀.trans hs.1)).continuousAt.continuousWithinAt
  have hDc : ContinuousOn D (Icc t₀ t) :=
    (hF.continuousOn_fderiv_of_isOpen hU le_rfl).comp hγc fun s hs => hγU s (ht₀.trans hs.1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hDc
  have hflow : ProbabilityTheory.IsForwardFlow Q t₀ t p := by
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · have h := (hvel s (ht₀.trans hs.1)).continuousAt
      refine (continuousAt_pi.2 fun i => ?_).continuousWithinAt
      fin_cases i
      · simpa [hp] using ((continuous_apply 0).continuousAt.comp h).const_mul σ
      · simpa [hp] using (((continuous_apply 1).continuousAt.comp h).const_mul σ).neg
    · have hs0 : 0 ≤ s := ht₀.trans hs.1.le
      have h := hvel s hs0
      have hlin : ∀ j : Fin 2, D s (F (γ s)) j =
          F (γ s) 0 * D s (Pi.single 0 1) j + F (γ s) 1 * D s (Pi.single 1 1) j := by
        intro j
        have e : ∀ i : Fin 2, (fun j : Fin 2 => if i = j then (1 : ℝ) else 0) = Pi.single i 1 :=
          fun i => by funext j; simp only [Pi.single_apply, eq_comm]
        have h := LinearMap.pi_apply_eq_sum_univ (D s).toLinearMap (F (γ s))
        simp only [ContinuousLinearMap.coe_coe, Fin.sum_univ_two, e] at h
        rw [h]
        simp
      have hvm : Matrix.vecMul (p s) (Q s) = ![σ * D s (F (γ s)) 0, -(σ * D s (F (γ s)) 1)] := by
        funext i
        fin_cases i
        · simp only [hp, hQ, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
          simp [hlin 0]
          ring
        · simp only [hp, hQ, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
          simp [hlin 1]
          ring
      rw [hvm]
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · simpa [hp] using (hasDerivAt_pi.1 h 0).const_mul σ
      · simpa [hp] using ((hasDerivAt_pi.1 h 1).const_mul σ).fun_neg
  have hbound : ∀ s ∈ Ioo t₀ t, ∀ i j, |Q s i j| ≤ M := by
    intro s hs i j
    have hDs := hM s (Ioo_subset_Icc_self hs)
    have hunit : ∀ (k l : Fin 2), |D s (Pi.single k 1) l| ≤ M := fun k l => by
      calc |D s (Pi.single k 1) l| = ‖D s (Pi.single k 1) l‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖D s (Pi.single k 1)‖ := norm_le_pi_norm _ l
        _ ≤ ‖D s‖ * ‖(Pi.single k 1 : Fin 2 → ℝ)‖ := (D s).le_opNorm _
        _ = ‖D s‖ := by rw [Pi.norm_single, norm_one, mul_one]
        _ ≤ M := hDs
    fin_cases i <;> fin_cases j <;> simp [hQ, hunit, abs_neg]
  have hoff : ∀ s ∈ Ioo t₀ t, ∀ i j, i ≠ j → 0 ≤ Q s i j := by
    intro s hs i j hij
    have hc := hcomp (γ s) (hγU s (ht₀.trans hs.1.le))
    fin_cases i <;> fin_cases j <;> simp_all
  have hnn := hflow.nonneg hoff hbound (fun i => by
    fin_cases i
    · simpa [hp] using h0.1
    · simpa [hp] using h0.2) t (right_mem_Icc.2 ht.le)
  exact ⟨by simpa [hp] using hnn 0, by simpa [hp] using hnn 1⟩

/-- **Planar competitive systems: eventual monotonicity.** Let `U ⊆ ℝ²` be open and
`F : ℝ² → ℝ²` be `C¹` on `U` with `∂F₀/∂z₁ ≤ 0` and `∂F₁/∂z₀ ≤ 0` at every point of `U`. If `γ` has
derivative `F (γ t)` at every `t ≥ 0` (two-sided also at `0`) and stays in `U`, then there is
`t₀ ≥ 0` after which each coordinate of `γ` is monotone or antitone.

Source: M. W. Hirsch, *Systems of differential equations that are competitive or cooperative II:
convergence almost everywhere*, SIAM J. Math. Anal. 16 (1985), 423–439, Theorem 2.7, for `F` `C¹`
on an open subset of the plane and cooperative or competitive. The proof follows Hirsch's quadrant
argument. -/
theorem eventually_monotone_of_competitive (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hcomp : ∀ z ∈ U, fderiv ℝ F z (Pi.single 1 1) 0 ≤ 0 ∧ fderiv ℝ F z (Pi.single 0 1) 1 ≤ 0)
    (hγ : ∀ t, 0 ≤ t → HasDerivAt γ (F (γ t)) t) (hγU : ∀ t, 0 ≤ t → γ t ∈ U) :
    ∃ t₀, 0 ≤ t₀ ∧ ∀ i : Fin 2,
      MonotoneOn (fun t => γ t i) (Ici t₀) ∨ AntitoneOn (fun t => γ t i) (Ici t₀) := by
  -- a coordinate whose derivative has one sign on `[t₀, ∞)` is monotone or antitone there
  have hmono : ∀ (t₀ : ℝ), 0 ≤ t₀ → ∀ i : Fin 2,
      ((∀ t, t₀ ≤ t → 0 ≤ F (γ t) i) → MonotoneOn (fun t => γ t i) (Ici t₀)) ∧
      ((∀ t, t₀ ≤ t → F (γ t) i ≤ 0) → AntitoneOn (fun t => γ t i) (Ici t₀)) := by
    intro t₀ ht₀ i
    have hd : ∀ t, t₀ ≤ t → HasDerivAt (fun s => γ s i) (F (γ t) i) t := fun t ht =>
      hasDerivAt_pi.1 (hγ t (ht₀.trans ht)) i
    have hc : ContinuousOn (fun s => γ s i) (Ici t₀) := fun t ht =>
      (hd t ht).continuousAt.continuousWithinAt
    have hdi : ∀ t ∈ interior (Ici t₀), HasDerivAt (fun s => γ s i) (F (γ t) i) t := by
      intro t ht
      rw [interior_Ici] at ht
      exact hd t (le_of_lt ht)
    refine ⟨fun h => monotoneOn_of_deriv_nonneg (convex_Ici t₀) hc
      (fun t ht => (hdi t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hdi t ht).deriv]; exact h t (interior_subset ht)),
      fun h => antitoneOn_of_deriv_nonpos (convex_Ici t₀) hc
      (fun t ht => (hdi t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hdi t ht).deriv]; exact h t (interior_subset ht))⟩
  by_cases hex : ∃ t₀, 0 ≤ t₀ ∧ ((0 ≤ F (γ t₀) 0 ∧ F (γ t₀) 1 ≤ 0) ∨
      (F (γ t₀) 0 ≤ 0 ∧ 0 ≤ F (γ t₀) 1))
  · obtain ⟨t₀, ht₀, h | h⟩ := hex
    · have hs := velocity_sign hU hF hcomp hγ hγU ht₀ 1 (by simpa using h)
      refine ⟨t₀, ht₀, fun i => ?_⟩
      fin_cases i
      · exact Or.inl ((hmono t₀ ht₀ 0).1 fun t ht => by simpa using (hs t ht).1)
      · exact Or.inr ((hmono t₀ ht₀ 1).2 fun t ht => by simpa using (hs t ht).2)
    · have hs := velocity_sign hU hF hcomp hγ hγU ht₀ (-1)
        (by constructor <;> simp <;> linarith [h.1, h.2])
      refine ⟨t₀, ht₀, fun i => ?_⟩
      fin_cases i
      · exact Or.inr ((hmono t₀ ht₀ 0).2 fun t ht => by simpa using (hs t ht).1)
      · exact Or.inl ((hmono t₀ ht₀ 1).1 fun t ht => by simpa using (hs t ht).2)
  · push Not at hex
    -- otherwise the two velocity coordinates have one common strict sign at every time
    have hsame : ∀ t, 0 ≤ t → (0 < F (γ t) 0 ∧ 0 < F (γ t) 1) ∨
        (F (γ t) 0 < 0 ∧ F (γ t) 1 < 0) := by
      intro t ht
      obtain ⟨h1, h2⟩ := hex t ht
      rcases lt_trichotomy (F (γ t) 0) 0 with h | h | h
      · exact Or.inr ⟨h, h2 h.le⟩
      · exact absurd (h2 h.le) (not_lt.2 (h1 h.ge).le)
      · exact Or.inl ⟨h, h1 h.le⟩
    -- and the first one keeps its sign, by the intermediate value theorem
    have hcont : ContinuousOn (fun t => F (γ t) 0) (Ici 0) := fun t ht =>
      ((continuous_apply 0).continuousAt.comp ((hF.continuousOn.continuousAt
        (hU.mem_nhds (hγU t ht))).comp (hγ t ht).continuousAt)).continuousWithinAt
    have hne : ∀ t, 0 ≤ t → F (γ t) 0 ≠ 0 := fun t ht => by
      rcases hsame t ht with h | h
      exacts [h.1.ne', h.1.ne]
    have hkeep : ∀ t, 0 ≤ t → (0 < F (γ 0) 0 ↔ 0 < F (γ t) 0) := by
      intro t ht
      constructor
      · intro h0
        by_contra hc
        obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht (hcont.mono Icc_subset_Ici_self)
          ⟨not_lt.1 hc, h0.le⟩
        exact hne s hs.1 hs0
      · intro ht0
        by_contra hc
        obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht (hcont.mono Icc_subset_Ici_self)
          ⟨not_lt.1 hc, ht0.le⟩
        exact hne s hs.1 hs0
    refine ⟨0, le_rfl, fun i => ?_⟩
    rcases hsame 0 le_rfl with h0 | h0
    · have hpos : ∀ t, 0 ≤ t → 0 < F (γ t) 0 ∧ 0 < F (γ t) 1 := fun t ht => by
        rcases hsame t ht with h | h
        · exact h
        · exact absurd ((hkeep t ht).1 h0.1) (not_lt.2 h.1.le)
      exact Or.inl ((hmono 0 le_rfl i).1 fun t ht => by
        fin_cases i
        exacts [(hpos t ht).1.le, (hpos t ht).2.le])
    · have hneg : ∀ t, 0 ≤ t → F (γ t) 0 < 0 ∧ F (γ t) 1 < 0 := fun t ht => by
        rcases hsame t ht with h | h
        · exact absurd ((hkeep t ht).2 h.1) (not_lt.2 h0.1.le)
        · exact h
      exact Or.inr ((hmono 0 le_rfl i).2 fun t ht => by
        fin_cases i
        exacts [(hneg t ht).1.le, (hneg t ht).2.le])

/-- The convergence statement for a curve with two-sided derivatives at every `t ≥ 0`. -/
private theorem exists_tendsto_of_hasDerivAt (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hcomp : ∀ z ∈ U, fderiv ℝ F z (Pi.single 1 1) 0 ≤ 0 ∧ fderiv ℝ F z (Pi.single 0 1) 1 ≤ 0)
    (hK : IsCompact K) (hKU : K ⊆ U) (hγ : ∀ t, 0 ≤ t → HasDerivAt γ (F (γ t)) t)
    (hγK : ∀ t, 0 ≤ t → γ t ∈ K) : ∃ p ∈ K, F p = 0 ∧ Tendsto γ atTop (𝓝 p) := by
  have hγU : ∀ t, 0 ≤ t → γ t ∈ U := fun t ht => hKU (hγK t ht)
  obtain ⟨t₀, ht₀, hmon⟩ := eventually_monotone_of_competitive hU hF hcomp hγ hγU
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  have hlim : ∀ i : Fin 2, ∃ L, Tendsto (fun t => γ t i) atTop (𝓝 L) := fun i =>
    exists_tendsto_of_monotoneOn_or_antitoneOn (hmon i) (B := B) fun t ht =>
      (norm_le_pi_norm (γ t) i).trans (hB _ (hγK t (ht₀.trans ht)))
  choose L hL using hlim
  have hγL : Tendsto γ atTop (𝓝 L) := tendsto_pi_nhds.2 hL
  have hLK : L ∈ K := hK.isClosed.mem_of_tendsto hγL
    (eventually_atTop.2 ⟨0, fun t ht => hγK t ht⟩)
  exact ⟨L, hLK, MathlibExt.Analysis.ODE.apply_eq_zero_of_tendsto
    (fun t ht => (hγ t ht).hasDerivWithinAt)
    (hF.continuousOn.continuousAt (hU.mem_nhds (hKU hLK))) hγL, hγL⟩

/-- The periodicity statement for a curve with two-sided derivatives at every `t ≥ 0`. -/
private theorem eq_of_periodic_of_hasDerivAt (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hcomp : ∀ z ∈ U, fderiv ℝ F z (Pi.single 1 1) 0 ≤ 0 ∧ fderiv ℝ F z (Pi.single 0 1) 1 ≤ 0)
    (hγ : ∀ t, 0 ≤ t → HasDerivAt γ (F (γ t)) t) (hγU : ∀ t, 0 ≤ t → γ t ∈ U) {T : ℝ}
    (hT : 0 < T) (hper : ∀ t, 0 ≤ t → γ (t + T) = γ t) : ∀ t, 0 ≤ t → γ t = γ 0 := by
  -- the orbit is the image of `[0, T]`
  have hper' : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → γ (t + n * T) = γ t := by
    intro n
    induction n with
    | zero => intro t _; simp
    | succ n ih =>
      intro t ht
      have h := hper (t + n * T) (by positivity)
      rw [show t + ((n + 1 : ℕ) : ℝ) * T = t + n * T + T by push_cast; ring, h, ih t ht]
  have hred : ∀ t, 0 ≤ t → ∃ s ∈ Icc 0 T, γ t = γ s := by
    intro t ht
    set n : ℕ := ⌊t / T⌋₊ with hn
    have h1 : (n : ℝ) * T ≤ t := by
      have := Nat.floor_le (div_nonneg ht hT.le)
      rwa [le_div_iff₀ hT] at this
    have h2 : t < (n + 1) * T := by
      have := Nat.lt_floor_add_one (t / T)
      rwa [div_lt_iff₀ hT] at this
    refine ⟨t - n * T, ⟨by linarith, by nlinarith⟩, ?_⟩
    rw [← hper' n (t - n * T) (by linarith), sub_add_cancel]
  set K := γ '' Icc 0 T with hKdef
  have hγc : ContinuousOn γ (Icc 0 T) := fun s hs => (hγ s hs.1).continuousAt.continuousWithinAt
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hγc
  have hKU : K ⊆ U := by
    rintro _ ⟨s, hs, rfl⟩
    exact hγU s hs.1
  have hγK : ∀ t, 0 ≤ t → γ t ∈ K := fun t ht => by
    obtain ⟨s, hs, he⟩ := hred t ht
    exact he ▸ mem_image_of_mem γ hs
  obtain ⟨p, -, -, hp⟩ := exists_tendsto_of_hasDerivAt hU hF hcomp hK hKU hγ hγK
  -- a periodic convergent curve is constant
  intro t ht
  have h1 : Tendsto (fun n : ℕ => γ (t + n * T)) atTop (𝓝 p) :=
    hp.comp (tendsto_atTop_add_const_left _ t
      (tendsto_natCast_atTop_atTop.atTop_mul_const hT))
  have h2 : Tendsto (fun n : ℕ => γ (0 + n * T)) atTop (𝓝 p) :=
    hp.comp (tendsto_atTop_add_const_left _ 0
      (tendsto_natCast_atTop_atTop.atTop_mul_const hT))
  have e1 : γ t = p := tendsto_nhds_unique (tendsto_const_nhds.congr fun n =>
    (hper' n t ht).symm) h1
  have e2 : γ 0 = p := tendsto_nhds_unique (tendsto_const_nhds.congr fun n =>
    (hper' n 0 le_rfl).symm) h2
  rw [e1, e2]

/-- An integral curve on `[0, ∞)`, shifted by `c > 0`, has two-sided derivatives at every
`t ≥ 0`. -/
private theorem hasDerivAt_shift (hγ : IsIntegralCurveOn γ (fun _ => F) (Ici 0)) {c : ℝ}
    (hc : 0 < c) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => γ (s + c)) (F (γ (t + c))) t :=
  HasDerivAt.comp_add_const t c ((hγ (t + c) (by simp only [mem_Ici]; linarith)).hasDerivAt
    (Ici_mem_nhds (by linarith)))

/-- **Planar competitive systems: bounded orbits converge to equilibria.** Let `U ⊆ ℝ²` be open
and `F : ℝ² → ℝ²` be `C¹` on `U` and competitive there: `∂F₀/∂z₁ ≤ 0` and `∂F₁/∂z₀ ≤ 0` at every
point of `U`, where `∂Fᵢ/∂zⱼ` is coordinate `i` of the derivative of `F` applied to the unit vector
`j`. If `γ` solves `γ' = F(γ)` on `[0, ∞)` (an integral curve of `F` on `[0, ∞)`, with a one-sided
derivative at `0`) and `γ t` lies in a compact set `K ⊆ U` for every `t ≥ 0`, then `γ t`
converges, as `t → ∞`, to a point `p ∈ K` with `F p = 0`.

Hirsch's version: for `F` `C¹` on an open subset of the plane and cooperative or competitive, his
Theorem 2.7 states that each coordinate of a solution on `[0, ∞)` is monotone for large `t`, and
his Corollary 2.8 that, when the closed positive quadrant is positively invariant, every bounded
trajectory in it converges.

Source: M. W. Hirsch, *Systems of differential equations that are competitive or cooperative II:
convergence almost everywhere*, SIAM J. Math. Anal. 16 (1985), 423–439, Theorem 2.7 and
Corollary 2.8. The proof follows Hirsch's quadrant argument. -/
theorem exists_tendsto_of_competitive (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hcomp : ∀ z ∈ U, fderiv ℝ F z (Pi.single 1 1) 0 ≤ 0 ∧ fderiv ℝ F z (Pi.single 0 1) 1 ≤ 0)
    (hK : IsCompact K) (hKU : K ⊆ U) (hγ : IsIntegralCurveOn γ (fun _ => F) (Ici 0))
    (hγK : ∀ t, 0 ≤ t → γ t ∈ K) : ∃ p ∈ K, F p = 0 ∧ Tendsto γ atTop (𝓝 p) := by
  obtain ⟨p, hpK, hp0, hlim⟩ := exists_tendsto_of_hasDerivAt (γ := fun s => γ (s + 1)) hU hF
    hcomp hK hKU (hasDerivAt_shift hγ one_pos) fun t ht => hγK (t + 1) (by linarith)
  refine ⟨p, hpK, hp0, ?_⟩
  have h := hlim.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
  refine h.congr fun t => ?_
  simp only [Function.comp_apply, id_eq, neg_add_cancel_right]

/-- **Planar competitive systems: no nonconstant periodic solutions.** Let `U ⊆ ℝ²` be open and
`F : ℝ² → ℝ²` be `C¹` on `U` with `∂F₀/∂z₁ ≤ 0` and `∂F₁/∂z₀ ≤ 0` at every point of `U`. If `γ`
solves `γ' = F(γ)` on `[0, ∞)` (an integral curve of `F` on `[0, ∞)`), stays in `U`, and satisfies
`γ (t + T) = γ t` for every `t ≥ 0`, for some `T > 0`, then `γ t = γ 0` for every `t ≥ 0`.

Source: a consequence of M. W. Hirsch, *Systems of differential equations that are competitive or
cooperative II: convergence almost everywhere*, SIAM J. Math. Anal. 16 (1985), 423–439,
Theorem 2.7 (each coordinate of a solution on `[0, ∞)` is monotone for large `t`), for `F` `C¹`
on an open subset of the plane and cooperative or competitive. The proof is derived here, from
`exists_tendsto_of_competitive`. -/
theorem eq_of_periodic_of_competitive (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hcomp : ∀ z ∈ U, fderiv ℝ F z (Pi.single 1 1) 0 ≤ 0 ∧ fderiv ℝ F z (Pi.single 0 1) 1 ≤ 0)
    (hγ : IsIntegralCurveOn γ (fun _ => F) (Ici 0)) (hγU : ∀ t, 0 ≤ t → γ t ∈ U) {T : ℝ}
    (hT : 0 < T) (hper : ∀ t, 0 ≤ t → γ (t + T) = γ t) : ∀ t, 0 ≤ t → γ t = γ 0 := by
  -- the shifted curve `t ↦ γ (t + T)` agrees with `γ` on `[0, ∞)`
  have heq : ∀ t, 0 ≤ t → γ (t + T) = γ t := hper
  have h := eq_of_periodic_of_hasDerivAt (γ := fun s => γ (s + T)) hU hF hcomp
    (hasDerivAt_shift hγ hT) (fun t ht => by rw [heq t ht]; exact hγU t ht) hT
    (fun t ht => by simp only [heq (t + T) (by linarith), heq t ht])
  intro t ht
  have h1 := h t ht
  simp only [heq t ht, zero_add] at h1
  rw [h1]
  simpa using hper 0 le_rfl

end MathlibExt.Analysis.ODE.PlanarCompetitive

end
