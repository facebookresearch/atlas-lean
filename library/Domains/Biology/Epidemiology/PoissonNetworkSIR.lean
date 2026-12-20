/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIR
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination

/-!
# Poisson network SIR as a reparametrized classical SIR model

The Poisson-network model and the classical SIR model have the same closed susceptible equation
and susceptible trajectory when `b = μ * β`, `c = β + γ`, and `d = ρ`. The infected compartment
on the network recovers at rate `γ`, not at the effective rate `β + γ`.

## Conventions

* We use equations (2) and (6) with initial susceptible size `1`. Sizes are measured relative to
  the initially susceptible group: the conserved totals are `1 + d` and `1 + ρ`, not `1`.
  The `1` in the classical `SIR.IsSolution` is the incidence denominator in equation (1),
  not a constraint on the conserved total. The algebra does not need a sign condition on the
  initial infected sizes; in particular it covers the zero-seed boundary.
* We use `HasDerivAt` for `t ≥ 0`, including a two-sided derivative at `0`. The network solution
  requires positive susceptible size, as needed for the logarithm. We compare the two right-hand
  sides on `(0, 1]`, not just along a single trajectory or as full SIR systems.
* The comparison assumes positive rates and positive mean degree. The paper's `R₀ < μ` follows
  from `γ > 0` when the parameters match. The pairwise-closure limit in Theorem 1 is not modeled;
  we start from the resulting deterministic system. We do not prove existence or dense-network
  convergence of trajectories. In the paper's dense-degree comparison the effective parameters
  stay fixed, not the per-edge transmission rate.

## Main definitions

* `susceptibleRhs`: right-hand side of the closed susceptible equation.
* `reproductionNumber`: the Poisson-network reproduction number.
* `IsSolution`: the closed deterministic Poisson-network SIR system.

## Main results

* `hasDerivAt_classical_susceptible`: the closed susceptible equation for the classical model.
* `susceptibleRhs_eqOn_iff`: equality of the scalar right-hand sides iff their parameters match.
* `reparametrization_iff`: matching implies equality of susceptible trajectories and gives the
  reproduction-number and infected-equation consequences.

## References

* J. K. Wairimu, A. Gothard and G. A. Rempała, *Poisson Network SIR Epidemic Model*,
  Afrika Matematika 36(3) (2025), 119. Sections 1 and 2, equations (2) and (6),
  Theorem 1 and Proposition 1. <https://doi.org/10.1007/s13370-025-01339-0>.
  Preprint: <https://arxiv.org/abs/2501.00187>.
-/

@[expose] public section

open Set
open MathlibExt.Biology.Epidemiology

namespace Domains.Biology.Epidemiology.PoissonNetworkSIR

/-- Closed susceptible right-hand side `-b * s * (1 + d - s + (c / b) * log s)` at `s > 0`,
with transmission rate `b`, recovery parameter `c`, and initial infected size `d`.
The quotient uses Lean's convention `c / 0 = 0`. -/
noncomputable def susceptibleRhs (b c d s : ℝ) : ℝ :=
  -b * s * (1 + d - s + (c / b) * Real.log s)

/-- Poisson-network reproduction number `μ * β / (β + γ)`, for mean degree `μ`, per-edge
transmission rate `β`, and recovery rate `γ`. Lean reads division by zero as zero. -/
noncomputable def reproductionNumber (μ β γ : ℝ) : ℝ := μ * β / (β + γ)

/-- `(S, I, R)` solves the closed Poisson-network SIR system with mean degree `μ`, per-edge
transmission rate `β`, recovery rate `γ`, and initial infected size `ρ`. We require `S(0) = 1`,
`I(0) = ρ`, and, at every `t ≥ 0`, `S(t) > 0`, `S' = F(t)`, `I' = -F(t) - γ * I(t)`, and
`R(t) = 1 + ρ - S(t) - I(t)`, where `F(t) = susceptibleRhs (μ * β) (β + γ) ρ (S(t))`. -/
structure IsSolution (μ β γ ρ : ℝ) (S I R : ℝ → ℝ) : Prop where
  /-- Initially the normalized susceptible size is one. -/
  susceptible_zero : S 0 = 1
  /-- Initially the infected size is `ρ`. -/
  infected_zero : I 0 = ρ
  /-- The susceptible size lies in the domain of the logarithm. -/
  susceptible_pos : ∀ t, 0 ≤ t → 0 < S t
  /-- Derivative given by the closed susceptible equation. -/
  hasDerivAt_susceptible : ∀ t, 0 ≤ t →
    HasDerivAt S (susceptibleRhs (μ * β) (β + γ) ρ (S t)) t
  /-- The infected compartment gains the explicit incidence and recovers at rate `γ`. -/
  hasDerivAt_infected : ∀ t, 0 ≤ t →
    HasDerivAt I (-susceptibleRhs (μ * β) (β + γ) ρ (S t) - γ * I t) t
  /-- Removed individuals account for the remaining size. -/
  removed_eq : ∀ t, 0 ≤ t → R t = 1 + ρ - S t - I t

private theorem classical_susceptible_eq_exp {b c : ℝ} {S I R : ℝ → ℝ}
    (h : SIR.IsSolution b c 1 S I R) (hc : c ≠ 0) (hS₀ : S 0 = 1) (hR₀ : R 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) : S t = Real.exp (-(b / c * R t)) := by
  have hcons : S t * Real.exp (b / c * R t) = 1 := by
    simpa [hS₀, hR₀] using h.susceptible_mul_exp_eq hc ht
  rw [Real.exp_neg, ← one_div]
  exact (eq_div_iff (Real.exp_pos _).ne').2 hcons

/-- A classical SIR solution with incidence denominator one, nonzero rates `b` and `c`, and
initial state `(1, d, 0)` satisfies the closed susceptible equation at every `t ≥ 0`. -/
theorem hasDerivAt_classical_susceptible {b c d : ℝ} {S I R : ℝ → ℝ}
    (h : SIR.IsSolution b c 1 S I R) (hb : b ≠ 0) (hc : c ≠ 0)
    (hS₀ : S 0 = 1) (hI₀ : I 0 = d) (hR₀ : R 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt S (susceptibleRhs b c d (S t)) t := by
  have hR : R t = -(c / b) * Real.log (S t) := by
    rw [classical_susceptible_eq_exp h hc hS₀ hR₀ ht, Real.log_exp]
    field_simp
  have hI : I t = 1 + d - S t + (c / b) * Real.log (S t) := by
    have htotal := h.total_eq ht
    rw [hS₀, hI₀, hR₀, hR] at htotal
    linarith
  refine (h.hasDerivAt_susceptible t ht).congr_deriv ?_
  rw [susceptibleRhs, div_one, hI, neg_mul, neg_mul]

/-- For nonzero transmission rates, two closed susceptible right-hand sides agree on `(0, 1]`
if and only if all three parameters agree. -/
theorem susceptibleRhs_eqOn_iff {b c d B C D : ℝ} (hb : b ≠ 0) (hB : B ≠ 0) :
    EqOn (susceptibleRhs b c d) (susceptibleRhs B C D) (Ioc 0 1) ↔ b = B ∧ d = D ∧ c = C := by
  constructor
  · intro h
    have hcoeff {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
        b * (1 + d - x) + c * Real.log x = B * (1 + D - x) + C * Real.log x := by
      have hform (p q r : ℝ) (hp : p ≠ 0) :
          susceptibleRhs p q r x = -x * (p * (1 + r - x) + q * Real.log x) := by
        unfold susceptibleRhs
        field_simp
      have heq := h hx
      rw [hform b c d hb, hform B C D hB] at heq
      exact mul_left_cancel₀ (neg_ne_zero.mpr hx.1.ne') heq
    have hOne := hcoeff (x := 1) ⟨zero_lt_one, le_rfl⟩
    have hHalf := hcoeff (x := 1 / 2) (by constructor <;> norm_num)
    have hQuarter := hcoeff (x := (1 / 2) * (1 / 2)) (by constructor <;> norm_num)
    rw [Real.log_one] at hOne
    rw [Real.log_mul (by norm_num) (by norm_num)] at hQuarter
    -- The second difference cancels the constant and logarithmic terms.
    have hRate : b = B := by
      linear_combination 8 * hHalf - 4 * hQuarter - 4 * hOne
    subst B
    have hSeedMul : b * d = b * D := by linear_combination hOne
    have hSeed := mul_left_cancel₀ hb hSeedMul
    rw [hSeed] at hHalf
    have hLog : Real.log (1 / 2) ≠ 0 :=
      (Real.log_neg (by norm_num) (by norm_num)).ne
    exact ⟨rfl, hSeed, mul_right_cancel₀ hLog (add_left_cancel hHalf)⟩
  · rintro ⟨rfl, rfl, rfl⟩ x _
    rfl

private theorem eqOn_of_closed_susceptible {b c d : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivAt f (susceptibleRhs b c d (f t)) t)
    (hg : ∀ t, 0 ≤ t → HasDerivAt g (susceptibleRhs b c d (g t)) t)
    (hfp : ∀ t, 0 ≤ t → 0 < f t) (hgp : ∀ t, 0 ≤ t → 0 < g t)
    (h₀ : f 0 = g 0) : EqOn f g (Ici 0) := by
  intro T hT
  have hcf : ContinuousOn f (Icc 0 T) := fun t ht =>
    (hf t ht.1).continuousAt.continuousWithinAt
  have hcg : ContinuousOn g (Icc 0 T) := fun t ht =>
    (hg t ht.1).continuousAt.continuousWithinAt
  let V := f '' Icc 0 T ∪ g '' Icc 0 T
  have hV : IsCompact V :=
    (isCompact_Icc.image_of_continuousOn hcf).union (isCompact_Icc.image_of_continuousOn hcg)
  have hV₀ : V.Nonempty := ⟨f 0, Or.inl ⟨0, ⟨le_rfl, hT⟩, rfl⟩⟩
  have hVp : V ⊆ Ioi 0 := by
    rintro x (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact hfp t ht.1
    · exact hgp t ht.1
  obtain ⟨l, hl, hmin⟩ := hV.exists_isMinOn hV₀ continuousOn_id
  obtain ⟨u, _, hmax⟩ := hV.exists_isMaxOn hV₀ continuousOn_id
  have hVU : V ⊆ Icc l u := fun _ hx => ⟨hmin hx, hmax hx⟩
  have hlog : ContDiffOn ℝ 1 Real.log (Icc l u) := fun _ hx =>
    (Real.contDiffAt_log.2 ((hVp hl).trans_le hx.1).ne').contDiffWithinAt
  have hdiff : ContDiffOn ℝ 1 (susceptibleRhs b c d) (Icc l u) := by
    unfold susceptibleRhs
    exact (contDiffOn_const.mul contDiffOn_id).mul
      ((contDiffOn_const.sub contDiffOn_id).add (contDiffOn_const.mul hlog))
  obtain ⟨K, hK⟩ := hdiff.exists_lipschitzOnWith one_ne_zero (convex_Icc l u) isCompact_Icc
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => Icc l u) (fun _ _ => hK)
    hcf (fun t ht => (hf t ht.1).hasDerivWithinAt)
    (fun t ht => hVU (Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩))
    hcg (fun t ht => (hg t ht.1).hasDerivWithinAt)
    (fun t ht => hVU (Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩)) h₀ ⟨hT, le_rfl⟩

/-- **Poisson network SIR reparametrization (Wairimu, Gothard and Rempała, Proposition 1).**
With positive rates and mean degree `μ > 0`, a classical solution starting at `(1, d, 0)`
satisfies the closed susceptible equation with parameters `(b, c, d)`. Its right-hand side equals
that of the Poisson-network model on `(0, 1]` iff `b = μ * β`, `d = ρ`, and `c = β + γ`.
In the matched case the susceptible trajectories agree for all `t ≥ 0`, `b / c` is the network
reproduction number and is less than `μ`, and the infected equation uses the explicit network
incidence and recovery rate `γ = c * (1 - (b / c) / μ)`. -/
theorem reparametrization_iff {b c d μ β γ ρ : ℝ} {S I R Sn In Rn : ℝ → ℝ}
    (hClassical : SIR.IsSolution b c 1 S I R) (hNetwork : IsSolution μ β γ ρ Sn In Rn)
    (hb : 0 < b) (hc : 0 < c) (hμ : 0 < μ) (hβ : 0 < β) (hγ : 0 < γ)
    (hS₀ : S 0 = 1) (hI₀ : I 0 = d) (hR₀ : R 0 = 0) :
    (∀ t, 0 ≤ t → HasDerivAt S (susceptibleRhs b c d (S t)) t) ∧
      (EqOn (susceptibleRhs b c d) (susceptibleRhs (μ * β) (β + γ) ρ) (Ioc 0 1) ↔
        b = μ * β ∧ d = ρ ∧ c = β + γ ∧ EqOn S Sn (Ici 0) ∧
        b / c = reproductionNumber μ β γ ∧ b / c < μ ∧
        γ = c * (1 - (b / c) / μ) ∧
        ∀ t, 0 ≤ t →
          HasDerivAt In
            (-susceptibleRhs (μ * β) (β + γ) ρ (Sn t) - c * (1 - (b / c) / μ) * In t) t) := by
  have hClosed t (ht : 0 ≤ t) :=
    hasDerivAt_classical_susceptible hClassical hb.ne' hc.ne' hS₀ hI₀ hR₀ ht
  refine ⟨hClosed, ?_⟩
  have hMatch := susceptibleRhs_eqOn_iff (c := c) (d := d) (C := β + γ) (D := ρ)
    hb.ne' (mul_pos hμ hβ).ne'
  constructor
  · intro h
    obtain ⟨hRate, hSeed, hRecovery⟩ := hMatch.mp h
    have hCurves : EqOn S Sn (Ici 0) := by
      have hPos t (ht : 0 ≤ t) : 0 < S t := by
        rw [classical_susceptible_eq_exp hClassical hc.ne' hS₀ hR₀ ht]
        exact Real.exp_pos _
      have hClosed' t (ht : 0 ≤ t) := hClosed t ht
      simp only [hRate, hSeed, hRecovery] at hClosed'
      exact eqOn_of_closed_susceptible hClosed' hNetwork.hasDerivAt_susceptible
        hPos hNetwork.susceptible_pos (hS₀.trans hNetwork.susceptible_zero.symm)
    have hR : b / c = reproductionNumber μ β γ := by rw [hRate, hRecovery, reproductionNumber]
    have hFactor : γ = c * (1 - (b / c) / μ) := by
      rw [hRate, hRecovery]
      have hsum := (add_pos hβ hγ).ne'
      field_simp
      ring
    have hlt : b / c < μ := by
      rw [← div_lt_one hμ, ← sub_pos]
      exact pos_of_mul_pos_right (hFactor ▸ hγ) hc.le
    refine ⟨hRate, hSeed, hRecovery, hCurves, hR, hlt, hFactor, fun t ht => ?_⟩
    rw [← hFactor]
    exact hNetwork.hasDerivAt_infected t ht
  · rintro ⟨hRate, hSeed, hRecovery, -⟩
    exact hMatch.mpr ⟨hRate, hSeed, hRecovery⟩

end Domains.Biology.Epidemiology.PoissonNetworkSIR
