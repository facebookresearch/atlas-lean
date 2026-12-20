/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.HypergeometricReduction
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The analytic inputs to the 1103 evaluation

This reduction keeps the local modular transformation as a separate hypothesis, on the functions
rather than on an isolated algebraic point. -/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

namespace Ramanujan1103
open MathlibExt.Analysis.Ramanujan Filter
open scoped Topology

noncomputable def alpha : ℝ := 1/2 - 910 * Real.sqrt 29 / 9801
noncomputable def beta : ℝ := 1 - alpha
noncomputable def zOf (x : ℝ) : ℝ := 4 * x * (1-x)

lemma alpha_in_interval : alpha ∈ Set.Ioo 0 (1 / 2) := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 29 by norm_num)
  have ht : 0 < Real.sqrt 29 := by positivity
  unfold alpha
  constructor
  · by_contra! hn
    have hbad : (9801:ℝ) ≤ 2 * 910 * Real.sqrt 29 := by linarith
    have hs := mul_self_le_mul_self (show (0:ℝ) ≤ 9801 by norm_num) hbad
    nlinarith
  · linarith

private theorem zOf_alpha : zOf alpha = 1 / 99^4 := by
  unfold zOf alpha
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 29 by norm_num)]

private theorem zOf_deriv (x : ℝ) : HasDerivAt zOf (4 * (1-2*x)) x := by
  convert (((hasDerivAt_id x).const_mul 4).mul ((hasDerivAt_id x).const_sub 1)) using 1
  · funext y; dsimp [zOf]
  · dsimp; ring

/- The series and its derivative at the point are determined by the local Clausen identity. -/
private theorem clausen_jet {F : ℝ → ℝ} (hF : DifferentiableAt ℝ F alpha)
    (clausen : (fun x => ramanujanSeries (zOf x)) =ᶠ[𝓝 alpha] (fun x => F x ^ 2)) :
    ramanujanSeries (zOf alpha) = F alpha ^ 2 ∧
    deriv ramanujanSeries (zOf alpha) * (4 * (1-2*alpha)) = 2 * F alpha * deriv F alpha := by
  have sz := ramanujanSeries_hasDerivAt (x := zOf alpha) (by rw [zOf_alpha]; norm_num)
    (by rw [zOf_alpha]; norm_num)
  have lhs := sz.comp alpha (zOf_deriv alpha)
  have rhs := ((hF.hasDerivAt.pow 2).congr_of_eventuallyEq clausen)
  exact ⟨clausen.eq_of_nhds, (lhs.unique rhs).trans (by ring)⟩

/- Differentiating a genuine local transformation gives the two relations at the special point. -/
private theorem modular_jet {F A B M : ℝ → ℝ} {u : ℝ}
    (hF : DifferentiableAt ℝ F alpha) (hG : DifferentiableAt ℝ F beta)
    (a : A u = alpha) (b : B u = beta) (m : M u = 1 / Real.sqrt 29)
    (da : HasDerivAt A (1 / 9801) u) (db : HasDerivAt B (1 / 9801) u)
    (dm : HasDerivAt M (-(8824 : ℝ) / 29) u)
    (modular : (fun x => F (A x)) =ᶠ[𝓝 u] (fun x => M x * F (B x))) :
    F alpha = (1 / Real.sqrt 29) * F beta ∧
    deriv F alpha * (1 / 9801) = (-(8824:ℝ)/29) * F beta +
      (1 / Real.sqrt 29) * (deriv F beta * (1 / 9801)) := by
  have h₁ : HasDerivAt F (deriv F alpha) (A u) := a ▸ hF.hasDerivAt
  have h₂ : HasDerivAt F (deriv F beta) (B u) := b ▸ hG.hasDerivAt
  have lhs := h₁.comp u da
  have rhs := (dm.mul (h₂.comp u db)).congr_of_eventuallyEq modular
  exact ⟨by simpa [a,b,m] using modular.eq_of_nhds,
    by simpa [b,m,mul_comm,add_comm] using lhs.unique rhs⟩

noncomputable abbrev quarterF : ℝ → ℝ := ordinaryHypergeometric (1/4 : ℝ) (3/4) 1

private theorem quarterF_diff {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    : DifferentiableAt ℝ quarterF x := by
  let p := ordinaryHypergeometricSeries ℝ (1/4 : ℝ) (3/4) 1
  have hrad : p.radius = 1 := ordinaryHypergeometricSeries_radius_eq_one _ _ _ _ (by
    intro n
    have := Nat.cast_nonneg (α := ℝ) n
    constructor <;> first | constructor <;> linarith | linarith)
  apply (p.analyticOnNhd x ?_).differentiableAt
  rw [hrad, Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_of_pos hx]
  simpa using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.le).2 hx1

/- Given the local Clausen identity, normalized Wronskian, and the analytic modular
transformation with its first-order data, the exact original `HasSum` follows. -/
theorem hasSum_of_analytic_identities {A B M : ℝ → ℝ} {u : ℝ}
    (clausen : (fun x => ramanujanSeries (zOf x)) =ᶠ[𝓝 alpha] (fun x => quarterF x ^ 2))
    (wronskian : alpha * beta * (quarterF alpha * deriv quarterF beta +
      quarterF beta * deriv quarterF alpha) = 1 / (Real.sqrt 2 * Real.pi))
    (a : A u = alpha) (b : B u = beta) (m : M u = 1 / Real.sqrt 29)
    (da : HasDerivAt A (1 / 9801) u) (db : HasDerivAt B (1 / 9801) u)
    (dm : HasDerivAt M (-(8824 : ℝ) / 29) u)
    (modular : (fun x => quarterF (A x)) =ᶠ[𝓝 u] (fun x => M x * quarterF (B x))) :
    HasSum (fun n : ℕ => (2 * Real.sqrt 2 / 9801) * ramanujan1103Term n) Real.pi⁻¹ := by
  let s := Real.sqrt 29
  let t := Real.sqrt 2
  let z := zOf alpha
  have hs : s^2 = 29 := Real.sq_sqrt (by norm_num)
  have hs0 : s ≠ 0 := by dsimp [s]; positivity
  have ht0 : t ≠ 0 := by dsimp [t]; positivity
  have ha := alpha_in_interval
  have hf := quarterF_diff ha.1 (by linarith [ha.2])
  have hg := quarterF_diff (x := beta) (by unfold beta; linarith [ha.2])
    (by unfold beta; linarith [ha.1])
  obtain ⟨hv, hd⟩ := clausen_jet hf clausen
  obtain ⟨hv', hd'⟩ := modular_jet hf hg a b m da db dm modular
  change quarterF alpha = 1 / s * quarterF beta at hv'
  change deriv quarterF alpha * (1/9801) = _ + 1 / s * _ at hd'
  have hvb : quarterF beta = s * quarterF alpha := by
    field_simp at hv'; linarith
  have hdb : deriv quarterF beta = s * deriv quarterF alpha + (8824 * 9801) * quarterF alpha := by
    rw [hvb] at hd'
    field_simp at hd'
    rw [hs] at hd'
    linarith
  have hz : z = 1 / 99^4 := zOf_alpha
  have hab : alpha * beta = z / 4 := by dsimp [beta,z,zOf]; ring
  have hA : 2206 * t / 9801 = t * (z/4) * (8824*9801) := by rw [hz]; ring
  have hB : 52780 * t / 9801 = t * s * (1-2*alpha) := by
    change _ = t * s * (1-2*(1/2-910*s/9801))
    linear_combination -(1820 * t / 9801) * hs
  have heval : 2206 * t / 9801 * ramanujanSeries z +
      52780 * t / 9801 * z * deriv ramanujanSeries z = Real.pi⁻¹ := by
    calc _ = t * (z/4) * ((8824*9801) * quarterF alpha^2 +
              s * (deriv ramanujanSeries z * (4*(1-2*alpha)))) := by rw [hA,hB,hv]; ring
      _ = t * (alpha * beta * (quarterF alpha * deriv quarterF beta +
              quarterF beta * deriv quarterF alpha)) := by rw [hd, hab, hdb, hvb]; ring
      _ = _ := by rw [wronskian]; change t * (1 / (t * Real.pi)) = _; field_simp
  rw [hz] at heval
  exact heval ▸ hasSum_ramanujan1103_differential

end Ramanujan1103

end MathlibExt.Analysis.Ramanujan.ReciprocalPi1103
