/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.AggregatedBiomassChemostat
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tests for the chemostat with planktonic and aggregated biomass

A value of the vector field at one state, computed with its unfolding lemmas; for linear
attachment with `a = 1` and constant detachment `b = 1 / 2`, the free fraction's value `1 / 5` at
`x = 2` and its derivative `-2 / 9` at `x = 1`; two attachment and detachment pairs that meet every
hypothesis of the slow-manifold theorem, `α(u, v) = u + v` with `β = 2` and with
`β(v) = min(1, 2 / (1 + v))`, each with free fraction strictly decreasing on `(0, ∞)`; the first
pair meeting every hypothesis of the theorem on continuous differentiability, with free fraction
continuously differentiable on `(0, ∞)`; for `μu(s) = 2 s`, `μv(s) = s` and
`a = b = D = Sin = 1`, exactly one coexistence steady state, and local exponential stability of
every coexistence steady state; and, for two choices of rates, one of them with the detachment
rate `β(0) = 2`, `β(v) = 1` for `v ≠ 0`, the invariance theorem's conclusion for every solution on
`[0, ∞)` that starts in the closed nonnegative orthant, together with the washout state as a
constant solution on `[0, ∞)` for the other choice.
-/

open Filter Set
open scoped Topology
open Domains.Biology.Dynamics.AggregatedBiomassChemostat

namespace DomainsTest.Biology.Dynamics.AggregatedBiomassChemostat

/-- For `μu(s) = s`, `μv(s) = s / 2`, `α(u, v) = u + v`, `β = 1`, `D = 1`, `Sin = 3`, `Du = 1` and
`Dv = 1 / 2`, the field at the state `(s, u, v) = (1, 2, 1)` is `(-1 / 2, -5, 5)`. -/
example : aggregatedField (fun s => s) (fun s => s / 2) (fun u v => u + v) (fun _ => 1) 1 3 1
    (1 / 2) ![1, 2, 1] = ![-1 / 2, -5, 5] := by
  ext i
  fin_cases i <;>
    norm_num [aggregatedField_apply_zero, aggregatedField_apply_one, aggregatedField_apply_two]

/-- For linear attachment `a = 1` and constant detachment `b = 1 / 2`, the free fraction at `x = 2`
is `1 / 5`. -/
example : aggregatedFreeFraction (fun u v => 1 * (u + v)) (fun _ => 1 / 2) 2 = 1 / 5 := by
  rw [aggregatedFreeFraction_linear one_pos (by norm_num) two_pos]
  norm_num

/-- For linear attachment `a = 1` and constant detachment `b = 1 / 2`, the free fraction has
derivative `-2 / 9` at `x = 1`. -/
example : HasDerivAt (aggregatedFreeFraction (fun u v => 1 * (u + v)) (fun _ => 1 / 2))
    (-2 / 9) 1 := by
  have hev : (fun x : ℝ => 1 / (1 + 2 * x)) =ᶠ[𝓝 1]
      aggregatedFreeFraction (fun u v => 1 * (u + v)) (fun _ => 1 / 2) := by
    filter_upwards [Ioi_mem_nhds one_pos] with x hx
    rw [aggregatedFreeFraction_linear one_pos (by norm_num) hx]
    congr 1
    ring
  have h1 : HasDerivAt (fun x : ℝ => 1 + 2 * x) 2 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).const_mul 2).const_add 1
  have h := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).div h1 (by norm_num)
  convert h.congr_of_eventuallyEq hev.symm using 1
  norm_num

/-- Linear attachment `α(u, v) = u + v` and constant detachment `β = 2` meet every hypothesis of
the slow-manifold theorem, and their free fraction is strictly decreasing on `(0, ∞)`. -/
example : StrictAntiOn (aggregatedFreeFraction (fun u v => u + v) (fun _ => 2)) (Ioi 0) := by
  have hpu : ∀ u v : ℝ, deriv (fun u' => u' + v) u = 1 := fun u v => by simp
  have hpv : ∀ u v : ℝ, deriv (fun v' => u + v') v = 1 := fun u v => by simp
  refine (aggregatedFreeFraction_slow_manifold (α := fun u v => u + v) (β := fun _ => 2)
    (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 + p.2) * p.1).continuousOn
    (by fun_prop : Differentiable ℝ fun p : ℝ × ℝ => p.1 + p.2).differentiableOn
    (fun u hu => by simpa using hu)
    (fun v _ u₁ _ u₂ _ h => by simpa using h) (fun u _ v₁ _ v₂ _ h => by simpa using h)
    (fun u v _ _ => by rw [hpu, hpv]) (fun _ _ _ _ _ => le_rfl) (fun _ _ => two_pos)
    (fun v₁ hv₁ v₂ hv₂ h => by simpa using h)).2.1

/-- Linear attachment `α(u, v) = u + v` and the detachment rate `β(v) = min(1, 2 / (1 + v))` meet
every hypothesis of the slow-manifold theorem, and their free fraction is strictly decreasing on
`(0, ∞)`. -/
example : StrictAntiOn
    (aggregatedFreeFraction (fun u v => u + v) (fun v => min 1 (2 / (1 + v)))) (Ioi 0) := by
  have hpu : ∀ u v : ℝ, deriv (fun u' => u' + v) u = 1 := fun u v => by simp
  have hpv : ∀ u v : ℝ, deriv (fun v' => u + v') v = 1 := fun u v => by simp
  have hanti : AntitoneOn (fun v : ℝ => min 1 (2 / (1 + v))) (Ici 0) := by
    intro v₁ hv₁ v₂ hv₂ h
    have hv₁' : (0 : ℝ) ≤ v₁ := hv₁
    exact min_le_min_left 1 (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by linarith))
  have hpos : ∀ v : ℝ, 0 < v → 0 < min 1 (2 / (1 + v)) := fun v hv =>
    lt_min one_pos (by positivity)
  have hmono : MonotoneOn (fun v : ℝ => min 1 (2 / (1 + v)) * v) (Ici 0) := by
    intro v₁ hv₁ v₂ hv₂ h
    have hv₁' : (0 : ℝ) ≤ v₁ := hv₁
    have hv₂' : (0 : ℝ) ≤ v₂ := hv₂
    simp only
    rw [min_mul_of_nonneg _ _ hv₁', min_mul_of_nonneg _ _ hv₂']
    refine min_le_min (by linarith) ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact (aggregatedFreeFraction_slow_manifold (α := fun u v => u + v)
    (β := fun v => min 1 (2 / (1 + v)))
    (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 + p.2) * p.1).continuousOn
    (by fun_prop : Differentiable ℝ fun p : ℝ × ℝ => p.1 + p.2).differentiableOn
    (fun u hu => by simpa using hu)
    (fun v _ u₁ _ u₂ _ h => by simpa using h) (fun u _ v₁ _ v₂ _ h => by simpa using h)
    (fun u v _ _ => by rw [hpu, hpv]) hanti hpos hmono).2.1

/-- Linear attachment `α(u, v) = u + v` and constant detachment `β = 2` meet every hypothesis of
the theorem for continuously differentiable rates, and their free fraction is continuously
differentiable on `(0, ∞)`. -/
example : ContDiffOn ℝ 1 (aggregatedFreeFraction (fun u v => u + v) (fun _ => 2)) (Ioi 0) := by
  have hpu : ∀ u v : ℝ, deriv (fun u' => u' + v) u = 1 := fun u v => by simp
  have hpv : ∀ u v : ℝ, deriv (fun v' => u + v') v = 1 := fun u v => by simp
  exact aggregatedFreeFraction_contDiffOn (α := fun u v => u + v) (β := fun _ => 2)
    (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 + p.2) * p.1).continuousOn
    (by fun_prop : ContDiff ℝ 1 fun p : ℝ × ℝ => p.1 + p.2).contDiffOn contDiffOn_const
    (fun u hu => by simpa using hu)
    (fun v _ u₁ _ u₂ _ h => by simpa using h) (fun u _ v₁ _ v₂ _ h => by simpa using h)
    (fun u v _ _ => by rw [hpu, hpv]) (fun _ _ _ _ _ => le_rfl) (fun _ _ => two_pos)
    (fun v₁ hv₁ v₂ hv₂ h => by simpa using h)

/-- For `μu(s) = 2 s`, `μv(s) = s` and `a = b = D = Sin = 1`, with `D = 1 < μu(Sin) = 2`, exactly
one coexistence steady state exists. -/
example : ∃! y : Fin 3 → ℝ, 0 ≤ y 0 ∧ 0 < y 1 ∧ 0 < y 2 ∧
    aggregatedField (fun s => 2 * s) (fun s => s) (fun u v => 1 * (u + v)) (fun _ => 1) 1 1 1 1
      y = 0 := by
  refine (existsUnique_coexistence_iff one_pos one_pos one_pos zero_le_one (by fun_prop)
    (by fun_prop) (fun s _ t _ h => by simpa using h) (fun s _ t _ h => by simpa using h)
    (by norm_num) rfl (fun s hs => by linarith)).2 (by norm_num)

/-- For `μu(s) = 2 s`, `μv(s) = s` and `a = b = D = Sin = 1`, every coexistence steady state is
locally exponentially stable. -/
example (y : Fin 3 → ℝ) (hs : 0 ≤ y 0) (hu : 0 < y 1) (hv : 0 < y 2)
    (hy : aggregatedField (fun s => 2 * s) (fun s => s) (fun u v => 1 * (u + v)) (fun _ => 1) 1
      1 1 1 y = 0) :
    MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable
      (aggregatedField (fun s => 2 * s) (fun s => s) (fun u v => 1 * (u + v)) (fun _ => 1) 1 1 1
        1) y :=
  isLocallyExponentiallyStable_coexistence one_pos one_pos (by fun_prop) (by fun_prop)
    (fun s _ t _ h => by simpa using h) (fun s _ t _ h => by simpa using h) (by norm_num) rfl
    (fun s hs => by linarith) hs hu hv hy

/-- For `μu(s) = 2 s`, `μv(s) = s`, `α(u, v) = u + v`, `β = 1`, `D = 1`, `Sin = 3`, `Du = 1` and
`Dv = 1 / 2`, the washout state `(3, 0, 0)` is a constant solution on `[0, ∞)`. -/
example : IsIntegralCurveOn (fun _ : ℝ => (![3, 0, 0] : Fin 3 → ℝ))
    (fun _ => aggregatedField (fun s => 2 * s) (fun s => s) (fun u v => u + v) (fun _ => 1) 1 3 1
      (1 / 2)) (Ici 0) := by
  intro τ _
  have h0 : aggregatedField (fun s => 2 * s) (fun s => s) (fun u v => u + v) (fun _ => 1) 1 3 1
      (1 / 2) ![3, 0, 0] = 0 := by
    ext i
    fin_cases i <;>
      norm_num [aggregatedField_apply_zero, aggregatedField_apply_one, aggregatedField_apply_two]
  convert hasDerivWithinAt_const τ (Ici (0 : ℝ)) (![3, 0, 0] : Fin 3 → ℝ) using 1

/-- For `μu(s) = 2 s`, `μv(s) = s`, `α(u, v) = u + v`, `β = 1`, `D = 1`, `Sin = 3`, `Du = 1` and
`Dv = 1 / 2`, every solution on `[0, ∞)` that starts in the closed nonnegative orthant is
nonnegative at every time `t ≥ 0`, and its total mass at `t` is at most the larger of its initial
total mass and `6`. -/
example {y : ℝ → Fin 3 → ℝ}
    (hy : IsIntegralCurveOn y (fun _ => aggregatedField (fun s => 2 * s) (fun s => s)
      (fun u v => u + v) (fun _ => 1) 1 3 1 (1 / 2)) (Ici 0))
    (hy0 : 0 ≤ y 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ y t ∧ y t 0 + y t 1 + y t 2 ≤ max (y 0 0 + y 0 1 + y 0 2) 6 := by
  have h := aggregatedField_forward_invariant
    (by fun_prop : ContDiff ℝ 1 fun s : ℝ => 2 * s).locallyLipschitz
    (by fun_prop : ContDiff ℝ 1 fun s : ℝ => s).locallyLipschitz
    (by fun_prop : ContDiff ℝ 1 fun p : ℝ × ℝ => (p.1 + p.2) * p.1).locallyLipschitz
    (by fun_prop : ContDiff ℝ 1 fun v : ℝ => 1 * v).locallyLipschitz (by norm_num)
    (by norm_num) (fun u hu => by simpa using hu) (fun _ _ => one_pos) (by norm_num) one_pos
    one_pos (by norm_num) ordConnected_Ici (mem_Ici.2 le_rfl) hy hy0 (mem_Ici.2 ht) ht
  have h6 : (1 : ℝ) * 3 / min 1 (min 1 (1 / 2)) = 6 := by norm_num
  rw [h6] at h
  exact h

/-- For `μu(s) = 2 s`, `μv(s) = s`, `α(u, v) = u + v`, `β(0) = 2` and `β(v) = 1` for `v ≠ 0`,
`D = 1`, `Sin = 3`, `Du = 1` and `Dv = 1 / 2`, every solution on `[0, ∞)` that starts in the
closed nonnegative orthant is nonnegative at every time `t ≥ 0`, and its total mass at `t` is at
most the larger of its initial total mass and `6`. -/
example {y : ℝ → Fin 3 → ℝ}
    (hy : IsIntegralCurveOn y (fun _ => aggregatedField (fun s => 2 * s) (fun s => s)
      (fun u v => u + v) (fun v => if v = 0 then 2 else 1) 1 3 1 (1 / 2)) (Ici 0))
    (hy0 : 0 ≤ y 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ y t ∧ y t 0 + y t 1 + y t 2 ≤ max (y 0 0 + y 0 1 + y 0 2) 6 := by
  -- The detachment flux `v ↦ β(v) v` is the identity although `β` jumps at `0`.
  have hflux : (fun v : ℝ => (if v = 0 then (2 : ℝ) else 1) * v) = id := by
    funext v
    by_cases hv : v = 0 <;> simp [hv]
  have h := aggregatedField_forward_invariant
    (by fun_prop : ContDiff ℝ 1 fun s : ℝ => 2 * s).locallyLipschitz
    (by fun_prop : ContDiff ℝ 1 fun s : ℝ => s).locallyLipschitz
    (by fun_prop : ContDiff ℝ 1 fun p : ℝ × ℝ => (p.1 + p.2) * p.1).locallyLipschitz
    (hflux ▸ LocallyLipschitz.id) (by norm_num) (by norm_num) (fun u hu => by simpa using hu)
    (fun v hv => by simp [hv.ne']) (by norm_num) one_pos one_pos (by norm_num) ordConnected_Ici
    (mem_Ici.2 le_rfl) hy hy0 (mem_Ici.2 ht) ht
  have h6 : (1 : ℝ) * 3 / min 1 (min 1 (1 / 2)) = 6 := by norm_num
  rw [h6] at h
  exact h

end DomainsTest.Biology.Dynamics.AggregatedBiomassChemostat
