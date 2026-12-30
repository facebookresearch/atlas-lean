/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.MichaelisMenten.Trajectories
import Domains.Chemistry.Kinetics.EnzymeTubeTransport
import PhyslibExt.FluidDynamics.LaminarFlowPorts

/-!
# Tests: enzyme transport in a tube without diffusion

The tests write the three equations with the scaled constants, and derive them from the balances for
Poiseuille flow in physical units. They give a solution for each constant feed, and show that the
partial derivatives have to exist off the front.
-/

namespace DomainsTest.Chemistry.Kinetics.EnzymeTubeTransport

open Domains.Chemistry.Kinetics.EnzymeTubeTransport Filter Topology
open FlowCoordinateBernoulli (crossSectionPoint pipePoiseuilleVelocity)
open MathlibExt.Biology.Dynamics.MichaelisMenten (complexRate exists_isSolution_nonneg
  substrateRate)
open MetaMathlibExt (partialDeriv)

variable {k₁ kb k₂ S₀ E₀ : ℝ}

-- The three equations, with the scaled constants.
example {f : ℝ → ℝ} {s c p : (Fin 2 → ℝ) → ℝ} (h : IsSolution k₁ kb k₂ S₀ E₀ f s c p)
    {q : Fin 2 → ℝ} (hy : 0 < q 0) (ht : 0 < q 1) (hq : q 0 ≠ q 1) :
    let ε := E₀ / S₀
    let Ks := (kb + k₂) / (k₁ * S₀)
    let Ls := kb / (k₁ * S₀)
    let μ := Ks - Ls
    let D (u : (Fin 2 → ℝ) → ℝ) := partialDeriv u 1 q + partialDeriv u 0 q
    ε * D c = s q * (1 - c q) - Ks * c q ∧ D s = Ls * c q - s q * (1 - c q) ∧ D p = μ * c q := by
  dsimp only
  rw [h.complex q hy ht hq, h.substrate q hy ht hq, h.product q hy ht hq]
  unfold complexRate substrateRate
  exact ⟨by ring, by ring, by ring⟩

/-! ### Physical units -/

private theorem partialDeriv_scaled (F : (Fin 2 → ℝ) → ℝ) (a q : Fin 2 → ℝ) (m : ℝ) (i : Fin 2) :
    partialDeriv (fun q => F (a * q) / m) i q = a i * partialDeriv F i (a * q) / m := by
  have key (h : ℝ) : a * (q + h • Pi.single i 1) = a * q + (a i * h) • Pi.single i 1 := by
    ext j
    obtain rfl | hj := eq_or_ne j i
    · simp [mul_add]
    · simp [hj]
  simp only [partialDeriv, key, deriv_div_const]
  congr 1
  simpa using deriv_comp_mul_left (a i) (fun h => F (a * q + h • Pi.single i 1)) 0

-- `S`, `C` and `P` are the concentrations at the distance `r R` from the axis of a tube of radius
-- `R`, as functions of the axial distance and the time, and `u` is the speed of the Poiseuille flow
-- there. The balances in physical units give the scaled equations. The unit of time is
-- `1 / (k₁ E₀)`, the unit of length is the speed on the axis times this, and `x = (1 - r²) y`.
example {G η R r z : ℝ} (hk₁ : 0 < k₁) (hS₀ : 0 < S₀) (hE₀ : 0 < E₀) (S C P : (Fin 2 → ℝ) → ℝ) :
    let speed (ρ : ℝ) := pipePoiseuilleVelocity G η R (crossSectionPoint z (ρ, 0)) 2
    let u := speed (r * R)
    let time := 1 / (k₁ * E₀)
    let phys (q : Fin 2 → ℝ) := ![speed 0 * time * (1 - r ^ 2), time] * q
    let s q := S (phys q) / S₀
    let c q := C (phys q) / E₀
    let p q := P (phys q) / S₀
    ∀ q, partialDeriv C 1 (phys q) + u * partialDeriv C 0 (phys q) =
        complexRate k₁ kb k₂ (S (phys q)) (C (phys q)) (E₀ - C (phys q)) →
      partialDeriv S 1 (phys q) + u * partialDeriv S 0 (phys q) =
        substrateRate k₁ kb (S (phys q)) (C (phys q)) (E₀ - C (phys q)) →
      partialDeriv P 1 (phys q) + u * partialDeriv P 0 (phys q) = k₂ * C (phys q) →
      E₀ / S₀ * (partialDeriv c 1 q + partialDeriv c 0 q) =
        complexRate 1 (kb / (k₁ * S₀)) (k₂ / (k₁ * S₀)) (s q) (c q) (1 - c q) ∧
      partialDeriv s 1 q + partialDeriv s 0 q =
        substrateRate 1 (kb / (k₁ * S₀)) (s q) (c q) (1 - c q) ∧
      partialDeriv p 1 q + partialDeriv p 0 q = k₂ / (k₁ * S₀) * c q := by
  intro speed u time phys s c p q hC hS hP
  have hu : speed 0 * (1 - r ^ 2) = u := by
    simp only [speed, u, pipePoiseuilleVelocity, crossSectionPoint]
    simp
    ring
  have D (F : (Fin 2 → ℝ) → ℝ) (m : ℝ) :
      partialDeriv (fun q => F (phys q) / m) 1 q + partialDeriv (fun q => F (phys q) / m) 0 q =
        time * (partialDeriv F 1 (phys q) + u * partialDeriv F 0 (phys q)) / m := by
    simp only [phys, partialDeriv_scaled, ← hu]
    simp
    ring
  simp only [s, c, p, D, hC, hS, hP, complexRate, substrateRate, time]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-! ### Constant feeds -/

-- Behind the front, the state depends only on the travel time. Ahead of it, the tube is empty.
private noncomputable def profile (g : ℝ → ℝ) (q : Fin 2 → ℝ) : ℝ :=
  if q 0 < q 1 then g (q 0) else 0

private theorem hasFDerivAt_profile {g : ℝ → ℝ} {g' : ℝ} {q : Fin 2 → ℝ}
    (hg : HasDerivAt g g' (q 0)) (hq : q 0 ≠ q 1) :
    HasFDerivAt (profile g)
      ((if q 0 < q 1 then g' else 0) • (.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ)) q := by
  obtain h | h := hq.lt_or_gt
  · rw [ite_eq_left h]
    refine (hg.comp_hasFDerivAt q (hasFDerivAt_apply 0 q)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_apply 0) (continuous_apply 1)).mem_nhds h] with r hr
    exact ite_eq_left hr
  · rw [ite_eq_right h.not_gt, zero_smul]
    refine (hasFDerivAt_const 0 q).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_apply 1) (continuous_apply 0)).mem_nhds h] with r hr
    exact ite_eq_right (not_lt_of_gt hr)

private theorem partialDeriv_profile {g : ℝ → ℝ} {g' : ℝ} {q : Fin 2 → ℝ}
    (hg : HasDerivAt g g' (q 0)) (hq : q 0 ≠ q 1) :
    partialDeriv (profile g) 1 q + partialDeriv (profile g) 0 q = if q 0 < q 1 then g' else 0 := by
  have h (i : Fin 2) := ((hasFDerivAt_profile hg hq).hasLineDerivAt (Pi.single i 1)).lineDeriv
  exact (congrArg₂ (· + ·) (h 1) (h 0)).trans (by split_ifs <;> simp)

-- Each constant feed has a solution. For a positive feed, the substrate jumps at the front.
example (hk₁ : 0 < k₁) (hkb : 0 < kb) (hk₂ : 0 < k₂) (hS₀ : 0 < S₀) (hE₀ : 0 < E₀) {a : ℝ}
    (ha : 0 ≤ a) : ∃ s c p, IsSolution k₁ kb k₂ S₀ E₀ (fun _ => a) s c p ∧
      (0 < a → ∀ t, 0 < t → ¬ ContinuousAt s ![t, t]) := by
  obtain ⟨s, c, e, p, h, hs, hc, -, hp, -, he, -, hpos⟩ := exists_isSolution_nonneg
    (k₁ := S₀ / E₀) (kb := kb / (k₁ * E₀)) (k₂ := k₂ / (k₁ * E₀)) (by positivity) (by positivity)
    (by positivity) ha le_rfl (div_pos hE₀ hS₀).le le_rfl
  have hc' (y : ℝ) (hy : 0 ≤ y) := (h.hasDerivAt_complex y hy).const_mul (S₀ / E₀)
  refine ⟨profile s, profile fun y => S₀ / E₀ * c y, profile p, ⟨⟨hk₁, hkb, hk₂⟩, ⟨hS₀, hE₀⟩,
    fun _ _ => ha, fun q hy _ hq i => ⟨?_, ?_, ?_⟩, fun q hy _ hq => ?_, fun q hy _ hq => ?_,
    fun q hy _ hq => ?_, fun y hy => ?_, fun t ht => ?_⟩, fun ha' t ht hs' => ?_⟩
  · exact (hasFDerivAt_profile (h.hasDerivAt_substrate _ hy.le) hq).differentiableAt
      |>.lineDifferentiableAt
  · exact (hasFDerivAt_profile (hc' _ hy.le) hq).differentiableAt.lineDifferentiableAt
  · exact (hasFDerivAt_profile (h.hasDerivAt_product _ hy.le) hq).differentiableAt
      |>.lineDifferentiableAt
  · rw [partialDeriv_profile (hc' _ hy.le) hq]
    have := he _ hy.le
    unfold profile complexRate
    split_ifs
    · rw [show e (q 0) = E₀ / S₀ - c (q 0) by linarith]
      field_simp
    · simp
  · rw [partialDeriv_profile (h.hasDerivAt_substrate _ hy.le) hq]
    have := he _ hy.le
    unfold profile substrateRate
    split_ifs
    · rw [show e (q 0) = E₀ / S₀ - c (q 0) by linarith]
      field_simp
    · simp
  · rw [partialDeriv_profile (h.hasDerivAt_product _ hy.le) hq]
    unfold profile
    split_ifs
    · field_simp
    · simp
  · simp [profile, hy.not_gt]
  · simp [profile, ht, hs, hc, hp]
  · have hl : Tendsto (fun h : ℝ => (![t, t + h] : Fin 2 → ℝ)) (𝓝[>] 0) (𝓝 ![t, t]) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun h : ℝ => profile s ![t, t + h]) (𝓝[>] 0) (𝓝 (s t)) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun h hh =>
        (ite_eq_left (lt_add_of_pos_right t hh)).symm)
    have h0 := tendsto_nhds_unique h1 (hs'.tendsto.comp hl)
    exact ((hpos t ht.le).1 ha').ne' (h0.trans (by simp [profile]))

/-! ### Existence of the partial derivatives -/

private theorem not_lineDifferentiableAt_indicator (q : Fin 2 → ℝ) (i : Fin 2) :
    ¬ LineDifferentiableAt ℝ (Set.indicator {q} 1 : (Fin 2 → ℝ) → ℝ) q (Pi.single i 1) := by
  intro h
  have h1 := (DifferentiableAt.continuousAt h).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have h0 : Tendsto (fun t : ℝ => Set.indicator {q} (1 : (Fin 2 → ℝ) → ℝ) (q + t • Pi.single i 1))
      (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t ht =>
      (Set.indicator_of_notMem (by simpa using ht) _).symm)
  simpa using tendsto_nhds_unique h1 h0

-- A product that is `1` at one point off the front and `0` elsewhere belongs to no solution. It has
-- no partial derivatives at that point. There `partialDeriv` is `0`, so that `Dp = 0` holds.
example :
    let p : (Fin 2 → ℝ) → ℝ := Set.indicator {![1, 2]} 1
    partialDeriv p 1 ![1, 2] + partialDeriv p 0 ![1, 2] = 0 ∧
      ¬ IsSolution k₁ kb k₂ S₀ E₀ 0 0 0 p := by
  have hn := not_lineDifferentiableAt_indicator ![1, 2]
  exact ⟨(congrArg₂ (· + ·) (deriv_zero_of_not_differentiableAt (hn 1))
      (deriv_zero_of_not_differentiableAt (hn 0))).trans (add_zero 0),
    fun h => hn 0 (h.lineDifferentiableAt _ (by simp) (by simp) (by simp) 0).2.2⟩

end DomainsTest.Chemistry.Kinetics.EnzymeTubeTransport
