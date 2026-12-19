/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.YieldOptimization
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for yield optimization and the Charnes–Cooper transformation

The network `x₀ - x₁ ≤ -1` with product `x₀` and substrate `x₁` exercises the forward and
inverse normalizations, the `t = 0` recession direction with limiting yield `1`, the `EReal`
supremum, and the approached-but-unattained optimum; the same polyhedron with substrate
`x₀ - x₁` exercises the infeasible case, where the transformed set is empty and both `EReal`
suprema equal `⊥`; the network `x₀ ≤ 1` exercises unbounded yields and objectives, with both
`EReal` suprema equal to `⊤`.

Sources: S. Klamt, S. Müller, G. Regensburger and J. Zanghellini, "A mathematical framework
for yield (vs. rate) optimization in constraint-based modeling and applications in metabolic
engineering", Metabolic Engineering (2018), Equations (3)–(4), (7)–(15), Section 2.2.2,
https://doi.org/10.1016/j.ymben.2018.02.001; A. Charnes and W. W. Cooper, "Programming with
linear fractional functionals", Naval Research Logistics Quarterly 9 (1962), 181–186,
https://doi.org/10.1002/nav.3800090303.
-/

namespace DomainsTest.Biology.YieldOptimization

open WantedExt.Biology.YieldOptimizationWanted
open Filter Topology
open scoped Matrix

private def A1 : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]
private def b1 : Fin 1 → ℝ := ![-1]
private def c1 : Fin 2 → ℝ := ![1, 0]
private def d1 : Fin 2 → ℝ := ![0, 1]
private def x0 : Fin 2 → ℝ := ![0, 1]
private def z1 : Fin 2 → ℝ := ![1, 1]
private def p1 : (Fin 2 → ℝ) × ℝ := (x0, 1)

private theorem hx0mem : x0 ∈ fluxPolyhedron A1 b1 := by
  intro i
  fin_cases i
  norm_num [A1, b1, x0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem hP1 : (fluxPolyhedron A1 b1).Nonempty := ⟨x0, hx0mem⟩

private theorem hx0pos : x0 ∈ positiveFluxes A1 b1 d1 := by
  refine ⟨hx0mem, ?_⟩
  norm_num [d1, x0, dotProduct, Fin.sum_univ_two]

private theorem hzmem : (z1, 0) ∈ transformedFluxes A1 b1 d1 := by
  refine ⟨?_, ?_, le_refl 0⟩
  · intro i
    fin_cases i
    norm_num [A1, b1, z1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
      smul_eq_mul]
  · norm_num [d1, z1, dotProduct, Fin.sum_univ_two]

private theorem hp1mem : p1 ∈ transformedFluxes A1 b1 d1 := by
  refine ⟨?_, ?_, by norm_num [p1]⟩
  · intro i
    fin_cases i
    norm_num [p1, A1, b1, x0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
      smul_eq_mul]
  · norm_num [p1, d1, x0, dotProduct, Fin.sum_univ_two]

private theorem hNonempty1 : (positiveFluxes A1 b1 d1).Nonempty ↔
    (transformedFluxes A1 b1 d1).Nonempty :=
  (yieldOptimization_charnesCooper 1 2 A1 b1 c1 d1 hP1).1

private theorem hFwd1 : ∀ x ∈ positiveFluxes A1 b1 d1,
    ((d1 ⬝ᵥ x)⁻¹ • x, (d1 ⬝ᵥ x)⁻¹) ∈ transformedFluxes A1 b1 d1 ∧
      0 < (d1 ⬝ᵥ x)⁻¹ ∧ c1 ⬝ᵥ ((d1 ⬝ᵥ x)⁻¹ • x) = fluxYield c1 d1 x :=
  (yieldOptimization_charnesCooper 1 2 A1 b1 c1 d1 hP1).2.2.2.1

private theorem hInv1 : ∀ p ∈ transformedFluxes A1 b1 d1, 0 < p.2 →
    p.2⁻¹ • p.1 ∈ positiveFluxes A1 b1 d1 ∧
      fluxYield c1 d1 (p.2⁻¹ • p.1) = c1 ⬝ᵥ p.1 :=
  (yieldOptimization_charnesCooper 1 2 A1 b1 c1 d1 hP1).2.2.2.2.1

private theorem hZero1 : ∀ z : Fin 2 → ℝ, (z, 0) ∈ transformedFluxes A1 b1 d1 →
    A1 *ᵥ z ≤ 0 ∧ d1 ⬝ᵥ z = 1 ∧
      (∀ x ∈ fluxPolyhedron A1 b1, ∀ a : ℝ, 0 ≤ a →
        x + a • z ∈ fluxPolyhedron A1 b1) ∧
      (∀ x₀ ∈ positiveFluxes A1 b1 d1,
        (∀ a : ℝ, 0 ≤ a → x₀ + a • z ∈ positiveFluxes A1 b1 d1) ∧
        Tendsto (fun a : ℝ => fluxYield c1 d1 (x₀ + a • z)) atTop (𝓝 (c1 ⬝ᵥ z))) :=
  (yieldOptimization_charnesCooper 1 2 A1 b1 c1 d1 hP1).2.2.2.2.2.1

private theorem hFinal1 : ∀ p ∈ transformedFluxes A1 b1 d1,
    IsGreatest ((fun p : (Fin 2 → ℝ) × ℝ => c1 ⬝ᵥ p.1) '' transformedFluxes A1 b1 d1)
      (c1 ⬝ᵥ p.1) →
      (∀ q ∈ transformedFluxes A1 b1 d1,
        IsGreatest ((fun p : (Fin 2 → ℝ) × ℝ => c1 ⬝ᵥ p.1) '' transformedFluxes A1 b1 d1)
          (c1 ⬝ᵥ q.1) → q.2 = 0) →
      (∀ x ∈ positiveFluxes A1 b1 d1, fluxYield c1 d1 x < c1 ⬝ᵥ p.1) ∧
        (∀ ε : ℝ, 0 < ε → ∃ x ∈ positiveFluxes A1 b1 d1,
          c1 ⬝ᵥ p.1 - ε < fluxYield c1 d1 x) :=
  (yieldOptimization_charnesCooper 1 2 A1 b1 c1 d1 hP1).2.2.2.2.2.2

private theorem hsSup1 :
    sSup ((fun r : ℝ => (r : EReal)) '' fluxYield c1 d1 '' positiveFluxes A1 b1 d1) =
      sSup ((fun r : ℝ => (r : EReal)) '' (fun p : (Fin 2 → ℝ) × ℝ => c1 ⬝ᵥ p.1) ''
        transformedFluxes A1 b1 d1) :=
  (yieldOptimization_charnesCooper 1 2 A1 b1 c1 d1 hP1).2.2.1

example : (transformedFluxes A1 b1 d1).Nonempty := hNonempty1.mp ⟨x0, hx0pos⟩

example : (positiveFluxes A1 b1 d1).Nonempty := hNonempty1.mpr ⟨(z1, 0), hzmem⟩

example : (d1 ⬝ᵥ x0)⁻¹ = 1 := by
  norm_num [d1, x0, dotProduct, Fin.sum_univ_two]

example : fluxYield c1 d1 x0 = 0 := by
  norm_num [fluxYield, c1, d1, x0, dotProduct, Fin.sum_univ_two]

example : ((d1 ⬝ᵥ x0)⁻¹ • x0, (d1 ⬝ᵥ x0)⁻¹) ∈ transformedFluxes A1 b1 d1
    ∧ c1 ⬝ᵥ ((d1 ⬝ᵥ x0)⁻¹ • x0) = fluxYield c1 d1 x0 := by
  have h := hFwd1 x0 hx0pos
  exact ⟨h.1, h.2.2⟩

example : (p1.2)⁻¹ • p1.1 ∈ positiveFluxes A1 b1 d1
    ∧ fluxYield c1 d1 ((p1.2)⁻¹ • p1.1) = c1 ⬝ᵥ p1.1 :=
  hInv1 p1 hp1mem (by norm_num [p1])

example : ∀ a : ℝ, 0 ≤ a → x0 + a • z1 ∈ positiveFluxes A1 b1 d1 := by
  have h := hZero1 z1 hzmem
  exact (h.2.2.2 x0 hx0pos).1

example : Tendsto (fun a : ℝ => fluxYield c1 d1 (x0 + a • z1)) atTop (𝓝 1) := by
  have h := hZero1 z1 hzmem
  have hlim := (h.2.2.2 x0 hx0pos).2
  have hc : c1 ⬝ᵥ z1 = 1 := by norm_num [c1, z1, dotProduct, Fin.sum_univ_two]
  rwa [hc] at hlim

private theorem obj_le_one : ∀ v ∈ (fun p : (Fin 2 → ℝ) × ℝ => c1 ⬝ᵥ p.1) ''
    transformedFluxes A1 b1 d1, v ≤ 1 := by
  intro v hv
  obtain ⟨⟨y, t⟩, h, rfl⟩ := hv
  obtain ⟨hineq, hdot, hnn⟩ := h
  have h0 : 1 * y 0 + -1 * y 1 ≤ t * -1 := by
    have hh := hineq 0
    simpa [A1, b1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
      smul_eq_mul] using hh
  have hd : 0 * y 0 + 1 * y 1 = 1 := by
    have hh : d1 ⬝ᵥ y = 1 := hdot
    simpa [d1, dotProduct, Fin.sum_univ_two] using hh
  have hc : c1 ⬝ᵥ y = 1 * y 0 + 0 * y 1 := by
    simp [c1, dotProduct, Fin.sum_univ_two]
  have hle : c1 ⬝ᵥ y ≤ 1 := by linarith
  exact hle

private theorem mem_one_obj : (1 : ℝ) ∈ (fun p : (Fin 2 → ℝ) × ℝ => c1 ⬝ᵥ p.1) ''
    transformedFluxes A1 b1 d1 := by
  have hc : c1 ⬝ᵥ z1 = 1 := by norm_num [c1, z1, dotProduct, Fin.sum_univ_two]
  exact ⟨(z1, 0), hzmem, hc⟩

private theorem hgreat1 : IsGreatest
    ((fun p : (Fin 2 → ℝ) × ℝ => c1 ⬝ᵥ p.1) '' transformedFluxes A1 b1 d1) 1 :=
  ⟨mem_one_obj, obj_le_one⟩

private theorem yield_lt_one :
    ∀ x ∈ positiveFluxes A1 b1 d1, fluxYield c1 d1 x < 1 := by
  intro x hx
  obtain ⟨hxP, hdx⟩ := hx
  have hdx_eq : d1 ⬝ᵥ x = x 1 := by simp [d1, dotProduct, Fin.sum_univ_two]
  have hcx_eq : c1 ⬝ᵥ x = x 0 := by simp [c1, dotProduct, Fin.sum_univ_two]
  have h0 : 1 * x 0 + -1 * x 1 ≤ -1 := by
    have hh := hxP 0
    simpa [A1, b1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hh
  rw [hdx_eq] at hdx
  unfold fluxYield
  rw [hcx_eq, hdx_eq, div_lt_one hdx]
  linarith

private theorem hall1 : ∀ q ∈ transformedFluxes A1 b1 d1,
    IsGreatest ((fun p : (Fin 2 → ℝ) × ℝ => c1 ⬝ᵥ p.1) '' transformedFluxes A1 b1 d1)
      (c1 ⬝ᵥ q.1) → q.2 = 0 := by
  intro q hq hqgreat
  obtain ⟨y, t⟩ := q
  by_cases ht : 0 < t
  · exfalso
    have hinv := hInv1 (y, t) hq ht
    have hlt := yield_lt_one _ hinv.1
    have hge : (1 : ℝ) ≤ c1 ⬝ᵥ (y, t).1 := (mem_upperBounds.mp hqgreat.2) _ mem_one_obj
    rw [← hinv.2] at hge
    linarith
  · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) hq.2.2
    exact ht0

example : (∀ x ∈ positiveFluxes A1 b1 d1, fluxYield c1 d1 x < 1)
    ∧ ∀ ε : ℝ, 0 < ε → ∃ x ∈ positiveFluxes A1 b1 d1, 1 - ε < fluxYield c1 d1 x := by
  have hc1 : c1 ⬝ᵥ z1 = 1 := by norm_num [c1, z1, dotProduct, Fin.sum_univ_two]
  have heq : c1 ⬝ᵥ (z1, 0).1 = 1 := hc1
  have hg : IsGreatest ((fun p : (Fin 2 → ℝ) × ℝ => c1 ⬝ᵥ p.1) ''
      transformedFluxes A1 b1 d1) (c1 ⬝ᵥ (z1, 0).1) := by
    rw [heq]
    exact hgreat1
  have h7 := hFinal1 (z1, 0) hzmem hg hall1
  rwa [heq] at h7

example : sSup ((fun r : ℝ => (r : EReal)) '' fluxYield c1 d1 '' positiveFluxes A1 b1 d1)
    = 1 := by
  rw [hsSup1]
  apply le_antisymm
  · refine sSup_le fun e he => ?_
    obtain ⟨v, hv, rfl⟩ := he
    have hle : v ≤ 1 := obj_le_one v hv
    have hle' : ((v : ℝ) : EReal) ≤ ((1 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hle
    exact hle'
  · have hmem : ((1 : ℝ) : EReal) ∈ (fun r : ℝ => (r : EReal)) ''
        ((fun p : (Fin 2 → ℝ) × ℝ => c1 ⬝ᵥ p.1) '' transformedFluxes A1 b1 d1) :=
      ⟨1, mem_one_obj, rfl⟩
    have h := le_sSup hmem
    exact h

private def d0 : Fin 2 → ℝ := ![1, -1]

private theorem hPosEmpty0 : positiveFluxes A1 b1 d0 = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hxP, hdx⟩ := hx
  have h0 : 1 * x 0 + -1 * x 1 ≤ -1 := by
    have hh := hxP 0
    simpa [A1, b1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hh
  have hdx_eq : d0 ⬝ᵥ x = 1 * x 0 + -1 * x 1 := by
    simp [d0, dotProduct, Fin.sum_univ_two]
  linarith

private theorem hNonempty0 : (positiveFluxes A1 b1 d0).Nonempty ↔
    (transformedFluxes A1 b1 d0).Nonempty :=
  (yieldOptimization_charnesCooper 1 2 A1 b1 c1 d0 hP1).1

private theorem hsSup0 :
    sSup ((fun r : ℝ => (r : EReal)) '' fluxYield c1 d0 '' positiveFluxes A1 b1 d0) =
      sSup ((fun r : ℝ => (r : EReal)) '' (fun p : (Fin 2 → ℝ) × ℝ => c1 ⬝ᵥ p.1) ''
        transformedFluxes A1 b1 d0) :=
  (yieldOptimization_charnesCooper 1 2 A1 b1 c1 d0 hP1).2.2.1

example : transformedFluxes A1 b1 d0 = ∅ :=
  Set.not_nonempty_iff_eq_empty.mp fun hT =>
    Set.not_nonempty_iff_eq_empty.mpr hPosEmpty0 (hNonempty0.mpr hT)

example : sSup ((fun r : ℝ => (r : EReal)) '' fluxYield c1 d0 '' positiveFluxes A1 b1 d0)
    = ⊥ := by
  rw [hPosEmpty0, Set.image_empty, Set.image_empty, sSup_empty]

example : sSup ((fun r : ℝ => (r : EReal)) '' (fun p : (Fin 2 → ℝ) × ℝ => c1 ⬝ᵥ p.1) ''
    transformedFluxes A1 b1 d0) = ⊥ := by
  rw [← hsSup0, hPosEmpty0, Set.image_empty, Set.image_empty, sSup_empty]

private def A2 : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
private def b2 : Fin 1 → ℝ := ![1]

private theorem hP2 : (fluxPolyhedron A2 b2).Nonempty := by
  refine ⟨![0, 0], ?_⟩
  intro i
  fin_cases i
  norm_num [A2, b2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem hBdd2 :
    ¬ BddAbove (fluxYield c1 d1 '' positiveFluxes A2 b2 d1) ↔
      ¬ BddAbove ((fun p : (Fin 2 → ℝ) × ℝ => c1 ⬝ᵥ p.1) ''
        transformedFluxes A2 b2 d1) :=
  (yieldOptimization_charnesCooper 1 2 A2 b2 c1 d1 hP2).2.1

private theorem hsSup2 :
    sSup ((fun r : ℝ => (r : EReal)) '' fluxYield c1 d1 '' positiveFluxes A2 b2 d1) =
      sSup ((fun r : ℝ => (r : EReal)) '' (fun p : (Fin 2 → ℝ) × ℝ => c1 ⬝ᵥ p.1) ''
        transformedFluxes A2 b2 d1) :=
  (yieldOptimization_charnesCooper 1 2 A2 b2 c1 d1 hP2).2.2.1

private theorem unb_yields : ¬ BddAbove (fluxYield c1 d1 '' positiveFluxes A2 b2 d1) := by
  intro hB
  obtain ⟨B, hB⟩ := hB
  set K : ℝ := |B| + 1 with hK
  have hKpos : 0 < K := by
    have h := abs_nonneg B
    linarith
  have hxmem : ![1, K⁻¹] ∈ positiveFluxes A2 b2 d1 := by
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      simp [A2, b2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · have hKm : d1 ⬝ᵥ ![1, K⁻¹] = K⁻¹ := by simp [d1, dotProduct, Fin.sum_univ_two]
      rw [hKm]
      exact inv_pos.mpr hKpos
  have hle := (mem_upperBounds.mp hB) _ ⟨_, hxmem, rfl⟩
  have hy : fluxYield c1 d1 ![1, K⁻¹] = K := by
    have h1 : c1 ⬝ᵥ ![1, K⁻¹] = 1 := by simp [c1, dotProduct, Fin.sum_univ_two]
    have h2 : d1 ⬝ᵥ ![1, K⁻¹] = K⁻¹ := by simp [d1, dotProduct, Fin.sum_univ_two]
    unfold fluxYield
    rw [h1, h2, div_eq_mul_inv, inv_inv, one_mul]
  rw [hy] at hle
  have hB' := le_abs_self B
  linarith

example : ¬ BddAbove ((fun p : (Fin 2 → ℝ) × ℝ => c1 ⬝ᵥ p.1) ''
    transformedFluxes A2 b2 d1) :=
  hBdd2.mp unb_yields

example : sSup ((fun r : ℝ => (r : EReal)) '' fluxYield c1 d1 '' positiveFluxes A2 b2 d1)
    = sSup ((fun r : ℝ => (r : EReal)) '' (fun p : (Fin 2 → ℝ) × ℝ => c1 ⬝ᵥ p.1) ''
      transformedFluxes A2 b2 d1) :=
  hsSup2

private theorem sSup_coe_eq_top_of_not_bddAbove {s : Set ℝ} (h : ¬ BddAbove s) :
    sSup ((fun r : ℝ => (r : EReal)) '' s) = ⊤ := by
  by_contra hne
  apply h
  by_cases hbot : sSup ((fun r : ℝ => (r : EReal)) '' s) = ⊥
  · refine ⟨0, fun y hy => ?_⟩
    have hle : ((y : ℝ) : EReal) ≤ sSup ((fun r : ℝ => (r : EReal)) '' s) :=
      le_sSup ⟨y, hy, rfl⟩
    rw [hbot] at hle
    exact absurd hle (not_le.mpr (EReal.bot_lt_coe y))
  · have hcoe := EReal.coe_toReal hne hbot
    refine ⟨(sSup ((fun r : ℝ => (r : EReal)) '' s)).toReal, fun y hy => ?_⟩
    have hle : ((y : ℝ) : EReal) ≤ sSup ((fun r : ℝ => (r : EReal)) '' s) :=
      le_sSup ⟨y, hy, rfl⟩
    rw [← hcoe] at hle
    exact EReal.coe_le_coe_iff.mp hle

example : sSup ((fun r : ℝ => (r : EReal)) '' fluxYield c1 d1 '' positiveFluxes A2 b2 d1)
    = ⊤ :=
  sSup_coe_eq_top_of_not_bddAbove unb_yields

example : sSup ((fun r : ℝ => (r : EReal)) '' (fun p : (Fin 2 → ℝ) × ℝ => c1 ⬝ᵥ p.1) ''
    transformedFluxes A2 b2 d1) = ⊤ := by
  rw [← hsSup2]
  exact sSup_coe_eq_top_of_not_bddAbove unb_yields

end DomainsTest.Biology.YieldOptimization
