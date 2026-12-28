/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Baire.Lemmas

/-!
# Perturbing a separator under finite linear exclusions

A small change of the normal preserves every strict sign on a finite point set while avoiding
finitely many prescribed zero evaluations of its linear part.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Filter Set Topology
open scoped InnerProductSpace

local notation "Space" => EuclideanSpace ℝ (Fin 3)

private theorem dense_off_hyperplane (c : ℝ) {w : Space} (hw : w ≠ 0) :
    Dense {v : Space | c + ⟪v, w⟫_ℝ ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨x, hx⟩
  by_cases h : c + ⟪x, w⟫_ℝ = 0
  · have cont : ContinuousAt (fun t : ℝ ↦ x + t • w) 0 := by fun_prop
    have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • w ∈ U :=
      cont.continuousWithinAt.preimage_mem_nhdsWithin (hU.mem_nhds (by simpa using hx))
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, htU, ht0⟩ := (ht.and hpos).exists
    refine ⟨x + t • w, htU, ?_⟩
    change c + ⟪x + t • w, w⟫_ℝ ≠ 0
    rw [inner_add_left, real_inner_smul_left, ← add_assoc, h, zero_add]
    exact mul_ne_zero ht0.ne' (inner_self_ne_zero.mpr hw)
  · exact ⟨x, hx, h⟩

/-- **Finite avoidance while preserving strict signs.** Let $f$ be an affine real functional
on three-space, $P,W$ finite point and vector sets, and $r>0$. There is a perturbation
$g(x)=f(x)+\langle v,x\rangle$ with $\|v\|<r$ which preserves both strict signs of $f$ on $P$.
The linear part of $g$ is nonzero on every nonzero member of $W$. -/
public theorem exists_perturbed_normal (f : Space →ᵃ[ℝ] ℝ) (P W : Finset Space)
    {r : ℝ} (hr : 0 < r) : ∃ v : Space, ‖v‖ < r ∧
      let g := f + ((innerₛₗ ℝ) v).toAffineMap
      (∀ x ∈ P, (0 < f x → 0 < g x) ∧ (f x < 0 → g x < 0)) ∧
      ∀ w ∈ W, w ≠ 0 → g.linear w ≠ 0 := by
  classical
  let V := W.erase 0
  let U (w : V) := {v : Space | f.linear w + ⟪v, (w : Space)⟫_ℝ ≠ 0}
  have dense : Dense (⋂ w, U w) := dense_iInter_of_isOpen
    (fun w ↦ (isOpen_ne (x := (0 : ℝ))).preimage
      (show Continuous (fun v : Space ↦ f.linear w + ⟪v, (w : Space)⟫_ℝ) by fun_prop))
    (fun w ↦ dense_off_hyperplane _ (Finset.ne_of_mem_erase w.property))
  have near : ∀ᶠ v : Space in 𝓝 0, ∀ x ∈ P,
      (0 < f x → 0 < f x + ⟪v, x⟫_ℝ) ∧ (f x < 0 → f x + ⟪v, x⟫_ℝ < 0) := by
    apply (Filter.eventually_all_finite P.finite_toSet).mpr
    intro x _
    have hc : ContinuousAt (fun v : Space ↦ f x + ⟪v, x⟫_ℝ) 0 := by fun_prop
    rcases lt_trichotomy 0 (f x) with hx | hx | hx
    · simpa [hx, hx.not_gt] using continuousAt_const.eventually_lt hc (by simpa using hx)
    · simp [← hx]
    · simpa [hx, hx.not_gt] using hc.eventually_lt continuousAt_const (by simpa using hx)
  have hball : ∀ᶠ v : Space in 𝓝 0, ‖v‖ < r :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hr)
  obtain ⟨v, hv, hnorm, hsign⟩ := dense.inter_nhds_nonempty (hball.and near)
  refine ⟨v, hnorm, hsign, fun w hw hn ↦ ?_⟩
  exact mem_iInter.mp hv ⟨w, Finset.mem_erase.mpr ⟨hn, hw⟩⟩

end MathlibExt.Combinatorics.ConvexPosition3D
