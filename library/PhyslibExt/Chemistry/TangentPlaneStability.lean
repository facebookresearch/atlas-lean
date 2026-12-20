/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Convex.SupportingGradient
public import PhyslibExt.Chemistry.Amounts.MolarMassComposition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The tangent-plane test for phase stability

For a feed with every component present and a molar Gibbs energy differentiable there along the
simplex, the feed is stable against splitting into phases of one model exactly when the tangent
plane of the energy at the feed composition lies below the energy on the composition simplex.

## i. Overview

Let `g` be a real-valued molar Gibbs energy on composition vectors, let `n` be strictly positive
component amounts and let `z = moleFraction n` be the feed composition, in the relative interior
of the closed composition simplex `S`. When `g` is differentiable at `z` within the affine hull of
`S`, with a linear functional `L` representing the derivative on zero-sum directions, the
tangent-plane distance `g w - g z - L (w - z)` is nonnegative on `S` if and only if every finite
split of the feed into compositions of `S` with nonnegative fractions balancing the material has
energy at least `g z`. No convexity of `g` is assumed.

## ii. Key results

- `WantedExt.Chemistry.tangent_plane_stability` : the tangent-plane test for stability against
  phase splitting.

## iii. Table of contents

- A. The tangent-plane test

## iv. References

The sources are given in the docstring of `WantedExt.Chemistry.tangent_plane_stability`.

-/

open Chemistry.Amounts MathlibExt.SupportingGradient Filter Topology

namespace WantedExt.Chemistry

/-!

## A. The tangent-plane test

-/

/-- At fixed temperature and pressure, let `g` be the finite, real-valued molar Gibbs energy
of one phase model, neglecting interfacial energy. The closed composition simplex `S` includes
boundary compositions. Strictly positive component amounts `n` give a relative-interior feed
`z = moleFraction n`.

The hypothesis `hdiff` requires differentiability only within the affine hull `∑ i, w i = 1`.
The ambient functional `L` represents its derivative on zero-sum directions; its values on
other directions are immaterial.

The tangent-plane distance is `D_z(w) = g w - g z - L (w - z)`. Nonnegativity at every `w ∈ S`,
expressed by `IsSupportingGradient`, is equivalent to every finite material-balanced split
having energy at least `g z`. Fractions may be zero. No convexity of `g` is assumed; equality
permits coexistence. All phases use the same model `g`.

Sources: M. L. Michelsen, *The isothermal flash problem. Part I. Stability*,
Fluid Phase Equilibria 9 (1982), 1–19; J. Gernert, A. Jäger and R. Span,
*Calculation of phase equilibria for multi-component mixtures using highly accurate Helmholtz
energy equations of state*, Fluid Phase Equilibria 375 (2014), 209–218, §3.1.3. -/
public theorem tangent_plane_stability {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : (ι → ℝ) → ℝ) (n : ι → ℝ) (hn : ∀ i, 0 < n i)
    (L : (ι → ℝ) →L[ℝ] ℝ)
    (hdiff : HasFDerivWithinAt g L {w : ι → ℝ | ∑ i, w i = 1} (moleFraction n)) :
    let z := moleFraction n
    let S : Set (ι → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
    IsSupportingGradient g S z L ↔
      ∀ (m : ℕ) (lam : Fin m → ℝ) (w : Fin m → ι → ℝ),
        (∀ j, 0 ≤ lam j) → (∀ j, w j ∈ S) →
        (∑ j, lam j = 1) → (∑ j, lam j • w j = z) →
        g z ≤ ∑ j, lam j * g (w j) := by
  intro z S
  have hsum_pos : 0 < ∑ i, n i := Finset.sum_pos (fun i _ => hn i) Finset.univ_nonempty
  have hz_pos : ∀ i, 0 < z i := fun i => div_pos (hn i) hsum_pos
  have hz_sum : ∑ i, z i = 1 := sum_moleFraction hsum_pos
  constructor
  · intro hsupp m lam w hlam hw hsum hbal
    have hdir : ∑ j, lam j • (w j - z) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul, hbal,
        sub_self]
    have hL : ∑ j, lam j * L (w j - z) = 0 := by
      have := congrArg L hdir
      simpa [map_sum, map_smul, smul_eq_mul] using this
    calc g z = ∑ j, lam j * (g z + L (w j - z)) := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul, hL,
            add_zero]
      _ ≤ ∑ j, lam j * g (w j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hsupp (w j) (hw j)) (hlam j)
  · -- Compare two-phase splits of the feed with the first-order expansion of `g` at `z`.
    intro hsplit y hy
    obtain ⟨hy0, hy1⟩ := hy
    have hy_le : ∀ i, y i ≤ 1 := fun i => by
      rw [← hy1]
      exact Finset.single_le_sum (fun j _ => hy0 j) (Finset.mem_univ i)
    -- The points `z + d t` approach `z` inside the affine hull from the direction `z - y`.
    set d : ℝ → ι → ℝ := fun t => (t / (1 - t)) • (z - y) with hd
    have hsum_d : ∀ t, ∑ i, (z + d t) i = 1 := fun t => by
      simp only [hd, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hz_sum, hy1, sub_self,
        mul_zero, add_zero]
    have hdtop : ∀ᶠ t in 𝓝[>] (0 : ℝ), z + d t ∈ {w : ι → ℝ | ∑ i, w i = 1} :=
      Eventually.of_forall hsum_d
    have hdlim : Tendsto d (𝓝[>] 0) (𝓝 0) := by
      have h10 : (1 : ℝ) - 0 ≠ 0 := by norm_num
      have h : Tendsto d (𝓝 0) (𝓝 (((0 : ℝ) / (1 - 0)) • (z - y))) :=
        (tendsto_id.div (tendsto_const_nhds.sub tendsto_id) h10).smul_const _
      simpa using h.mono_left nhdsWithin_le_nhds
    have hcd : Tendsto (fun t : ℝ => t⁻¹ • d t) (𝓝[>] 0) (𝓝 (z - y)) := by
      have hcont : Tendsto (fun t : ℝ => (1 - t)⁻¹ • (z - y)) (𝓝[>] 0) (𝓝 (z - y)) := by
        have h : Tendsto (fun t : ℝ => (1 - t)⁻¹ • (z - y)) (𝓝 0)
            (𝓝 (((1 : ℝ) - 0)⁻¹ • (z - y))) :=
          ((tendsto_const_nhds.sub tendsto_id).inv₀ (by norm_num)).smul_const _
        simpa using h.mono_left nhdsWithin_le_nhds
      refine hcont.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [hd, smul_smul]
      congr 1
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt ht), one_mul]
    have hlim := hdiff.lim hdlim hdtop hcd
    -- Each small `t` gives a two-phase split of `z` into `y` and `z + d t`.
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 ∧ ∀ i, t < z i := by
      have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
      have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, t < z i :=
        eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hz_pos i))
      filter_upwards [self_mem_nhdsWithin, h1, h2] with t ht0 ht1 ht2
      exact ⟨ht0, ht1, ht2⟩
    have hineq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        0 ≤ (g y - g z) + (1 - t) * (t⁻¹ • (g (z + d t) - g z)) := by
      filter_upwards [hsmall] with t ⟨ht0, ht1, ht2⟩
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      have hmem : z + d t ∈ S := by
        refine ⟨fun i => ?_, ?_⟩
        · simp only [hd, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          have hti : t * y i ≤ z i := by nlinarith [hy0 i, hy_le i, ht2 i]
          have : z i + t / (1 - t) * (z i - y i) = (z i - t * y i) / (1 - t) := by
            field_simp
            ring
          rw [this]
          exact div_nonneg (by linarith) h1t.le
        · exact hsum_d t
      have hyS : y ∈ S := ⟨hy0, hy1⟩
      have hsp := hsplit 2 ![t, 1 - t] ![y, z + d t]
        (fun j => by fin_cases j <;> simp [ht0.le, h1t.le])
        (fun j => by fin_cases j <;> simp [hmem, hyS])
        (by simp)
        (by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, hd, smul_add, smul_smul]
          have : (1 - t) * (t / (1 - t)) = t := by field_simp
          rw [this, smul_sub, sub_smul, one_smul]
          abel)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hsp
      rw [smul_eq_mul]
      have key : 0 ≤ t * (g y - g z) + (1 - t) * (g (z + d t) - g z) := by nlinarith
      have : (g y - g z) + (1 - t) * (t⁻¹ * (g (z + d t) - g z)) =
          t⁻¹ * (t * (g y - g z) + (1 - t) * (g (z + d t) - g z)) := by
        field_simp
      rw [this]
      exact mul_nonneg (inv_nonneg.mpr ht0.le) key
    have hφ : Tendsto (fun t : ℝ => (g y - g z) + (1 - t) * (t⁻¹ • (g (z + d t) - g z)))
        (𝓝[>] 0) (𝓝 ((g y - g z) + (1 - 0) * L (z - y))) := by
      refine tendsto_const_nhds.add (Tendsto.mul ?_ hlim)
      exact ((tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds)
    have hfin := ge_of_tendsto hφ hineq
    have hLneg : L (z - y) = -L (y - z) := by
      rw [← map_neg, neg_sub]
    rw [hLneg] at hfin
    linarith

end WantedExt.Chemistry
