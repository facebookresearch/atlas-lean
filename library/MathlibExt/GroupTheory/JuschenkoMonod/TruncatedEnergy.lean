/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.ProfileBounds
public import MathlibExt.GroupTheory.JuschenkoMonod.RadialEnergy
import Mathlib.Data.Int.Interval

/-! # Truncated profile energy for affine permutations

Truncate the finite-subset vector to a symmetric interval whose boundary factor is at most
`2/n`. This preserves the one-step variation bound. A permutation contributes at most its
squared-displacement energy; finite bit toggles contribute only on their finitely many sites.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

open Filter
open scoped Topology

/-- Radial factor of the product vector truncated to sites of radius at most `R`. -/
@[expose] noncomputable def truncatedFactor (n R i : ℕ) : ℝ :=
  if i ≤ R then radialFactor n i else 0

/-- The truncated factors are still in `[0,1]`. -/
theorem truncatedFactor_mem (n R i : ℕ) :
    0 ≤ truncatedFactor n R i ∧ truncatedFactor n R i ≤ 1 := by
  by_cases h : i ≤ R <;> simp [truncatedFactor, h, radialFactor_mem]

private theorem truncated_mono (n R : ℕ) : Antitone (truncatedFactor n R) := by
  intro i j hij
  by_cases hj : j ≤ R
  · simpa [truncatedFactor, hj, hij.trans hj] using radialFactor_antitone n hij
  · simpa [truncatedFactor, hj] using (truncatedFactor_mem n R i).1

private theorem truncated_step {n R : ℕ} (hn : 0 < n) (hR : radialFactor n R ≤ 2 / n) (i : ℕ) :
    truncatedFactor n R i - truncatedFactor n R (i+1) ≤ 2/n := by
  by_cases hi : i+1 ≤ R
  · simpa [truncatedFactor, hi, show i ≤ R by omega] using radialFactor_step hn i
  by_cases he : i = R
  · subst i; simpa [truncatedFactor] using hR
  · simpa [truncatedFactor, hi, show ¬ i ≤ R by omega] using (by positivity : (0 : ℝ) ≤ 2 / n)

/-- The uniform energy budget for displacement at most `B`, and at most `B` toggles
whose source and destination radii are at most `B`. -/
@[expose] noncomputable def affineBudget (n B : ℕ) : ℝ :=
  6 * (B : ℝ)^2 * (2 / n) + B * (2 * (1 - radialFactor n B))^2

/-- The affine energy budget tends to zero for each fixed bound `B`. -/
theorem affineBudget_tendsto (B : ℕ) : Tendsto (fun n => affineBudget n B) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_mul (6*(B : ℝ)^2)
  have h' := (((tendsto_const_nhds (x := (1 : ℝ))).sub (radialFactor_head B)).const_mul 2).pow 2
  simpa [affineBudget] using h.add (h'.const_mul (B : ℝ))

/-- Summed one-site errors for a permutation of displacement at most `B` with at most `B`
toggles, all of source and destination radius at most `B`, obey the affine energy budget.
The truncation radius is beyond these sites and its boundary factor is at most `2/n`. -/
theorem truncated_affine_energy (g : Equiv.Perm ℤ) (D : Finset ℤ) {n B R : ℕ} (hn : 0 < n)
    (hBR : B ≤ R) (hR : radialFactor n R ≤ 2 / n) (bd : ∀ x, (g x - x).natAbs ≤ B)
    (hcard : D.card ≤ B) (hsite : ∀ x, g x ∈ D → x.natAbs ≤ B ∧ (g x).natAbs ≤ B) (J : Finset ℤ) :
    let r := fun x : ℤ => truncatedFactor n R x.natAbs
    (∑ i ∈ J, if g i ∈ D then (1-r i*r (g i))^2 else (r i-r (g i))^2) ≤ affineBudget n B := by
  classical
  let p := truncatedFactor n R
  let r (i : ℤ) := p i.natAbs
  let e := (2*(1-radialFactor n B))^2
  have hbase := radial_displacement_energy p (fun i => (truncatedFactor_mem n R i).1)
    (fun i => (truncatedFactor_mem n R i).2) (truncated_mono n R) (2/n) (by positivity)
    (truncated_step hn hR) g B bd J
  have herr (i : ℤ) (hi : g i ∈ D) : (1 - r i*r (g i))^2 ≤ e := by
    obtain ⟨hl, hr⟩ := hsite i hi
    have lower (j : ℤ) (hj : j.natAbs ≤ B) : radialFactor n B ≤ r j := by
      simpa [r,p,truncatedFactor,hj.trans hBR] using radialFactor_antitone n hj
    have h₁ := truncatedFactor_mem n R i.natAbs
    have h₂ := truncatedFactor_mem n R (g i).natAbs
    change 0 ≤ r i ∧ r i ≤ 1 at h₁
    change 0 ≤ r (g i) ∧ r (g i) ≤ 1 at h₂
    apply pow_le_pow_left₀ (sub_nonneg.mpr ((mul_le_of_le_one_right h₁.1 h₂.2).trans h₁.2))
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁.2) (sub_nonneg.mpr h₂.2), lower i hl, lower (g i) hr]
  let F := J.filter fun i => g i ∈ D
  have hf : F.card ≤ D.card :=
    Finset.card_le_card_of_injOn g (fun _ hi => (Finset.mem_filter.mp hi).2) g.injective.injOn
  calc
    _ ≤ ∑ i ∈ J, ((r i - r (g i))^2 + (if g i ∈ D then e else 0)) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : g i ∈ D <;> simp only [h, ↓reduceIte, add_zero]
      · exact (herr i h).trans (le_add_of_nonneg_left (sq_nonneg _))
      · exact le_rfl
    _ = (∑ i ∈ J, (r i - r (g i))^2) + F.card * e := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]; simp [F]
    _ ≤ _ := add_le_add hbase
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hf.trans hcard) (sq_nonneg _))

end MathlibExt.GroupTheory.JuschenkoMonod
