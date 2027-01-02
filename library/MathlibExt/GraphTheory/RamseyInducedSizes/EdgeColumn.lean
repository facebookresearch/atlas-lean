/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.AugmentationValues
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Counting augmentation values at one vertex count

Disjoint equal-sized petals keep the vertex count fixed. A square-root number of switching
indices, each contributing linearly many balanced edge totals close to separated centres,
suffices for the three-halves-power bound at that order.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- The set of edge counts of `u`-vertex induced subgraphs of `G`. -/
@[expose] public noncomputable def edgeColumn {n : ℕ} (G : SimpleGraph (Fin n))
    (u : ℕ) : Finset ℕ :=
  (univ.powersetCard u).image (edgesIn G)

/-- With disjoint `W,U` and pairwise disjoint `k`-element petals outside `W ∪ U`, all the
balanced augmentation counts for `z` petals are realized at vertex count `W.card+U.card+k*z`,
regardless of the balance target and tolerance. -/
public theorem augmentation_subset_column {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (W U : Finset (Fin n)) (M : Finset (Finset (Fin n))) (k z : ℕ) (target B : ℝ)
    (hd : Disjoint W U) (hM : (M : Set (Finset (Fin n))).Pairwise Disjoint)
    (hp : ∀ x ∈ M, x.card = k ∧ Disjoint (W ∪ U) x) :
    augmentationValues G W U M z target B ⊆ edgeColumn G (W.card + U.card + k * z) := by
  classical
  intro y hy
  obtain ⟨Z, hZ, rfl⟩ := mem_image.mp hy
  obtain ⟨hZM, hZc⟩ := mem_powersetCard.mp (mem_filter.mp hZ).1
  have hdZ : Disjoint (W ∪ U) (Z.biUnion id) := (disjoint_biUnion_right ..).mpr
    (fun x hx => (hp x (hZM hx)).2)
  have hZsize : (Z.biUnion id).card = k * z := by
    rw [card_biUnion (t := id) (fun _ hx _ hy => hM (hZM hx) (hZM hy))]
    simp only [id_eq, sum_congr rfl (fun x hx => (hp x (hZM hx)).1), sum_const, smul_eq_mul, hZc,
      mul_comm z k]
  refine mem_image.mpr ⟨_, mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, rfl⟩
  rw [card_union_of_disjoint hdZ, card_union_of_disjoint hd, hZsize]

/-- Suppose `J` has at least `a √n` switches, each producing at least `b n` induced edge totals
at the same order `u`. If the totals at each switch lie within `r n` of its centre and the
centres increase by at least `σ n` in index order, the column has size at least
`(a b σ / (2r+σ)) n^(3/2)` for `n,σ > 0` and `b,r ≥ 0`. -/
public theorem many_at_one_order {n u : ℕ} (G : SimpleGraph (Fin n)) (J : Finset ℕ)
    (values : ℕ → Finset ℕ) (p : ℕ → ℝ) {a b r σ : ℝ} (hn : 0 < n)
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hσ : 0 < σ) (hJ : a * Real.sqrt n ≤ J.card)
    (hvalues : ∀ i ∈ J, values i ⊆ edgeColumn G u ∧ b * n ≤ (values i).card)
    (hwin : ∀ i ∈ J, ∀ y ∈ values i, |(y : ℝ) - p i| ≤ r * n)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i < j → p i + σ * n ≤ p j) :
    (a * b * σ / (2 * r + σ)) * (n : ℝ) ^ (3 / 2 : ℝ) ≤ (edgeColumn G u).card := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h := separated_window_count (edgeColumn G u) J values Nat.cast p
    (mul_nonneg hr hn'.le) (mul_pos hσ hn') (fun i hi => (hvalues i hi).1)
    (fun i hi => (hvalues i hi).2) hwin hsep
  have hp : (n : ℝ) ^ (3/2 : ℝ) = n * Real.sqrt n := by
    rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hn', Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hp, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right (a := (n : ℝ)) _ hn'
  have hcnt := mul_le_mul_of_nonneg_left hJ (mul_nonneg (mul_nonneg hb hn'.le) (mul_pos hσ hn').le)
  nlinarith only [h,hcnt]

end MathlibExt.GraphTheory.RamseyInducedSizes
