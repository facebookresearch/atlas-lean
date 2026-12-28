/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Order.Lattice.Nat

/-!
# Covering a set with a lower mass bound

A probability lower bound on open balls limits how many disjoint half-radius balls can
fit around points of the set. A family of maximum size yields the required open cover.
-/

open MeasureTheory

namespace Metric

/-- For a probability measure `P` with `P.real (ball x t) ≥ min 1 (a * t ^ b)` at all
`x ∈ M` and all positive `t`, the least number of radius-`r` open balls centered in `M`
covering `M` is at most `max 1 (2 ^ b / (a * r ^ b))` for `a > 0` and `r > 0`.

The compact support of a Borel probability measure with a positive exponent is the case
in the reference. Only measurability of open sets and the mass bound at `r / 2` enter
the argument, so `M` may be any set and `b` any real exponent.

Source: [F. Chazal, M. Glisse, C. Labruère and B. Michel, *Convergence Rates for Persistence
Diagram Estimation in Topological Data Analysis*, JMLR 16(110), 2015, §2.2, (2.2),
pp. 3608–3609, Appendix B.1, (B.1) and Lemma 10, pp. 3625–3626][chazal2015convergence]. -/
public theorem isLeast_card_openBall_cover_of_lower_mass {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (M : Set X) {a b r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hlower : ∀ x ∈ M, ∀ t : ℝ, 0 < t → min 1 (a * t ^ b) ≤ P.real (ball x t)) :
    ∃ n : ℕ, IsLeast {k : ℕ | ∃ C : Finset X, C.card = k ∧ (↑C : Set X) ⊆ M ∧
      ∀ x ∈ M, ∃ y ∈ C, x ∈ ball y r} n ∧ (n : ℝ) ≤ max 1 ((2 : ℝ) ^ b / (a * r ^ b)) := by
  classical
  let L := max 1 ((2 : ℝ) ^ b / (a * r ^ b))
  let sizes := {k : ℕ | ∃ C : Finset X, C.card = k ∧ (↑C : Set X) ⊆ M ∧
    (↑C : Set X).PairwiseDisjoint (fun x => ball x (r / 2))}
  have estimate (k : ℕ) (hk : k ∈ sizes) : (k : ℝ) ≤ L := by
    obtain ⟨C, rfl, hsub, hdis⟩ := hk
    have hs : (C.card : ℝ) * min 1 (a * (r / 2) ^ b) ≤ 1 := by
      calc
        _ = ∑ _x ∈ C, min 1 (a * (r / 2) ^ b) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ C, P.real (ball x (r / 2)) :=
          Finset.sum_le_sum fun x hx => hlower x (hsub hx) _ (half_pos hr)
        _ = P.real (⋃ x ∈ C, ball x (r / 2)) :=
          (measureReal_biUnion_finset (μ := P) hdis fun _ _ => isOpen_ball.measurableSet).symm
        _ ≤ 1 := measureReal_le_one
    rcases le_total 1 (a * (r / 2) ^ b) with h | h
    · rw [min_eq_left h, mul_one] at hs
      exact hs.trans (le_max_left _ _)
    · rw [min_eq_right h, Real.div_rpow hr.le zero_lt_two.le b, ← mul_div_assoc,
        ← mul_div_assoc, div_le_iff₀ (Real.rpow_pos_of_pos zero_lt_two b), one_mul] at hs
      exact ((le_div_iff₀ (mul_pos ha (Real.rpow_pos_of_pos hr b))).mpr hs).trans
        (le_max_right _ _)
  have h₀ : (0 : ℕ) ∈ sizes := ⟨∅, rfl, by simp, by simp⟩
  obtain ⟨K, hK⟩ := exists_nat_gt L
  have hbounded : BddAbove sizes :=
    ⟨K, fun k hk => Nat.cast_le.mp ((estimate k hk).trans hK.le)⟩
  obtain ⟨C, hcard, hsub, hdis⟩ :=
    Nat.sSup_mem (show sizes.Nonempty from ⟨0, h₀⟩) hbounded
  have cover : ∀ x ∈ M, ∃ y ∈ C, x ∈ ball y r := by
    intro x hx
    by_contra miss
    have far (y : X) (hy : y ∈ C) : r ≤ dist x y :=
      le_of_not_gt fun h => miss ⟨y, hy, mem_ball.mpr h⟩
    have hnot : x ∉ C := fun h => hr.not_ge (by simpa using far x h)
    have hInsert : (insert x C).card ∈ sizes := by
      refine ⟨insert x C, rfl, ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact Set.insert_subset hx hsub
      · rw [Finset.coe_insert]
        exact hdis.insert fun y hy _ => ball_disjoint_ball (by rw [add_halves]; exact far y hy)
    have hle := le_csSup hbounded hInsert
    rw [Finset.card_insert_of_notMem hnot, hcard] at hle
    exact (Nat.not_succ_le_self _) hle
  let cards := {k : ℕ | ∃ D : Finset X, D.card = k ∧ (↑D : Set X) ⊆ M ∧
    ∀ x ∈ M, ∃ y ∈ D, x ∈ ball y r}
  have hw : C.card ∈ cards := ⟨C, rfl, hsub, cover⟩
  have least := isLeast_csInf (show cards.Nonempty from ⟨C.card, hw⟩)
  refine ⟨sInf cards, least, ?_⟩
  exact (Nat.cast_le.mpr (least.2 hw)).trans (estimate C.card ⟨C, rfl, hsub, hdis⟩)

end Metric
