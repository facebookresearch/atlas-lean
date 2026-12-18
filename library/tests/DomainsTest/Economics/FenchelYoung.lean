/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.FenchelYoung

/-!
# Tests for the Fenchel–Young gap

The function `DomainsTest.Economics.FenchelYoung.coordinateAbs` on two-dimensional
Euclidean space exercises finite equality, finite strict inequality, and an infinite
conjugate at nonzero points. Private lemmas
`DomainsTest.Economics.FenchelYoung.coordinateAbs_convex`,
`DomainsTest.Economics.FenchelYoung.coordinateAbs_lsc`,
`DomainsTest.Economics.FenchelYoung.coordinateAbs_conjugate_one`, and
`DomainsTest.Economics.FenchelYoung.coordinateAbs_conjugate_two` verify its hypotheses
and conjugate values. The examples apply
`Domains.Economics.FenchelYoung.fenchelYoung_inequality_eq_iff` to check the
subgradient characterization in each case.

Reference: A. Jofré, R. T. Rockafellar and R. J-B. Wets, *Variational inequalities and economic
equilibrium*, Mathematics of Operations Research 32(1):32–50, 2007,
https://doi.org/10.1287/moor.1060.0233, Section 3, (3.4), (3.10) and (3.11), where the fact is
quoted from R. T. Rockafellar and R. J-B. Wets, *Variational Analysis*, 11.5.
-/

@[expose] public section

open scoped InnerProductSpace
open MathlibExt.Analysis.Convex.FenchelMoreau
open Domains.Economics.FenchelYoung

namespace DomainsTest.Economics.FenchelYoung

private noncomputable def coordinateAbs (u : EuclideanSpace ℝ (Fin 2)) : EReal :=
  (|u 0| : ℝ)

private theorem coordinateAbs_convex :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | coordinateAbs p.1 ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb _
  have hp' : |p.1 0| ≤ p.2 := EReal.coe_le_coe_iff.1 hp
  have hq' : |q.1 0| ≤ q.2 := EReal.coe_le_coe_iff.1 hq
  change ((|a * p.1 0 + b * q.1 0| : ℝ) : EReal) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
  apply EReal.coe_le_coe_iff.2
  calc
    |a * p.1 0 + b * q.1 0| ≤ |a * p.1 0| + |b * q.1 0| := abs_add_le _ _
    _ = a * |p.1 0| + b * |q.1 0| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * p.2 + b * q.2 := add_le_add
      (mul_le_mul_of_nonneg_left hp' ha) (mul_le_mul_of_nonneg_left hq' hb)

private theorem coordinateAbs_lsc : LowerSemicontinuous coordinateAbs := by
  exact (EReal.continuous_coe_iff.2
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).abs).lowerSemicontinuous

private theorem coordinateAbs_conjugate_one :
    fenchelConj coordinateAbs (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) 1)) = 0 := by
  apply le_antisymm
  · apply iSup_le
    intro u
    simp only [innerSL_apply_apply, EuclideanSpace.inner_single_left, map_one, one_mul,
      coordinateAbs, ← EReal.coe_sub]
    exact EReal.coe_le_coe_iff.2 (sub_nonpos.2 (le_abs_self _))
  · simpa [coordinateAbs, fenchelConj] using
      le_iSup (fun u => (((innerSL ℝ (EuclideanSpace.single (0 : Fin 2) 1)) u : ℝ) : EReal)
        - coordinateAbs u) 0

private theorem coordinateAbs_conjugate_two :
    fenchelConj coordinateAbs (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) 2)) = ⊤ := by
  apply (EReal.eq_top_iff_forall_lt _).2
  intro r
  have hpos : 0 ≤ |r| + 1 := by positivity
  have hlower : ((|r| + 1 : ℝ) : EReal) ≤
      fenchelConj coordinateAbs (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) 2)) := by
    have h := le_iSup (fun u =>
      (((innerSL ℝ (EuclideanSpace.single (0 : Fin 2) 2)) u : ℝ) : EReal) - coordinateAbs u)
      (EuclideanSpace.single (0 : Fin 2) (|r| + 1))
    have hterm : (((innerSL ℝ (EuclideanSpace.single (0 : Fin 2) 2))
        (EuclideanSpace.single (0 : Fin 2) (|r| + 1)) : ℝ) : EReal) -
        coordinateAbs (EuclideanSpace.single (0 : Fin 2) (|r| + 1)) =
        ((|r| + 1 : ℝ) : EReal) := by
      simp only [innerSL_apply_apply, EuclideanSpace.inner_single_left, coordinateAbs,
        PiLp.single_apply, ↓reduceIte, map_ofNat, abs_of_nonneg hpos]
      rw [← EReal.coe_sub]
      congr 1
      ring
    rw [hterm] at h
    exact h
  exact (EReal.coe_lt_coe_iff.2 (by linarith [le_abs_self r])).trans_le hlower

example :
    let v := EuclideanSpace.single (0 : Fin 2) (2 : ℝ)
    let w := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    0 ≤ coordinateAbs v + fenchelConj coordinateAbs (innerSL ℝ w) - (⟪v, w⟫_ℝ : ℝ) ∧
      coordinateAbs v + fenchelConj coordinateAbs (innerSL ℝ w) - (⟪v, w⟫_ℝ : ℝ) = 0 ∧
      ∀ u, coordinateAbs v + (⟪w, u - v⟫_ℝ : ℝ) ≤ coordinateAbs u := by
  dsimp only
  have h := fenchelYoung_inequality_eq_iff coordinateAbs
    (fun _ => EReal.coe_ne_bot _) ⟨EuclideanSpace.single 0 2, EReal.coe_ne_top _⟩
    coordinateAbs_convex coordinateAbs_lsc
    (EuclideanSpace.single 0 2) (EuclideanSpace.single 0 1) (EReal.coe_ne_top _)
  have heq : coordinateAbs (EuclideanSpace.single (0 : Fin 2) 2) +
      fenchelConj coordinateAbs (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) 1)) -
      (⟪EuclideanSpace.single (0 : Fin 2) (2 : ℝ),
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ : ℝ) = 0 := by
    norm_num [coordinateAbs_conjugate_one, coordinateAbs, EuclideanSpace.inner_single_left,
      PiLp.single_apply, ← EReal.coe_sub]
  exact ⟨h.1, heq, h.2.1 heq⟩

example :
    let v := EuclideanSpace.single (0 : Fin 2) (-2 : ℝ)
    let w := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    coordinateAbs v + fenchelConj coordinateAbs (innerSL ℝ w) - (⟪v, w⟫_ℝ : ℝ) = 4 ∧
      ¬ ∀ u, coordinateAbs v + (⟪w, u - v⟫_ℝ : ℝ) ≤ coordinateAbs u := by
  dsimp only
  have h := fenchelYoung_inequality_eq_iff coordinateAbs
    (fun _ => EReal.coe_ne_bot _) ⟨EuclideanSpace.single 0 2, EReal.coe_ne_top _⟩
    coordinateAbs_convex coordinateAbs_lsc
    (EuclideanSpace.single 0 (-2)) (EuclideanSpace.single 0 1) (EReal.coe_ne_top _)
  have hgap : coordinateAbs (EuclideanSpace.single (0 : Fin 2) (-2)) +
      fenchelConj coordinateAbs (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) 1)) -
      (⟪EuclideanSpace.single (0 : Fin 2) (-2 : ℝ),
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ : ℝ) = 4 := by
    norm_num [coordinateAbs_conjugate_one, coordinateAbs, EuclideanSpace.inner_single_left,
      PiLp.single_apply, ← EReal.coe_sub]
    norm_cast
  refine ⟨hgap, fun hs => ?_⟩
  have hz := h.2.2 hs
  rw [hgap] at hz
  norm_num at hz

example :
    let v := EuclideanSpace.single (0 : Fin 2) (2 : ℝ)
    let w := EuclideanSpace.single (0 : Fin 2) (2 : ℝ)
    coordinateAbs v + fenchelConj coordinateAbs (innerSL ℝ w) - (⟪v, w⟫_ℝ : ℝ) = ⊤ ∧
      ¬ ∀ u, coordinateAbs v + (⟪w, u - v⟫_ℝ : ℝ) ≤ coordinateAbs u := by
  dsimp only
  have h := fenchelYoung_inequality_eq_iff coordinateAbs
    (fun _ => EReal.coe_ne_bot _) ⟨EuclideanSpace.single 0 2, EReal.coe_ne_top _⟩
    coordinateAbs_convex coordinateAbs_lsc
    (EuclideanSpace.single 0 2) (EuclideanSpace.single 0 2) (EReal.coe_ne_top _)
  have hgap : coordinateAbs (EuclideanSpace.single (0 : Fin 2) 2) +
      fenchelConj coordinateAbs (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) 2)) -
      (⟪EuclideanSpace.single (0 : Fin 2) (2 : ℝ),
        EuclideanSpace.single (0 : Fin 2) (2 : ℝ)⟫_ℝ : ℝ) = ⊤ := by
    rw [coordinateAbs_conjugate_two, coordinateAbs, EReal.coe_add_top]
    exact EReal.top_sub (EReal.coe_ne_top _)
  refine ⟨hgap, fun hs => ?_⟩
  have hz := h.2.2 hs
  rw [hgap] at hz
  exact EReal.top_ne_zero hz

end DomainsTest.Economics.FenchelYoung
