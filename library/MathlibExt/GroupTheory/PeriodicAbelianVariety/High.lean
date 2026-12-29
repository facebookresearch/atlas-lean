/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Marker
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith

/-! # Long marker values at high energy -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric
open scoped commutatorElement

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  {δ E A L : ℝ} {a b g x y : G} {o : X}

private theorem shift_finite (v : VertexMetric X) (h : IsDeltaHyperbolic X δ)
    (o : X) (hf : IsOfFinOrder g) : shift X g ≤ 4 * δ + 6 := by
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  obtain ⟨z, hz⟩ := exists_orbit_centre v h g o n
  exact (shift_le g z).trans (by simpa [he, mv] using hz 1 hn)

/-- Under the stated action, mover, centraliser and scale hypotheses, the shorter run is
bounded by `110` times the shift of a nonidentity element centralising the product. -/
public theorem TwoRuns.min_run (p : TwoRuns a b o L) (v : VertexMetric X)
    (h : IsDeltaHyperbolic X δ) (ac : Movers G X A) (ct : RigidCentre G)
    (hd : 1 ≤ δ) (hl : δ ≤ L) (ha : A ≤ L) (hg : g ≠ 1) (hc : Commute (a * b) g) :
    min (mv a o) (mv b o) ≤ 110 * shift X g := by
  have h₀ := p.longA
  have h₁ := p.longB
  have hh := p.centralizer v h ac ct hd hl ha hg hc
  obtain ⟨hm, hj⟩ := p.straight h hd hl
  have he : mv g o ≤ shift X g + 19 * L := by
    linarith [mv_of_commute v h hd (by linarith : 20 * δ < shift X (a * b)) hc o]
  have he' : mv g ((a * b) • o) ≤ shift X g + 19 * L := by
    unfold mv
    rw [← mul_smul, ← hc.eq, mul_smul (a * b), dist_smul]
    exact he
  have hz := move_at_seam h p.ab he he'
  obtain ⟨r, s, hrs, hr, hr', hs, hs'⟩ := p.labels
  by_contra! hu
  obtain ⟨hu₁, hu₂⟩ := lt_min_iff.mp hu
  have hrg : Commute r g := by
    apply ac _ _ o (a • o) (shift X g + 22 * L) (by change _ < mv a o; linarith) <;> linarith
  have hsg : Commute s g := by
    have hi : dist (a • o) ((a * b) • o) = mv b o := by rw [mul_smul, dist_smul]; rfl
    apply ac _ _ (a • o) ((a * b) • o) (shift X g + 22 * L) (by linarith) <;> linarith
  exact hrs (ct r g s hg hrg hsg.symm)

/-- Shift, infinite order and noncommutation with the input commutator for markers of
noncommuting pairs at a large joint minimum under the action, reflection and parameter
hypotheses below. -/
public theorem marker_long (p : Balanced x y o E) (v : VertexMetric X)
    (h : IsDeltaHyperbolic X δ) (ac : Movers G X A) (rig : ConjRigid G)
    (ct : RigidCentre G) (hd : 1 ≤ δ) (ha : 0 ≤ A) (he : 10 ^ 150 * (δ + A + 1) ≤ E)
    (r : Reflects G 100000) (r' : Reflects G 1000000000000000000000000)
    (rn : Reflects G (10 ^ 65)) (rs : Reflects G (10 ^ 130)) (hne : ¬ Commute x y)
    {k : ℕ} (hk : 1 ≤ k) {t : G} (ht : t = 1 ∨ t = y) :
    1000000 * (10000 * (10 ^ 161 * E)) ≤ shift X (marker x y k t) ∧
    ¬ IsOfFinOrder (marker x y k t) ∧ ¬ Commute (marker x y k t) ⁅x, y⁆ := by
  have H := (controlled_of_balanced p v h ac rig ct hd ha he r r' rn rs hne).runs
    v h ac rig hd ha he p.right hk ht
  have hl : δ ≤ 10000 * (10 ^ 161 * E) := by linarith
  have hA : A ≤ 10000 * (10 ^ 161 * E) := by linarith
  have hs : 1000000 * (10000 * (10 ^ 161 * E)) ≤ shift X (marker x y k t) := by
    apply le_trans _ (H.straight h hd hl).1
    apply le_sub_iff_add_le.mpr
    exact le_trans (by linarith only [hl, hd]) (add_le_add H.longA H.longB)
  refine ⟨hs, fun hf => ?_, fun hc => ?_⟩
  · linarith [shift_finite v h o hf]
  · have hxy : ⁅x, y⁆ ≠ 1 := fun h₁ => hne (commutatorElement_eq_one_iff_mul_comm.mp h₁)
    have h₁ := H.centralizer v h ac ct hd hl hA hxy hc
    have h₂ : mv ⁅x, y⁆ o ≤ 4 * E := by
      rw [commutatorElement_def]
      have h₃ := mv_mul (x * y) x⁻¹ o
      have h₄ := mv_mul (x * y * x⁻¹) y⁻¹ o
      rw [mv_inv] at h₃ h₄
      linarith [p.left, p.right, mv_mul x y o]
    linarith [shift_le ⁅x, y⁆ o]

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
