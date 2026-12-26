/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Estimates for a sum over an isometric orbit

Convergence of the Poincaré series at `1/8` implies proper discontinuity. The sum of the
inverse square roots of hyperbolic cosines is bounded by a constant times the exponential
of minus one quarter of the distance to the orbit. No curvature assumption is needed here.
-/

open Set Filter Topology Metric Real

namespace MathlibExt.OrbitPotential

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X] {o : X}

/-- The potential of an orbit, counting the elements of the acting group. -/
@[expose] public noncomputable def potential (G : Type*) [Group G] [MulAction G X]
    (o x : X) : ℝ := ∑' g : G, cosh (dist x (g • o)) ^ (-(1 / 2) : ℝ)

variable (hs : Summable fun g : G => exp (-(1 / 8) * dist o (g • o)))

include hs in
private theorem bounded_finite (r : ℝ) : {g : G | dist o (g • o) ≤ r}.Finite := by
  have h := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds (exp_pos (-(1 / 8) * r)))
  refine (eventually_cofinite.mp h).subset fun g hg => not_lt.mpr ?_
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left hg (by norm_num))

variable [IsIsometricSMul G X]

include hs in
public theorem properlyDiscontinuous : ProperlyDiscontinuousSMul G X := by
  constructor
  intro K L hK hL
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall o).mp hK.isBounded
  obtain ⟨s, hs'⟩ := (isBounded_iff_subset_closedBall o).mp hL.isBounded
  refine (bounded_finite hs (s + r)).subset ?_
  rintro g ⟨_, ⟨x, hx, rfl⟩, hg⟩
  apply (dist_triangle o (g • x) (g • o)).trans
  rw [dist_smul, dist_comm o]
  exact add_le_add (hs' hg) (hr hx)

omit [IsIsometricSMul G X] in
include hs in
private theorem nearest (x : X) : ∃ h : G, ∀ g : G, dist x (h • o) ≤ dist x (g • o) := by
  let S := {g : G | dist x (g • o) ≤ dist x o}
  have hf : S.Finite := (bounded_finite hs (dist o x + dist x o)).subset fun g hg =>
    (dist_triangle _ x _).trans (add_le_add le_rfl hg)
  have h1 : (1 : G) ∈ S := by simp [S]
  obtain ⟨h, hh, hm⟩ := Set.exists_min_image S (fun g => dist x (g • o)) hf ⟨1, h1⟩
  refine ⟨h, fun g => ?_⟩
  rcases le_total (dist x (g • o)) (dist x o) with hle | hle
  · exact hm g hle
  · exact le_trans hh hle

private theorem term_bound {a b R : ℝ} (ha : a ≤ 2 * b) (hr : R ≤ b) :
    cosh b ^ (-(1 / 2) : ℝ) ≤
      (1 / 2 : ℝ) ^ (-(1 / 2) : ℝ) * exp (-(R / 4)) * exp (-(1 / 8) * a) := by
  have hb : 1 / 2 * exp b ≤ cosh b := by rw [cosh_eq]; linarith [exp_pos (-b)]
  apply (rpow_le_rpow_of_nonpos (by positivity) hb (by norm_num : -(1 / 2 : ℝ) ≤ 0)).trans
  rw [Real.mul_rpow (by norm_num) (exp_pos _).le, ← Real.exp_mul, mul_assoc, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)

/-- The sum is constant on orbits, regardless of convergence. -/
public theorem invariant (g : G) (x : X) : potential G o (g • x) = potential G o x := by
  unfold potential
  rw [← (Equiv.mulLeft g).tsum_eq (fun k : G => cosh (dist (g • x) (k • o)) ^ (-(1 / 2) : ℝ))]
  simp only [Equiv.coe_mulLeft, mul_smul, dist_smul]

include hs in
private theorem estimate : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : X,
    (Summable fun g : G => cosh (dist x (g • o)) ^ (-(1 / 2) : ℝ)) ∧
      ∃ h : G, potential G o x ≤ M * exp (-(dist x (h • o) / 4)) := by
  let w (g : G) := exp (-(1 / 8) * dist o (g • o))
  let C := (1 / 2 : ℝ) ^ (-(1 / 2) : ℝ)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C * ∑' g, w g, mul_nonneg hC (tsum_nonneg fun _ => (exp_pos _).le), fun x => ?_⟩
  obtain ⟨h, hh⟩ := nearest hs x
  let A := C * exp (-(dist x (h • o) / 4))
  let v (g : G) := cosh (dist x (g • o)) ^ (-(1 / 2) : ℝ)
  have hsum : Summable (fun g : G => A * w (h⁻¹ * g)) :=
    (hs.comp_injective (Equiv.mulLeft h⁻¹).injective).mul_left A
  have hle (g : G) : v g ≤ A * w (h⁻¹ * g) := by
    apply term_bound _ (hh g)
    rw [mul_smul, ← dist_smul h o, smul_inv_smul]
    linarith [dist_triangle (h • o) x (g • o), dist_comm x (h • o), hh g]
  have hv : Summable v := hsum.of_nonneg_of_le
    (fun g => Real.rpow_nonneg (cosh_pos _).le _) hle
  refine ⟨hv, h, (hv.tsum_le_tsum hle hsum).trans_eq ?_⟩
  rw [tsum_mul_left]
  change A * ∑' g, w (Equiv.mulLeft h⁻¹ g) = _
  rw [(Equiv.mulLeft h⁻¹).tsum_eq w]
  exact mul_right_comm _ _ _

include hs in
/-- Summability at every center, positivity and a global upper bound. -/
public theorem bounds :
    (∀ x, Summable fun g : G => cosh (dist x (g • o)) ^ (-(1 / 2) : ℝ)) ∧
    (∀ x, 0 < potential G o x) ∧ ∃ M, 0 ≤ M ∧ ∀ x, potential G o x ≤ M := by
  obtain ⟨M, hm, h⟩ := estimate hs
  refine ⟨fun x => (h x).1, fun x => (h x).1.tsum_pos
    (fun _ => Real.rpow_nonneg (cosh_pos _).le _) 1 (Real.rpow_pos_of_pos (cosh_pos _) _),
    M, hm, fun x => ?_⟩
  obtain ⟨g, hg⟩ := (h x).2
  exact hg.trans (mul_le_of_le_one_right hm (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))

include hs in
/-- A single compact set meets every orbit above a prescribed positive level. -/
public theorem representatives [ProperSpace X] (t : ℝ) (ht : 0 < t) :
    ∃ K : Set X, IsCompact K ∧ K.Nonempty ∧ ∀ y, t < potential G o y → ∃ g : G, g • y ∈ K := by
  obtain ⟨M, _, h⟩ := estimate hs
  have htend : Tendsto (fun r : ℝ => M * exp (-r)) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul M
  obtain ⟨R, hR⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds ht))
  refine ⟨closedBall o (max 0 (4 * R)), isCompact_closedBall _ _,
    ⟨o, mem_closedBall_self (le_max_left _ _)⟩, fun y hy => ?_⟩
  obtain ⟨g, hg⟩ := (h y).2
  refine ⟨g⁻¹, ?_⟩
  rw [mem_closedBall, ← dist_smul g, smul_inv_smul]
  have hl : dist y (g • o) / 4 < R := lt_of_not_ge fun he =>
    (hy.trans_le hg).not_ge (hR _ he).le
  exact le_max_of_le_right (by linarith)

end MathlibExt.OrbitPotential
