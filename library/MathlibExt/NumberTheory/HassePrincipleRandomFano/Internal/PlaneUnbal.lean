/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.PlaneNear
public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.PlaneWedge

/-!
# An upper bound for primitive integer points without short independent relations
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.Planes

open RealInnerProductSpace

open Classical in
/-- For `n = m + 1` with `m ≥ 1`, there is `C > 0` such that, for `√(2 (m + 2)^(m + 2)) ≤ K ≤ B`, at
most `C B² (B/K)^n` primitive points of norm at most `B` lack `n` independent integer relations of
length at most `K`. -/
theorem card_unbal {m : ℕ} (hm : 1 ≤ m) : ∃ C : ℝ, 0 < C ∧ ∀ B K : ℝ,
    √(2 * ((m + 2 : ℕ) : ℝ) ^ (m + 2)) ≤ K → K ≤ B →
    (((ballPts (n := m + 1) B).filter fun x => Prim x ∧ ¬ BalP K x).card : ℝ) ≤
      C * B ^ 2 * (B / K) ^ (m + 1) := by
  obtain ⟨C₀, hC₀, hcnt⟩ := card_near_planes (n := m + 1) (by omega)
  set κ := √(2 * ((m + 2 : ℕ) : ℝ) ^ (m + 2))
  have hκ1 : 1 ≤ κ := Real.one_le_sqrt.mpr (by
    have : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ (m + 2) := one_le_pow₀ (by norm_cast; omega)
    linarith)
  have hκsq : κ ^ 2 = 2 * ((m + 2 : ℕ) : ℝ) ^ (m + 2) := Real.sq_sqrt (by positivity)
  refine ⟨C₀ * κ ^ (m + 1), by positivity, fun B K hK hKB => ?_⟩
  have hK0 : 0 < K := by linarith
  have hB0 : 0 < B := by linarith
  set D := κ * B / K
  have hD1 : 1 ≤ D := by
    rw [le_div_iff₀ hK0]; nlinarith
  have hDB : D ≤ B := by
    rw [div_le_iff₀ hK0]; nlinarith
  have hsub : ((ballPts (n := m + 1) B).filter fun x => Prim x ∧ ¬ BalP K x) ⊆
      (ballPts (n := m + 1) B).filter fun x => Prim x ∧
        ∃ z : Fin (m + 1 + 1) → ℤ, 0 < G (iv x) (iv z) ∧ G (iv x) (iv z) ≤ D ^ 2 := by
    intro x hx
    obtain ⟨hxB, hxp, hxnb⟩ := Finset.mem_filter.mp hx
    obtain ⟨z, hz1, hz2⟩ := exists_wedge_small (m := m) hxp hK0 hxnb
    refine Finset.mem_filter.mpr ⟨hxB, hxp, z, hz1, hz2.trans ?_⟩
    have hxn : ‖iv x‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (mem_ballPts.mp hxB) 2
    rw [show D ^ 2 = κ ^ 2 * B ^ 2 / K ^ 2 by simp only [D]; ring, hκsq]
    gcongr
  calc (((ballPts (n := m + 1) B).filter fun x => Prim x ∧ ¬ BalP K x).card : ℝ) ≤
      (((ballPts (n := m + 1) B).filter fun x => Prim x ∧
        ∃ z : Fin (m + 1 + 1) → ℤ, 0 < G (iv x) (iv z) ∧ G (iv x) (iv z) ≤ D ^ 2).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ C₀ * B ^ 2 * D ^ (m + 1) := hcnt B D hD1 hDB
    _ = C₀ * κ ^ (m + 1) * B ^ 2 * (B / K) ^ (m + 1) := by
        simp only [D]; rw [mul_div_assoc, mul_pow]; ring

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.Planes
