/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BoundedBurnside.Axis
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Coarse quasi-centres of bounded subgroups

For a left-invariant `2`-hyperbolic pseudometric with coarse geodesics of position error and
excess at most `1`, a subgroup with a bounded orbit moves some point by at most `10`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ}

/-- **Coarse quasi-centres.** For a left-invariant `2`-hyperbolic pseudometric with coarse
geodesics of position error and excess at most `1`, a subgroup with a bounded orbit moves some
point by at most `10`. -/
theorem exists_coarse_center (H : LHyp d 2)
    (geo : ∀ (x y : Γ) (t : ℝ), 0 ≤ t → t ≤ d x y → ∃ m, |d x m - t| ≤ 1 ∧
      d x m + d m y ≤ d x y + 1)
    (K : Subgroup Γ) (x₀ : Γ) {R : ℝ} (hR : ∀ k ∈ K, d x₀ (k * x₀) ≤ R) :
    ∃ y : Γ, ∀ k ∈ K, d y (k * y) ≤ 10 := by
  set A : Set ℝ := {r | ∃ y : Γ, ∀ k ∈ K, d y (k * x₀) ≤ r} with hA
  have hAne : A.Nonempty := ⟨R, x₀, hR⟩
  have hAbdd : BddBelow A := ⟨0, fun r ⟨y, hy⟩ => (H.hyp.nonneg _ _).trans (hy 1 K.one_mem)⟩
  obtain ⟨r₁, ⟨y₀, hy₀⟩, hr₁⟩ := exists_lt_of_csInf_lt hAne (lt_add_one (sInf A))
  refine ⟨y₀, fun h hh => ?_⟩
  set D := d y₀ (h * y₀) with hD
  by_contra hcon
  push Not at hcon
  obtain ⟨m, h1, h2⟩ := geo y₀ (h * y₀) (D / 2) (by linarith) (by linarith)
  rw [abs_le] at h1
  have hm : ∀ k ∈ K, d m (k * x₀) ≤ r₁ - D / 2 + 4 := by
    intro k hk
    have a1 := hy₀ k hk
    have a2 : d (h * y₀) (k * x₀) ≤ r₁ := by
      have := hy₀ (h⁻¹ * k) (K.mul_mem (K.inv_mem hh) hk)
      rw [← H.inv h, mul_assoc, mul_inv_cancel_left] at this
      exact this
    rcases H.hyp.four y₀ m (h * y₀) (k * x₀) with c | c <;> linarith
  have hmem : r₁ - D / 2 + 4 ∈ A := ⟨m, hm⟩
  have := csInf_le hAbdd hmem
  linarith

/-- Under the same metric and coarse-geodesic hypotheses, if `s ≥ 0`, `OnAx d s g p` and `u` has
finite order and commutes with `g`, then `d p (u * p) ≤ s + 20`. -/
theorem disp_le_of_isOfFinOrder (H : LHyp d 2)
    (geo : ∀ (x y : Γ) (t : ℝ), 0 ≤ t → t ≤ d x y → ∃ m, |d x m - t| ≤ 1 ∧
      d x m + d m y ≤ d x y + 1)
    {g p u : Γ} {s : ℝ} (hs : 0 ≤ s) (h : OnAx d s g p) (hu : Commute u g)
    (hfin : IsOfFinOrder u) : d p (u * p) ≤ s + 20 := by
  set m := orderOf u with hmdef
  have hm : 0 < m := hfin.orderOf_pos
  set R := ∑ i ∈ Finset.range m, d p (u ^ i * p) with hRdef
  have hR : ∀ k ∈ Subgroup.zpowers u, d p (k * p) ≤ R := by
    intro k hk
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.1 hk
    have hnn : 0 ≤ z % (m : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hm.ne')
    have e : u ^ z = u ^ (z % (m : ℤ)).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn, hmdef, zpow_mod_orderOf]
    have hlt : (z % (m : ℤ)).toNat < m := by
      have := Int.emod_lt_of_pos z (by exact_mod_cast hm : (0 : ℤ) < m)
      omega
    rw [e]
    exact Finset.single_le_sum (f := fun i => d p (u ^ i * p)) (fun i _ => H.hyp.nonneg _ _)
      (Finset.mem_range.2 hlt)
  obtain ⟨y, hy⟩ := exists_coarse_center H geo (Subgroup.zpowers u) p hR
  have := h.disp_le H hs hu y
  linarith [hy u (Subgroup.mem_zpowers u)]

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent
