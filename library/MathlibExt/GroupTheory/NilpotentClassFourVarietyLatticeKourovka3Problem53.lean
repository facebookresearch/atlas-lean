/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53Defs
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Tactic.Ring

/-!
# Varieties of nilpotent groups of class at most four: distributivity fails

Ordered by inclusion, the varieties of groups whose members are all nilpotent of class at most `4`
form a lattice, and this lattice violates the distributive law. That answers Kourovka Problem 3.53
in the negative. `nilpotentClassFourVarietyLatticeDistributive_refuted` expresses the failure
through laws, for the fully invariant subgroups of `FreeGroup ℕ` that contain the fifth term of its
lower central series.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 3.53 (D. M.
Smirnov) (not read; unverified). UnsolvedMath record UM-00700202 (`KOU-3.53`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53Wanted

open scoped commutatorElement

/-- Coefficients of a power series `1 + ⋯` over `ℤ` in noncommuting letters `x`, `y`, `z`, kept at
the nonempty factors of the words `xyxz` and `yxxz`. Each field is named after its word. -/
@[ext] private structure Magnus where
  (x y z xx xy yx xz xyx yxx yxz xxz xyxz yxxz : ℤ)

namespace Magnus

@[simps] private instance instOneMagnus : One Magnus := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- Multiplication of power series. -/
@[simps] private instance instMulMagnus : Mul Magnus where
  mul g h :=
    { x := g.x + h.x
      y := g.y + h.y
      z := g.z + h.z
      xx := g.xx + g.x * h.x + h.xx
      xy := g.xy + g.x * h.y + h.xy
      yx := g.yx + g.y * h.x + h.yx
      xz := g.xz + g.x * h.z + h.xz
      xyx := g.xyx + g.xy * h.x + g.x * h.yx + h.xyx
      yxx := g.yxx + g.yx * h.x + g.y * h.xx + h.yxx
      yxz := g.yxz + g.yx * h.z + g.y * h.xz + h.yxz
      xxz := g.xxz + g.xx * h.z + g.x * h.xz + h.xxz
      xyxz := g.xyxz + g.xyx * h.z + g.xy * h.xz + g.x * h.yxz + h.xyxz
      yxxz := g.yxxz + g.yxx * h.z + g.yx * h.xz + g.y * h.xxz + h.yxxz }

/-- Inversion of power series. -/
@[simps] private instance instInvMagnus : Inv Magnus where
  inv g :=
    { x := -g.x
      y := -g.y
      z := -g.z
      xx := -g.xx + g.x * g.x
      xy := -g.xy + g.x * g.y
      yx := -g.yx + g.y * g.x
      xz := -g.xz + g.x * g.z
      xyx := -g.xyx + g.xy * g.x + g.x * g.yx - g.x * g.y * g.x
      yxx := -g.yxx + g.yx * g.x + g.y * g.xx - g.y * g.x * g.x
      yxz := -g.yxz + g.yx * g.z + g.y * g.xz - g.y * g.x * g.z
      xxz := -g.xxz + g.xx * g.z + g.x * g.xz - g.x * g.x * g.z
      xyxz := -g.xyxz + g.xyx * g.z + g.xy * g.xz + g.x * g.yxz - g.xy * g.x * g.z -
        g.x * g.yx * g.z - g.x * g.y * g.xz + g.x * g.y * g.x * g.z
      yxxz := -g.yxxz + g.yxx * g.z + g.yx * g.xz + g.y * g.xxz - g.yx * g.x * g.z -
        g.y * g.xx * g.z - g.y * g.x * g.xz + g.y * g.x * g.x * g.z }

private instance instGroupMagnus : Group Magnus :=
  Group.ofLeftAxioms (fun _ _ _ ↦ by ext <;> simp <;> ring) (fun _ ↦ by ext <;> simp)
    (fun _ ↦ by ext <;> simp <;> ring)

private lemma commutator_low (g h : Magnus) : ⁅g, h⁆.x = 0 ∧ ⁅g, h⁆.y = 0 ∧ ⁅g, h⁆.z = 0 ∧
    ⁅g, h⁆.xx = 0 ∧ ⁅g, h⁆.xy = g.x * h.y - h.x * g.y ∧
    ⁅g, h⁆.yx = g.y * h.x - h.y * g.x ∧ ⁅g, h⁆.xz = g.x * h.z - h.x * g.z := by
  simp only [commutatorElement_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring

private lemma commutator_high {g : Magnus} (hx : g.x = 0) (hy : g.y = 0) (hz : g.z = 0)
    (h : Magnus) :
    ⁅g, h⁆.xyx = g.xy * h.x - h.x * g.yx ∧ ⁅g, h⁆.yxx = g.yx * h.x - h.y * g.xx ∧
    ⁅g, h⁆.yxz = g.yx * h.z - h.y * g.xz ∧ ⁅g, h⁆.xxz = g.xx * h.z - h.x * g.xz ∧
    ⁅g, h⁆.xyxz = g.xyx * h.z + g.xy * h.xz - h.xy * g.xz - h.x * g.yxz -
      (g.xy * h.x - h.x * g.yx) * h.z ∧
    ⁅g, h⁆.yxxz = g.yxx * h.z + g.yx * h.xz - h.yx * g.xz - h.y * g.xxz -
      (g.yx * h.x - h.y * g.xx) * h.z := by
  simp only [commutatorElement_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hx, hy, hz] <;> ring

/-- The series with coefficient `a` at `xyxz`, `b` at `yxxz` and `0` at the other words. -/
private def quartic (a b : ℤ) : Magnus := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, a, b⟩

private lemma quartic_mul (a b c d : ℤ) :
    quartic a b * quartic c d = quartic (a + c) (b + d) := by
  ext <;> simp [quartic]

private lemma quartic_inv (a b : ℤ) : (quartic a b)⁻¹ = quartic (-a) (-b) := by
  ext <;> simp [quartic]

private lemma left_normed_eq_quartic (g h k l : Magnus) : ⁅⁅⁅g, h⁆, k⁆, l⁆ = quartic
    (2 * (g.x * h.y - h.x * g.y) * k.x * l.z +
      l.x * ((g.x * h.y - h.x * g.y) * k.z + (g.x * h.z - h.x * g.z) * k.y))
    ((g.x * h.z - h.x * g.z) * k.x * l.y - (g.x * h.y - h.x * g.y) * k.x * l.z) := by
  ext <;> simp [quartic, commutator_low, commutator_high]
  all_goals ring

private lemma double_commutator_eq_quartic (g h k l : Magnus) : ⁅⁅g, h⁆, ⁅k, l⁆⁆ = quartic
    ((g.x * h.y - h.x * g.y) * (k.x * l.z - l.x * k.z) -
      (k.x * l.y - l.x * k.y) * (g.x * h.z - h.x * g.z))
    (-((g.x * h.y - h.x * g.y) * (k.x * l.z - l.x * k.z) -
      (k.x * l.y - l.x * k.y) * (g.x * h.z - h.x * g.z))) := by
  ext <;> simp [quartic, commutator_low, commutator_high]
  ring

private lemma exists_quartic (g h k : Magnus) : ∃ a b c, ⁅⁅⁅g, h⁆, h⁆, k⁆ = quartic a b ∧
    ⁅⁅g, h⁆, ⁅k, h⁆⁆ = quartic c (-c) ∧ 4 ∣ 2 * (a - b) + 2 * c :=
  ⟨_, _, _, left_normed_eq_quartic g h h k, double_commutator_eq_quartic g h k h,
    (g.x * h.y - h.x * g.y) * (h.x * k.z + h.z * k.x), by ring⟩

private lemma lowerCentralSeries_four : (⊤ : Subgroup Magnus).lowerCentralSeries 4 = ⊥ := by
  rw [Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top, eq_top_iff]
  intro g _ h k l m
  change ⁅⁅⁅⁅g, h⁆, k⁆, l⁆, m⁆ = 1
  rw [left_normed_eq_quartic]
  ext <;> simp [quartic, commutator_low]

end Magnus

open FreeGroup (of)
open Magnus

/-- The words that every homomorphism to `Magnus` maps to a series `quartic a b` with
`4 ∣ m * a + n * b`. -/
private def laws (m n : ℤ) : Subgroup (FreeGroup ℕ) where
  carrier := {w | ∀ φ : FreeGroup ℕ →* Magnus, ∃ a b, φ w = quartic a b ∧ 4 ∣ m * a + n * b}
  one_mem' φ := ⟨0, 0, map_one φ, by simp⟩
  mul_mem' hv hw φ := by
    obtain ⟨a, b, h, hab⟩ := hv φ
    obtain ⟨c, d, k, hcd⟩ := hw φ
    refine ⟨a + c, b + d, by rw [map_mul, h, k, quartic_mul], ?_⟩
    rw [mul_add, mul_add, add_add_add_comm]
    exact dvd_add hab hcd
  inv_mem' hw φ := by
    obtain ⟨a, b, h, hab⟩ := hw φ
    refine ⟨-a, -b, by rw [map_inv, h, quartic_inv], ?_⟩
    rwa [mul_neg, mul_neg, ← neg_add, dvd_neg]

private lemma isNilpotentClassFourLawSubgroup_laws (m n : ℤ) :
    IsNilpotentClassFourLawSubgroup (laws m n) := by
  constructor
  · rintro φ _ ⟨w, hw, rfl⟩ ψ
    exact hw (ψ.comp φ)
  · intro w hw φ
    have h : φ w ∈ (⊤ : Subgroup Magnus).lowerCentralSeries 4 :=
      (Subgroup.map_lowerCentralSeries ⊤ φ 4).le.trans (Subgroup.lowerCentralSeries_mono 4 le_top)
        (Subgroup.mem_map_of_mem φ hw)
    rw [lowerCentralSeries_four] at h
    exact ⟨0, 0, Subgroup.mem_bot.mp h, by simp⟩

/--
Distributivity fails for the varieties of groups that are nilpotent of class at most `4`, ordered by
inclusion. The statement concerns the dually isomorphic lattice of law subgroups: the free group
`F_ω = FreeGroup ℕ` has fully invariant subgroups `U`, `V` and `W`, all containing `γ₅(F_ω)`, for
which `U ⊓ (V ⊔ W)` and `(U ⊓ V) ⊔ (U ⊓ W)` are different. This answers Kourovka Problem 3.53 in the
negative.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 3.53 (D. M.
Smirnov) (not read; unverified); resolution: Yu. A. Belov, The lattice of nilpotent varieties of
class four groups, Algebra and Logic 9 (1970), 371-374, https://doi.org/10.1007/BF02219039.
-/
public theorem nilpotentClassFourVarietyLatticeDistributive_refuted :
    ¬ nilpotentClassFourVarietyLatticeDistributive := by
  intro h
  let v : FreeGroup ℕ := ⁅⁅⁅of 0, of 1⁆, of 1⁆, of 2⁆
  let w : FreeGroup ℕ := ⁅⁅of 0, of 1⁆, ⁅of 2, of 1⁆⁆
  have key (φ : FreeGroup ℕ →* Magnus) :
      ∃ a b c, φ v = quartic a b ∧ φ w = quartic c (-c) ∧ 4 ∣ 2 * (a - b) + 2 * c := by
    simpa only [v, w, map_commutatorElement] using exists_quartic _ _ _
  have hv : v * v ∈ laws 2 0 := fun φ ↦ by
    obtain ⟨a, b, _, hv, -⟩ := key φ
    exact ⟨a + a, b + b, by rw [map_mul, hv, quartic_mul], a, by ring⟩
  have hw : w ∈ laws 1 1 := fun φ ↦ by
    obtain ⟨_, _, c, _, hw, -⟩ := key φ
    exact ⟨c, -c, hw, by simp⟩
  have hvw : v * v * w ∈ laws 1 (-1) := fun φ ↦ by
    obtain ⟨a, b, c, hv, hw, hc⟩ := key φ
    exact ⟨a + a + c, b + b + -c, by rw [map_mul, map_mul, hv, hw, quartic_mul, quartic_mul],
      by convert hc using 1; ring⟩
  have hle : laws 1 (-1) ⊓ laws 1 1 ≤ laws 2 0 := fun u hu φ ↦ by
    obtain ⟨a, b, hab, h₁⟩ := hu.1 φ
    obtain ⟨c, d, hcd, h₂⟩ := hu.2 φ
    obtain ⟨rfl, rfl⟩ : a = c ∧ b = d := by simpa [quartic] using hab.symm.trans hcd
    exact ⟨a, b, hab, by omega⟩
  have hmem : v * v * w ∈ laws 2 0 := by
    have hdistrib := h _ _ _ (isNilpotentClassFourLawSubgroup_laws 1 (-1))
      (isNilpotentClassFourLawSubgroup_laws 2 0) (isNilpotentClassFourLawSubgroup_laws 1 1)
    refine sup_le inf_le_right hle (hdistrib.le ⟨hvw, ?_⟩)
    exact mul_mem (Subgroup.mem_sup_left hv) (Subgroup.mem_sup_right hw)
  rw [Subgroup.mul_mem_cancel_left _ hv] at hmem
  obtain ⟨a, b, hab, hdvd⟩ := hmem (FreeGroup.lift fun i ↦
    ⟨if i = 1 then 1 else 0, if i = 0 then 1 else 0, if i = 2 then 1 else 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  obtain ⟨rfl, rfl⟩ : 1 = a ∧ -1 = b := by
    simpa [w, double_commutator_eq_quartic, quartic] using hab
  omega

end MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53Wanted
