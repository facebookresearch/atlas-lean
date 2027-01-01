/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Steinhaus.CirclePole
public import MathlibExt.Geometry.Steinhaus.GridAvoidance
import MathlibExt.Geometry.Steinhaus.Pencil
import Mathlib.Tactic.LinearCombination

/-!
# Simultaneous avoidance of centers in a support field

Take a grid with nonzero direction of integer squared length and parameters
that do not both lie in the field. If the direction belongs to the field,
moving the center gives a fixed circle problem. Otherwise, frequent obstructions
force the offset to be affine in the direction by interpolation and the
three-value lemma. In that case there is at most one obstructing
center for points outside the field.
-/

noncomputable section

namespace MathlibExt.Geometry.Steinhaus

local notation "cj" => starRingEnd ℂ

variable {s S : Set ℂ} {v u : ℂ} {n : ℤ}

private theorem miss_field (h : ¬(v ∈ supportField s ∧ u ∈ supportField s)) :
    Filter.Eventually (fun z => v + u * grid z ∉ supportField s) gridFilter := by
  apply Filter.not_frequently.mp
  intro hf
  obtain ⟨z, hz, w, hw, hzw⟩ := grid_pair hf
  have hn := sub_ne_zero.mpr (grid_injective.ne hzw)
  have hu : u ∈ supportField s := by
    have hd := sub_mem hz hw
    rw [add_sub_add_left_eq_sub, ← mul_sub] at hd
    have hg := rationalGrid_le_supportField s (sub_mem (grid_mem z) (grid_mem w))
    simpa [hn] using div_mem hd hg
  have hv := sub_mem hz (mul_mem hu (rationalGrid_le_supportField s (grid_mem z)))
  exact h ⟨by simpa using hv, hu⟩

private theorem dependent_of_center {x y : ℂ} (hy : y ∈ supportField s)
    (hr : (x - y) * cj (x - y) ∈ rationalGrid) :
    ¬LinearIndependent (supportField s) ![1, x, cj x, x * cj x] := by
  let a : supportField s := ⟨y, hy⟩
  let b : supportField s := ⟨cj y, conj_mem_supportField hy⟩
  let r : supportField s := ⟨_, rationalGrid_le_supportField s hr⟩
  apply Fintype.not_linearIndependent_iff.mpr
  refine ⟨![a * b - r, -b, -a, 1], ?_, 3, one_ne_zero⟩
  rw [Fin.sum_univ_four]
  change (y * cj y - (x - y) * cj (x - y)) * 1 + -cj y * x + -y * cj x + 1 * (x * cj x) = 0
  rw [map_sub]
  ring

private def Obstruction (s S : Set ℂ) (v u : ℂ) (z : ℤ × ℤ) : Prop :=
  ∃ y ∈ S, y ∈ supportField s ∧ y ∉ plane v u ∧
    (v + u * grid z - y) * cj (v + u * grid z - y) ∈ rationalGrid

private theorem affine_offset (hu : u ∉ supportField s)
    (h : Filter.Frequently (Obstruction s S v u) gridFilter) :
    ∃ c ∈ supportField s, ∃ a ∈ supportField s, v = c + u * a := by
  by_cases hv : v ∈ supportField s
  · exact ⟨v, hv, 0, zero_mem _, by simp⟩
  have hc : cj v ∉ supportField s := fun h => hv (by simpa using conj_mem_supportField h)
  have hi : Complex.I ∈ supportField s := rationalGrid_le_supportField _
    (by simpa [grid] using grid_mem (0, 1))
  have ht (t : ℂ) (ht : t ∈ supportField s) :
      ¬LinearIndependent (supportField s)
        ![1, v, cj v + cj u * t, v * (cj v + cj u * t)] := by
    have hf := independent_parameters hi v u (h.mono fun z hz => by
      obtain ⟨y, _, hy, _, hr⟩ := hz
      exact dependent_of_center hy hr) (zero_mem _) ht
    simpa using hf
  have h₂ : 2 * (cj v + cj u) - cj v = cj v + cj u * (1 + 1) := by ring
  obtain ⟨a, b, he⟩ := affine_of_pencil (z := cj v + cj u) hv
    (transcendental_of_notMem hc) (by simpa using ht 0 (zero_mem _))
    (by simpa using ht 1 (one_mem _)) (by rw [h₂]; exact ht _ (add_mem (one_mem _) (one_mem _)))
  have hg := congrArg (cj) he
  simp only [map_add, map_mul, starRingEnd_self_apply] at hg
  have ha := conj_mem_supportField a.property
  have hb := sub_mem (conj_mem_supportField b.property) (one_mem _)
  have hn : cj (b : ℂ) - 1 ≠ 0 := by
    intro hb'
    rw [sub_eq_zero.mp hb', one_mul] at hg
    exact hu (by rw [add_comm (cj (a : ℂ))] at hg; rwa [add_left_cancel hg])
  refine ⟨-cj (a : ℂ) / (cj (b : ℂ) - 1), div_mem (neg_mem ha) hb,
    (cj (b : ℂ) - 1)⁻¹, inv_mem hb, ?_⟩
  field_simp
  linear_combination -hg

private theorem fixed_direction (hS : Separated S) (hu : u ≠ 0) (hn : u * cj u = n)
    (hv : v ∉ supportField s) (hf : u ∈ supportField s) :
    ¬Filter.Frequently (Obstruction s S v u) gridFilter := by
  intro h
  obtain ⟨z, ⟨y, hy, hyf, _, hyr⟩, w, ⟨x, hx, hxf, _, hxr⟩, hzw⟩ := grid_pair h
  have he : y - u * grid z = x - u * grid w := by
    apply center_unique hv
      (sub_mem hyf (mul_mem hf (rationalGrid_le_supportField s (grid_mem z))))
      (sub_mem hxf (mul_mem hf (rationalGrid_le_supportField s (grid_mem w))))
    · rw [show v - (y - u * grid z) = v + u * grid z - y by ring]
      exact rationalGrid_le_supportField _ hyr
    · rw [show v - (x - u * grid w) = v + u * grid w - x by ring]
      exact rationalGrid_le_supportField _ hxr
  have h₁ : y ∈ lattice (x - u * grid w) u := ⟨z, by dsimp; rw [← he, sub_add_cancel]⟩
  have h₂ : x ∈ lattice (x - u * grid w) u := ⟨w, sub_add_cancel _ _⟩
  obtain ⟨k, hk⟩ := lattice_distance hn h₁ h₂
  rw [hS _ hy _ hx k hk] at he
  exact hzw (grid_injective (mul_left_cancel₀ hu (sub_right_injective he)))

private theorem moving_direction (hn : u * cj u = n) (hf : u ∉ supportField s) :
    ¬Filter.Frequently (Obstruction s S v u) gridFilter := by
  intro h
  have hu : u ≠ 0 := fun he => hf (by rw [he]; exact zero_mem _)
  obtain ⟨c, hc, a, ha, he⟩ := affine_offset hf h
  have ht := miss_field (v := v) (u := u) (s := s) (fun h => hf h.2)
  have hb : Filter.Frequently (fun z =>
      c ∉ plane v u ∧ (v + u * grid z - c) * cj (v + u * grid z - c) ∈ rationalGrid)
      gridFilter := by
    apply (h.and_eventually ht).mono
    rintro z ⟨⟨y, _, hy, hp, hr⟩, hz⟩
    have hlen : (v + u * grid z - c) * cj (v + u * grid z - c) ∈ supportField s := by
      rw [he, show c + u * a + u * grid z - c = u * (a + grid z) by ring,
        map_mul, mul_mul_mul_comm, hn]
      have hg := add_mem ha (rationalGrid_le_supportField s (grid_mem z))
      exact mul_mem (intCast_mem _ _) (mul_mem hg (conj_mem_supportField hg))
    have hcy := center_unique hz hc hy hlen (rationalGrid_le_supportField _ hr)
    exact hcy.symm ▸ And.intro hp hr
  obtain ⟨_, hp, _⟩ := hb.exists
  exact (hb.mono fun z hz => hz.2) (avoid_center hu (by rw [hn]; exact intCast_mem _ _) hp)

/-- Suppose the direction is nonzero with integer squared length, and the
offset and direction do not both belong to the given support field. For a
separated set `S`, eventually in the iterated cofinite filter the grid point
is outside the field and has squared distance outside the rational grid field
from every point of `S` in the support field but outside the grid's plane. -/
public theorem avoid_supportField (hS : Separated S) (hu : u ≠ 0) (hn : u * cj u = n)
    (h : ¬(v ∈ supportField s ∧ u ∈ supportField s)) :
    Filter.Eventually (fun z => v + u * grid z ∉ supportField s ∧
      ∀ y ∈ S, y ∈ supportField s → y ∉ plane v u →
        (v + u * grid z - y) * cj (v + u * grid z - y) ∉ rationalGrid) gridFilter := by
  have hb : ¬Filter.Frequently (Obstruction s S v u) gridFilter := by
    by_cases hf : u ∈ supportField s
    · exact fixed_direction hS hu hn (fun hv => h ⟨hv, hf⟩) hf
    · exact moving_direction hn hf
  refine ((miss_field h).and (Filter.not_frequently.mp hb)).mono fun z hz =>
    ⟨hz.1, fun y hy hf hp hr => hz.2 ⟨y, hy, hf, hp, hr⟩⟩

end MathlibExt.Geometry.Steinhaus
