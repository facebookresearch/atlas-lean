/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Steinhaus.GridInterpolation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Avoiding a center outside a rational plane

Consider a grid with nonzero direction of rational squared length. On each
integer row the squared distance has a fixed quadratic term. Two values
determine its other coefficients. Applying this observation along both axes
shows that a center at rational squared distance frequently in the iterated
cofinite filter must belong to the rational plane of the grid.
-/

noncomputable section

namespace MathlibExt.Geometry.Steinhaus

local notation "cj" => starRingEnd ℂ
local notation "K" => rationalGrid

/-- Distinct points of a separated set have nonintegral squared distance. -/
@[expose] public def Separated (S : Set ℂ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ n : ℤ, (x - y) * cj (x - y) = n → x = y

/-- Conjugation preserves the field of rational grid coordinates. -/
public lemma conj_rationalGrid {x : ℂ} (h : x ∈ K) : cj x ∈ K := by
  obtain ⟨m, hm, a, ha⟩ := h
  exact ⟨m, hm, (a.1, -a.2), by rw [← conj_grid, ← ha, map_mul, map_natCast]⟩

/-- The squared distance between two points on a grid whose direction has
integer squared length is an integer. -/
public lemma lattice_distance {v u x y : ℂ} {n : ℤ} (hu : u * cj u = n)
    (hx : x ∈ lattice v u) (hy : y ∈ lattice v u) :
    ∃ k : ℤ, (x - y) * cj (x - y) = k := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  refine ⟨n * sqLen (a - b), ?_⟩
  dsimp only
  rw [add_sub_add_left_eq_sub, ← mul_sub, ← map_sub, map_mul, mul_mul_mul_comm, hu,
    Complex.mul_conj, normSq_grid, Complex.ofReal_intCast, Int.cast_mul]

/-- A property frequent in the iterated cofinite filter holds at two
different grid indices. -/
public lemma grid_pair {p : ℤ × ℤ → Prop} (h : Filter.Frequently p gridFilter) :
    ∃ z, p z ∧ ∃ w, p w ∧ z ≠ w := by
  rw [gridFilter, Filter.frequently_curry_iff] at h
  obtain ⟨n, hn⟩ := h.exists
  obtain ⟨a, ha, b, hb, hab⟩ := (Filter.frequently_cofinite_iff_infinite.mp hn).nontrivial
  exact ⟨(n, a), ha, (n, b), hb, fun he => hab (congrArg Prod.snd he)⟩

private lemma coefficients (a b : ℂ) (h : Filter.Frequently
    (fun n : ℤ => a + b * n + (n : ℂ) ^ 2 ∈ K) Filter.cofinite) : a ∈ K ∧ b ∈ K := by
  have hs : Filter.Frequently (fun n : ℤ => a + b * n ∈ K) Filter.cofinite := by
    refine h.mono fun n hn => ?_
    simpa using sub_mem hn (pow_mem (intCast_mem K n) 2)
  obtain ⟨m, hm, n, hn, hmn⟩ := (Filter.frequently_cofinite_iff_infinite.mp hs).nontrivial
  have hd : (m : ℂ) - n ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne hmn)
  have hb : b ∈ K := by
    have he : b = ((a + b * m) - (a + b * n)) / ((m : ℂ) - n) :=
      (eq_div_iff hd).mpr (by ring)
    rw [he]
    exact div_mem (sub_mem hm hn) (sub_mem (intCast_mem _ _) (intCast_mem _ _))
  have ha := sub_mem (show a + b * m ∈ K from hm) (mul_mem hb (intCast_mem K m))
  exact ⟨by simpa using ha, hb⟩

private theorem offset_rational (d : ℂ) (h : Filter.Frequently
    (fun z => (d + grid z) * cj (d + grid z) ∈ K) gridFilter) : d ∈ K := by
  rw [gridFilter, Filter.frequently_curry_iff] at h
  have hc := h.mono fun n hn =>
    coefficients (d * cj d + (d + cj d) * n + (n : ℂ) ^ 2) (Complex.I * (cj d - d))
      (hn.mono fun m hm => by
        have he : (d + grid (n, m)) * cj (d + grid (n, m)) =
            d * cj d + (d + cj d) * n + (n : ℂ) ^ 2 +
              Complex.I * (cj d - d) * m + (m : ℂ) ^ 2 := by
          simp [grid]
          linear_combination -((m : ℂ) ^ 2) * Complex.I_sq
        rwa [← he])
  have h₁ := (coefficients _ _ (hc.mono fun _ hn => hn.1)).2
  obtain ⟨_, _, h₂⟩ := hc.exists
  have hi : Complex.I ∈ K := by simpa [grid] using grid_mem (0, 1)
  have he : d = ((d + cj d) + Complex.I * (Complex.I * (cj d - d))) / (1 + 1) := by
    linear_combination (d - cj d) / 2 * Complex.I_sq
  rw [he]
  exact div_mem (add_mem h₁ (mul_mem hi h₂)) (add_mem (one_mem _) (one_mem _))

/-- On a grid with nonzero direction of rational squared length, the
squared distance to a fixed point outside its rational plane lies outside
the rational grid field eventually in the iterated cofinite filter. -/
public theorem avoid_center {v u y : ℂ} (hu : u ≠ 0) (hn : u * cj u ∈ K)
    (hy : y ∉ plane v u) :
    Filter.Eventually (fun z =>
      (v + u * grid z - y) * cj (v + u * grid z - y) ∉ K) gridFilter := by
  apply Filter.not_frequently.mp
  intro h
  let d := (v - y) / u
  have hd : d ∈ K := by
    apply offset_rational
    apply h.mono
    intro z hz
    have he : v + u * grid z - y = u * (d + grid z) := by
      dsimp [d]
      field_simp
      ring
    rw [he, map_mul, mul_mul_mul_comm] at hz
    have h0 := mul_ne_zero hu ((map_ne_zero (cj)).mpr hu)
    simpa [h0] using div_mem hz hn
  apply hy
  refine ⟨-d, neg_mem hd, ?_⟩
  dsimp [d]
  field_simp
  ring

end MathlibExt.Geometry.Steinhaus
