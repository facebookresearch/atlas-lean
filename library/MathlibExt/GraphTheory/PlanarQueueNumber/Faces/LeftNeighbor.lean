/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions adapted from the following files in this repository:
`library/CSLibExt/Complexity/NPComplete/FlipDistancePointSetTriangulation/Internal/Geometry.lean`
Copyright (c) Meta Platforms, Inc. and affiliates. Licensed under the repository LICENSE.
-/

module

public import MathlibExt.GraphTheory.PlanarQueueNumber.Faces.VisibilityCone

/-! # A neighbor on a populated side of a line -/

@[expose] public section

namespace PlanarQueueNumber.Geometry.Faces

open Set

/-- **Existence of a left neighbor.** In a maximal general-position drawing, if any vertex is
strictly left of an oriented line through two labels, the first label has a neighbor strictly to
the left. -/
public theorem exists_left_neighbor {V : Type*} [Finite V] {pts : V → ℝ × ℝ}
    (hgp : GeneralPosition pts) {T : SimpleGraph V}
    (hT : Maximal (EdgeCompatible pts) T) {a b p₀ : V} (hp₀ : 0 < Orient pts a b p₀) :
    ∃ c : V, T.Adj a c ∧ 0 < Orient pts a b c := by
  let finiteV : Fintype V := Fintype.ofFinite V
  by_cases hap : T.Adj a p₀
  · exact ⟨p₀, hap, hp₀⟩
  · have hne : a ≠ p₀ := by rintro rfl; simp [Orient, cross] at hp₀
    obtain ⟨u, v, huv, hcr, ht0, ht1, hquv, hnoaq⟩ := exists_min_crossing_edge hgp hT hne hap
    set t := crossParam (pts a) (pts p₀) (pts u) (pts v)
    let q := (1 - t) • pts a + t • pts p₀
    let H : Set (ℝ × ℝ) := {x | 0 < cross (pts b - pts a) (x - pts a)}
    have hHconv : Convex ℝ H := by
      intro x hx y hy r s hr hs hrs
      change 0 < cross (pts b - pts a) (x - pts a) at hx
      change 0 < cross (pts b - pts a) (y - pts a) at hy
      change 0 < cross (pts b - pts a) (r • x + s • y - pts a)
      have haff : cross (pts b - pts a) (r • x + s • y - pts a) =
          r * cross (pts b - pts a) (x - pts a) + s * cross (pts b - pts a) (y - pts a) := by
        have hs' : s = 1 - r := by linarith
        simp only [hs', cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [haff]
      rcases eq_or_lt_of_le hr with rfl | hr'
      · have hs1 : s = 1 := by linarith
        subst hs1; linarith
      · nlinarith
    have hHcone : ∀ x ∈ H, ∀ r : ℝ, 0 < r → pts a + r • (x - pts a) ∈ H := by
      intro x hx r hr
      change 0 < cross (pts b - pts a) (x - pts a) at hx
      change 0 < cross (pts b - pts a) (pts a + r • (x - pts a) - pts a)
      have hlin : cross (pts b - pts a) (pts a + r • (x - pts a) - pts a) =
          r * cross (pts b - pts a) (x - pts a) := by
        simp only [cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hlin]; exact mul_pos hr hx
    have hqH : q ∈ H := by
      have : q = pts a + t • (pts p₀ - pts a) := by
        dsimp only [q]; apply Prod.ext <;> simp <;> ring
      rw [this]; exact hHcone (pts p₀) hp₀ t ht0
    have hex_uv : ∃ p : V, (p = u ∨ p = v) ∧ pts p ∈ H := by
      obtain ⟨α, β, hα, hβ, hαβ, hqc⟩ := hquv
      have haff : cross (pts b - pts a) (q - pts a) =
          α * cross (pts b - pts a) (pts u - pts a) +
            β * cross (pts b - pts a) (pts v - pts a) := by
        have hα' : α = 1 - β := by linarith
        dsimp only [q]
        rw [← hqc, hα']
        simp only [cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      by_contra hnone
      push Not at hnone
      have hu : cross (pts b - pts a) (pts u - pts a) ≤ 0 := not_lt.mp (hnone u (Or.inl rfl))
      have hv : cross (pts b - pts a) (pts v - pts a) ≤ 0 := not_lt.mp (hnone v (Or.inr rfl))
      have hqpos : 0 < cross (pts b - pts a) (q - pts a) := hqH
      nlinarith
    obtain ⟨p, hpuv, hpH⟩ := hex_uv
    have hcross : cross (q - pts a) (pts p - pts a) ≠ 0 := by
      have hce : cross (q - pts a) (pts p - pts a) = t * Orient pts a p₀ p := by
        dsimp only [q, Orient, cross]
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hce]
      have ho : Orient pts a p₀ p ≠ 0 := by
        rcases hpuv with rfl | rfl
        · rcases hcr.2 with ⟨h', _⟩ | ⟨h', _⟩ <;> linarith
        · rcases hcr.2 with ⟨_, h'⟩ | ⟨_, h'⟩ <;> linarith
      exact mul_ne_zero ht0.ne' ho
    exact exists_adj_in_cone hgp hT a H hHconv hHcone _ p u v q huv hpuv hpH hqH hcross hquv
      hnoaq rfl

end PlanarQueueNumber.Geometry.Faces
