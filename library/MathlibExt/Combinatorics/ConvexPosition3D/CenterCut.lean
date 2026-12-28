/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# A simultaneous cut of prescribed sides through centerpoints

In dimension $d>0$ a hyperplane can pass through the first $d$ of any $d+1$ centers.
Its orientation can then put the last center on its prescribed closed side.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Set
open scoped InnerProductSpace

/-- **Prescribed weak sides for centers.** For $d>0$ let $q_0,\ldots,q_d$ be points of
$\mathbb R^d$, and mark each index lower or upper. There is a nonzero vector $v$ and a real
$b$ such that $\langle v,q_i\rangle\le b$ at each lower index and
$b\le\langle v,q_i\rangle$ at each upper index. -/
public theorem exists_oriented_center_cut {d : ℕ} (hd : 0 < d)
    (q : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (lower : Fin (d + 1) → Bool) :
    ∃ v : EuclideanSpace ℝ (Fin d), v ≠ 0 ∧ ∃ b : ℝ, ∀ i,
      if lower i then ⟪v, q i⟫_ℝ ≤ b else b ≤ ⟪v, q i⟫_ℝ := by
  let p (i : Fin d) := q i.castSucc
  let H := affineSpan ℝ (range p)
  let i₀ : Fin d := ⟨0, hd⟩
  have hH : H ≠ ⊤ := affineSpan_range_ne_top_of_card_le_finrank ℝ (by simp) p
  have hp (i : Fin d) : p i ∈ H := mem_affineSpan ℝ (mem_range_self i)
  have hdir : H.direction ≠ ⊤ := fun h ↦ hH
    ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨p i₀, hp i₀⟩).mp h)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.orthogonal_eq_bot_iff.mp hdir)
  let b := ⟪v, p i₀⟫_ℝ
  have heq (i : Fin d) : ⟪v, p i⟫_ℝ = b := by
    have h := (Submodule.mem_orthogonal' _ _).mp hv _ (H.vsub_mem_direction (hp i) (hp i₀))
    exact sub_eq_zero.mp (by simpa [inner_sub_right, b] using h)
  have orient (w : EuclideanSpace ℝ (Fin d)) (hw : w ≠ 0) (c : ℝ)
      (hfirst : ∀ i, ⟪w, p i⟫_ℝ = c)
      (hlast : if lower (Fin.last d) then ⟪w, q (Fin.last d)⟫_ℝ ≤ c
        else c ≤ ⟪w, q (Fin.last d)⟫_ℝ) :
      ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ ∃ t : ℝ, ∀ i,
        if lower i then ⟪u, q i⟫_ℝ ≤ t else t ≤ ⟪u, q i⟫_ℝ := by
    refine ⟨w, hw, c, fun i ↦ Fin.lastCases hlast (fun j ↦ ?_) i⟩
    change if lower j.castSucc then ⟪w, p j⟫_ℝ ≤ c else c ≤ ⟪w, p j⟫_ℝ
    simp [hfirst]
  by_cases h : if lower (Fin.last d) then ⟪v, q (Fin.last d)⟫_ℝ ≤ b else b ≤ ⟪v, q (Fin.last d)⟫_ℝ
  · exact orient v hv0 b heq h
  · apply orient (-v) (neg_ne_zero.mpr hv0) (-b) (fun i ↦ by simp [heq])
    cases hb : lower (Fin.last d) <;> simp_all [inner_neg_left, le_of_lt]

end MathlibExt.Combinatorics.ConvexPosition3D
