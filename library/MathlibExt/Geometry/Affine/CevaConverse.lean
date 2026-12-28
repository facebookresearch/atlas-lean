/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.AffineSpace.Ceva

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The converse of Ceva's theorem

Three cevians satisfying the product condition either meet at a point or are pairwise parallel.
A single triple of homogeneous barycentric weights gives the two cases: if its sum is nonzero,
normalize to obtain the common point; if its sum is zero, the weighted displacement gives a common
direction. No metric on the affine space is used.

* Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, Theorem 5.1.1, p. 41.
-/

open scoped Affine BigOperators
open AffineSubspace

namespace Affine.Triangle

variable {k V P : Type*} [Field k] [AddCommGroup V] [Module k V] [AffineSpace V P]

private theorem lineMap_vsub_eq (a b p : P) (r : k) :
    AffineMap.lineMap a b r -ᵥ p = (1 - r) • (a -ᵥ p) + r • (b -ᵥ p) := by
  have h : b -ᵥ a = (b -ᵥ p) - (a -ᵥ p) := eq_sub_of_add_eq (vsub_add_vsub_cancel b a p)
  rw [AffineMap.lineMap_apply, vadd_vsub_assoc, h]
  module

private theorem sum_eq_cyclic (w : Fin 3 → k) (i : Fin 3) :
    (∑ j, w j) = w i + (w (i + 1) + w (i + 2)) := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · change w 0 + w 1 + w 2 = w 0 + (w 1 + w 2)
    ring
  · change w 0 + w 1 + w 2 = w 1 + (w 2 + w 0)
    ring
  · change w 0 + w 1 + w 2 = w 2 + (w 0 + w 1)
    ring

private theorem cevian_weightedVSub (t : Triangle k P) (w r : Fin 3 → k) (i : Fin 3)
    (h : (w (i + 1) + w (i + 2)) * r i = w (i + 2)) :
    Finset.univ.weightedVSubOfPoint t.points (t.points i) w =
      (w (i + 1) + w (i + 2)) •
        (AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i) -ᵥ t.points i) := by
  have h' : (w (i + 1) + w (i + 2)) * (1 - r i) = w (i + 1) := by
    rw [mul_sub, mul_one, h, add_sub_cancel_right]
  rw [lineMap_vsub_eq, smul_add, smul_smul, smul_smul, h', h,
    Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
  fin_cases i
  · change w 0 • (t.points 0 -ᵥ t.points 0) + w 1 • (t.points 1 -ᵥ t.points 0) +
        w 2 • (t.points 2 -ᵥ t.points 0) = _
    simp
  · change _ + w 1 • (t.points 1 -ᵥ t.points 1) + _ =
      w 2 • (t.points 2 -ᵥ t.points 1) + w 0 • (t.points 0 -ᵥ t.points 1)
    simp [add_comm]
  · change _ + _ + w 2 • (t.points 2 -ᵥ t.points 2) =
      w 0 • (t.points 0 -ᵥ t.points 2) + w 1 • (t.points 1 -ᵥ t.points 2)
    simp

private theorem exists_cevian_weights (r : Fin 3 → k) (hr0 : ∀ i, r i ≠ 0)
    (hr1 : ∀ i, r i ≠ 1) (hprod : ∏ i, r i = ∏ i, (1 - r i)) :
    ∃ w : Fin 3 → k, (∀ i, w i ≠ 0) ∧
      ∀ i, (w (i + 1) + w (i + 2)) * r i = w (i + 2) := by
  let w : Fin 3 → k := ![r 1 * (1 - r 2), r 1 * r 2, (1 - r 1) * (1 - r 2)]
  have hd (i : Fin 3) : 1 - r i ≠ 0 := sub_ne_zero.mpr (hr1 i).symm
  refine ⟨w, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact mul_ne_zero (hr0 1) (hd 2)
    · exact mul_ne_zero (hr0 1) (hr0 2)
    · exact mul_ne_zero (hd 1) (hd 2)
  · intro i
    rw [Fin.prod_univ_three, Fin.prod_univ_three] at hprod
    fin_cases i
    · change (r 1 * r 2 + (1 - r 1) * (1 - r 2)) * r 0 = (1 - r 1) * (1 - r 2)
      linear_combination hprod
    · change ((1 - r 1) * (1 - r 2) + r 1 * (1 - r 2)) * r 1 = r 1 * (1 - r 2)
      ring
    · change (r 1 * (1 - r 2) + r 1 * r 2) * r 2 = r 1 * r 2
      ring

/-- **An affine combination on a cevian.** Let `t` be a triangle in an affine space over a
field, and let `u` be weights on its vertices with sum `1`. For a vertex index `i` and a
parameter `r`, let `d` be the point `AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) r`
of the line through the other two vertices. If `(u (i + 1) + u (i + 2)) * r = u (i + 2)`, then
the affine combination of the vertices with weights `u` lies on the line through `t.points i`
and `d`. -/
public theorem affineCombination_mem_line_lineMap (t : Triangle k P) (u : Fin 3 → k) (r : k)
    (i : Fin 3) (hu : ∑ j, u j = 1) (hside : (u (i + 1) + u (i + 2)) * r = u (i + 2)) :
    Finset.univ.affineCombination k t.points u ∈
      line[k, t.points i, AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) r] := by
  rw [Finset.univ.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one u t.points hu
    (t.points i), cevian_weightedVSub t u (fun _ => r) i hside]
  exact smul_vsub_vadd_mem_affineSpan_pair _ _ _

/-- A weight triple compatible with the three side parameters and with nonzero sum
normalizes to an affine combination lying in all three cevians. -/
public theorem exists_mem_cevians_of_weights (t : Triangle k P) (r w : Fin 3 → k)
    (hside : ∀ i, (w (i + 1) + w (i + 2)) * r i = w (i + 2)) (hs : (∑ i, w i) ≠ 0) :
    let d i := AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)
    ∃ q : P, ∀ i, q ∈ line[k, t.points i, d i] := by
  let s := ∑ i, w i
  let u (i : Fin 3) := w i / s
  have hu : ∑ i, u i = 1 := by
    simp only [u, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hs
  have huside (i : Fin 3) : (u (i + 1) + u (i + 2)) * r i = u (i + 2) := by
    simp only [u, ← add_div, div_mul_eq_mul_div, hside]
  exact ⟨Finset.univ.affineCombination k t.points u,
    fun i => affineCombination_mem_line_lineMap t u (r i) i hu (huside i)⟩

/-- A weight triple compatible with the three side parameters, with all weights nonzero
and total weight zero, gives a common direction for the cevians. -/
public theorem pairwise_parallel_cevians_of_weights (t : Triangle k P) (r w : Fin 3 → k)
    (hw : ∀ i, w i ≠ 0) (hside : ∀ i, (w (i + 1) + w (i + 2)) * r i = w (i + 2))
    (hs : (∑ i, w i) = 0) :
    let d i := AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)
    Pairwise (fun i j => (line[k, t.points i, d i]).Parallel (line[k, t.points j, d j])) := by
  let d (i : Fin 3) := AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)
  let z (i : Fin 3) := w (i + 1) + w (i + 2)
  have hz (i : Fin 3) : z i ≠ 0 := by
    have h := (sum_eq_cyclic w i).symm.trans hs
    change w i + z i = 0 at h
    intro h0
    exact hw i (by simpa [h0] using h)
  let v := Finset.univ.weightedVSubOfPoint t.points (t.points 0) w
  have hv (i : Fin 3) : v = z i • (d i -ᵥ t.points i) := by
    exact (Finset.univ.weightedVSubOfPoint_eq_of_sum_eq_zero w t.points hs _ _).trans
      (cevian_weightedVSub t w r i (hside i))
  change Pairwise (fun i j => (line[k, t.points i, d i]).Parallel (line[k, t.points j, d j]))
  intro i j _
  apply affineSpan_pair_parallel_iff_exists_unit_smul'.mpr
  refine ⟨Units.mk0 (z i / z j) (div_ne_zero (hz i) (hz j)), ?_⟩
  change (z i / z j) • (d i -ᵥ t.points i) = d j -ᵥ t.points j
  calc
    _ = (z j)⁻¹ • (z i • (d i -ᵥ t.points i)) := by
      rw [smul_smul, div_eq_mul_inv, mul_comm]
    _ = (z j)⁻¹ • (z j • (d j -ᵥ t.points j)) := by rw [← hv i, hv j]
    _ = _ := by rw [smul_smul, inv_mul_cancel₀ (hz j), one_smul]

/-- **Ceva's converse, in terms of side parameters.** For a triangle, choose a point on each
opposite side line by `lineMap` with parameter `r i` different from both endpoints' parameters.
If the product of the `r i` equals the product of the `1 - r i`, the cevians have a common point
or are pairwise parallel. This statement works in an affine space over any field. -/
public theorem ceva_converse_of_prod_eq (t : Triangle k P) (r : Fin 3 → k)
    (hr0 : ∀ i, r i ≠ 0) (hr1 : ∀ i, r i ≠ 1) (hprod : ∏ i, r i = ∏ i, (1 - r i)) :
    let d i := AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)
    (∃ q : P, ∀ i, q ∈ line[k, t.points i, d i]) ∨
      Pairwise (fun i j => (line[k, t.points i, d i]).Parallel (line[k, t.points j, d j])) := by
  obtain ⟨w, hw, hside⟩ := exists_cevian_weights r hr0 hr1 hprod
  by_cases hs : (∑ i, w i) = 0
  · exact Or.inr (pairwise_parallel_cevians_of_weights t r w hw hside hs)
  · exact Or.inl (exists_mem_cevians_of_weights t r w hside hs)


/-- **Converse of Ceva's theorem.** For `r i ≠ 1`, the signed ratio on the opposite side from
`t.points (i + 1)` through the chosen point to `t.points (i + 2)` is `r i / (1 - r i)`.
If the three signed ratios multiply to one, the cevians are concurrent or pairwise parallel. -/
public theorem ceva_converse (t : Triangle k P) (r : Fin 3 → k) (hr1 : ∀ i, r i ≠ 1)
    (h : ∏ i, r i / (1 - r i) = 1) :
    let d i := AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)
    (∃ q : P, ∀ i, q ∈ line[k, t.points i, d i]) ∨
      Pairwise (fun i j => (line[k, t.points i, d i]).Parallel (line[k, t.points j, d j])) := by
  rw [Finset.prod_div_distrib] at h
  have hd : ∏ i, (1 - r i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hr1 i).symm
  have heq : ∏ i, r i = ∏ i, (1 - r i) := by simpa using (div_eq_iff hd).mp h
  have hn : ∏ i, r i ≠ 0 := by rwa [heq]
  exact ceva_converse_of_prod_eq t r (fun i => (Finset.prod_ne_zero_iff.mp hn) i (by simp)) hr1 heq

/-- **Converse of Ceva's theorem with signed ratios.** Each `d i` lies on the side line from
`t.points (i + 1)` to `t.points (i + 2)`, but is not the latter vertex. Its signed ratio `ρ i`
is specified by the vector equality in `hρ`. If the ratios multiply to one, the cevians
through `t.points i` and `d i` are concurrent or pairwise parallel. -/
public theorem ceva_converse_of_signed_ratios (t : Triangle k P) (d : Fin 3 → P) (ρ : Fin 3 → k)
    (hd : ∀ i, d i ∈ line[k, t.points (i + 1), t.points (i + 2)])
    (hne : ∀ i, d i ≠ t.points (i + 2))
    (hρ : ∀ i, d i -ᵥ t.points (i + 1) = ρ i • (t.points (i + 2) -ᵥ d i))
    (hprod : ∏ i, ρ i = 1) :
    (∃ q : P, ∀ i, q ∈ line[k, t.points i, d i]) ∨
      Pairwise (fun i j => (line[k, t.points i, d i]).Parallel (line[k, t.points j, d j])) := by
  choose r hr using fun i => mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hd i)
  have hr1 (i : Fin 3) : r i ≠ 1 := by
    intro h
    exact hne i (by simpa [h] using (hr i).symm)
  have hrho (i : Fin 3) : r i / (1 - r i) = ρ i := by
    have hij : i + 2 ≠ i + 1 := by fin_cases i <;> decide
    have hv : t.points (i + 2) -ᵥ t.points (i + 1) ≠ (0 : V) :=
      vsub_ne_zero.mpr (t.independent.injective.ne hij)
    have hu := hρ i
    rw [← hr i, AffineMap.lineMap_vsub_left, AffineMap.right_vsub_lineMap, smul_smul] at hu
    have hz : (r i - ρ i * (1 - r i)) • (t.points (i + 2) -ᵥ t.points (i + 1)) = 0 := by
      rw [sub_smul, hu, sub_self]
    exact (div_eq_iff (sub_ne_zero.mpr (hr1 i).symm)).mpr
      (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hv))
  have h := ceva_converse t r hr1 (by simpa only [hrho] using hprod)
  simpa only [hr] using h

private theorem eq_of_mem_two_side_lines (t : Triangle k P) {i j l : Fin 3}
    (hil : i ≠ l) {q : P}
    (h₁ : q ∈ line[k, t.points i, t.points j]) (h₂ : q ∈ line[k, t.points j, t.points l]) :
    q = t.points j := by
  have hs : ({i, j} : Set (Fin 3)) ∩ {j, l} = {j} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    grind
  have hm : q ∈ affineSpan k (t.points '' (({i, j} : Set (Fin 3)) ∩ {j, l})) := by
    rw [← t.independent.inf_affineSpan_eq_affineSpan_inter]
    change (q ∈ affineSpan k (t.points '' {i, j})) ∧ (q ∈ affineSpan k (t.points '' {j, l}))
    exact ⟨by simpa only [Set.image_insert_eq, Set.image_singleton] using h₁,
      by simpa only [Set.image_insert_eq, Set.image_singleton] using h₂⟩
  rwa [hs, Set.image_singleton, mem_affineSpan_singleton] at hm

/-- For opposite side points different from the vertices, the parallel cevians of a triangle
are disjoint, so the parallel case does not describe coincident lines. -/
public theorem pairwise_disjoint_cevians_of_parallel (t : Triangle k P) (r : Fin 3 → k)
    (hr0 : ∀ i, r i ≠ 0) (hr1 : ∀ i, r i ≠ 1) :
    let d i := AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)
    Pairwise (fun i j => (line[k, t.points i, d i]).Parallel (line[k, t.points j, d j])) →
      Pairwise (fun i j => Disjoint (line[k, t.points i, d i] : Set P)
        (line[k, t.points j, d j] : Set P)) := by
  let d (i : Fin 3) := AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)
  let L (i : Fin 3) := line[k, t.points i, d i]
  change Pairwise (fun i j => (L i).Parallel (L j)) →
    Pairwise (fun i j => Disjoint (L i : Set P) (L j : Set P))
  intro hpar i j hij
  apply Set.disjoint_left.mpr
  intro q hqᵢ hqⱼ
  have hL : L i = L j := (eq_iff_direction_eq_of_mem hqᵢ hqⱼ).2 (hpar hij).direction_eq
  have hp : t.points j ∈ L i := by rw [hL]; exact left_mem_affineSpan_pair _ _ _
  have he : line[k, t.points i, t.points j] = L i :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair _ _ _) hp
      (t.independent.injective.ne hij)
  have hd : d i ∈ line[k, t.points i, t.points j] := by
    rw [he]
    exact right_mem_affineSpan_pair _ _ _
  have hside : d i ∈ line[k, t.points (i + 1), t.points (i + 2)] :=
    AffineMap.lineMap_mem_affineSpan_pair _ _ _
  have hnext : ∀ i : Fin 3, i ≠ i + 1 := by decide
  have hprev : ∀ i : Fin 3, i ≠ i + 2 := by decide
  have h12 : ∀ i : Fin 3, i + 1 ≠ i + 2 := by decide
  have hcases : ∀ i j : Fin 3, i ≠ j → j = i + 1 ∨ j = i + 2 := by decide
  rcases hcases i j hij with rfl | rfl
  · have h := eq_of_mem_two_side_lines t (hprev i) hd hside
    exact hr0 i ((AffineMap.lineMap_eq_left_iff.mp h).resolve_left
      (t.independent.injective.ne (h12 i)))
  · rw [affineSpan_pair_comm] at hside
    have h := eq_of_mem_two_side_lines t (hnext i) hd hside
    exact hr1 i ((AffineMap.lineMap_eq_right_iff.mp h).resolve_left
      (t.independent.injective.ne (h12 i)))

end Affine.Triangle
