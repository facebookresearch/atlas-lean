/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# The Newton–Gauss line

The three diagonals of a complete quadrilateral join intersection points that share no line.
Their midpoints lie on a line and are pairwise distinct. We use affine coordinates relative to
three noncollinear intersection points. This proof does not use the metric of the plane.

See K. S. Kedlaya, *Geometry Unbound*, §8.4, Problem 2, and R. A. Johnson, *Modern Geometry*,
§§89–91.
-/

public section

open scoped BigOperators

namespace MathlibExt.Geometry

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma two_coords {u v : V} (h : LinearIndependent ℝ ![u, v]) {a b c d : ℝ}
    (he : a • u + b • v = c • u + d • v) : a = c ∧ b = d := by
  have hs : ∑ i : Fin 2, (![a, b] : Fin 2 → ℝ) i • (![u, v] : Fin 2 → V) i =
      ∑ i : Fin 2, (![c, d] : Fin 2 → ℝ) i • (![u, v] : Fin 2 → V) i := by
    simpa [Fin.sum_univ_two] using he
  exact ⟨h.eq_coords_of_eq hs 0, h.eq_coords_of_eq hs 1⟩

private lemma two_vsubs {A B C : V} (h : AffineIndependent ℝ ![A, B, C]) :
    LinearIndependent ℝ ![B - A, C - A] := by
  let e (i : Fin 2) : {j : Fin 3 // j ≠ 0} := ⟨i.succ, Fin.succ_ne_zero i⟩
  have he : Function.Injective e := by
    intro i j h
    exact Fin.succ_inj.mp (congrArg Subtype.val h)
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ ![A, B, C] (0 : Fin 3)).mp h
  convert hli.comp e he using 1
  funext i
  fin_cases i <;> rfl

private lemma midpoint_module (p q : V) : midpoint ℝ p q = (1 / 2 : ℝ) • (p + q) := by
  rw [midpoint_eq_smul_add, invOf_eq_inv, one_div]

/-- The incidence form of the Newton–Gauss theorem. The four lines are spanned by
`A,B`, `A,C`, `B,C`, and `X,Y`; the additional points on the first three lines are `X,Y,Z`
respectively, and `Z` also lies on the fourth line. For distinct intersection points and a
noncollinear triangle `A,B,C`, the three opposite-pair midpoints are distinct and collinear. -/
lemma newton_gauss_line_of_incidence {A B C X Y Z : V}
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hDistinct : Function.Injective (![A, B, C, X, Y, Z] : Fin 6 → V))
    (hX : X ∈ affineSpan ℝ ({A, B} : Set V)) (hY : Y ∈ affineSpan ℝ ({A, C} : Set V))
    (hZ : Z ∈ affineSpan ℝ ({B, C} : Set V)) (hXYZ : Z ∈ affineSpan ℝ ({X, Y} : Set V)) :
    let m₁ := midpoint ℝ A Z
    let m₂ := midpoint ℝ B Y
    let m₃ := midpoint ℝ X C
    m₁ ≠ m₂ ∧ m₁ ≠ m₃ ∧ m₂ ≠ m₃ ∧ Collinear ℝ ({m₁, m₂, m₃} : Set V) := by
  intro m₁ m₂ m₃
  obtain ⟨x, hx⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hX
  obtain ⟨y, hy⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hY
  obtain ⟨z, hz⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hZ
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hXYZ
  have hx₀ : x ≠ 0 := by
    intro h
    rw [h, AffineMap.lineMap_apply_zero] at hx
    exact (by decide : (0 : Fin 6) ≠ 3) (@hDistinct 0 3 hx)
  have hx₁ : x ≠ 1 := by
    intro h
    rw [h, AffineMap.lineMap_apply_one] at hx
    exact (by decide : (1 : Fin 6) ≠ 3) (@hDistinct 1 3 hx)
  have hy₀ : y ≠ 0 := by
    intro h
    rw [h, AffineMap.lineMap_apply_zero] at hy
    exact (by decide : (0 : Fin 6) ≠ 4) (@hDistinct 0 4 hy)
  let u := B - A
  let v := C - A
  have hli : LinearIndependent ℝ ![u, v] := two_vsubs hABC
  have hX' : X = A + x • u := by rw [← hx, AffineMap.lineMap_apply_module', add_comm]
  have hY' : Y = A + y • v := by rw [← hy, AffineMap.lineMap_apply_module', add_comm]
  have hZ' : Z = A + (1 - z) • u + z • v := by
    rw [← hz, AffineMap.lineMap_apply_module]
    dsimp [u, v]
    module
  have hc : ((1 - t) * x) • u + (t * y) • v = (1 - z) • u + z • v := by
    calc
      _ = AffineMap.lineMap X Y t - A := by
        rw [AffineMap.lineMap_apply_module, hX', hY']
        module
      _ = _ := by rw [ht, hZ']; module
  obtain ⟨hc₁, hc₂⟩ := two_coords hli hc
  have hsum : (1 - t) * x + t * y = 1 := by linarith only [hc₁, hc₂]
  have hxy : x - y ≠ 0 := by
    intro h
    have he : x = y := sub_eq_zero.mp h
    apply hx₁
    rw [← he] at hsum
    linarith only [hsum]
  have hleft : x - 1 = t * (x - y) := by linarith only [hsum]
  have hright : 1 - y = (1 - t) * (x - y) := by linarith only [hsum]
  let k := -y / (x - y)
  have hkxy : k * (x - y) = -y := div_mul_cancel₀ _ hxy
  have hk₀ : k ≠ 0 := div_ne_zero (neg_ne_zero.mpr hy₀) hxy
  have hk₁ : k ≠ 1 := by
    intro h
    rw [h, one_mul] at hkxy
    exact hx₀ (by linarith only [hkxy])
  have h32 : m₃ - m₂ = ((x - 1) / 2) • u + ((1 - y) / 2) • v := by
    simp only [m₃, m₂, midpoint_module, hX', hY']
    dsimp [u, v]
    module
  have h12 : m₁ - m₂ = (-z / 2) • u + ((z - y) / 2) • v := by
    simp only [m₁, m₂, midpoint_module, hZ', hY']
    dsimp [u, v]
    module
  have ha : -z / 2 = k * ((x - 1) / 2) := by
    rw [hleft, ← hc₂]
    linear_combination -(t / 2) * hkxy
  have hb : (z - y) / 2 = k * ((1 - y) / 2) := by
    rw [hright, ← hc₂]
    linear_combination -((1 - t) / 2) * hkxy
  have hrel : m₁ - m₂ = k • (m₃ - m₂) := by
    rw [h12, h32, smul_add, ← mul_smul, ← mul_smul, ← ha, ← hb]
  have hne : m₃ - m₂ ≠ 0 := by
    intro h
    have hzero : ((x - 1) / 2) • u + ((1 - y) / 2) • v = (0 : ℝ) • u + (0 : ℝ) • v := by
      simpa only [zero_smul, add_zero, ← h32] using h
    exact hx₁ (by linarith only [(two_coords hli hzero).1])
  refine ⟨?_, ?_, (sub_ne_zero.mp hne).symm, ?_⟩
  · intro he
    rw [he, sub_self] at hrel
    exact (smul_ne_zero hk₀ hne) hrel.symm
  · intro he
    rw [he] at hrel
    have hzero : (k - 1) • (m₃ - m₂) = 0 := by
      rw [sub_smul, one_smul, ← hrel, sub_self]
    exact (smul_ne_zero (sub_ne_zero.mpr hk₁) hne) hzero
  · apply collinear_insert_of_mem_affineSpan_pair
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨k, ?_⟩
    rw [AffineMap.lineMap_apply_module', ← hrel, sub_add_cancel]

private lemma affineSpan_pair_eq_line [FiniteDimensional ℝ V] {S : AffineSubspace ℝ V}
    (hS : Module.finrank ℝ S.direction = 1) {p q : V} (hp : p ∈ S) (hq : q ∈ S)
    (hne : p ≠ q) : affineSpan ℝ ({p, q} : Set V) = S := by
  have hr : Set.range (![p, q] : Fin 2 → V) = ({p, q} : Set V) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hsub : affineSpan ℝ ({p, q} : Set V) ≤ S := by
    rw [affineSpan_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hp, hq⟩
  rw [← hr] at hsub ⊢
  exact (affineIndependent_of_ne ℝ hne).affineSpan_eq_of_le_of_card_eq_finrank_add_one
    hsub (by simp [hS])

private def firstLine : Fin 6 → Fin 4 := ![0, 0, 1, 0, 1, 2]
private def secondLine : Fin 6 → Fin 4 := ![1, 2, 2, 3, 3, 3]

/-- **Newton–Gauss line.** Take four affine lines in the Euclidean plane, numbered `0` to `3`.
For each `i < j`, the point `p i j` belongs to both lines (so each pair intersects), and no
three of the lines share a point. The six intersections are distinct, and the midpoints of
`p 0 1` with `p 2 3`, `p 1 2` with `p 0 3`, and `p 1 3` with `p 0 2` are pairwise distinct
and collinear. Those pairs are the three diagonals, since their endpoints share no line. -/
lemma newton_gauss_line
    (L : Fin 4 → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (p : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 2))
    (hline : ∀ i, Module.finrank ℝ (L i).direction = 1)
    (hinc : ∀ i j, i < j → p i j ∈ L i ∧ p i j ∈ L j)
    (hno3 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ P, P ∈ L i → P ∈ L j → P ∉ L k) :
    let q : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
      ![p 0 1, p 0 2, p 1 2, p 0 3, p 1 3, p 2 3]
    let m₁ := midpoint ℝ (p 0 1) (p 2 3)
    let m₂ := midpoint ℝ (p 0 2) (p 1 3)
    let m₃ := midpoint ℝ (p 0 3) (p 1 2)
    Function.Injective q ∧ m₁ ≠ m₂ ∧ m₁ ≠ m₃ ∧ m₂ ≠ m₃ ∧
      Collinear ℝ ({m₁, m₂, m₃} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro q m₁ m₂ m₃
  have horder : ∀ j : Fin 6, firstLine j < secondLine j := by decide
  have htab (j : Fin 6) : p (firstLine j) (secondLine j) = q j := by
    fin_cases j <;> rfl
  have hmem (j : Fin 6) : q j ∈ L (firstLine j) ∧ q j ∈ L (secondLine j) := by
    rw [← htab j]
    exact hinc _ _ (horder j)
  have hsep : ∀ i j : Fin 6, i ≠ j → ∃ k : Fin 4,
      k ≠ firstLine i ∧ k ≠ secondLine i ∧ (k = firstLine j ∨ k = secondLine j) := by
    decide
  have hdist : Function.Injective q := by
    intro i j h
    by_contra hij
    obtain ⟨k, hk₁, hk₂, hk⟩ := hsep i j hij
    have hw : q j ∈ L k := by
      rcases hk with rfl | rfl
      · exact (hmem j).1
      · exact (hmem j).2
    exact hno3 _ _ k (ne_of_lt (horder i)) hk₁.symm hk₂.symm _
      (hmem i).1 (hmem i).2 (h.symm ▸ hw)
  have hne (i j : Fin 6) (h : i ≠ j) : q i ≠ q j := fun e => h (hdist e)
  have h01 := hinc 0 1 (by decide)
  have h02 := hinc 0 2 (by decide)
  have h12 := hinc 1 2 (by decide)
  have h03 := hinc 0 3 (by decide)
  have h13 := hinc 1 3 (by decide)
  have h23 := hinc 2 3 (by decide)
  have hABC : AffineIndependent ℝ ![p 0 1, p 0 2, p 1 2] :=
    affineIndependent_of_ne_of_mem_of_mem_of_notMem (hne 0 1 (by decide)) h01.1 h02.1
      (hno3 1 2 0 (by decide) (by decide) (by decide) _ h12.1 h12.2)
  have hspan₁ := affineSpan_pair_eq_line (hline 0) h01.1 h02.1 (hne 0 1 (by decide))
  have hspan₂ := affineSpan_pair_eq_line (hline 1) h01.2 h12.1 (hne 0 2 (by decide))
  have hspan₃ := affineSpan_pair_eq_line (hline 2) h02.2 h12.2 (hne 1 2 (by decide))
  have hspan₄ := affineSpan_pair_eq_line (hline 3) h03.2 h13.2 (hne 3 4 (by decide))
  exact ⟨hdist, newton_gauss_line_of_incidence hABC hdist (hspan₁ ▸ h03.1)
    (hspan₂ ▸ h13.1) (hspan₃ ▸ h23.1) (hspan₄ ▸ h23.2)⟩

end MathlibExt.Geometry
