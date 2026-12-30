/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
import MathlibExt.Combinatorics.ConvexPosition3D.EdgeProjection
import MathlibExt.Combinatorics.ConvexPosition3D.ProjectedAntichain
import Mathlib.Tactic.FinCases

/-!
# Three edge projections suffice for a wedge

The projections record the values of consecutive pairs of defining functionals. An omitted
inequality is detected on the line parameter, even when the wedge is unbounded.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Set
open scoped Affine

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem exists_cyclic_pair (a : Fin 3 → ℝ → Prop)
    (h : ∃ i j, i ≠ j ∧ ¬ ∃ t, a i t ∧ a j t) :
    ∃ i, ¬ ∃ t, a i t ∧ a (i + 1) t := by
  obtain ⟨i, j, hij, h⟩ := h
  have swap : ¬ ∃ t, a j t ∧ a i t := fun ⟨t, hj, hi⟩ ↦ h ⟨t, hi, hj⟩
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact ⟨0, h⟩ | exact ⟨1, h⟩ | exact ⟨2, h⟩
    | exact ⟨0, swap⟩ | exact ⟨1, swap⟩ | exact ⟨2, swap⟩

/-- **One of three edge projections avoids all secants of a large subset.**
Let $g_0,g_1,g_2$ be affine real functionals on a real vector space, and let $u_a$ be a finite
indexed family of points whose pairwise lines miss the wedge given by $g_0,g_1,g_2\ge0$.
Suppose $g_0,g_1\le-\varepsilon$ on the family for some $\varepsilon>0$, and each projection
$u\mapsto(g_i(u),g_{i+1}(u))$ is injective on the indices (subscripts modulo three).
If there are more than $k^3$ indices, then more than $k$ of them have all pairwise lines missing
the closed positive quadrant in one common projection. -/
public theorem exists_secant_free_edge_projection {A : Type*} [Fintype A] (g : Fin 3 → E →ᵃ[ℝ] ℝ)
    (u : A → E) {ε : ℝ} (hε : 0 < ε) (hneg : ∀ a, g 0 (u a) ≤ -ε ∧ g 1 (u a) ≤ -ε)
    (hinj : ∀ i : Fin 3, Function.Injective (fun a ↦ (g i (u a), g (i + 1) (u a))))
    (hfree : ∀ x y : A, x ≠ y → ¬ ∃ t : ℝ, ∀ i, 0 ≤ g i (AffineMap.lineMap (u x) (u y) t))
    (k : ℕ) (hk : k ^ 3 < Fintype.card A) :
    ∃ i : Fin 3, ∃ S : Finset A, k < S.card ∧ (S : Set A).Pairwise fun x y ↦
      Disjoint (line[ℝ, (g i (u x), g (i + 1) (u x)), (g i (u y), g (i + 1) (u y))] :
        Set (ℝ × ℝ)) (Ici 0 ×ˢ Ici 0) := by
  let p (i : Fin 3) (a : A) := (g i (u a), g (i + 1) (u a))
  let f (i : Fin 3) : ℝ × ℝ →ᵃ[ℝ] ℝ := if i = 2 then -AffineMap.snd else -AffineMap.fst
  apply exists_large_secant_free_projection p hinj (fun _ ↦ Ici 0 ×ˢ Ici 0)
    (fun _ ↦ (convex_Ici _).prod (convex_Ici _)) f (fun _ ↦ ε) _ _ k (by simpa using hk)
  · intro x y hne
    obtain ⟨i, hi⟩ := exists_cyclic_pair (fun i t ↦ 0 ≤ g i (AffineMap.lineMap (u x) (u y) t))
      (exists_pair_of_line_misses_wedge g _ (hfree x y hne))
    refine ⟨i, Set.disjoint_left.mpr ?_⟩
    intro z hz hQ
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
    have hmap := ((g i).prod (g (i + 1))).apply_lineMap (u x) (u y) t
    apply hi
    refine ⟨t, ?_⟩
    change ((g i).prod (g (i + 1))) (AffineMap.lineMap (u x) (u y) t) ∈ Ici 0 ×ˢ Ici 0
    rwa [hmap]
  · rintro i z ⟨hz, hz'⟩
    fin_cases i <;> simp [f] <;> linarith [show 0 ≤ z.1 from hz, show 0 ≤ z.2 from hz']
  · intro i a
    fin_cases i <;> simp [f, p] <;> linarith only [(hneg a).1, (hneg a).2]

end MathlibExt.Combinatorics.ConvexPosition3D
