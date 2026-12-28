/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ConvexPosition3D.CapWitness
public import MathlibExt.Combinatorics.ConvexPosition3D.RegularPair
import MathlibExt.Combinatorics.ConvexPosition3D.WedgeProjection
import MathlibExt.Combinatorics.ConvexPosition3D.PlanarDichotomy
import Mathlib.Data.Finset.Sort

/-!
# The cap-or-convex dichotomy for a trihedral wedge

One coordinate pair misses the quadrant on a large subset. Sorting by its first coordinate
puts the projected points in the order required by the planar dichotomy.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Set
open scoped Affine
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Form" => Space →ᵃ[ℝ] ℝ

private theorem sort_by_coordinate {A : Type*} (S : Finset A) (x : A → ℝ)
    (hx : Function.Injective x) :
    ∃ e : Fin S.card ↪ A, (∀ i, e i ∈ S) ∧ StrictMono (x ∘ e) := by
  classical
  let R := S.image x
  have hR : R.card = S.card := Finset.card_image_of_injective S hx
  let t := R.orderEmbOfFin hR
  have mem (i) : ∃ a ∈ S, x a = t i := Finset.mem_image.mp (R.orderEmbOfFin_mem hR i)
  choose f hf he using mem
  have hmono : StrictMono (x ∘ f) := by simpa only [Function.comp_def, he] using t.strictMono
  exact ⟨⟨f, fun a b h ↦ hmono.injective (congrArg x h)⟩, hf, hmono⟩

/-- **Cap or convex set outside a wedge.** Let $P$ be given by three affine inequalities
$g_i\ge0$ in three-space. Suppose all secants of a finite family miss $P$, and $g_0,g_1\le
-\varepsilon$ on the family for some $\varepsilon>0$. Assume each coordinate is injective and
every pair gives nondegenerate projections of every triple. More than $\binom{a+b}{a}^3$ family
members force either an $a$-point cap protected by $P$ or $b$ points in convex position. -/
public theorem wedge_dichotomy {A : Type*} [Fintype A] (u : A → Space) (g : Fin 3 → Form)
    {ε : ℝ} (hε : 0 < ε) (hneg : ∀ a, g 0 (u a) ≤ -ε ∧ g 1 (u a) ≤ -ε)
    (hi : ∀ i, Function.Injective (g i ∘ u)) (hg : ∀ i j, i ≠ j → RegularPair u (g i) (g j))
    (hfree : ∀ x y : A, x ≠ y → ¬ ∃ t : ℝ, ∀ i, 0 ≤ g i (AffineMap.lineMap (u x) (u y) t))
    (a b : ℕ) (hsize : (a + b).choose a ^ 3 < Fintype.card A) :
    HasCap (range u) {z | ∀ i, 0 ≤ g i z} a ∨ HasConvex (range u) b := by
  obtain ⟨i, S, hS, hlines⟩ := exists_secant_free_edge_projection g u hε hneg
    (fun i _ _ h ↦ hi i (congrArg Prod.fst h)) hfree _ hsize
  obtain ⟨e, hem, hmono⟩ := sort_by_coordinate S (g i ∘ u) (hi i)
  let v := u ∘ e
  have hs : range v ⊆ range u := range_comp_subset_range ..
  have hne : i ≠ i + 1 := by fin_cases i <;> decide
  obtain h | h := protected_or_convex_of_quadrant_projection v (g i) (g (i + 1))
    {z | ∀ j, 0 ≤ g j z} (fun z hz ↦ ⟨hz _, hz _⟩) hmono (by
      intro l m n hl hm heq
      have hbad := (div_eq_div_iff (sub_ne_zero.mpr (hmono hl).ne')
        (sub_ne_zero.mpr (hmono hm).ne')).mp heq
      have hr := hg _ _ hne (e l) (e m) (e n) (e.injective.ne hl.ne)
        (e.injective.ne (hl.trans hm).ne) (e.injective.ne hm.ne)
      exact hr (by simpa only [v, Function.comp_apply, mul_comm] using hbad.symm))
    (fun x y h ↦ hlines (hem x) (hem y) (e.injective.ne h.ne)) a b hS
  · exact Or.inl (HasCap.mono h hs Subset.rfl)
  · exact Or.inr (HasConvex.mono h hs)

end MathlibExt.Combinatorics.ConvexPosition3D
