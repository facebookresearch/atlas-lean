/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ConvexPosition3D.RegularPair
import MathlibExt.Combinatorics.ConvexPosition3D.PerturbNormal
import Mathlib.Tactic.FinCases

/-!
# Simultaneous generic choice of three separators

Choose one normal at a time. Each previous coordinate turns the noncollinearity requirement for
a triple into one linear exclusion for the new normal.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Set
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Form" => Space →ᵃ[ℝ] ℝ

private theorem choose_coordinate {A I : Type*} [Finite A] [Finite I] (u : A → Space)
    (hu : Function.Injective u) (hg : IsGeneralPosition ℝ 3 u) (F : Form) (P : Finset Space)
    (H : I → Form) (hH : ∀ l, Function.Injective (H l ∘ u)) :
    ∃ G : Form, (∀ x ∈ P, (0 < F x → 0 < G x) ∧ (F x < 0 → G x < 0)) ∧
      Function.Injective (G ∘ u) ∧ ∀ l, RegularPair u (H l) G := by
  classical
  let diff (p : A × A) := u p.2 - u p.1
  let turn (p : I × A × A × A) :=
    let (l, i, j, k) := p
    (H l (u j) - H l (u i)) • (u k - u j) - (H l (u k) - H l (u j)) • (u j - u i)
  let W := (finite_range diff).toFinset ∪ (finite_range turn).toFinset
  obtain ⟨v, _, hsign, hw⟩ := exists_perturbed_normal F P W zero_lt_one
  let G := F + ((innerₛₗ ℝ) v).toAffineMap
  have sub (x y : Space) : G.linear (x - y) = G x - G y := G.linear_apply_vsub x y
  refine ⟨G, hsign, ?_, ?_⟩
  · intro x y he
    by_contra hne
    have hmem : diff (x, y) ∈ W := Finset.mem_union_left _
      ((finite_range diff).mem_toFinset.mpr (mem_range_self _))
    have h := hw _ hmem (sub_ne_zero.mpr (hu.ne (Ne.symm hne)))
    exact h ((sub _ _).trans (sub_eq_zero.mpr he.symm))
  · intro l i j k hij hik hjk
    have hmem : turn (l, i, j, k) ∈ W := Finset.mem_union_right _
      ((finite_range turn).mem_toFinset.mpr ⟨(l, i, j, k), rfl⟩)
    have hn := hw _ hmem (projected_turn_vector_ne_zero hg _ hij hik hjk ((hH l).ne hij))
    change G.linear (_ • _ - _ • _) ≠ 0 at hn
    rw [map_sub, map_smul, map_smul, sub, sub, smul_eq_mul, smul_eq_mul] at hn
    exact fun he ↦ hn (sub_eq_zero.mpr (he.trans (mul_comm ..)))

/-- **Generic coordinates preserving prescribed signs.** Let $P$ be a finite set of points
and let $u$ be a finite injectively indexed general-position family in real three-space. Given
three affine functionals, there exist three new ones with the same strict signs on $P$. Each
new coordinate is injective on the family, and each pair of distinct coordinates maps every
triple of distinct indexed points to a nondegenerate planar triangle. -/
public theorem exists_generic_coordinates {A : Type*} [Finite A] (u : A → Space)
    (hu : Function.Injective u) (hg : IsGeneralPosition ℝ 3 u) (F : Fin 3 → Form)
    (P : Finset Space) :
    ∃ G : Fin 3 → Form, (∀ i x, x ∈ P → (0 < F i x → 0 < G i x) ∧ (F i x < 0 → G i x < 0)) ∧
      (∀ i, Function.Injective (G i ∘ u)) ∧ ∀ i j, i ≠ j → RegularPair u (G i) (G j) := by
  obtain ⟨a, ha, hia, _⟩ := choose_coordinate u hu hg (F 0) P (fun e : Empty ↦ e.elim)
    (fun e ↦ e.elim)
  obtain ⟨b, hb, hib, hab⟩ := choose_coordinate u hu hg (F 1) P (fun _ : Unit ↦ a) (fun _ ↦ hia)
  obtain ⟨c, hc, hic, hbc⟩ := choose_coordinate u hu hg (F 2) P (![a,b] : Fin 2 → Form)
    (by intro i; fin_cases i <;> assumption)
  have ab := hab ()
  have ac := hbc 0
  have bc := hbc 1
  refine ⟨![a,b,c], ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim | exact ab | exact ab.symm | exact ac | exact ac.symm
      | exact bc | exact bc.symm

end MathlibExt.Combinatorics.ConvexPosition3D
