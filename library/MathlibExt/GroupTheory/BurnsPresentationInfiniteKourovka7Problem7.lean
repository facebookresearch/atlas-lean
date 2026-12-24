/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PresentedGroup
import MathlibExt.GroupTheory.BurnsPresentation.RankBounds

/-!
# Burns's group is infinite

The shift `s` on the nine-step Fibonacci group and the map `g ↦ x⁻¹ * s⁻¹ g` give a
permutation representation. The image contains every left translation, so the orbit of
the identity is infinite.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BurnsPresentationInfiniteKourovka7Problem7Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 7.7 (R. G.
Burns). UnsolvedMath record UM-00700413 (`KOU-7.7`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The group is Mathlib's `PresentedGroup` on two generators `a = of 0`, `b = of 1` with relators `a⁹`
and `ab (b²a²)⁻¹`.
-/

/-- The group `⟨a, b | a⁹ = 1, ab = b²a²⟩`, with `a = of 0` and `b = of 1`. -/
abbrev burnsGroup : Type :=
  PresentedGroup ({FreeGroup.of 0 ^ 9,
    FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 1 ^ 2 * FreeGroup.of 0 ^ 2)⁻¹} :
      Set (FreeGroup (Fin 2)))

/-- Kourovka 7.7 (R. G. Burns): the group `⟨a, b | a⁹ = 1, ab = b²a²⟩` is finite. -/
def burnsGroupFinite : Prop := Finite burnsGroup

open BurnsPresentation Equiv

private theorem orbit : ∃ p : burnsGroup →* Perm F, Function.Surjective fun g => p g 1 := by
  obtain ⟨s, hs, hx, hy, hm⟩ := shift
  let l := MulAction.toPermHom F F
  let b := l x⁻¹ * s⁻¹
  have hi (g : F) : s g⁻¹ = (s g)⁻¹ := by
    have h : s 1 = 1 := mul_left_cancel (show s 1 * s 1 = s 1 * 1 by rw [← hm, mul_one, mul_one])
    rw [← mul_eq_one_iff_eq_inv, ← hm, inv_mul_cancel, h]
  have hba : b * s = l x⁻¹ := inv_mul_cancel_right _ _
  have hab : s * b = l y⁻¹ := by
    apply Perm.ext
    intro g
    change s (x⁻¹ * s.symm g) = y⁻¹ * g
    rw [hm, hi, hx, apply_symm_apply]
  have hbb : b ^ 2 * s ^ 2 = l y⁻¹ := by
    rw [sq, sq, mul_assoc, ← mul_assoc b s, hba]
    apply Perm.ext
    intro g
    change x⁻¹ * s.symm (x⁻¹ * s g) = y⁻¹ * g
    apply s.injective
    rw [hm, apply_symm_apply, hm, hi, hx, hi, hy, mul_inv_rev, mul_assoc]
  let f : Fin 2 → Perm F := fun i => if i = 0 then s else b
  have rel : ∀ r ∈ ({FreeGroup.of 0 ^ 9,
      FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 1 ^ 2 * FreeGroup.of 0 ^ 2)⁻¹} :
        Set (FreeGroup (Fin 2))), FreeGroup.lift f r = 1 := by
    rintro r (rfl | hr)
    · rw [map_pow, FreeGroup.lift_apply_of]; exact hs
    · obtain rfl := Set.mem_singleton_iff.mp hr
      rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_pow, map_pow,
        FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      exact hab.trans hbb.symm
  let p : burnsGroup →* Perm F := PresentedGroup.toGroup rel
  have ha : s ∈ p.range := ⟨PresentedGroup.of 0, PresentedGroup.toGroup.of rel⟩
  have hb : b ∈ p.range := ⟨PresentedGroup.of 1, PresentedGroup.toGroup.of rel⟩
  have hl (g : F) : l g ∈ p.range := by
    apply generate (p.range.comap l) _ _ g
    · rw [Subgroup.mem_comap, ← Subgroup.inv_mem_iff, ← map_inv, ← hba]
      exact p.range.mul_mem hb ha
    · rw [Subgroup.mem_comap, ← Subgroup.inv_mem_iff, ← map_inv, ← hab]
      exact p.range.mul_mem ha hb
  refine ⟨p, fun g => ?_⟩
  obtain ⟨a, he⟩ := hl g
  exact ⟨a, (DFunLike.congr_fun he 1).trans (mul_one g)⟩

/--
Resolved false: the Kourovka Archive answers 7.7 "No, it is infinite", since the group contains the
Fibonacci group `F(2, 9)`, which Newman proved infinite in Proving a group infinite (1990). Source:
E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook,
21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 7.7 (R. G. Burns);
resolution: M. F. Newman, Proving a group infinite, Arch. Math. 54 (1990), 209-211, Kourovka
Archive, Problem 7.7: No, it is infinite, since F(2, 9) is infinite (Newman),
https://doi.org/10.1007/BF01188513.
-/
public theorem burnsGroupFinite_refuted : ¬ burnsGroupFinite := by
  intro h
  have : Finite burnsGroup := h
  obtain ⟨p, hp⟩ := orbit
  exact fibonacci_infinite (Finite.of_surjective (fun g => p g 1) hp)

end MathlibExt.GroupTheory.BurnsPresentationInfiniteKourovka7Problem7Wanted
