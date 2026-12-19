/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.RepresentationTheory.Rep.CyclicPermutationCoinduced
public meta import Mathlib.Tactic.NormNum

/-!
# Inverse coinduction with a nontrivial kernel and coefficient action

The character projects `C₂ × C₂` onto its first factor, and the coefficient
representation permutes two integer coordinates. The coinduced function is defined
directly by its coordinate values, independently of either comparison. At a lift
of the nonzero character value its coordinates are `(5,3)`. The inverse lift acts
by swapping them, so the inverse comparison has coordinates `(3,5)`. Omitting the
inverse coefficient action would change both values.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CyclicCoinducedInverseValueClients

private abbrev C₂ := Multiplicative (ZMod 2)
private abbrev G := C₂ × C₂
private def generator : C₂ := Multiplicative.ofAdd 1
private def χ : G →* C₂ := MonoidHom.fst C₂ C₂
private theorem χ_surjective : Function.Surjective χ := fun g => ⟨(g, 1), rfl⟩

private abbrev A := Rep.cyclicPermutation 2 χ (Rep.trivial ℤ G ℤ)

private def values (g : G) (i : ZMod 2) : ℤ :=
  if (χ g).toAdd = 0 then
    if i = 0 then 1 else 2
  else
    if i = 0 then 5 else 3

private def F : Rep.coind χ.ker.subtype (Rep.res χ.ker.subtype A) :=
  ⟨values, by
    intro h g
    funext i
    have hh : χ (h : G) = 1 := h.property
    change values ((h : G) * g) i = values g (i + (χ (h : G)).toAdd)
    rw [hh]
    change values ((h : G) * g) i = values g (i + 0)
    rw [add_zero]
    unfold values
    rw [map_mul χ, hh, one_mul]⟩

private def lift : G := Rep.cyclicCharacterLift χ χ_surjective (1 : ZMod 2)

private theorem lift_character : χ lift = Multiplicative.ofAdd (1 : ZMod 2) :=
  Rep.cyclicCharacterLift_spec χ χ_surjective 1

private theorem inverse_character : (χ lift⁻¹).toAdd = (1 : ZMod 2) := by
  rw [map_inv, lift_character]
  rfl

example : χ (1, generator) = 1 ∧ (1, generator) ≠ (1 : G) := by
  decide

example : F.1 lift 0 = (5 : ℤ) := by
  change values lift 0 = 5
  simp [values, lift_character]

example :
    (Rep.cyclicPermutationCoinducedLinearEquiv 2 χ χ_surjective A).symm F 1 0 =
      (3 : ℤ) := by
  rw [Rep.cyclicPermutationCoinducedLinearEquiv_symm_apply]
  change values lift (0 + (χ lift⁻¹).toAdd) = 3
  rw [inverse_character]
  simp [values, lift_character]

example : (Rep.cyclicPermutationCoinducedIso 2 χ χ_surjective A).inv.hom F 1 1 =
    (5 : ℤ) := by
  rw [Rep.cyclicPermutationCoinducedIso_inv_apply]
  change values lift (1 + (χ lift⁻¹).toAdd) = 5
  rw [inverse_character]
  change values lift 0 = 5
  simp [values, lift_character]

end CyclicCoinducedInverseValueClients

namespace CyclicCoinducedOrderThreeClients

private abbrev C₃ := Multiplicative (ZMod 3)
private abbrev G := C₃ × C₃
private def χ : G →* C₃ := MonoidHom.fst C₃ C₃
private theorem χ_surjective : Function.Surjective χ := fun g => ⟨(g, 1), rfl⟩
private abbrev A := Rep.cyclicPermutation 3 χ (Rep.trivial ℤ G ℤ)

private def v (i : ZMod 3) : ℤ := if i = 0 then 10 else if i = 1 then 20 else 30

private def F : Rep.coind χ.ker.subtype (Rep.res χ.ker.subtype A) :=
  ⟨fun _ => v, by
    intro h g
    funext i
    have hh : χ (h : G) = 1 := h.property
    change v i = v (i + (χ (h : G)).toAdd)
    rw [hh]
    change v i = v (i + 0)
    rw [add_zero]⟩

private def lift : G := Rep.cyclicCharacterLift χ χ_surjective (1 : ZMod 3)
private theorem lift_character : χ lift = Multiplicative.ofAdd (1 : ZMod 3) :=
  Rep.cyclicCharacterLift_spec χ χ_surjective 1

private theorem inverse_character : (χ lift⁻¹).toAdd = (2 : ZMod 3) := by
  rw [map_inv, lift_character]
  rfl

-- Positive translation would give twenty, and omitting the action would give ten.
example :
    (Rep.cyclicPermutationCoinducedLinearEquiv 3 χ χ_surjective A).symm F 1 0 =
      (30 : ℤ) := by
  rw [Rep.cyclicPermutationCoinducedLinearEquiv_symm_apply]
  change v (0 + (χ lift⁻¹).toAdd) = 30
  rw [inverse_character]
  change (if (2 : ZMod 3) = 0 then (10 : ℤ) else
    if (2 : ZMod 3) = 1 then 20 else 30) = 30
  decide

example : (Rep.cyclicPermutationCoinducedIso 3 χ χ_surjective A).inv.hom F 1 1 =
    (10 : ℤ) := by
  rw [Rep.cyclicPermutationCoinducedIso_inv_apply]
  change v (1 + (χ lift⁻¹).toAdd) = 10
  rw [inverse_character]
  change v 0 = 10
  simp [v]

private def forwardValues (i j : ZMod 3) : ℤ :=
  (if i = 0 then 10 else if i = 1 then 20 else 30) +
  (if j = 0 then 100 else if j = 1 then 200 else 300)

example :
    ((Rep.cyclicPermutationCoinducedIso 3 χ χ_surjective A).hom.hom forwardValues :
      Rep.coind χ.ker.subtype (Rep.res χ.ker.subtype A)).1
      (Multiplicative.ofAdd (1 : ZMod 3), 1) 0 = (220 : ℤ) := by
  rw [Rep.cyclicPermutationCoinducedIso_hom_apply]
  change forwardValues 1 1 = 220
  decide

end CyclicCoinducedOrderThreeClients
