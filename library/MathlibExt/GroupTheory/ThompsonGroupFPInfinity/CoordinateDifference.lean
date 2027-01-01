/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.IntegerDifference
public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Exact coordinate differences of representations

For an integral character, let the group act on two-sided sequences by shifting
the index and acting on each value. A generator of character one that fixes the
value representation acts by plain shift. Its difference from the identity is
onto and has the constant sequences as kernel.
-/

@[expose] public section

open CategoryTheory

namespace ThompsonHomology

variable {G : Type} [CommGroup G]

/-- Action on integer-indexed sequences shifted by a character. -/
def sequenceRep (χ : G →* Multiplicative ℤ) (A : Rep.{0} ℤ G) : Rep ℤ G :=
  Rep.of (show Representation ℤ G (ℤ → A.V) from {
    toFun := fun g ↦ AddMonoidHom.toIntLinearMap {
      toFun := fun (f : ℤ → A.V) t ↦ A.ρ g (f (t + (χ g).toAdd))
      map_zero' := funext fun _ ↦ (A.ρ g).map_zero
      map_add' := fun f h ↦ funext fun _ ↦ (A.ρ g).map_add (f _) (h _) }
    map_one' := by ext f t; simp
    map_mul' := fun g h ↦ by
      ext f t
      change A.ρ (g * h) (f (t + (χ (g * h)).toAdd)) = A.ρ g (A.ρ h (f _))
      simp [add_assoc] })

/-- Include the constant sequences. -/
def constants (χ : G →* Multiplicative ℤ) (A : Rep.{0} ℤ G) : A ⟶ sequenceRep χ A :=
  Rep.ofHom {
    toLinearMap := {
      toFun := fun x _ ↦ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ funext fun _ ↦ int_smul_eq_zsmul A.hV2 r x }
    isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }

/-- The sequence difference in the direction `z`. -/
def difference (χ : G →* Multiplicative ℤ) (A : Rep.{0} ℤ G) (z : G) :
    sequenceRep χ A ⟶ sequenceRep χ A := (sequenceRep χ A).applyAsHom z - 𝟙 _

private theorem difference_apply {χ : G →* Multiplicative ℤ} {A : Rep.{0} ℤ G} {z : G}
    (hχ : (χ z).toAdd = 1) (hA : ∀ x, A.ρ z x = x) (f : ℤ → A.V) (t : ℤ) :
    ((difference χ A z).hom f : ℤ → A.V) t = f (t + 1) - f t := by
  change A.ρ z (f (t + (χ z).toAdd)) - f t = _
  rw [hχ, hA]

/-- For an abelian group, suppose `(χ z).toAdd = 1` and `z` acts trivially on `A`.
Inclusion of constant sequences followed by the forward difference gives a short complex. -/
def differenceSequence (χ : G →* Multiplicative ℤ) (A : Rep.{0} ℤ G) (z : G)
    (hχ : (χ z).toAdd = 1) (hA : ∀ x, A.ρ z x = x) : ShortComplex (Rep ℤ G) :=
  ShortComplex.mk (constants χ A) (difference χ A z) (by
    apply Rep.hom_ext
    ext x
    apply funext
    intro t
    exact (difference_apply hχ hA (fun _ ↦ x) t).trans (sub_self x))

/-- If `G` is abelian, `(χ z).toAdd = 1`, and `z` acts trivially on `A`, the forward
difference is onto and its kernel consists of the constant sequences. -/
theorem differenceSequence_shortExact (χ : G →* Multiplicative ℤ) (A : Rep.{0} ℤ G) (z : G)
    (hχ : (χ z).toAdd = 1) (hA : ∀ x, A.ρ z x = x) :
    (differenceSequence χ A z hχ hA).ShortExact := by
  let S := differenceSequence χ A z hχ hA
  change S.ShortExact
  refine { exact := (S.exact_map_iff_of_faithful (forget₂ (Rep ℤ G) (ModuleCat ℤ))).mp ?_,
           mono_f := (Rep.mono_iff_injective _).mpr ?_, epi_g := (Rep.epi_iff_surjective _).mpr ?_ }
  · apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro f hf
    change (difference χ A z).hom f = 0 at hf
    have hc (t : ℤ) : f (t + 1) = f t := by
      apply sub_eq_zero.mp
      exact (difference_apply hχ hA f t).symm.trans (congrFun hf t)
    exact ⟨f 0, funext fun t ↦ (eq_at_zero_of_period_one hc t).symm⟩
  · intro x y e
    exact congrFun (show (fun _ : ℤ ↦ x) = (fun _ ↦ y) from e) 0
  · intro f
    obtain ⟨p, hp⟩ := exists_primitive (show ℤ → A.V from f)
    exact ⟨p, funext fun t ↦ (difference_apply hχ hA p t).trans (hp t)⟩

end ThompsonHomology
