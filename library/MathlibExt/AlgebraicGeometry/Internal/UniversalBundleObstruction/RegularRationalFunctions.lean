/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.RationalFunctionModules
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.FrameTrivialization
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule

@[expose] public noncomputable section

/-!
# Regular rational functions and local frames
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.RationalFunctionModules

universe u

variable {Y : Scheme.{u}} [IsIntegral Y]

-- A rational function is regular on `W` when it is the image of a function on `W` (for nonempty
-- `W`).
def IsRegularOn (W : Y.Opens) (z : Y.functionField) : Prop :=
  ∀ _hW : Nonempty W, ∃ h : Γ(Y, W), Y.germToFunctionField W h = z

-- Restriction to a nonempty smaller open preserves the rational function of a section.
theorem germToFunctionField_map {W W' : Y.Opens} [Nonempty W'] (i : W' ≤ W) (h : Γ(Y, W)) :
    haveI : Nonempty W := ⟨⟨(Classical.arbitrary W').1, i (Classical.arbitrary W').2⟩⟩
    Y.germToFunctionField W' (Y.presheaf.map (homOfLE i).op h) = Y.germToFunctionField W h := by
  have : Nonempty W := ⟨⟨(Classical.arbitrary W').1, i (Classical.arbitrary W').2⟩⟩
  change (Y.presheaf.map (homOfLE i).op ≫ Y.presheaf.germ W' _ _) h = Y.presheaf.germ W _ _ h
  rw [TopCat.Presheaf.germ_res]

-- A rational function regular on an open is regular on every smaller open.
theorem IsRegularOn.mono {W W' : Y.Opens} (i : W' ≤ W) {z : Y.functionField}
    (h : IsRegularOn W z) : IsRegularOn W' z := by
  intro hW'
  have : Nonempty W := ⟨⟨(Classical.arbitrary W').1, i (Classical.arbitrary W').2⟩⟩
  obtain ⟨g, hg⟩ := h inferInstance
  exact ⟨Y.presheaf.map (homOfLE i).op g, (germToFunctionField_map i g).trans hg⟩

-- **Regularity is local.** A rational function that is regular on a neighbourhood in `W` of every
-- point of `W` is regular on `W`.
theorem IsRegularOn.of_locally {W : Y.Opens} {z : Y.functionField}
    (h : ∀ y ∈ W, ∃ W' : Y.Opens, W' ≤ W ∧ y ∈ W' ∧ IsRegularOn W' z) : IsRegularOn W z := by
  intro hW
  choose W' hW'W hyW' hreg using h
  let ι := {y // y ∈ W}
  let O : ι → Y.Opens := fun y ↦ W' y.1 y.2
  have hne : ∀ y : ι, Nonempty (O y) := fun y ↦ ⟨⟨y.1, hyW' y.1 y.2⟩⟩
  choose g hg using fun y : ι ↦ hreg y.1 y.2 (hne y)
  have hcompat : TopCat.Presheaf.IsCompatible Y.presheaf O g := by
    intro y y'
    by_cases hne' : Nonempty (O y ⊓ O y' : Y.Opens)
    · change Y.presheaf.map (homOfLE (inf_le_left : O y ⊓ O y' ≤ O y)).op (g y) =
        Y.presheaf.map (homOfLE (inf_le_right : O y ⊓ O y' ≤ O y')).op (g y')
      apply Y.germToFunctionField_injective _
      have := hne y
      have := hne y'
      rw [germToFunctionField_map, germToFunctionField_map, hg y, hg y']
    · have : (O y ⊓ O y' : Y.Opens) = ⊥ := by
        ext p
        simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
        exact fun hp ↦ hne' ⟨⟨p, hp⟩⟩
      have hsub : Subsingleton Γ(Y, O y ⊓ O y') := by
        rw [this]
        exact CommRingCat.subsingleton_of_isTerminal Y.sheaf.isTerminalOfEmpty
      exact Subsingleton.elim _ _
  obtain ⟨h, hh, -⟩ := TopCat.Sheaf.existsUnique_gluing' Y.sheaf O W
    (fun y ↦ homOfLE (hW'W y.1 y.2)) (fun p hp ↦ Opens.mem_iSup.mpr ⟨⟨p, hp⟩, hyW' p hp⟩) g hcompat
  refine ⟨h, ?_⟩
  obtain ⟨⟨y, hy⟩⟩ := hW
  have := hne ⟨y, hy⟩
  rw [← germToFunctionField_map (hW'W y hy) h]
  exact (congrArg _ (hh ⟨y, hy⟩)).trans (hg ⟨y, hy⟩)

-- Sums of regular rational functions are regular.
theorem IsRegularOn.add {W : Y.Opens} {z z' : Y.functionField} (h : IsRegularOn W z)
    (h' : IsRegularOn W z') : IsRegularOn W (z + z') := by
  intro hW
  obtain ⟨g, rfl⟩ := h hW
  obtain ⟨g', rfl⟩ := h' hW
  exact ⟨g + g', map_add _ _ _⟩

-- The zero rational function is regular on every open.
theorem IsRegularOn.zero (W : Y.Opens) : IsRegularOn W (0 : Y.functionField) :=
  fun _ ↦ ⟨0, map_zero _⟩

-- Products of regular rational functions are regular.
theorem IsRegularOn.mul {W : Y.Opens} {z z' : Y.functionField} (h : IsRegularOn W z)
    (h' : IsRegularOn W z') : IsRegularOn W (z * z') := by
  intro hW
  obtain ⟨g, rfl⟩ := h hW
  obtain ⟨g', rfl⟩ := h' hW
  exact ⟨g * g', map_mul _ _ _⟩

-- Finite sums of regular rational functions are regular.
theorem IsRegularOn.sum {W : Y.Opens} {ι : Type*} (S : Finset ι) {z : ι → Y.functionField}
    (h : ∀ i ∈ S, IsRegularOn W (z i)) : IsRegularOn W (∑ i ∈ S, z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using IsRegularOn.zero W
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a S)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

-- The image of a function on `O` is regular on every open subset of `O`.
theorem isRegularOn_germ {O W : Y.Opens} (hO : Nonempty O) (i : W ≤ O) (r : Γ(Y, O)) :
    IsRegularOn W (@Scheme.germToFunctionField _ _ O hO r) := fun hW ↦
  ⟨Y.presheaf.map (homOfLE i).op r, by
    change (Y.presheaf.map (homOfLE i).op ≫ Y.presheaf.germ W _ _) r = Y.presheaf.germ O _ _ r
    rw [TopCat.Presheaf.germ_res]⟩

-- The constant one is regular on every open.
theorem isRegularOn_one (W : Y.Opens) : IsRegularOn W (1 : Y.functionField) :=
  fun _ ↦ ⟨1, map_one _⟩

-- A scalar entry of the identity matrix is regular.
theorem isRegularOn_ite (W : Y.Opens) (p : Prop) [Decidable p] :
    IsRegularOn W (if p then (1 : Y.functionField) else 0) := by
  split_ifs
  · exact isRegularOn_one W
  · exact IsRegularOn.zero W

omit [_root_.AlgebraicGeometry.IsIntegral Y] in
-- A family of sections over `O` giving bases over every nonempty open subset gives bases over
-- every open subset (the empty one carries the zero module over the zero ring).
theorem frame_of_nonempty {F : Y.Modules} {O : Y.Opens} {r : ℕ} (e : Fin r → Γ(F, O))
    (he : ∀ (W : Y.Opens) (hW : W ≤ O), Nonempty W → ∃ B : Module.Basis (Fin r) Γ(Y, W) Γ(F, W),
      ∀ i, B i = F.presheaf.map (homOfLE hW).op (e i)) :
    ∀ (W : Y.Opens) (hW : W ≤ O), ∃ B : Module.Basis (Fin r) Γ(Y, W) Γ(F, W),
      ∀ i, B i = F.presheaf.map (homOfLE hW).op (e i) := by
  intro W hW
  by_cases hne : Nonempty W
  · exact he W hW hne
  · have hb : W = ⊥ := by
      ext p
      exact ⟨fun hp ↦ absurd ⟨⟨p, hp⟩⟩ hne, fun hp ↦ hp.elim⟩
    subst hb
    have : Subsingleton Γ(Y, (⊥ : Y.Opens)) :=
      CommRingCat.subsingleton_of_isTerminal Y.sheaf.isTerminalOfEmpty
    have : Subsingleton Γ(F, (⊥ : Y.Opens)) := Module.subsingleton Γ(Y, (⊥ : Y.Opens)) _
    have : Subsingleton (Fin r →₀ Γ(Y, (⊥ : Y.Opens))) := inferInstance
    exact ⟨Module.Basis.ofRepr (LinearEquiv.ofSubsingleton _ _), fun i ↦ Subsingleton.elim _ _⟩

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
