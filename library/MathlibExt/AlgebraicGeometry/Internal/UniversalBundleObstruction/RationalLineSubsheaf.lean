/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.RationalSubmoduleMul

@[expose] public noncomputable section

/-!
# Lines in rational sheaves

For a subsheaf `E` of `K^r` on an integral scheme and a tuple `w` of rational functions, the
sections of `E` whose tuple is a multiple of `w` form a subsheaf of `E`.
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.RationalFunctionModules

universe u

variable {Y : Scheme.{u}} [IsIntegral Y] {r : ℕ}

-- The sections of `E` over `O` whose tuples are multiples of `w`.
def linePred (E : (rationalPow Y r).Submodule) (w : Fin r → Y.functionField) (O : Y.Opens)
    (s : Γ(rationalPow Y r, O)) : Prop :=
  s ∈ E.obj (op O) ∧ ∀ hO : Nonempty O, ∃ c : Y.functionField, ratTuple O hO s = c • w

variable (E : (rationalPow Y r).Submodule) (w : Fin r → Y.functionField)

-- The rational-line condition holds for the zero section.
private theorem linePred_zero (O : Y.Opens) : linePred E w O 0 :=
  ⟨(E.obj (op O)).zero_mem, fun hO ↦ ⟨0, by rw [ratTuple_zero, zero_smul]⟩⟩

-- The rational-line condition is closed under addition.
private theorem linePred_add (O : Y.Opens) {s s' : Γ(rationalPow Y r, O)} (hs : linePred E w O s)
    (hs' : linePred E w O s') : linePred E w O (s + s') := by
  refine ⟨(E.obj (op O)).add_mem hs.1 hs'.1, fun hO ↦ ?_⟩
  obtain ⟨c, hc⟩ := hs.2 hO
  obtain ⟨c', hc'⟩ := hs'.2 hO
  exact ⟨c + c', by rw [ratTuple_add, hc, hc', add_smul]⟩

-- The rational-line condition is preserved by scalar multiplication.
private theorem linePred_smul (O : Y.Opens) (a : Γ(Y, O)) {s : Γ(rationalPow Y r, O)}
    (hs : linePred E w O s) : linePred E w O (a • s) := by
  refine ⟨(E.obj (op O)).smul_mem a hs.1, fun hO ↦ ?_⟩
  obtain ⟨c, hc⟩ := hs.2 hO
  exact ⟨@Scheme.germToFunctionField _ _ O hO a * c, by rw [ratTuple_smul, hc, smul_smul]⟩

-- The rational-line condition is preserved by restriction.
private theorem linePred_map {O O' : Y.Opens} (hle : O' ≤ O) {s : Γ(rationalPow Y r, O)}
    (hs : linePred E w O s) :
    linePred E w O' ((rationalPow Y r).presheaf.map (homOfLE hle).op s) := by
  refine ⟨E.map (homOfLE hle).op hs.1, fun hO' ↦ ?_⟩
  have hO : Nonempty O := ⟨⟨hO'.some.1, hle hO'.some.2⟩⟩
  obtain ⟨c, hc⟩ := hs.2 hO
  exact ⟨c, by rw [ratTuple_map hO hO' hle, hc]⟩

-- The rational-line condition holds if it holds on an open cover.
private theorem linePred_of_locally {O : Y.Opens} {s : Γ(rationalPow Y r, O)}
    (H : ∀ y ∈ O, ∃ (W : Y.Opens) (hle : W ≤ O), y ∈ W ∧
      linePred E w W ((rationalPow Y r).presheaf.map (homOfLE hle).op s)) :
    linePred E w O s := by
  refine ⟨E.isSheaf s fun y hy ↦ ?_, fun hO ↦ ?_⟩
  · obtain ⟨W, hle, hyW, hW⟩ := H y hy
    exact ⟨W, homOfLE hle, hW.1, hyW⟩
  · obtain ⟨y, hy⟩ := hO.some
    obtain ⟨W, hle, hyW, hW⟩ := H y hy
    have hW' : Nonempty W := ⟨⟨y, hyW⟩⟩
    obtain ⟨c, hc⟩ := hW.2 hW'
    exact ⟨c, by rw [← ratTuple_map hO hW' hle]; exact hc⟩

-- **The line subsheaf** `E ∩ K w`.
def lineSub : (rationalPow Y r).Submodule where
  obj O :=
    { carrier := {s | linePred E w O.unop s}
      add_mem' := fun hs hs' ↦ by exact linePred_add E w _ hs hs'
      zero_mem' := by exact linePred_zero E w _
      smul_mem' := fun a _ hs ↦ by exact linePred_smul E w _ a hs }
  map {O O'} f s hs := by exact linePred_map E w (leOfHom f.unop) hs
  isSheaf O s hs := by
    apply linePred_of_locally E w
    intro y hy
    obtain ⟨W, i, hW, hyW⟩ := hs y hy
    exact ⟨W, leOfHom i, hyW, hW⟩

-- The line subsheaf as a sheaf of modules.
abbrev lineSheaf : Y.Modules := (lineSub E w).toSheafOfModules

-- The sections of the line subsheaf over `O`, as sections of `K^r`.
abbrev lineIncl (O : Y.Opens) : Γ(lineSheaf E w, O) →ₗ[Γ(Y, O)] Γ(rationalPow Y r, O) :=
  ((lineSub E w).obj (op O)).subtype

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
