/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ShiftFamilies
public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.SourceShiftCochain

/-! # Homogeneous naturality under translation of the source module -/

public noncomputable section

open CategoryTheory MathlibExt.DGSource CochainComplex.HomComplex
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels

namespace MathlibExt.CategoryTheory.DGModuleShifts

universe u
variable {k : Type u} [CommRing k] {C : DGCat k} {P M : RightModule k C}

private def test (P M : RightModule k C) (r : ℤ)
    (b : ∀ x, Cochain (P.toEnrichedFunctor.obj x) (M.toEnrichedFunctor.obj x) r)
    {x y : Cᵒᵖ} {p : ℤ} (a : DGHom k p x y) (i j l t : ℤ)
    (hij : i + p = j) (hil : i + r = l) (hjt : j + r = t) : Prop :=
  (p * r).negOnePow • ((P.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j hij ≫
    (b y).v j t hjt) = (b x).v i l hil ≫ (M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v l t
      (by omega)

private theorem natTests {r : ℤ}
    {b : ∀ x, Cochain (P.toEnrichedFunctor.obj x) (M.toEnrichedFunctor.obj x) r} :
    DGFunctor.IsNatural (F := P) (G := M) b ↔ ∀ {x y : Cᵒᵖ} {p : ℤ} (a : DGHom k p x y)
      (i j l t : ℤ) (hij : i + p = j) (hil : i + r = l) (hjt : j + r = t),
      test P M r b a i j l t hij hil hjt := by
  rw [isNatural_iff_componentNatural]
  constructor
  · intro h x y p a i j l t hj hl ht
    subst j l t
    exact h p a i
  · intro h x y p a i
    exact h a i (i + p) (i + r) (i + p + r) rfl rfl rfl

private theorem translate_test {d s r : ℤ} {h : d + s = r}
    {b : ∀ x, Cochain (P.toEnrichedFunctor.obj x) (M.toEnrichedFunctor.obj x) d}
    {x y : Cᵒᵖ} {p : ℤ} {a : DGHom k p x y} {i j l t : ℤ}
    {hij : i + p = j} {hil : i + r = l} {hjt : j + r = t} :
    test (shiftModel P s).module M r (fun x ↦ sourceReindex d s r h (b x)) a i j l t hij hil hjt ↔
      test P M d b a (i + s) (j + s) l t (by omega) (by omega) (by omega) := by
  let v := (P.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v (i + s) (j + s) (by omega)
  let w := (M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v l t (by omega)
  have left : ((shiftModel P s).module.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j hij ≫
      (sourceReindex d s r h (b y)).v j t hjt = (s * p).negOnePow • (v ≫ (b y).v (j + s) t
        (by omega)) := by
    exact (congrArg₂ (fun (f : (P.toEnrichedFunctor.obj x).X (i + s) ⟶
        (P.toEnrichedFunctor.obj y).X (j + s)) (g : _ ⟶ (M.toEnrichedFunctor.obj y).X t) ↦ f ≫ g)
      (shiftModel_action_v s a i j hij) (sourceReindex_v h (b y) j t hjt)).trans
        (Linear.units_smul_comp _ _ _)
  have right := congrArg (· ≫ w) (sourceReindex_v h (b x) i l hil)
  have signs : (p * r).negOnePow * (s * p).negOnePow = (p * d).negOnePow := by
    rw [← h, mul_add, Int.negOnePow_add, mul_comm s p, mul_assoc, Int.units_mul_self, mul_one]
  let m := v ≫ (b y).v (j + s) t (by omega)
  have scale : (p * r).negOnePow • (s * p).negOnePow • m = (p * d).negOnePow • m := by
    rw [smul_smul, signs]
  have scaled := (congrArg ((p * r).negOnePow • ·) left).trans scale
  exact ⟨fun e ↦ scaled.symm.trans (e.trans right), fun e ↦ scaled.trans (e.trans right.symm)⟩

/-- Translating the degree of a family by shifting its source preserves and reflects
naturality with respect to every homogeneous arrow. -/
theorem sourceReindex_natural {d s r : ℤ} {h : d + s = r}
    {b : ∀ x, Cochain (P.toEnrichedFunctor.obj x) (M.toEnrichedFunctor.obj x) d} :
    DGFunctor.IsNatural (F := (shiftModel P s).module) (G := M) (n := r)
      (fun x ↦ sourceReindex d s r h (b x)) ↔ DGFunctor.IsNatural (F := P) (G := M) b := by
  let c (x : Cᵒᵖ) : Cochain ((shiftModel P s).module.toEnrichedFunctor.obj x)
      (M.toEnrichedFunctor.obj x) r := sourceReindex d s r h (b x)
  refine (natTests (P := (shiftModel P s).module) (M := M) (b := c)).trans
    (Iff.trans ?_ (natTests (P := P) (M := M) (b := b)).symm)
  constructor
  · intro hc x y p a i j l t hij hil hjt
    obtain ⟨i', rfl⟩ : ∃ t, i = t + s := ⟨i - s, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ t, j = t + s := ⟨j - s, by omega⟩
    exact (translate_test (h := h) (b := b) (a := a) (i := i') (j := j') (l := l) (t := t)
      (hij := by omega) (hil := by omega) (hjt := by omega)).1 (hc a _ _ _ _ _ _ _)
  · intro hb x y p a i j l t hij hil hjt
    exact (translate_test (h := h) (b := b) (a := a) (hij := hij) (hil := hil) (hjt := hjt)).2
      (hb a _ _ _ _ _ _ _)

end MathlibExt.CategoryTheory.DGModuleShifts
