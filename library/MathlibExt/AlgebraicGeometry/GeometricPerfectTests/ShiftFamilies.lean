/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ModuleShift

/-! # Componentwise test for naturality of homogeneous module maps -/

public section

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open CochainComplex.HomComplex

namespace MathlibExt.CategoryTheory.DGModuleShifts

universe u
variable {k : Type u} [CommRing k] {C : DGCat k} {P B : RightModule k C}

/-- Graded naturality tested on homogeneous arrows and a single source degree at a time. -/
@[expose] def ComponentNatural (P B : RightModule k C) (n : ℤ)
    (b : ∀ x, Cochain (P.toEnrichedFunctor.obj x) (B.toEnrichedFunctor.obj x) n) : Prop :=
  ∀ {x y : Cᵒᵖ} (p : ℤ) (a : DGHom k p x y) (i : ℤ),
    (p * n).negOnePow • ((P.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i (i + p) rfl ≫
      (b y).v (i + p) (i + p + n) rfl) = (b x).v i (i + n) rfl ≫
      (B.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v (i + n) (i + p + n) (by omega)

/-- The component test is equivalent to naturality in the DG functor category. -/
theorem isNatural_iff_componentNatural {n : ℤ}
    {b : ∀ x, Cochain (P.toEnrichedFunctor.obj x) (B.toEnrichedFunctor.obj x) n} :
    DGFunctor.IsNatural (F := P) (G := B) b ↔ ComponentNatural P B n b := by
  rw [DGFunctor.isNatural_iff]
  constructor
  · intro h x y p a i
    have e := h p a
    rw [dgComp_linearHomComplex, dgComp_linearHomComplex, smul_smul, mul_comm n p,
      Int.units_mul_self, one_smul] at e
    have v := Cochain.congr_v e i (i + p + n) (by omega)
    simpa only [Cochain.units_smul_v, Cochain.comp_v _ _ _ i (i + p) (i + p + n) rfl rfl,
      Cochain.comp_v (b x) (B.toEnrichedFunctor.dgMap p a) (add_comm n p) i (i + n) (i + p + n)
        rfl (by omega)] using v
  · intro h x y p a
    rw [dgComp_linearHomComplex, dgComp_linearHomComplex, smul_smul, mul_comm n p,
      Int.units_mul_self, one_smul]
    apply Cochain.ext
    intro i j hij
    obtain rfl : j = i + p + n := by omega
    simpa only [Cochain.units_smul_v, Cochain.comp_v _ _ _ i (i + p) (i + p + n) rfl rfl,
      Cochain.comp_v (b x) (B.toEnrichedFunctor.dgMap p a) (add_comm n p) i (i + n) (i + p + n)
        rfl (by omega)] using! h p a i

/-- In coordinates the shifted action is the original action in the translated degrees,
with the Koszul sign. -/
theorem shiftModel_action_v (s : ℤ) {x y : Cᵒᵖ} {p : ℤ} (a : DGHom k p x y)
    (i j : ℤ) (h : i + p = j) :
    ((shiftModel B s).module.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j h =
      (s * p).negOnePow •
        (B.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v (i + s) (j + s) (by omega) := by
  let get (z : Cochain ((B.toEnrichedFunctor.obj x)⟦s⟧) ((B.toEnrichedFunctor.obj y)⟦s⟧) p) :=
    z.v i j h
  have e := (EnrichedFunctor.comp_dgMap B.toEnrichedFunctor (shiftDG s) a).trans
    (shiftDG_dgMap s p (B.toEnrichedFunctor.dgMap p a))
  refine (congrArg get e).trans ?_
  dsimp only [get]
  rw [Cochain.units_smul_v, Cochain.shift_v']

private theorem rightShift_zero_v {K L : Cochains k} {n : ℤ} (z : Cochain K L n) (i : ℤ) :
    (z.rightShift n 0 (zero_add n)).v i i (add_zero _) = z.v i (i + n) rfl := by
  simp [Cochain.rightShift_v z n 0 (zero_add n) i i (add_zero _) (i + n) rfl,
    CochainComplex.shiftFunctorObjXIso]

/-- In degree zero the component test is an ordinary commutative square in each degree. -/
theorem zeroNatural_iff {M N : RightModule k C}
    {b : ∀ x, Cochain (M.toEnrichedFunctor.obj x) (N.toEnrichedFunctor.obj x) 0} :
    ComponentNatural M N 0 b ↔ ∀ {x y : Cᵒᵖ} (p : ℤ) (a : DGHom k p x y) (i : ℤ),
      (M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i (i + p) rfl ≫
        (b y).v (i + p) (i + p) (add_zero _) = (b x).v i i (add_zero _) ≫
        (N.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i (i + p) rfl := by
  refine ⟨fun h x y p a i ↦ ?_, fun h x y p a i ↦ ?_⟩
  · have aux (t l : ℤ) (ht : i + 0 = t) (hl : i + p + 0 = l) :
        (M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i (i + p) rfl ≫ (b y).v _ l hl =
          (b x).v i t ht ≫ (N.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v t l (by omega) := by
      subst t l
      simpa only [mul_zero, Int.negOnePow_zero, one_smul] using h p a i
    exact aux i (i + p) (add_zero _) (add_zero _)
  · have aux (t l : ℤ) (ht : t = i) (hl : l = i + p) :
        (M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i (i + p) rfl ≫ (b y).v _ l (by omega) =
          (b x).v i t (by omega) ≫ (N.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v t l
            (by omega) := by
      subst t l
      exact h p a i
    simpa only [mul_zero, Int.negOnePow_zero, one_smul] using
      aux (i + 0) (i + p + 0) (add_zero _) (add_zero _)
/-- Right shifting a degree-`n` family into degree zero preserves and reflects naturality
for the full module action. -/
theorem shift_family_natural_iff {s : ℤ}
    {b : ∀ x, Cochain (P.toEnrichedFunctor.obj x) (B.toEnrichedFunctor.obj x) s} :
    DGFunctor.IsNatural (F := P) (G := (shiftModel B s).module) (n := 0)
        (fun x ↦ (b x).rightShift s 0 (zero_add _)) ↔ DGFunctor.IsNatural (F := P) (G := B) b := by
  let b' (x : Cᵒᵖ) : Cochain (P.toEnrichedFunctor.obj x)
      ((shiftModel B s).module.toEnrichedFunctor.obj x) 0 := (b x).rightShift s 0 (zero_add _)
  refine ((isNatural_iff_componentNatural (B := (shiftModel B s).module) (b := b')).trans
    (zeroNatural_iff (b := b'))).trans (Iff.trans ?_ (isNatural_iff_componentNatural (b := b)).symm)
  unfold ComponentNatural
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ forall_congr' fun p ↦ forall_congr' fun a ↦
    forall_congr' fun i ↦ ?_
  let γ := (B.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v (i + s) (i + p + s) (by omega)
  let α := (P.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i (i + p) rfl
  let β (x : Cᵒᵖ) (i : ℤ) := (b x).v i (i + s) rfl
  have hβ (x : Cᵒᵖ) (i : ℤ) : (b' x).v i i (add_zero _) = β x i := rightShift_zero_v (b x) i
  have hLeft : α ≫ (b' y).v (i + p) (i + p) (add_zero _) = α ≫ β y (i + p) :=
    congrArg (α ≫ ·) (hβ y (i + p))
  have hRight : (b' x).v i i (add_zero _) ≫
      ((shiftModel B s).module.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i (i + p) rfl =
      (p * s).negOnePow • (β x i ≫ γ) := by
    refine (congrArg₂ (fun (f : (P.toEnrichedFunctor.obj x).X i ⟶ (B.toEnrichedFunctor.obj x).X
      (i + s)) (g : _ ⟶ (B.toEnrichedFunctor.obj y).X (i + p + s)) ↦ f ≫ g)
      (hβ x i) (shiftModel_action_v (B := B) s a i (i + p) rfl)).trans ?_
    rw [Linear.comp_units_smul, mul_comm s p]
  rw [hLeft, hRight]
  change α ≫ β y (i + p) = (p * s).negOnePow • (β x i ≫ γ) ↔
    (p * s).negOnePow • (α ≫ β y (i + p)) = β x i ≫ γ
  constructor
  · intro h
    rw [h, smul_smul, Int.units_mul_self, one_smul]
  · intro h
    rw [← h, smul_smul, Int.units_mul_self, one_smul]

end MathlibExt.CategoryTheory.DGModuleShifts
