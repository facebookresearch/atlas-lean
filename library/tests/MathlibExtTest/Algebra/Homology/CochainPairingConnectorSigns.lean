/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.CochainGradedPairingConnector
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
meta import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# Integral signs of cochain connecting maps

The degreewise exact sequence is the inclusion and projection
`0 → ℤ → ℤ × ℤ → ℤ → 0`. Its middle differential sends `(a,b)` to `(b,0)`
from degree zero to degree one. The target sequence puts the negative of that
differential from degree one to degree two.

Pairing with the unit in a complex concentrated in degree one gives the signed
right differential and connecting-map laws. The paired source connecting class
has coordinate `1`, while the target connecting class has coordinate `-1`.
Both classes are nonzero, so omitting the Koszul sign gives a false statement.
The signed right-unitors give the pairing with the degree-one factor on the
right; its left connecting law has coefficient one and nonzero output `-1`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open scoped TensorProduct ZeroObject

noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.CochainPairingConnectorSigns

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := 𝟙_ C
private abbrev V := ModuleCat.of ℤ (ℤ × ℤ)

private lemma leftUnitor_apply (A : C) (r : ℤ) (x : A) :
    (λ_ A).hom.hom (r ⊗ₜ[ℤ] x) = r • x := by
  rw [ModuleCat.hom_hom_leftUnitor]
  exact (TensorProduct.lid_tmul x r).trans
    (by simpa using (Int.cast_smul_eq_zsmul (R := ℤ) r x))

private lemma rightUnitor_apply (A : C) (x : A) (r : ℤ) :
    (ρ_ A).hom.hom (x ⊗ₜ[ℤ] r) = r • x := by
  rw [ModuleCat.hom_hom_rightUnitor]
  exact (TensorProduct.rid_tmul x r).trans
    (by simpa using (Int.cast_smul_eq_zsmul (R := ℤ) r x))

private abbrev constant : CochainComplex C ℕ where
  X _ := Z
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private abbrev K : CochainComplex C ℕ where
  X n := if n = 1 then Z else 0
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

@[simp]
private lemma constant_d_zero (i j : ℕ) : constant.d i j = 0 := rfl

@[simp]
private lemma K_d_zero (i j : ℕ) : K.d i j = 0 := rfl

private def inl : Z ⟶ V := ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)
private def snd : V ⟶ Z := ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)
private abbrev bridge : V ⟶ V := snd ≫ inl

private lemma inl_snd : inl ≫ snd = 0 := by
  apply ModuleCat.hom_ext
  rfl

private def step (a : ℕ) (s : ℤ) (n : ℕ) : V ⟶ V :=
  if n = a then s • bridge else 0

private lemma step_square (a : ℕ) (s : ℤ) (n : ℕ) :
    step a s n ≫ step a s (n + 1) = 0 := by
  by_cases hn : n = a
  · have hn' : n + 1 ≠ a := by omega
    simp only [step, ite_eq_left hn, ite_eq_right hn', comp_zero]
  · simp only [step, ite_eq_right hn, zero_comp]

private abbrev middle (a : ℕ) (s : ℤ) : CochainComplex C ℕ :=
  CochainComplex.of (fun _ => V) (step a s) (step_square a s)

@[simp]
private lemma middle_d (a : ℕ) (s : ℤ) (n : ℕ) :
    (middle a s).d n (n + 1) = step a s n :=
  CochainComplex.of_d (fun _ => V) (step a s) n

@[simp]
private lemma middle_XIso (a : ℕ) (s : ℤ) {i j : ℕ} (h : i = j) :
    ((middle a s).XIsoOfEq h).hom = 𝟙 V := by
  cases h
  rfl

private def inclusion (a : ℕ) (s : ℤ) : constant ⟶ middle a s :=
  CochainComplex.ofHom (fun _ => inl) (by
    intro n
    change inl ≫ (middle a s).d n (n + 1) = (0 : Z ⟶ Z) ≫ inl
    rw [zero_comp, middle_d]
    by_cases hn : n = a
    · simp only [step, ite_eq_left hn, bridge, Preadditive.comp_zsmul,
        ← Category.assoc, inl_snd, zero_comp, zsmul_zero]
    · simp only [step, ite_eq_right hn, comp_zero])

private def projection (a : ℕ) (s : ℤ) : middle a s ⟶ constant :=
  CochainComplex.ofHom (fun _ => snd) (by
    intro n
    change snd ≫ (0 : Z ⟶ Z) = (middle a s).d n (n + 1) ≫ snd
    rw [comp_zero, middle_d]
    by_cases hn : n = a
    · simp only [step, ite_eq_left hn, bridge, Preadditive.zsmul_comp,
        Category.assoc, inl_snd, comp_zero, zsmul_zero]
    · simp only [step, ite_eq_right hn, zero_comp])

private def sequence (a : ℕ) (s : ℤ) : ShortComplex (CochainComplex C ℕ) :=
  ShortComplex.mk (inclusion a s) (projection a s) (by
    ext n
    rfl)

private theorem sequence_shortExact (a : ℕ) (s : ℤ) : (sequence a s).ShortExact := by
  apply (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mpr
  intro n
  change (ShortComplex.mk inl snd inl_snd).ShortExact
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.moduleCat_exact_iff _).mpr
    rintro ⟨x, y⟩ hy
    change y = 0 at hy
    refine ⟨x, ?_⟩
    change (x, 0) = (x, y)
    simp only [hy]
  · apply (ModuleCat.mono_iff_injective inl).mpr
    intro x y h
    exact congrArg Prod.fst h
  · apply (ModuleCat.epi_iff_surjective snd).mpr
    intro x
    exact ⟨(0, x), rfl⟩

private def scalarPair (A : C) (p : ℕ) : K.X p ⊗ A ⟶ A :=
  if h : p = 1 then by subst p; exact (λ_ A).hom else 0

@[simp]
private lemma scalarPair_one (A : C) : scalarPair A 1 = (λ_ A).hom := rfl

private lemma scalarPair_of_ne (A : C) (p : ℕ) (hp : p ≠ 1) :
    scalarPair A p = 0 := by
  simp only [scalarPair, dite_eq_right hp]

private def pairedZ : CochainGradedPairing K constant constant where
  pair p _ := scalarPair Z p
  leibniz p q := by
    simp only [K_d_zero, constant_d_zero, MonoidalPreadditive.zero_tensor,
      MonoidalPreadditive.tensor_zero, comp_zero, zero_comp, zsmul_zero, add_zero]

private def pairedMiddle : CochainGradedPairing K (middle 0 1) (middle 1 (-1)) where
  pair p _ := scalarPair V p
  leibniz p q := by
    simp only [K_d_zero, MonoidalPreadditive.zero_tensor, zero_comp, zero_add]
    by_cases hp : p = 1
    · subst p
      simp only [scalarPair_one, middle_XIso, Category.comp_id, pow_one,
        neg_one_zsmul, CochainComplex.of_d]
      by_cases hq : q = 0
      · subst q
        simp only [step, Nat.add_zero, ite_true, one_zsmul, neg_one_zsmul]
        change (λ_ V).hom ≫ (-bridge) = -((𝟙 Z ⊗ₘ bridge) ≫ (λ_ V).hom)
        rw [Preadditive.comp_neg]
        have hnat : (λ_ V).hom ≫ bridge = (𝟙 Z ⊗ₘ bridge) ≫ (λ_ V).hom := by
          simpa only [id_tensorHom] using
            (MonoidalCategory.leftUnitor_naturality bridge).symm
        exact congrArg (fun f : (Z ⊗ V : C) ⟶ V => -f) hnat
      · have hq' : 1 + q ≠ 1 := by omega
        simp only [step, ite_eq_right hq, ite_eq_right hq', comp_zero,
          MonoidalPreadditive.tensor_zero, zero_comp, neg_zero]
    · simp only [scalarPair_of_ne V p hp, comp_zero, zero_comp, zsmul_zero]

private theorem compatible_inclusion (p q : ℕ) :
    pairedZ.pair p q ≫ (sequence 1 (-1)).f.f (p + q) =
      (𝟙 (K.X p) ⊗ₘ (sequence 0 1).f.f q) ≫ pairedMiddle.pair p q := by
  by_cases hp : p = 1
  · subst p
    change (λ_ Z).hom ≫ inl = (𝟙 Z ⊗ₘ inl) ≫ (λ_ V).hom
    exact (MonoidalCategory.leftUnitor_naturality inl).symm
  · simp only [pairedZ, pairedMiddle, scalarPair_of_ne Z p hp,
      scalarPair_of_ne V p hp]
    exact zero_comp.trans comp_zero.symm

private theorem compatible_projection (p q : ℕ) :
    pairedMiddle.pair p q ≫ (sequence 1 (-1)).g.f (p + q) =
      (𝟙 (K.X p) ⊗ₘ (sequence 0 1).g.f q) ≫ pairedZ.pair p q := by
  by_cases hp : p = 1
  · subst p
    change (λ_ V).hom ≫ snd = (𝟙 Z ⊗ₘ snd) ≫ (λ_ Z).hom
    exact (MonoidalCategory.leftUnitor_naturality snd).symm
  · simp only [pairedZ, pairedMiddle, scalarPair_of_ne Z p hp,
      scalarPair_of_ne V p hp]
    exact zero_comp.trans comp_zero.symm

private def leftScalarPair (A : C) (p q : ℕ) : A ⊗ K.X q ⟶ A :=
  if h : q = 1 then by subst q; exact ((-1 : ℤ) ^ p) • (ρ_ A).hom else 0

@[simp]
private lemma leftScalarPair_one (A : C) (p : ℕ) :
    leftScalarPair A p 1 = ((-1 : ℤ) ^ p) • (ρ_ A).hom := rfl

private lemma leftScalarPair_of_ne (A : C) (p q : ℕ) (hq : q ≠ 1) :
    leftScalarPair A p q = 0 := by
  simp only [leftScalarPair, dite_eq_right hq]

private def leftPairedZ : CochainGradedPairing constant K constant where
  pair := leftScalarPair Z
  leibniz p q := by
    simp only [K_d_zero, constant_d_zero, MonoidalPreadditive.zero_tensor,
      MonoidalPreadditive.tensor_zero, comp_zero, zero_comp, zsmul_zero, add_zero]

private def leftPairedMiddle : CochainGradedPairing (middle 0 1) K (middle 1 (-1)) where
  pair := leftScalarPair V
  leibniz p q := by
    simp only [K_d_zero, MonoidalPreadditive.tensor_zero, zero_comp, zsmul_zero, add_zero]
    by_cases hq : q = 1
    · subst q
      simp only [leftScalarPair_one, middle_XIso, Category.comp_id, CochainComplex.of_d]
      by_cases hp : p = 0
      · subst p
        simp only [step, Nat.zero_add, ite_true, pow_zero, pow_one,
          one_zsmul, neg_one_zsmul]
        change (ρ_ V).hom ≫ (-bridge) = (bridge ⊗ₘ 𝟙 Z) ≫ (-(ρ_ V).hom)
        rw [Preadditive.comp_neg, Preadditive.comp_neg]
        have hnat : (ρ_ V).hom ≫ bridge = (bridge ⊗ₘ 𝟙 Z) ≫ (ρ_ V).hom := by
          simpa only [tensorHom_id] using
            (MonoidalCategory.rightUnitor_naturality bridge).symm
        exact congrArg (fun f : (V ⊗ Z : C) ⟶ V => -f) hnat
      · have hp' : p + 1 ≠ 1 := by omega
        simp only [step, ite_eq_right hp, ite_eq_right hp', comp_zero,
          MonoidalPreadditive.zero_tensor, zero_comp]
    · simp only [leftScalarPair_of_ne V p q hq,
        leftScalarPair_of_ne V (p + 1) q hq, comp_zero, zero_comp]

private theorem left_compatible_inclusion (p q : ℕ) :
    leftPairedZ.pair p q ≫ (sequence 1 (-1)).f.f (p + q) =
      ((sequence 0 1).f.f p ⊗ₘ 𝟙 (K.X q)) ≫ leftPairedMiddle.pair p q := by
  by_cases hq : q = 1
  · subst q
    change (((-1 : ℤ) ^ p) • (ρ_ Z).hom) ≫ inl =
      (inl ⊗ₘ 𝟙 Z) ≫ (((-1 : ℤ) ^ p) • (ρ_ V).hom)
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
    have hnat : (ρ_ Z).hom ≫ inl = (inl ⊗ₘ 𝟙 Z) ≫ (ρ_ V).hom := by
      simpa only [tensorHom_id] using (MonoidalCategory.rightUnitor_naturality inl).symm
    exact congrArg (fun f : (Z ⊗ Z : C) ⟶ V => ((-1 : ℤ) ^ p) • f) hnat
  · simp only [leftPairedZ, leftPairedMiddle, leftScalarPair_of_ne Z p q hq,
      leftScalarPair_of_ne V p q hq]
    exact zero_comp.trans comp_zero.symm

private theorem left_compatible_projection (p q : ℕ) :
    leftPairedMiddle.pair p q ≫ (sequence 1 (-1)).g.f (p + q) =
      ((sequence 0 1).g.f p ⊗ₘ 𝟙 (K.X q)) ≫ leftPairedZ.pair p q := by
  by_cases hq : q = 1
  · subst q
    change (((-1 : ℤ) ^ p) • (ρ_ V).hom) ≫ snd =
      (snd ⊗ₘ 𝟙 Z) ≫ (((-1 : ℤ) ^ p) • (ρ_ Z).hom)
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
    have hnat : (ρ_ V).hom ≫ snd = (snd ⊗ₘ 𝟙 Z) ≫ (ρ_ Z).hom := by
      simpa only [tensorHom_id] using (MonoidalCategory.rightUnitor_naturality snd).symm
    exact congrArg (fun f : (V ⊗ Z : C) ⟶ Z => ((-1 : ℤ) ^ p) • f) hnat
  · simp only [leftPairedZ, leftPairedMiddle, leftScalarPair_of_ne Z p q hq,
      leftScalarPair_of_ne V p q hq]
    exact zero_comp.trans comp_zero.symm

private def cycleIso (n : ℕ) : constant.cycles n ≅ Z :=
  constant.iCyclesIso n (n + 1) (CochainComplex.next ℕ n) rfl

private def classIso (n : ℕ) : constant.cycles n ≅ constant.homology n :=
  constant.isoHomologyπ ((ComplexShape.up ℕ).prev n) n rfl rfl

private def coordinate (n : ℕ) : constant.homology n ≅ Z :=
  (classIso n).symm ≪≫ cycleIso n

private def cycle (n : ℕ) (x : ℤ) : constant.cycles n := (cycleIso n).inv.hom x
private def cls (n : ℕ) (x : ℤ) : constant.homology n :=
  (constant.homologyπ n).hom (cycle n x)

private lemma cycle_inclusion (n : ℕ) (x : ℤ) :
    (constant.iCycles n).hom (cycle n x) = x := by
  have h := congrArg (fun f => f.hom x)
    (constant.iCyclesIso_inv_hom_id n (n + 1) (CochainComplex.next ℕ n) rfl)
  exact h

private lemma coordinate_pi (n : ℕ) (z : constant.cycles n) :
    (coordinate n).hom.hom ((constant.homologyπ n).hom z) =
      (constant.iCycles n).hom z := by
  have h := congrArg (fun f => f.hom z)
    (constant.isoHomologyπ_hom_inv_id ((ComplexShape.up ℕ).prev n) n rfl rfl)
  have h' : (classIso n).inv.hom ((constant.homologyπ n).hom z) = z := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply, classIso] using h
  change (cycleIso n).hom.hom ((classIso n).inv.hom ((constant.homologyπ n).hom z)) = _
  rw [h']
  rfl

private lemma class_coordinate (n : ℕ) (x : ℤ) :
    (coordinate n).hom.hom (cls n x) = x :=
  (coordinate_pi n (cycle n x)).trans (cycle_inclusion n x)

private lemma cyclesMk_eq (n : ℕ) (x : ℤ) :
    constant.cyclesMk (i := n) x (n + 1) (CochainComplex.next ℕ n) rfl = cycle n x := by
  apply (ModuleCat.mono_iff_injective (constant.iCycles n)).mp inferInstance
  have hmk : (constant.iCycles n).hom
      (constant.cyclesMk (i := n) x (n + 1) (CochainComplex.next ℕ n) rfl) = x := by
    exact HomologicalComplex.i_cyclesMk (i := n)
      constant x (n + 1) (CochainComplex.next ℕ n) rfl
  exact hmk.trans (cycle_inclusion n x).symm

private def kCycle : K.cycles 1 :=
  (K.iCyclesIso 1 2 (CochainComplex.next ℕ 1) rfl).inv.hom (1 : ℤ)
private def kClass : K.homology 1 := (K.homologyπ 1).hom kCycle

private lemma kCycle_inclusion : (K.iCycles 1).hom kCycle = (1 : ℤ) := by
  have h := congrArg (fun f => f.hom (1 : ℤ))
    (K.iCyclesIso_inv_hom_id 1 2 (CochainComplex.next ℕ 1) rfl)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply, kCycle] using h

private lemma differential_lift (n : ℕ) (s : ℤ) :
    ((sequence n s).f.f (n + 1)).hom s =
      ((sequence n s).X₂.d n (n + 1)).hom (0, 1) := by
  change inl.hom s = ((middle n s).d n (n + 1)).hom (0, 1)
  rw [middle_d]
  simp only [step, ite_true]
  change ((s, 0) : ℤ × ℤ) = s • ((1, 0) : ℤ × ℤ)
  simp

private lemma delta_value (n : ℕ) (s : ℤ) :
    ((sequence_shortExact n s).δ n (n + 1) rfl).hom (cls n 1) = cls (n + 1) s := by
  have h := (sequence_shortExact n s).δ_apply n (n + 1) rfl
    (1 : ℤ) (by rfl) (0, 1) (by rfl) s (differential_lift n s)
    (n + 2) (CochainComplex.next ℕ (n + 1))
  have h' : ((sequence_shortExact n s).δ n (n + 1) rfl).hom
      ((constant.homologyπ n).hom
        (constant.cyclesMk (i := n) (1 : ℤ) (n + 1) (CochainComplex.next ℕ n) rfl)) =
      (constant.homologyπ (n + 1)).hom
        (constant.cyclesMk (i := n + 1) s (n + 2)
          (CochainComplex.next ℕ (n + 1)) rfl) := by
    exact h
  have hnext : constant.cyclesMk (i := n + 1) s (n + 2)
      (CochainComplex.next ℕ (n + 1)) rfl = cycle (n + 1) s :=
    cyclesMk_eq (n + 1) s
  rw [cyclesMk_eq n 1, hnext] at h'
  exact h'

private lemma delta_coordinate (n : ℕ) (s : ℤ) :
    (coordinate (n + 1)).hom.hom
      (((sequence_shortExact n s).δ n (n + 1) rfl).hom (cls n 1)) = s := by
  rw [delta_value, class_coordinate]

private lemma pairing_coordinate (q : ℕ) (x : ℤ) :
    (coordinate (1 + q)).hom.hom
      ((pairedZ.pairHomology 1 q).hom (kClass ⊗ₜ[ℤ] cls q x)) = x := by
  dsimp only [kClass, cls]
  rw [CochainGradedPairing.pairHomology_π_apply ℤ pairedZ 1 q,
    coordinate_pi, CochainGradedPairing.pairCycles_i_apply ℤ pairedZ 1 q,
    kCycle_inclusion, cycle_inclusion]
  change (λ_ Z).hom.hom ((1 : ℤ) ⊗ₜ[ℤ] x) = x
  simp only [leftUnitor_apply, one_smul]

private lemma pairing_value (q : ℕ) (x : ℤ) :
    (pairedZ.pairHomology 1 q).hom (kClass ⊗ₜ[ℤ] cls q x) = cls (1 + q) x := by
  apply (ModuleCat.mono_iff_injective ((coordinate (1 + q)).hom)).mp inferInstance
  rw [pairing_coordinate, class_coordinate]

private lemma zsmul_apply {A B : C} (s : ℤ) (f : A ⟶ B) (x : A) :
    (s • f).hom x = s • f.hom x := rfl

private lemma left_pairing_coordinate (p : ℕ) (x : ℤ) :
    (coordinate (p + 1)).hom.hom
      ((leftPairedZ.pairHomology p 1).hom (cls p x ⊗ₜ[ℤ] kClass)) =
        ((-1 : ℤ) ^ p) • x := by
  dsimp only [cls, kClass]
  rw [CochainGradedPairing.pairHomology_π_apply ℤ leftPairedZ p 1,
    coordinate_pi, CochainGradedPairing.pairCycles_i_apply ℤ leftPairedZ p 1,
    cycle_inclusion, kCycle_inclusion]
  change ((((-1 : ℤ) ^ p) • (ρ_ Z).hom).hom (x ⊗ₜ[ℤ] (1 : ℤ))) = _
  rw [zsmul_apply, rightUnitor_apply, one_smul]

private lemma left_pairing_value (p : ℕ) (x : ℤ) :
    (leftPairedZ.pairHomology p 1).hom (cls p x ⊗ₜ[ℤ] kClass) =
      cls (p + 1) (((-1 : ℤ) ^ p) • x) := by
  apply (ModuleCat.mono_iff_injective ((coordinate (p + 1)).hom)).mp inferInstance
  rw [left_pairing_coordinate, class_coordinate]

private abbrev δS := (sequence_shortExact 0 1).δ 0 1 rfl
private abbrev δT := (sequence_shortExact 1 (-1)).δ 1 2 rfl
private def inputClass : (K.homology 1 ⊗ constant.homology 0 : C) :=
  kClass ⊗ₜ[ℤ] cls 0 1
private def pairedSourceClass : constant.homology 2 :=
  (pairedZ.pairHomology 1 1).hom (kClass ⊗ₜ[ℤ] δS.hom (cls 0 1))
private def targetClass : constant.homology 2 :=
  δT.hom ((pairedZ.pairHomology 1 0).hom inputClass)
private def leftInputClass : (constant.homology 0 ⊗ K.homology 1 : C) :=
  cls 0 1 ⊗ₜ[ℤ] kClass
private def leftPairedSourceClass : constant.homology 2 :=
  (leftPairedZ.pairHomology 1 1).hom (δS.hom (cls 0 1) ⊗ₜ[ℤ] kClass)
private def leftTargetClass : constant.homology 2 :=
  δT.hom ((leftPairedZ.pairHomology 0 1).hom leftInputClass)

private lemma pairedSource_coordinate : (coordinate 2).hom.hom pairedSourceClass = 1 := by
  change (coordinate 2).hom.hom
    ((pairedZ.pairHomology 1 1).hom (kClass ⊗ₜ[ℤ]
      ((sequence_shortExact 0 1).δ 0 1 rfl).hom (cls 0 1))) = 1
  have hs : δS.hom (cls 0 1) = cls 1 1 := delta_value 0 1
  rw [hs]
  exact pairing_coordinate 1 1

private lemma target_coordinate : (coordinate 2).hom.hom targetClass = -1 := by
  change (coordinate 2).hom.hom
    (((sequence_shortExact 1 (-1)).δ 1 2 rfl).hom
      ((pairedZ.pairHomology 1 0).hom (kClass ⊗ₜ[ℤ] cls 0 1))) = -1
  rw [pairing_value]
  change (coordinate 2).hom.hom (δT.hom (cls 1 1)) = -1
  exact delta_coordinate 1 (-1)

private lemma leftSource_coordinate : (coordinate 2).hom.hom leftPairedSourceClass = -1 := by
  change (coordinate 2).hom.hom
    ((leftPairedZ.pairHomology 1 1).hom
      (((sequence_shortExact 0 1).δ 0 1 rfl).hom (cls 0 1) ⊗ₜ[ℤ] kClass)) = -1
  have hs : δS.hom (cls 0 1) = cls 1 1 := delta_value 0 1
  rw [hs, left_pairing_coordinate]
  simp

private lemma leftTarget_coordinate : (coordinate 2).hom.hom leftTargetClass = -1 := by
  change (coordinate 2).hom.hom
    (((sequence_shortExact 1 (-1)).δ 1 2 rfl).hom
      ((leftPairedZ.pairHomology 0 1).hom (cls 0 1 ⊗ₜ[ℤ] kClass))) = -1
  rw [left_pairing_value]
  simp only [pow_zero, one_smul]
  exact delta_coordinate 1 (-1)

private theorem connecting_identity :
    ((𝟙 (K.homology 1) ⊗ₘ δS) ≫ pairedZ.pairHomology 1 1 ≫
      (constant.homologyIsoOfEq (show 1 + (0 + 1) = 1 + 0 + 1 by omega)).hom) =
      ((-1 : ℤ) ^ 1) • (pairedZ.pairHomology 1 0 ≫ δT) :=
  CochainGradedPairing.pairHomology_delta_right ℤ
    (sequence_shortExact 0 1) (sequence_shortExact 1 (-1))
    pairedZ pairedMiddle pairedZ compatible_inclusion compatible_projection 1 0

private theorem left_connecting_identity :
    ((δS ⊗ₘ 𝟙 (K.homology 1)) ≫ leftPairedZ.pairHomology 1 1 ≫
      (constant.homologyIsoOfEq (show (0 + 1) + 1 = 0 + 1 + 1 by omega)).hom) =
      leftPairedZ.pairHomology 0 1 ≫ δT :=
  CochainGradedPairing.pairHomology_delta_left ℤ
    (sequence_shortExact 0 1) (sequence_shortExact 1 (-1))
    leftPairedZ leftPairedMiddle leftPairedZ
    left_compatible_inclusion left_compatible_projection 0 1

example : (sequence 0 1).ShortExact ∧ (sequence 1 (-1)).ShortExact :=
  ⟨sequence_shortExact 0 1, sequence_shortExact 1 (-1)⟩

example (n : ℕ) (hn : n ≠ 1) : IsZero (K.X n) := by
  simpa only [K, ite_eq_right hn] using (isZero_zero C)

example : ((middle 0 1).d 0 1).hom (0, 1) = (1, 0) := by
  exact (differential_lift 0 1).symm

example : ((middle 1 (-1)).d 1 2).hom (0, 1) = (-1, 0) := by
  exact (differential_lift 1 (-1)).symm

example :
    ((middle 1 (-1)).d 1 2).hom
      ((pairedMiddle.pair 1 0).hom ((K.iCycles 1).hom kCycle ⊗ₜ[ℤ] (0, 1))) =
      -((pairedMiddle.pair 1 1).hom
        ((K.iCycles 1).hom kCycle ⊗ₜ[ℤ] ((middle 0 1).d 0 1).hom (0, 1))) := by
  simpa only [Nat.add_zero, Nat.zero_add, pow_one, neg_one_zsmul, middle_XIso,
    ModuleCat.hom_id, LinearMap.id_apply] using
    pairedMiddle.pair_d_right_of_cycle ℤ 1 0 kCycle (0, 1)

example :
    ((middle 1 (-1)).d 1 2).hom
      ((pairedMiddle.pair 1 0).hom ((K.iCycles 1).hom kCycle ⊗ₜ[ℤ] (0, 1))) = (-1, 0) := by
  rw [kCycle_inclusion]
  change ((middle 1 (-1)).d 1 2).hom ((λ_ V).hom.hom ((1 : ℤ) ⊗ₜ[ℤ] (0, 1))) = _
  rw [leftUnitor_apply, one_smul]
  exact (differential_lift 1 (-1)).symm

example : (coordinate 2).hom.hom pairedSourceClass = 1 := pairedSource_coordinate
example : (coordinate 2).hom.hom targetClass = -1 := target_coordinate

example : pairedSourceClass = -targetClass := by
  have h := congrArg (fun f => f.hom inputClass) connecting_identity
  change pairedSourceClass = ((-1 : ℤ) ^ 1) • targetClass at h
  simpa only [pow_one, neg_one_zsmul] using h

example :
    ((middle 1 (-1)).d 1 2).hom
      ((leftPairedMiddle.pair 0 1).hom ((0, 1) ⊗ₜ[ℤ] (K.iCycles 1).hom kCycle)) =
      (leftPairedMiddle.pair 1 1).hom
        (((middle 0 1).d 0 1).hom (0, 1) ⊗ₜ[ℤ] (K.iCycles 1).hom kCycle) := by
  simpa only [Nat.add_zero, Nat.zero_add, middle_XIso,
    ModuleCat.hom_id, LinearMap.id_apply] using
    leftPairedMiddle.pair_d_left_of_cycle ℤ 0 1 (0, 1) kCycle

example :
    ((middle 1 (-1)).d 1 2).hom
      ((leftPairedMiddle.pair 0 1).hom ((0, 1) ⊗ₜ[ℤ] (K.iCycles 1).hom kCycle)) = (-1, 0) := by
  rw [kCycle_inclusion]
  change ((middle 1 (-1)).d 1 2).hom
    ((leftScalarPair V 0 1).hom ((0, 1) ⊗ₜ[ℤ] (1 : ℤ))) = _
  rw [leftScalarPair_one]
  simp only [pow_zero, one_zsmul]
  rw [rightUnitor_apply, one_smul]
  exact (differential_lift 1 (-1)).symm

example : leftPairedSourceClass = leftTargetClass := by
  have h := congrArg (fun f => f.hom leftInputClass) left_connecting_identity
  change leftPairedSourceClass = leftTargetClass at h
  exact h

example : (coordinate 2).hom.hom leftPairedSourceClass = -1 := leftSource_coordinate
example : (coordinate 2).hom.hom leftTargetClass = -1 := leftTarget_coordinate

example : targetClass ≠ 0 := by
  intro h
  have h' := congrArg (coordinate 2).hom.hom h
  rw [target_coordinate, map_zero] at h'
  exact (one_ne_zero : (1 : ℤ) ≠ 0) (neg_eq_zero.mp h')

example : pairedSourceClass ≠ 0 := by
  intro h
  have h' := congrArg (coordinate 2).hom.hom h
  rw [pairedSource_coordinate, map_zero] at h'
  exact (one_ne_zero : (1 : ℤ) ≠ 0) h'

example : (𝟙 (K.homology 1) ⊗ₘ δS) ≫ pairedZ.pairHomology 1 1 ≠
    pairedZ.pairHomology 1 0 ≫ δT := by
  intro h
  have h' := congrArg (fun f => (coordinate 2).hom.hom (f.hom inputClass)) h
  change (coordinate 2).hom.hom pairedSourceClass =
    (coordinate 2).hom.hom targetClass at h'
  rw [pairedSource_coordinate, target_coordinate] at h'
  norm_num at h'

end MathlibExtTest.CochainPairingConnectorSigns
