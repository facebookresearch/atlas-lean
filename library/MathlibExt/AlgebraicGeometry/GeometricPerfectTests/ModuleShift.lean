/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleConeShiftModels
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift

/-! # Shifts of right DG modules over a commutative ring -/

@[expose] public noncomputable section

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels CochainComplex.HomComplex

namespace MathlibExt.CategoryTheory.DGModuleShifts

universe u

variable {k : Type u} [CommRing k] {C : DGCat k}

/-- Simultaneous shift on the cochain Hom group, including the sign required by the differential. -/
def signedShift (s p : ℤ) (K L : Cochains k) :
    Cochain K L p →ₗ[k] Cochain (K⟦s⟧) (L⟦s⟧) p :=
  (s * p).negOnePow • Cochain.shiftLinearMap k K L p s

private theorem signedShift_d (s p : ℤ) {K L : Cochains k} (f : Cochain K L p) :
    signedShift s (p + 1) K L (δ p (p + 1) f) = δ p (p + 1) (signedShift s p K L f) := by
  change (s * (p + 1)).negOnePow • (δ p (p + 1) f).shift s =
    δ p (p + 1) ((s * p).negOnePow • f.shift s)
  rw [δ_units_smul, Cochain.δ_shift, smul_smul, mul_add, mul_one, Int.negOnePow_add]

private theorem signedShift_id (s : ℤ) (K : Cochains k) :
    signedShift s 0 K K (Cochain.ofHom (𝟙 K)) = Cochain.ofHom (𝟙 (K⟦s⟧)) := by
  change (s * 0).negOnePow • (Cochain.ofHom (𝟙 K)).shift s = _
  rw [mul_zero, Int.negOnePow_zero, one_smul]
  apply Cochain.ext₀
  intro i
  simp [Cochain.shift_v']

private theorem signedShift_comp (s : ℤ) {K L N : Cochains k} {p q r : ℤ} (h : p + q = r)
    (f : Cochain K L p) (g : Cochain L N q) :
    signedShift s r K N (f.comp g h) = (signedShift s p K L f).comp (signedShift s q L N g) h := by
  subst r
  change (s * (p + q)).negOnePow • (f.comp g rfl).shift s =
    ((s * p).negOnePow • f.shift s).comp ((s * q).negOnePow • g.shift s) _
  rw [Cochain.units_smul_comp, Cochain.comp_units_smul, smul_smul, mul_add, Int.negOnePow_add]
  congr 1
  apply Cochain.ext
  intro i j hij
  rw [Cochain.shift_v', Cochain.comp_v _ _ rfl (i + s) (i + p + s) (j + s) (by omega) (by omega),
    Cochain.comp_v _ _ rfl i (i + p) j rfl (by omega), Cochain.shift_v', Cochain.shift_v']

private theorem signedShift_dg_comp (s : ℤ) {K L N : Cochains k} {p q r : ℤ} (h : p + q = r)
    (f : DGHom k p K L) (g : DGHom k q L N) :
    signedShift s r K N (dgComp k f g h) = dgComp (X := K⟦s⟧) (Y := L⟦s⟧) (Z := N⟦s⟧) k
      (signedShift s p K L f) (signedShift s q L N g) h := by
  rw [dgComp_linearHomComplex, dgComp_linearHomComplex]
  simp only [Units.smul_def, map_zsmul, signedShift_comp]

/-- The DG shift on coefficient complexes multiplies a homogeneous cochain by the shift sign. -/
def shiftDG (s : ℤ) : EnrichedFunctor (Cochains k) (Cochains k) (Cochains k) :=
  EnrichedFunctor.ofDGMap (fun K ↦ K⟦s⟧) (fun {K L} p ↦ signedShift s p K L)
    (by
      intro K L p f
      rw [dgDifferential_linearHomComplex, dgDifferential_linearHomComplex]
      exact signedShift_d s p f)
    (by
      intro K
      rw [dgId_linearHomComplex, dgId_linearHomComplex]
      exact signedShift_id s K)
    (by
      intro K L N p q r f g h
      exact signedShift_dg_comp s h f g)

/-- The action of a degree-`p` morphism under the DG shift by `s`. -/
theorem shiftDG_dgMap (s p : ℤ) {K L : Cochains k} (f : DGHom k p K L) :
    (shiftDG (k := k) s).dgMap p f = (s * p).negOnePow • (f : Cochain K L p).shift s := by
  unfold shiftDG
  generalize_proofs
  apply EnrichedFunctor.dgMap_ofDGMap <;> assumption

/-- Shifting every coefficient complex with its signed action constructs a shift of the entire
right DG module. -/
def shiftModel (M : RightModule k C) (s : ℤ) : ModuleShiftModel M s where
  module := ⟨M.toEnrichedFunctor.comp (Cochains k) (shiftDG s)⟩
  valueIso x := Iso.refl ((M.toEnrichedFunctor.obj x)⟦s⟧)
  action_eq x y p i a := by
    have e : ((M.toEnrichedFunctor.comp (Cochains k) (shiftDG s)).dgMap p a :
        Cochain ((M.toEnrichedFunctor.obj x)⟦s⟧) ((M.toEnrichedFunctor.obj y)⟦s⟧) p) =
        (s * p).negOnePow • (M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).shift s :=
      (EnrichedFunctor.comp_dgMap M.toEnrichedFunctor (shiftDG s) a).trans
        (shiftDG_dgMap s p (M.toEnrichedFunctor.dgMap p a))
    let get (f : Cochain ((M.toEnrichedFunctor.obj x)⟦s⟧) ((M.toEnrichedFunctor.obj y)⟦s⟧) p) :=
      f.v i (i + p) rfl
    refine ((Category.comp_id _).trans ((congrArg get e).trans ?_)).trans
      (Category.id_comp (shiftActionDegree M s x y p i a)).symm
    change ((s * p).negOnePow • (M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).shift s).v i _ _ = _
    rw [Cochain.units_smul_v, Cochain.shift_v _ s i (i + p) rfl (i + s) (i + p + s) rfl rfl]
    rfl

end MathlibExt.CategoryTheory.DGModuleShifts
