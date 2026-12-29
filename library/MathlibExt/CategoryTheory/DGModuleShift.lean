/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleConeShiftModelsShiftMap
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Shifts of cofibrant right DG modules

The pointwise shift by `n` with action sign `(-1)^(n p)` in degree `p` preserves cofibrancy.
-/

open CategoryTheory
open CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

universe u

section

variable {k : Type u} [CommRing k] {C : DGCat k}

namespace MathlibExt.CategoryTheory.DGModuleConeShiftModels

/-- Over a commutative ring, shift cochain complexes by `n` and multiply the shift
of each degree-`p` cochain by `(-1)^(n * p)` to preserve the DG differential. -/
@[expose] public noncomputable def shiftCochains (n : ℤ) :
    EnrichedFunctor (Cochains k) (Cochains k) (Cochains k) := by
  refine EnrichedFunctor.ofDGMap (fun X : Cochains k => X⟦n⟧)
    (fun {X Y} p => (n * p).negOnePow • Cochain.shiftLinearMap k X Y p n) ?_ ?_ ?_
  · intro X Y p f
    rw [dgDifferential_linearHomComplex, dgDifferential_linearHomComplex]
    change (n * (p + 1)).negOnePow • (δ p (p + 1) f).shift n =
      δ p (p + 1) ((n * p).negOnePow • (f : Cochain _ _ p).shift n)
    rw [δ_units_smul, Cochain.δ_shift, smul_smul, mul_add, mul_one, Int.negOnePow_add]
  · intro X
    rw [dgId_linearHomComplex, dgId_linearHomComplex]
    change (n * 0).negOnePow • (Cochain.ofHom (𝟙 X)).shift n = _
    rw [mul_zero, Int.negOnePow_zero, one_smul]
    refine Cochain.ext _ _ fun i j hij => ?_
    obtain rfl : j = i := by omega
    rw [Cochain.shift_v', Cochain.ofHom_v, Cochain.ofHom_v]
    rfl
  · intro X Y Z p q t f g h
    rw [dgComp_linearHomComplex, dgComp_linearHomComplex]
    change (n * t).negOnePow • ((p * q).negOnePow • Cochain.comp f g h).shift n =
      (p * q).negOnePow • Cochain.comp ((n * p).negOnePow • (f : Cochain _ _ p).shift n)
        ((n * q).negOnePow • (g : Cochain _ _ q).shift n) h
    rw [Cochain.shift_units_smul, smul_comm, show n * t = n * p + n * q by rw [← h, mul_add],
      Int.negOnePow_add, mul_smul, Cochain.units_smul_comp, Cochain.comp_units_smul]
    refine Cochain.ext _ _ fun i j hij => ?_
    simp only [Cochain.units_smul_v, Cochain.shift_v']
    rw [Cochain.comp_v _ _ h i (i + p) j rfl (by omega), Cochain.shift_v', Cochain.shift_v',
      Cochain.comp_v _ _ h (i + n) (i + p + n) (j + n) (by omega) (by omega)]

/-- For a right DG module over a commutative ring, the action of a degree-`p` arrow
after shifting by `n` is the shifted action multiplied by `(-1)^(n * p)`. -/
public theorem shiftCochains_map (M : RightModule k C) (n : ℤ) {x y : Cᵒᵖ} {p : ℤ}
    (a : DGHom k p x y) :
    (M.toEnrichedFunctor.comp (Cochains k) (shiftCochains n)).dgMap p a =
      (n * p).negOnePow • (M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).shift n := by
  rw [EnrichedFunctor.comp_dgMap]
  unfold shiftCochains
  generalize_proofs
  erw [EnrichedFunctor.dgMap_ofDGMap]
  · rfl
  all_goals assumption

end MathlibExt.CategoryTheory.DGModuleConeShiftModels

private noncomputable def shifted (M : RightModule k C) (n : ℤ) : ModuleShiftModel M n where
  module := ⟨M.toEnrichedFunctor.comp (Cochains k) (shiftCochains n)⟩
  valueIso _ := Iso.refl _
  action_eq x y p r a := by
    dsimp only [Iso.refl_hom, HomologicalComplex.id_f]
    rw [shiftCochains_map]
    change ((n * p).negOnePow • (M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).shift n).v
      r (r + p) rfl ≫ 𝟙 _ = 𝟙 _ ≫ shiftActionDegree M n x y p r a
    rw [Category.comp_id, Category.id_comp, Cochain.units_smul_v,
      Cochain.shift_v _ n r (r + p) rfl _ _ rfl rfl, shiftActionDegree]

private noncomputable def unshifted (M : RightModule k C) (n m : ℤ) (h : n + m = 0) :
    ModuleShiftModel (shifted M n).module m where
  module := M
  valueIso x := (shiftFunctorCompIsoId (Cochains k) n m h).symm.app (M.toEnrichedFunctor.obj x)
  action_eq x y p r a := by
    let z : Cochain _ _ p := M.toEnrichedFunctor.dgMap p a
    have act : shiftActionDegree (shifted M n).module m x y p r a =
        z.v (r + m + n) (r + p + m + n) (by omega) := by
      rw [shiftActionDegree, ← Cochain.shift_v _ m r (r + p) rfl _ _ rfl rfl]
      erw [shiftCochains_map M n a]
      change (m * p).negOnePow • (((n * p).negOnePow • z.shift n).shift m).v r (r + p) rfl = _
      rw [Cochain.shift_v', Cochain.units_smul_v, Cochain.shift_v', smul_smul,
        ← Int.negOnePow_add, ← add_mul, add_comm m, h, zero_mul, Int.negOnePow_zero, one_smul]
    have e (X : Cochains k) (i : ℤ) : ((shiftFunctorCompIsoId (Cochains k) n m h).inv.app X).f i =
        (X.XIsoOfEq (show i = i + m + n by omega)).hom := by
      simp only [shiftFunctorCompIsoId, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
        HomologicalComplex.comp_f, CochainComplex.shiftFunctorZero_inv_app_f,
        CochainComplex.shiftFunctorAdd'_hom_app_f', HomologicalComplex.XIsoOfEq, eqToIso,
        eqToHom_trans]
    rw [act]
    change z.v r (r + p) rfl ≫ ((shiftFunctorCompIsoId (Cochains k) n m h).inv.app
      (M.toEnrichedFunctor.obj y)).f (r + p) = ((shiftFunctorCompIsoId (Cochains k) n m h).inv.app
      (M.toEnrichedFunctor.obj x)).f r ≫ z.v (r + m + n) (r + p + m + n) (by omega)
    rw [e, e, Cochain.v_comp_XIsoOfEq_hom]
    suffices ∀ (i : ℤ) (hi : r = i), z.v r (r + p + m + n) (by omega) =
        ((M.toEnrichedFunctor.obj x).XIsoOfEq hi).hom ≫ z.v i (r + p + m + n) (by omega) from
      this _ (by omega)
    rintro _ rfl
    simp [HomologicalComplex.XIsoOfEq]

end

private theorem shifted_cofibrant {k : Type u} [Field k] {C : DGCat k} (M : RightModule k C)
    (hM : IsCofibrantModule M) (n : ℤ) : IsCofibrantModule (shifted M n).module := by
  intro N P p hp f
  -- Transpose the lifting problem along the shift adjunction at every object.
  let p' := dg_diagram_module_shift_map k C N P p (-n) (shifted N (-n)) (shifted P (-n))
  let f' := dg_diagram_module_shift_map k C _ P f (-n)
    (unshifted M n (-n) (add_neg_cancel n)) (shifted P (-n))
  have hpx (x : Cᵒᵖ) : moduleComponent p'.map x = (moduleComponent p x)⟦-n⟧' := by
    have e := p'.normalized x
    change moduleComponent p'.map x ≫ 𝟙 _ = 𝟙 _ ≫ (moduleComponent p x)⟦-n⟧' at e
    rwa [Category.comp_id, Category.id_comp] at e
  have hp' : IsModuleTrivialFibration p'.map := by
    intro x
    rw [hpx]
    exact ⟨(CochainComplex.quasiIso_shift_iff _ _).2 (hp x).1, fun i => (hp x).2 (i + -n)⟩
  obtain ⟨g, hg⟩ := hM _ _ p'.map hp' f'.map
  let g' := dg_diagram_module_shift_map k C M _ g n (shifted M n)
    (unshifted N (-n) n (neg_add_cancel n))
  refine ⟨g'.map, DGNatTrans.ext_dgApp fun x => ?_⟩
  let adj : shiftFunctor (Cochains k) n ⊣ shiftFunctor (Cochains k) (-n) :=
    (shiftEquiv (Cochains k) n).toAdjunction
  let X := M.toEnrichedFunctor.obj x
  let Y := N.toEnrichedFunctor.obj x
  let Z := P.toEnrichedFunctor.obj x
  have hf : moduleComponent f'.map x = adj.homEquiv X Z (moduleComponent f x) := by
    have e := f'.normalized x
    change moduleComponent f'.map x ≫ 𝟙 _ = adj.homEquiv X Z (moduleComponent f x) at e
    rwa [Category.comp_id] at e
  have hg' : moduleComponent g'.map x = (adj.homEquiv X Y).symm (moduleComponent g x) := by
    have e := g'.normalized x
    change moduleComponent g'.map x ≫ (shiftNegShift Y n).inv =
      𝟙 _ ≫ (moduleComponent g x)⟦n⟧' at e
    erw [Category.id_comp, Iso.comp_inv_eq] at e
    exact e
  have eq : moduleComponent (g'.map ≫ p) x = moduleComponent f x := by
    erw [moduleComponent_comp, hg', ← adj.homEquiv_naturality_right_symm,
      ← hpx, ← moduleComponent_comp, hg, hf, Equiv.symm_apply_apply]
  refine Cochain.ext _ _ fun i j hij => ?_
  obtain rfl : j = i := by omega
  exact congrArg (fun φ => φ.f j) eq

namespace WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

/-- The projective module shift has every value and all homogeneous actions fixed. -/
@[nolint defsWithUnderscore]
public noncomputable def dg_module_shift (k : Type u) [Field k] (C : DGCat k)
    (M : DGDerivedModules k C) (n : ℤ) : CofibrantShiftModel M n :=
  ⟨shifted M.obj n, shifted_cofibrant M.obj M.property n⟩

end WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
