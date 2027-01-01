/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGScalarExtensionModels
public import MathlibExt.CategoryTheory.DGCoinducedModule
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import MathlibExt.CategoryTheory.DGModuleCofibrantHom
import MathlibExt.Algebra.Homology.QuasiIsoElements
import MathlibExt.Algebra.Homology.KInjective.ConeCocycles
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# The unit of derived extension of scalars along a quasi-isomorphism

Let `f : C ⟶ D` be a DG functor over a commutative ring and `c` an object of `C` such that
`C(c, y) ⟶ D(f c, f y)` is a quasi-isomorphism for every `y`. For a cofibrant right DG module
`M` over `C`, the unit of extension of scalars `M(c) ⟶ (f_! M)(f c)` is a quasi-isomorphism. No
flatness over the ground ring is assumed. The file also compares the modules coinduced at `f c` and
at `c` from the same K-injective complex: restriction along `f` relates them by a quasi-isomorphism.
-/

public noncomputable section

open CategoryTheory Opposite
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGModuleHomogeneousMaps
open MathlibExt.CategoryTheory.DGModuleConeShiftModels (moduleCycle)
open MathlibExt.CategoryTheory.DGCoinducedModule
open CochainComplex.HomComplex

namespace MathlibExt.CategoryTheory.DGScalarExtensionUnit

universe u

variable {k : Type u} [CommRing k] {C D : DGCat k} (f : C ⟶ D)

/-- A homogeneous element acts on a restricted module through its image under `f`. -/
theorem act_restrictModule (N : RightModule k D) {x y : Cᵒᵖ} {p i j : ℤ}
    (a : DGHom k p x y) (h : i + p = j) (n : Fiber N (op (f.obj x.unop)) i) :
    act (restrictModule f N) a h n =
      act N (EnrichedFunctor.dgMap f p (a : DGHom k p y.unop x.unop) :
        DGHom k p (op (f.obj x.unop)) (op (f.obj y.unop))) h n := by
  unfold act
  have : (restrictModule f N).toEnrichedFunctor.dgMap p a =
      N.toEnrichedFunctor.dgMap p (EnrichedFunctor.dgMap f p (a : DGHom k p y.unop x.unop) :
        DGHom k p (op (f.obj x.unop)) (op (f.obj y.unop))) := by
    refine (EnrichedFunctor.comp_dgMap _ _ _).trans ?_
    rw [EnrichedFunctor.op_dgMap]
    rfl
  rw [this]
  rfl

variable (c : C) (J : Cochains k)

/-- Precomposition with `C(c, x) ⟶ D(f c, f x)` on one graded piece. -/
private def restrictAt (x : Cᵒᵖ) {i j : ℤ} (h : i + 0 = j) :
    Fiber (restrictModule f (coinduced (f.obj c) J)) x i →ₗ[k] Fiber (coinduced c J) x j where
  toFun θ := (Cochain.ofHom (f.map c x.unop)).comp
    (θ : Cochain (dgHomComplex k (f.obj c) (f.obj x.unop)) J i) (by omega : 0 + i = j)
  map_add' _ _ := Cochain.comp_add _ _ _ _
  map_smul' _ _ := Cochain.comp_smul _ _ _ _

private theorem restrictAt_v (x : Cᵒᵖ) {i j q l : ℤ} (h : i + 0 = j) (hq : q + j = l)
    (θ : Cochain (dgHomComplex k (f.obj c) (f.obj x.unop)) J i) (b : DGHom k q c x.unop) :
    ((restrictAt f c J x h θ : Cochain (dgHomComplex k c x.unop) J j).v q l hq).hom b =
      (θ.v q l (by omega)).hom (EnrichedFunctor.dgMap f q b) := by
  obtain rfl : j = i := by omega
  change (((Cochain.ofHom (f.map c x.unop)).comp θ (zero_add j)).v q l hq).hom b = _
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, EnrichedFunctor.dgMap_apply]
  rfl

private theorem restrictAt_act {x y : Cᵒᵖ} {p : ℤ} (a : DGHom k p x y) {i j i' j' : ℤ}
    (h : i + p = i') (e : i' + 0 = j') (e' : i + 0 = j) (g : j + p = j')
    (θ : Fiber (restrictModule f (coinduced (f.obj c) J)) x i) :
    restrictAt f c J y e (act (restrictModule f (coinduced (f.obj c) J)) a h θ) =
      (p * 0).negOnePow • act (coinduced c J) a g (restrictAt f c J x e' θ) := by
  obtain rfl : j = i := by omega
  rw [mul_zero, Int.negOnePow_zero, one_smul]
  refine (congrArg (restrictAt f c J y e)
    (act_restrictModule f (coinduced (f.obj c) J) a h θ)).trans ?_
  refine Cochain.ext _ _ fun q l hq => ModuleCat.hom_ext (LinearMap.ext fun (b :
    DGHom k q c y.unop) => ?_)
  let a' : DGHom k p y.unop x.unop := a
  have h₁ := coinduced_act_v (c := c) (J := J) a g (restrictAt f c J x e' θ) hq rfl b
  have h₂ := coinduced_act_v (c := f.obj c) (J := J) (x := op (f.obj x.unop))
    (y := op (f.obj y.unop)) (EnrichedFunctor.dgMap f p a') h θ (show q + i' = l by omega) rfl
    (EnrichedFunctor.dgMap f q b)
  refine (restrictAt_v f c J y e hq _ b).trans (h₂.trans (Eq.trans ?_ h₁.symm))
  rw [restrictAt_v f c J x e' _ θ, EnrichedFunctor.dgMap_dgComp]
  rfl

private theorem closed_restrictAt : dgDifferential k 0
    (ofMapAt (fun x _ _ h => restrictAt f c J x h) (by exact restrictAt_act f c J)) = 0 := by
  refine ext_mapAt fun x i j h θ => ?_
  obtain rfl : j = i + 1 := by omega
  rw [mapAt_dgDifferential _ x h (add_zero i) (add_zero (i + 1)), mapAt_zero,
    mapAt_ofMapAt _ (restrictAt_act f c J), mapAt_ofMapAt _ (restrictAt_act f c J)]
  let θ' : Cochain (dgHomComplex k (f.obj c) (f.obj x.unop)) J i := θ
  let φ := Cochain.ofHom (f.map c x.unop)
  have h₁ : ((coinduced c J).toEnrichedFunctor.obj x).d i (i + 1)
      (restrictAt f c J x (add_zero i) θ) = φ.comp (δ i (i + 1) θ') (zero_add _) :=
    (dgDifferential_linearHomComplex k i _).trans (δ_ofHom_comp _ _ _)
  have h₂ : ((restrictModule f (coinduced (f.obj c) J)).toEnrichedFunctor.obj x).d i (i + 1) θ =
      δ i (i + 1) θ' := dgDifferential_linearHomComplex k i θ'
  rw [h₁, h₂, zero_add, Int.negOnePow_one, Units.neg_smul, one_smul]
  exact add_neg_cancel _

/-- The comparison of the module over `D` coinduced at `f c`, restricted along `f`, with the module
over `C` coinduced at `c`: it precomposes with `C(c, x) ⟶ D(f c, f x)`. -/
def restrictCoinduced : restrictModule f (coinduced (f.obj c) J) ⟶ coinduced c J :=
  (exists_moduleCycle_eq _ (closed_restrictAt f c J)).choose

theorem moduleComponent_restrictCoinduced (x : Cᵒᵖ) (i : ℤ)
    (θ : Fiber (restrictModule f (coinduced (f.obj c) J)) x i) :
    (moduleComponent (restrictCoinduced f c J) x).f i θ =
      (Cochain.ofHom (f.map c x.unop)).comp
        (θ : Cochain (dgHomComplex k (f.obj c) (f.obj x.unop)) J i) (zero_add i) := by
  rw [← mapAt_moduleCycle, restrictCoinduced,
    (exists_moduleCycle_eq _ (closed_restrictAt f c J)).choose_spec,
    mapAt_ofMapAt _ (restrictAt_act f c J)]
  rfl

/-- For a K-injective complex `J`, the comparison of coinduced modules is a quasi-isomorphism at
every object `x` such that `C(c, x) ⟶ D(f c, f x)` is a quasi-isomorphism. -/
theorem quasiIso_restrictCoinduced [CochainComplex.IsKInjective J] (x : Cᵒᵖ)
    [QuasiIso (f.map c x.unop)] : QuasiIso (moduleComponent (restrictCoinduced f c J) x) := by
  rw [quasiIso_iff]
  intro n
  obtain ⟨i, rfl⟩ : ∃ i : ℤ, n = i + 1 := ⟨n - 1, by omega⟩
  rw [HomologicalComplex.moduleCat_quasiIsoAt_iff _ i (i + 1) (i + 1 + 1) (by simp) (by simp)]
  constructor
  · intro (θ : Cochain (dgHomComplex k (f.obj c) (f.obj x.unop)) J (i + 1)) hθ
      (w : Cochain (dgHomComplex k c x.unop) J i) hw
    replace hw := hw.trans (moduleComponent_restrictCoinduced f c J x (i + 1) θ)
    obtain ⟨u, _, hu, _⟩ := CochainComplex.exists_δ_eq_of_isKInjective (f.map c x.unop) J
      (l := i - 1) (by omega) rfl θ w
      ((dgDifferential_linearHomComplex k (i + 1) θ).symm.trans hθ)
      ((dgDifferential_linearHomComplex k i w).symm.trans hw)
    exact ⟨u, (dgDifferential_linearHomComplex k i u).trans hu⟩
  · intro (θ : Cochain (dgHomComplex k c x.unop) J (i + 1)) hθ
    obtain ⟨u, w, hu, hw⟩ := CochainComplex.exists_δ_eq_of_isKInjective (f.map c x.unop) J
      (l := i) rfl rfl 0 θ (by simp) (by
        rw [Cochain.comp_zero]
        exact (dgDifferential_linearHomComplex k (i + 1) θ).symm.trans hθ)
    let w' : Fiber (coinduced c J) x i := w
    refine ⟨u, -w', (dgDifferential_linearHomComplex k (i + 1) u).trans hu, ?_⟩
    have h₁ := moduleComponent_restrictCoinduced f c J x (i + 1) u
    have h₂ := (dgDifferential_linearHomComplex k i w).trans hw
    rw [map_neg]
    refine (congrArg₂ (fun a b : Fiber (coinduced c J) x (i + 1) => a + -b) h₁ h₂).trans ?_
    exact (by intros; abel : ∀ a b : Cochain (dgHomComplex k c x.unop) J (i + 1),
      a + -(a - b) = b) _ _

/-- Evaluation of a homogeneous map into the restriction of the module coinduced at `f c`, after the
comparison with the module coinduced at `c`. -/
theorem evalAt_dgComp_restrictCoinduced {M : RightModule k C} {X : RightModule k D} {r : ℤ}
    (v : DGHom k r M (restrictModule f (coinduced (f.obj c) J)))
    (η : DGHom k r X (coinduced (f.obj c) J))
    (φ : M.toEnrichedFunctor.obj (op c) ⟶ X.toEnrichedFunctor.obj (op (f.obj c)))
    (h : ∀ {i j : ℤ} (e : i + r = j) (m : Fiber M (op c) i),
      mapAt v (op c) e m = mapAt η (op (f.obj c)) e (φ.f i m)) :
    evalAt (dgComp k v (moduleCycle (restrictCoinduced f c J)) (add_zero r)) =
      (Cochain.ofHom φ).comp (evalAt η) (zero_add r) := by
  refine Cochain.ext _ _ fun i j e => ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  refine (evalAt_v _ e m).trans ?_
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v]
  refine Eq.trans ?_ (evalAt_v η e (φ.f i m)).symm
  rw [← h e m, mapAt_dgComp v _ (add_zero r) (op c) e e (add_zero j), mul_zero,
    Int.negOnePow_zero, one_smul, mapAt_moduleCycle]
  let θ : Cochain (dgHomComplex k (f.obj c) (f.obj c)) J j := mapAt v (op c) e m
  refine (congrArg (fun z : Cochain (dgHomComplex k c c) J j =>
    (z.v 0 j (zero_add j)).hom (dgId k c))
      (moduleComponent_restrictCoinduced f c J (op c) j θ)).trans ?_
  have h₁ : (f.map c c).f 0 (dgId k c) = dgId k (f.obj c) :=
    (EnrichedFunctor.dgMap_apply (F := f) (dgId k c)).symm.trans (EnrichedFunctor.dgMap_dgId f c)
  refine Eq.trans ?_ (congrArg (fun z => (θ.v 0 j (zero_add j)).hom z) h₁)
  dsimp only
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v]
  rfl

/-- **The unit of derived extension of scalars.** If `C(c, y) ⟶ D(f c, f y)` is a quasi-isomorphism
for every `y`, then the unit of extension of scalars of a cofibrant module along `f` is a
quasi-isomorphism at `c`. -/
theorem quasiIso_unit (R : RestrictionModel f) (S : ExtensionModel f R) (M : DGDerivedModules k C)
    (hf : ∀ y, QuasiIso (f.map c y)) (u : M.obj ⟶ R.functor.obj (S.functor.obj M).obj)
    (hu : moduleCycle u = S.unit M) : QuasiIso (moduleComponent u (op c)) := by
  obtain ⟨⟨obj, map, h₁, h₂⟩, objeq, compeq⟩ := R
  obtain rfl : obj = restrictModule f := funext objeq
  let R : EnrichedFunctor (Cochains k) (RightModule k D) (RightModule k C) :=
    ⟨restrictModule f, map, h₁, h₂⟩
  let X := (S.functor.obj M).obj
  let φ : M.obj.toEnrichedFunctor.obj (op c) ⟶ X.toEnrichedFunctor.obj (op (f.obj c)) :=
    moduleComponent u (op c)
  change QuasiIso φ
  refine CochainComplex.quasiIso_of_forall_isKInjective.{u} φ fun J _ β α hβ hα => ?_
  let I := coinduced (f.obj c) J
  let g := restrictCoinduced f c J
  let H := S.homIso M I
  -- The cochains `β` and `α` give homogeneous maps `v` and `a` out of `M`.
  let b : DGHom k 0 X I := ofCochain β
  let v : DGHom k 0 M.obj (restrictModule f I) := H.hom.f 0 b
  let a : DGHom k (-1) M.obj (coinduced c J) := ofCochain α
  -- The adjunction isomorphism in coordinates.
  have hR {r : ℤ} (η : DGHom k r X I) {i j : ℤ} (e : i + r = j) (z : Fiber X (op (f.obj c)) i) :
      mapAt (R.dgMap r η : DGHom k r (restrictModule f X) (restrictModule f I)) (op c) e z =
        mapAt η (op (f.obj c)) e z :=
    congrArg (fun ξ : Cochain (X.toEnrichedFunctor.obj (op (f.obj c)))
      (I.toEnrichedFunctor.obj (op (f.obj c))) r => (ξ.v i j e).hom z)
        (eq_of_heq (compeq X I r η (op c)))
  have hH {r : ℤ} (η : DGHom k r X I) {i j : ℤ} (e : i + r = j) (m : Fiber M.obj (op c) i) :
      mapAt (H.hom.f r η : DGHom k r M.obj (restrictModule f I)) (op c) e m =
        mapAt η (op (f.obj c)) e (φ.f i m) := by
    have h₃ : (H.hom.f r η : DGHom k r M.obj (restrictModule f I)) =
        dgComp k (moduleCycle u) (R.dgMap r η) (zero_add r) := by
      rw [hu]; exact S.hom_formula M I r η
    rw [h₃, mapAt_dgComp _ _ (zero_add r) (op c) e (add_zero i) e, zero_mul, Int.negOnePow_zero,
      one_smul, mapAt_moduleCycle]
    exact hR η e _
  have hinv {r : ℤ} (ν : DGHom k r M.obj (restrictModule f I)) :
      (H.hom.f r (H.inv.f r ν) : DGHom k r M.obj (restrictModule f I)) = ν := by
    rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, H.inv_hom_id]; rfl
  have hv : dgDifferential k 0 v = 0 := by
    have h₃ : dgDifferential k 0 b = 0 := ext_evalAt (by
      rw [evalAt_dgDifferential, evalAt_ofCochain]
      refine Eq.trans hβ (Cochain.ext _ _ fun i j e =>
        ModuleCat.hom_ext (LinearMap.ext fun m => ?_))
      rw [evalAt_v, mapAt_zero]; rfl)
    have h₄ := ConcreteCategory.congr_hom (H.hom.comm 0 (0 + 1)) b
    refine h₄.trans ((congrArg (H.hom.f (0 + 1)) h₃).trans (map_zero _))
  have ha : dgDifferential k (-1) a = dgComp k v (moduleCycle g) (add_zero 0) := by
    refine ext_evalAt ?_
    rw [evalAt_dgDifferential, evalAt_ofCochain]
    refine hα.trans (Eq.trans ?_ (evalAt_dgComp_restrictCoinduced f c J v b φ (hH b)).symm)
    rw [evalAt_ofCochain]
  obtain ⟨ν, ρ, hν, hρ⟩ := DGModuleCofibrantHom.exists_dgDifferential_eq (l := -2) v a M.property g
    (fun x => quasiIso_restrictCoinduced f c J x) hv ha
  let ν' : DGHom k (-1) X I := H.inv.f (-1) ν
  refine ⟨evalAt ν', evalAt ρ, ?_, ?_⟩
  · refine (evalAt_dgDifferential ν').symm.trans (Eq.trans (congrArg evalAt ?_)
      (evalAt_ofCochain β))
    have h₄ := ConcreteCategory.congr_hom (H.inv.comm (-1) (-1 + 1)) ν
    have h₅ : H.inv.f 0 (H.hom.f 0 b) = b := by
      rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, H.hom_inv_id]; rfl
    exact h₄.trans ((congrArg (H.inv.f 0) hν).trans h₅)
  · refine (evalAt_dgDifferential ρ).symm.trans ((congrArg evalAt hρ).trans ?_)
    rw [evalAt_sub]
    refine congrArg₂ (· - ·) (evalAt_dgComp_restrictCoinduced f c J ν ν' φ fun e m => ?_)
      (evalAt_ofCochain α)
    exact (congrArg (fun ξ => mapAt ξ (op c) e m) (hinv ν).symm).trans (hH ν' e m)

end MathlibExt.CategoryTheory.DGScalarExtensionUnit
