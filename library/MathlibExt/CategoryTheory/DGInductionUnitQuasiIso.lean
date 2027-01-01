/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleAcyclicHom
public import MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
public import MathlibExt.CategoryTheory.EnrichedDGModuleRestriction
import MathlibExt.CategoryTheory.DGCoinducedModule
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# The unit of induction along a quasi-fully faithful DG functor

Let `f : C ⟶ D` be a DG functor over an arbitrary commutative ground ring. If `f` is a
quasi-isomorphism on the Hom complexes out of an object `z` of `C`, then for every cofibrant right
DG module `M` over `C` the unit from `M` to the restriction of its extension along `f` is a
quasi-isomorphism at `z`. The extension is any `ExtensionModel`, normalized by its enriched
adjunction with the restriction; no flatness of the Hom complexes is assumed.

The statement is derived here for these models. For extension and restriction along a DG functor
see B. Keller, *Deriving DG categories*, §6 (not read; unverified).
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MathlibExt.CategoryTheory.DGInductionUnitQuasiIso

open _root_.CategoryTheory _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGModuleAcyclicHom
open MathlibExt.CategoryTheory.DGModuleHomogeneousMaps (mapAt mapAt_dgComp)
open MathlibExt.CategoryTheory.DGCoinducedModule
open MathlibExt.CategoryTheory.PerfectDGModuleModels (act)
open CochainComplex CochainComplex.HomComplex

universe u
variable {k : Type u} [CommRing k]

section Evaluation

variable {C : DGCat k} {z : C} {W : Cochains k} {V V' : RightModule k C}

theorem evalAt_zero {n : ℤ} : evalAt (0 : DGHom k n V (coinduced z W)) = 0 := by
  simpa using evalAt_sub (0 : DGHom k n V (coinduced z W)) 0

theorem evalAt_d {n n' : ℤ} (h : n + 1 = n') (a : DGHom k n V (coinduced z W)) :
    evalAt (((dgHomComplex k V (coinduced z W)).d n n').hom a) =
      ((dgHomComplex k (V.toEnrichedFunctor.obj (op z)) W).d n n').hom (evalAt a) := by
  subst h
  exact (evalAt_dgDifferential a).trans (dgDifferential_linearHomComplex k n (evalAt a)).symm

theorem evalAt_dgComp {n n' q : ℤ} (a : DGHom k n V V') (b : DGHom k n' V' (coinduced z W))
    (h : n + n' = q) :
    evalAt (dgComp k a b h) = dgComp k (DGFunctor.dgApp k n (op z) a) (evalAt b) h := by
  refine Cochain.ext _ _ fun i j hij => ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  rw [evalAt_v, mapAt_dgComp a b h (op z) hij rfl (by omega),
    dgComp_v k _ _ h i (i + n) j rfl (by omega)]
  exact congrArg ((n * n').negOnePow • ·) (evalAt_v b (by omega) _).symm

theorem ofCochain_d {n n' : ℤ} (h : n + 1 = n')
    (l : DGHom k n (V.toEnrichedFunctor.obj (op z)) W) :
    ((dgHomComplex k V (coinduced z W)).d n n').hom (ofCochain l) =
      ofCochain (((dgHomComplex k (V.toEnrichedFunctor.obj (op z)) W).d n n').hom l) :=
  ext_evalAt (by rw [evalAt_d h, evalAt_ofCochain, evalAt_ofCochain])

theorem ofCochain_zero {n : ℤ} :
    ofCochain (0 : DGHom k n (V.toEnrichedFunctor.obj (op z)) W) = 0 :=
  ext_evalAt ((evalAt_ofCochain _).trans evalAt_zero.symm)

end Evaluation

section Restriction

variable {C D : DGCat k} (f : C ⟶ D) (z : C) (W : Cochains k)

theorem restrictModule_dgMap (V : RightModule k D) {x y : Cᵒᵖ} {p : ℤ} (a : DGHom k p x y) :
    (restrictModule f V).toEnrichedFunctor.dgMap p a =
      V.toEnrichedFunctor.dgMap p (X := op (f.obj x.unop)) (Y := op (f.obj y.unop))
        (f.dgMap p a) := by
  refine (EnrichedFunctor.comp_dgMap (EnrichedFunctor.op (V := Cochains k) f)
    V.toEnrichedFunctor a).trans ?_
  rw [EnrichedFunctor.op_dgMap]
  rfl

theorem precomp_apply {F G : Cochains k} (φ : F ⟶ G) (W : Cochains k) (i : ℤ)
    (ξ : Cochain G W i) (s t : ℤ) (hs : s + i = t) (g : F.X s) :
    ((linearHomComplexPrecomp k φ W).f i ξ : Cochain F W i).v s t hs g =
      ξ.v s t hs (φ.f s g) := by
  have e : ((linearHomComplexPrecomp k φ W).f i ξ : Cochain F W i) =
    (Cochain.ofHom φ).comp ξ (zero_add i) := linearHomComplexPrecomp_f_apply φ W i ξ
  rw [e, Cochain.zero_cochain_comp_v, Cochain.ofHom_v]
  rfl

/-- Precomposition with the Hom maps of a DG functor `f`, as a map from the restriction of
`coinduced (f z) W` to `coinduced z W`: the map given by evaluation at the identity of `f z`. -/
def coinducedRestrictHom : DGHom k 0 (restrictModule f (coinduced (f.obj z) W)) (coinduced z W) :=
  ofCochain (evalAt (dgId k (coinduced (f.obj z) W)) :)

theorem dgDifferential_coinducedRestrictHom :
    dgDifferential k 0 (coinducedRestrictHom f z W) = 0 := by
  refine (ofCochain_d (zero_add 1) _).trans ((congrArg ofCochain ?_).trans ofCochain_zero)
  exact (evalAt_d (zero_add 1) _).symm.trans
    ((congrArg evalAt (dgDifferential_dgId k _)).trans evalAt_zero)

/-- The restriction map of `coinducedRestrictHom`, as a morphism. -/
def coinducedRestrict : restrictModule f (coinduced (f.obj z) W) ⟶ coinduced z W :=
  ofCycle _ (dgDifferential_coinducedRestrictHom f z W)

theorem moduleComponent_coinducedRestrict (y : Cᵒᵖ) :
    moduleComponent (coinducedRestrict f z W) y =
      linearHomComplexPrecomp k (f.map z y.unop) W := by
  refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun ξ => ?_)
  refine Cochain.ext _ _ fun s t hs => ModuleCat.hom_ext (LinearMap.ext fun g => ?_)
  rw [moduleComponent_f_eq, coinducedRestrict, moduleCycle_ofCycle]
  refine (mapAt_coinduced_v (coinducedRestrictHom f z W) (add_zero i) hs rfl ξ g).trans ?_
  rw [coinducedRestrictHom, evalAt_ofCochain]
  have e : act (restrictModule f (coinduced (f.obj z) W)) (x := y) (y := op z) g rfl ξ =
      act (coinduced (f.obj z) W) (x := op (f.obj y.unop)) (y := op (f.obj z)) (f.dgMap s g)
        rfl ξ :=
    congrArg (fun φ => ModuleCat.Hom.hom (Cochain.v φ i (i + s) rfl) ξ) (restrictModule_dgMap f _ g)
  rw [e]
  refine (mapAt_coinduced_v (dgId k (coinduced (f.obj z) W)) (add_zero i) hs rfl ξ
    (f.dgMap s g)).symm.trans (Eq.trans ?_ (precomp_apply (f.map z y.unop) W i ξ s t hs g).symm)
  rw [mapAt, DGFunctor.dgApp_dgId, dgId_linearHomComplex, EnrichedFunctor.dgMap_apply]
  rfl

/-- Restriction of a homogeneous map along `f`, componentwise. -/
def restrictHom {V V' : RightModule k D} {n : ℤ} (a : DGHom k n V V') :
    DGHom k n (restrictModule f V) (restrictModule f V') :=
  (enriched_dg_module_restriction k C D f).functor.dgMap n a

theorem dgApp_restrictHom {V V' : RightModule k D} {n : ℤ} (a : DGHom k n V V') (x : Cᵒᵖ) :
    DGFunctor.dgApp k n x (restrictHom f a) = DGFunctor.dgApp k n (op (f.obj x.unop)) a :=
  eq_of_heq ((enriched_dg_module_restriction k C D f).component_eq V V' n a x)

end Restriction

section Unit

variable {C D : DGCat k} (f : C ⟶ D) {M : RightModule k C} {L : RightModule k D}
  (u : M ⟶ restrictModule f L)

theorem restrictHom_d {V V' : RightModule k D} {n : ℤ} (a : DGHom k n V V') :
    restrictHom f (dgDifferential k n a) = dgDifferential k n (restrictHom f a) :=
  (enriched_dg_module_restriction k C D f).functor.dgMap_dgDifferential a

/-- Composition of the restriction of a homogeneous map with `u`. -/
def adj {N : RightModule k D} {n : ℤ} (a : DGHom k n L N) : DGHom k n M (restrictModule f N) :=
  dgComp k (moduleCycle u) (restrictHom f a) (zero_add n)

theorem d_moduleCycle (n : ℤ) (hn : 0 + 1 = n) :
    ((dgHomComplex k M (restrictModule f L)).d 0 n).hom (moduleCycle u) = 0 := by
  subst hn; exact dgDifferential_moduleCycle u

theorem adj_d {N : RightModule k D} {n n' : ℤ} (h : n + 1 = n') (a : DGHom k n L N) :
    adj f u (((dgHomComplex k L N).d n n').hom a) =
      ((dgHomComplex k M (restrictModule f N)).d n n').hom (adj f u a) := by
  subst h
  rw [adj, adj, dgHomComplex_d_dgComp k rfl rfl rfl, d_moduleCycle f u _ rfl, zero_dgComp,
    zero_add, Int.negOnePow_zero, one_smul, restrictHom_d]

theorem adj_zero {N : RightModule k D} {n : ℤ} : adj f u (0 : DGHom k n L N) = 0 := by
  rw [adj, restrictHom, map_zero, dgComp_zero]

variable (z : C) (W : Cochains k)

theorem evalAt_adj {n : ℤ} (a : DGHom k n L (coinduced (f.obj z) W)) :
    evalAt (dgComp k (adj f u a) (coinducedRestrictHom f z W) (add_zero n)) =
      dgComp k (DGFunctor.dgApp k 0 (op z) (moduleCycle u)) (evalAt a :) (zero_add n) := by
  rw [evalAt_dgComp, coinducedRestrictHom, evalAt_ofCochain, adj, DGFunctor.dgApp_dgComp,
    dgApp_restrictHom]
  refine (dgComp_assoc k _ _ _ (zero_add n) (add_zero n) (by omega)).trans ?_
  congr 1
  exact (evalAt_dgComp a (dgId k _) (add_zero n)).symm.trans (congrArg evalAt (dgComp_dgId k a))

variable [W.IsKInjective] (hM : IsCofibrantModule M)
  (hu : ∀ (N : RightModule k D) (n : ℤ), Function.Bijective (adj (N := N) (n := n) f u))
  (hz : ∀ y : C, QuasiIso (f.map z y))

include hM hu hz

omit hM hu in
theorem acyclic_cone : Acyclic (coneModule (coinducedRestrict f z W)) := by
  refine acyclic_coneModule _ fun y => ?_
  rw [moduleComponent_coinducedRestrict]
  have := hz y.unop
  exact quasiIso_linearHomComplexPrecomp _ W

theorem exists_extension (l : DGHom k 0 (M.toEnrichedFunctor.obj (op z)) W)
    (hl : ((dgHomComplex k _ W).d 0 1).hom l = 0) :
    ∃ m : DGHom k 0 (L.toEnrichedFunctor.obj (op (f.obj z))) W,
      ((dgHomComplex k _ W).d 0 1).hom m = 0 ∧
      ∃ w : DGHom k (-1) (M.toEnrichedFunctor.obj (op z)) W,
        dgComp k (DGFunctor.dgApp k 0 (op z) (moduleCycle u)) m (add_zero 0) =
          l + ((dgHomComplex k _ W).d (-1) 0).hom w := by
  let T := coinducedRestrict f z W
  have hT : moduleCycle T = coinducedRestrictHom f z W := moduleCycle_ofCycle _ _
  let g : DGHom k 0 M (coinduced z W) := ofCochain l
  have hg : ((dgHomComplex k _ _).d 0 1).hom g = 0 :=
    (ofCochain_d (zero_add 1) l).trans ((congrArg ofCochain hl).trans ofCochain_zero)
  let c : DGHom k 0 M (coneModule T) := dgComp k g (moduleCycle (coneInclusion T)) (add_zero 0)
  have hi : ((dgHomComplex k _ _).d 0 1).hom (moduleCycle (coneInclusion T)) = 0 :=
    dgDifferential_moduleCycle _
  have hc : ((dgHomComplex k _ _).d 0 1).hom c = 0 := by
    rw [dgHomComplex_d_dgComp k (zero_add 1) (zero_add 1) (zero_add 1), hg, hi, zero_dgComp,
      dgComp_zero, smul_zero, add_zero]
  obtain ⟨b, hb⟩ := (acyclic_iff_exists_d_eq _).1
    (acyclic_dgHomComplex hM (acyclic_cone f z W hz)) _ _ _ (neg_add_cancel 1) (zero_add 1) c hc
  let x : DGHom k 0 M (restrictModule f (coinduced (f.obj z) W)) :=
    dgComp k b (coneProjection T) (neg_add_cancel 1)
  let y : DGHom k (-1) M (coinduced z W) := dgComp k b (coneSnd T) (add_zero (-1))
  have hx : ((dgHomComplex k _ _).d 0 1).hom x = 0 := by
    have hp : ((dgHomComplex k _ _).d 1 2).hom (coneProjection T) = 0 :=
      dgDifferential_coneProjection T
    rw [dgHomComplex_d_dgComp k (neg_add_cancel 1) (one_add_one_eq_two) (zero_add 1), hb, hp,
      dgComp_zero, smul_zero, add_zero, dgComp_assoc k _ _ _ (add_zero 0) (zero_add 1) (by omega),
      coneInclusion_comp_coneProjection, dgComp_zero]
  have hy : ((dgHomComplex k _ _).d (-1) 0).hom y =
      g + dgComp k x (moduleCycle T) (add_zero 0) := by
    have hs : ((dgHomComplex k _ _).d 0 1).hom (coneSnd T) =
      -dgComp k (coneProjection T) (moduleCycle T) (add_zero 1) := dgDifferential_coneSnd T
    rw [dgHomComplex_d_dgComp k (neg_add_cancel 1) (zero_add 1) (neg_add_cancel 1), hb, hs,
      dgComp_neg, dgComp_assoc k _ _ _ (add_zero 0) (add_zero 0) (by omega),
      coneInclusion_comp_coneSnd, dgComp_dgId, Int.negOnePow_neg, Int.negOnePow_one,
      Units.neg_smul, one_smul, neg_neg,
      dgComp_assoc k _ _ _ (neg_add_cancel 1) (add_zero 1) (by omega)]
  obtain ⟨a, ha⟩ := (hu _ 0).2 (-x)
  have ha' : ((dgHomComplex k _ _).d 0 1).hom a = 0 := by
    apply (hu _ _).1
    rw [adj_d f u (zero_add 1), ha, adj_zero, map_neg, hx, neg_zero]
  refine ⟨evalAt a, by rw [← evalAt_d (zero_add 1), ha', evalAt_zero], -evalAt y, ?_⟩
  rw [← evalAt_adj, ha, neg_dgComp, ← hT, eq_sub_of_add_eq' hy.symm, neg_sub, evalAt_sub,
    evalAt_d (neg_add_cancel 1), evalAt_ofCochain, map_neg]
  exact sub_eq_add_neg _ _

theorem exists_primitive (m : DGHom k 0 (L.toEnrichedFunctor.obj (op (f.obj z))) W)
    (hm : ((dgHomComplex k _ W).d 0 1).hom m = 0)
    (w : DGHom k (-1) (M.toEnrichedFunctor.obj (op z)) W)
    (hw : dgComp k (DGFunctor.dgApp k 0 (op z) (moduleCycle u)) m (add_zero 0) =
      ((dgHomComplex k _ W).d (-1) 0).hom w) :
    ∃ w' : DGHom k (-1) (L.toEnrichedFunctor.obj (op (f.obj z))) W,
      ((dgHomComplex k _ W).d (-1) 0).hom w' = m := by
  let T := coinducedRestrict f z W
  have hT : moduleCycle T = coinducedRestrictHom f z W := moduleCycle_ofCycle _ _
  let μ : DGHom k 0 L (coinduced (f.obj z) W) := ofCochain m
  have hμ : ((dgHomComplex k _ _).d 0 1).hom μ = 0 :=
    (ofCochain_d (zero_add 1) m).trans ((congrArg ofCochain hm).trans ofCochain_zero)
  let g := adj f u μ
  have hg : ((dgHomComplex k _ _).d 0 1).hom g = 0 := by
    rw [← adj_d f u (zero_add 1), hμ, adj_zero]
  let q : DGHom k (-1) M (coinduced z W) := ofCochain w
  have hq : ((dgHomComplex k _ _).d (-1) 0).hom q = dgComp k g (moduleCycle T) (add_zero 0) := by
    refine ext_evalAt ?_
    rw [hT, evalAt_adj, evalAt_ofCochain, hw, evalAt_d (neg_add_cancel 1), evalAt_ofCochain]
  have hi : ((dgHomComplex k _ _).d 0 1).hom (moduleCycle (coneInclusion T)) = 0 :=
    dgDifferential_moduleCycle _
  have hl : ((dgHomComplex k _ _).d (-1) 0).hom (coneInl T) =
    dgComp k (moduleCycle T) (moduleCycle (coneInclusion T)) (add_zero 0) :=
      dgDifferential_coneInl T
  let c : DGHom k (-1) M (coneModule T) := dgComp k g (coneInl T) (zero_add (-1)) -
    dgComp k q (moduleCycle (coneInclusion T)) (add_zero (-1))
  have hcd : c = dgComp k g (coneInl T) (zero_add (-1)) +
    -dgComp k q (moduleCycle (coneInclusion T)) (add_zero (-1)) := sub_eq_add_neg _ _
  have hc : ((dgHomComplex k _ _).d (-1) 0).hom c = 0 := by
    rw [map_sub, dgHomComplex_d_dgComp k (zero_add 1) (neg_add_cancel 1) (neg_add_cancel 1),
      dgHomComplex_d_dgComp k (neg_add_cancel 1) (zero_add 1) (neg_add_cancel 1), hg, hi, hq, hl,
      zero_dgComp, zero_add, Int.negOnePow_zero, one_smul, dgComp_zero, smul_zero, add_zero,
      dgComp_assoc k _ _ _ (add_zero 0) (add_zero 0) (by omega), sub_self]
  obtain ⟨b, hb⟩ := (acyclic_iff_exists_d_eq _).1
    (acyclic_dgHomComplex hM (acyclic_cone f z W hz)) (-2) (-1) 0 (by norm_num)
    (neg_add_cancel 1) c hc
  let t : DGHom k (-1) M (restrictModule f (coinduced (f.obj z) W)) :=
    dgComp k b (coneProjection T) (by norm_num)
  have ht : ((dgHomComplex k _ _).d (-1) 0).hom t = -g := by
    have hp : ((dgHomComplex k _ _).d 1 2).hom (coneProjection T) = 0 :=
      dgDifferential_coneProjection T
    rw [dgHomComplex_d_dgComp k (show (-2 : ℤ) + 1 = -1 by norm_num) one_add_one_eq_two
      (neg_add_cancel 1), hb, hp, dgComp_zero, smul_zero, add_zero, hcd, add_dgComp,
      neg_dgComp, dgComp_assoc k _ _ _ (zero_add (-1)) (neg_add_cancel 1) (by omega),
      dgComp_assoc k _ _ _ (add_zero (-1)) (zero_add 1) (by omega),
      coneInl_comp_coneProjection, coneInclusion_comp_coneProjection, dgComp_zero, neg_zero,
      add_zero, dgComp_neg, dgComp_dgId]
  obtain ⟨a, ha⟩ := (hu _ (-1)).2 (-t)
  have ha' : ((dgHomComplex k _ _).d (-1) 0).hom a = μ := by
    apply (hu _ _).1
    rw [adj_d f u (neg_add_cancel 1), ha, map_neg, ht, neg_neg]
  exact ⟨evalAt a, by rw [← evalAt_d (neg_add_cancel 1), ha', evalAt_ofCochain]⟩

omit hM hu hz [W.IsKInjective] in
theorem single_eq_zero (I : ModuleCat.{u} k) {j i : ℤ} (h : i ≠ j)
    (v : ((HomologicalComplex.single (ModuleCat.{u} k) (ComplexShape.up ℤ) j).obj I).X i) :
    v = 0 := by
  have := ModuleCat.subsingleton_of_isZero
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) j I i h)
  exact Subsingleton.elim _ _

omit [W.IsKInjective] in
/-- **The unit of a corepresented restriction is a quasi-isomorphism.** -/
theorem quasiIso_moduleComponent_of_bijective : QuasiIso (moduleComponent u (op z)) := by
  rw [quasiIso_iff_exists]
  intro i j l hi hj
  let A := M.toEnrichedFunctor.obj (op z)
  let B := L.toEnrichedFunctor.obj (op (f.obj z))
  let φ : A ⟶ B := moduleComponent u (op z)
  have hφ (n : ℤ) : φ.f n = (DGFunctor.dgApp k 0 (op z) (moduleCycle u) : Cochain A B 0).v n n
    (add_zero n) := moduleComponent_f_eq u (op z) n
  let W (I : ModuleCat.{u} k) : Cochains k :=
    (HomologicalComplex.single (ModuleCat.{u} k) (ComplexShape.up ℤ) j).obj I
  have hW (I : ModuleCat.{u} k) [Injective I] : (W I).IsKInjective := by
    have (n : ℤ) : Injective ((W I).X n) := by
      by_cases h : n = j
      · subst h
        exact Injective.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n I).symm
          inferInstance
      · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) j I n h).injective
    exact isKInjective_of_injective (W I) j
  have closed {K : Cochains k} (I : ModuleCat.{u} k) (t : K.X j ⟶ (W I).X j)
      (ht : K.d i j ≫ t = 0) :
      ((dgHomComplex k K (W I)).d 0 1).hom (Cochain.single t 0 : Cochain K (W I) 0) = 0 := by
    refine (linearHomComplex_d_hom_apply k K (W I) 0 1 _).trans ?_
    have h₀ : t ≫ (W I).d j l = 0 := by
      ext v
      exact single_eq_zero I (by omega) _
    rw [Cochain.δ_single t 0 1 (zero_add 1) i l hi hj, ht, h₀, Cochain.single_zero,
      Cochain.single_zero, smul_zero, add_zero]
  have vanish {K : Cochains k} (I : ModuleCat.{u} k) (w : Cochain K (W I) (-1)) (v : K.X j)
      (hv : K.d j l v = 0) : (((dgHomComplex k K (W I)).d (-1) 0).hom w : Cochain K (W I) 0).v j j
        (add_zero j) v = 0 := by
    have e : (((dgHomComplex k K (W I)).d (-1) 0).hom w : Cochain K (W I) 0) = δ (-1) 0 w :=
      linearHomComplex_d_hom_apply k K (W I) (-1) 0 w
    rw [e, δ_v (-1) 0 (neg_add_cancel 1) w j j (add_zero j) i l (by omega) hj]
    change (W I).d i j (w.v j i (by omega) v) + (0 : ℤ).negOnePow •
      w.v l j (by omega) (K.d j l v) = 0
    rw [hv, single_eq_zero I (by omega) (w.v j i (by omega) v), map_zero, map_zero, smul_zero,
      add_zero]
  have exists_fn (K : Cochains k) (S : Submodule k (K.X j)) : ∃ (I : ModuleCat.{u} k)
      (_ : Injective I) (t : K.X j ⟶ (W I).X j), ∀ v, t v = 0 ↔ v ∈ S := by
    let Q : ModuleCat.{u} k := ModuleCat.of k (K.X j ⧸ S)
    let r : Q ⟶ (W (Injective.under Q)).X j := Injective.ι Q ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) j (Injective.under Q)).inv
    refine ⟨Injective.under Q, inferInstance, ModuleCat.ofHom S.mkQ ≫ r, fun v => ?_⟩
    change r (S.mkQ v) = 0 ↔ _
    exact ((injective_iff_map_eq_zero' r.hom).1 ((ModuleCat.mono_iff_injective r).1 inferInstance)
      _).trans (Submodule.Quotient.mk_eq_zero S)
  have closed_v {K : Cochains k} (I : ModuleCat.{u} k) (m : Cochain K (W I) 0)
      (hm : ((dgHomComplex k K (W I)).d 0 1).hom m = 0) (v : K.X i) :
      m.v j j (add_zero j) (K.d i j v) = 0 := by
    have e : δ 0 1 m = 0 := (linearHomComplex_d_hom_apply k K (W I) 0 1 m).symm.trans hm
    have e' := congrArg (fun q => ModuleCat.Hom.hom q v) (Cochain.congr_v e i j hi)
    rw [δ_zero_cochain_v] at e'
    change (W I).d i j (m.v i i (add_zero i) v) - m.v j j (add_zero j) (K.d i j v) = 0 at e'
    rwa [single_eq_zero I (by omega) (m.v i i (add_zero i) v), map_zero, zero_sub,
      neg_eq_zero] at e'
  have comp_v (I : ModuleCat.{u} k) (m : Cochain B (W I) 0) (n : ℤ) (v : A.X n) :
      (dgComp k (DGFunctor.dgApp k 0 (op z) (moduleCycle u)) (m : DGHom k 0 B (W I))
        (add_zero 0) : Cochain A (W I) 0).v n n (add_zero n) v =
          m.v n n (add_zero n) (φ.f n v) := by
    rw [dgComp_v k _ _ (add_zero 0) n n n (add_zero n) (add_zero n), hφ, mul_zero,
      Int.negOnePow_zero, one_smul]
    rfl
  constructor
  · intro a ha b hb
    obtain ⟨I, _, t, ht⟩ := exists_fn A (LinearMap.range (A.d i j).hom)
    have := hW I
    have ht₀ : A.d i j ≫ t = 0 := by
      ext v
      exact (ht _).2 ⟨v, rfl⟩
    obtain ⟨m, hm, w, hw⟩ := exists_extension f u z (W I) hM hu hz _ (closed I t ht₀)
    have e := congrArg (fun c : Cochain A (W I) 0 => c.v j j (add_zero j) a) hw
    have e₁ := (comp_v I m j a).symm.trans e
    have e₂ : m.v j j (add_zero j) (φ.f j a) = t a := by
      refine e₁.trans ((congrArg₂ (· + ·) rfl (vanish I w a ha)).trans ((add_zero _).trans ?_))
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Cochain.single_v t 0 (add_zero j))) a
    exact (ht a).1 (e₂.symm.trans ((congrArg (m.v j j (add_zero j)) hb.symm).trans
      (closed_v I m hm b)))
  · intro b hb
    obtain ⟨I, _, t, ht⟩ := exists_fn B (LinearMap.range (B.d i j).hom ⊔
      (LinearMap.ker (A.d j l).hom).map (φ.f j).hom)
    have := hW I
    have ht₀ : B.d i j ≫ t = 0 := by
      ext v
      exact (ht _).2 (Submodule.mem_sup_left ⟨v, rfl⟩)
    have : Injective ((W I).X j) :=
      Injective.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) j I).symm
        inferInstance
    obtain ⟨w, hw⟩ : ∃ w : A.X l ⟶ (W I).X j, A.d j l ≫ w = φ.f j ≫ t := by
      let S := ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker (A.d j l).hom).subtype) (A.d j l)
        (by ext v; exact v.2)
      have hS : S.Exact := (ShortComplex.moduleCat_exact_iff S).2 fun v hv => ⟨⟨v, hv⟩, rfl⟩
      have h₀ : S.f ≫ φ.f j ≫ t = 0 := by
        ext v
        exact (ht _).2 (Submodule.mem_sup_right ⟨v, v.2, rfl⟩)
      exact ⟨hS.descToInjective _ h₀, hS.comp_descToInjective _ h₀⟩
    obtain ⟨w', hw'⟩ := exists_primitive f u z (W I) hM hu hz _ (closed I t ht₀)
      (Cochain.single w (-1) : Cochain A (W I) (-1)) (by
        refine Cochain.ext₀ _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
        by_cases hn : n = j
        · subst hn
          refine (comp_v I _ n v).trans ?_
          have e : (((dgHomComplex k A (W I)).d (-1) 0).hom (Cochain.single w (-1) :
              Cochain A (W I) (-1)) : Cochain A (W I) 0) = δ (-1) 0 (Cochain.single w (-1)) :=
            linearHomComplex_d_hom_apply k A (W I) (-1) 0 _
          rw [e, δ_v (-1) 0 (neg_add_cancel 1) _ n n (add_zero n) i l (by omega) hj,
            Cochain.single_v, Cochain.single_v, hw, Int.negOnePow_zero, one_smul,
            Cochain.single_v_eq_zero _ _ _ _ _ (by omega), Limits.zero_comp, zero_add]
          rfl
        · exact (single_eq_zero I hn _).trans (single_eq_zero I hn _).symm)
    have e := vanish I w' b hb
    rw [hw', Cochain.single_v] at e
    obtain ⟨_, ⟨b', rfl⟩, _, ⟨a, ha, rfl⟩, h⟩ := Submodule.mem_sup.1 ((ht b).1 e)
    refine ⟨a, -b', ha, ?_⟩
    rw [map_neg, ← h]
    exact (add_neg_cancel_comm _ _).symm

end Unit

/-- **The unit of induction along a quasi-fully faithful DG functor is a quasi-isomorphism.** Let
`E` be an extension model along a DG functor `f : C ⟶ D`, normalized against the restriction model
`R`, and let `z` be an object of `C` for which `C(z, y) ⟶ D(f z, f y)` is a quasi-isomorphism for
every object `y` of `C`. Then for every cofibrant right DG module `M` over `C` the component at `z`
of the unit from `M` to the restriction of `E M` is a quasi-isomorphism. -/
public theorem quasiIso_moduleComponent_unit {C D : DGCat k} {f : C ⟶ D} {R : RestrictionModel f}
    (E : ExtensionModel f R) (M : DGDerivedModules k C) (z : C)
    (hz : ∀ y : C, QuasiIso (f.map z y)) :
    QuasiIso (moduleComponent (ofCycle (E.unit M) (E.unit_closed M)) (op z)) := by
  obtain ⟨⟨obj, map, map_id, map_comp⟩, hobj, hR⟩ := R
  obtain rfl : obj = restrictModule f := funext hobj
  refine quasiIso_moduleComponent_of_bijective f (ofCycle (E.unit M) (E.unit_closed M)) z
    M.property (fun N n => ?_) hz
  have e : adj (N := N) (n := n) f (ofCycle (E.unit M) (E.unit_closed M)) =
      fun a => (E.homIso M N).hom.f n a := by
    funext a
    refine Eq.trans ?_ (E.hom_formula M N n a).symm
    rw [adj, moduleCycle_ofCycle]
    congr 1
    refine DGFunctor.dgHom_ext k fun x => ?_
    rw [dgApp_restrictHom]
    exact (eq_of_heq (hR _ _ n a x)).symm
  rw [e]
  exact ConcreteCategory.bijective_of_isIso ((E.homIso M N).hom.f n)

end MathlibExt.CategoryTheory.DGInductionUnitQuasiIso
