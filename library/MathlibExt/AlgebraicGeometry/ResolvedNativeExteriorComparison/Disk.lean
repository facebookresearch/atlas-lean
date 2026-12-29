/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGAlgebraCategoryModels
public import MathlibExt.CategoryTheory.DGModuleCone
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import MathlibExt.CategoryTheory.DGModuleStablePart

/-!
# Disks over a differential graded algebra

Over a DG algebra over a commutative ring, the disk of a graded action has terms
`V i × V (i + 1)` and differential `(x, y) ↦ (y, 0)`. Its action includes the derivative
of the acting element. For any cofibrant native module, every degreewise surjective
graded action map onto its underlying graded module admits a graded section.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

open _root_.CategoryTheory Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.Algebra.Homology
open CochainComplex.HomComplex

universe u

variable {k : Type u} [CommRing k] {S : DGAlgebra k}

/-- The unique object of the enriched category of a DG algebra. -/
def vertex (S : DGAlgebra k) : algebraCategory S := PUnit.unit

/-- A graded module over a commutative ring with a unital, associative left action of the
homogeneous endomorphisms of the unique object of the DG algebra category. A scalar of degree
`p` sends degree `i` to degree `i + p`. -/
structure GradedAction (S : DGAlgebra k) where
  /-- The underlying graded modules over the base ring. -/
  V : ℤ → ModuleCat.{u} k
  /-- The bilinear action with an explicit output index. -/
  act : ∀ {p i j : ℤ}, i + p = j → DGHom k p (vertex S) (vertex S) →ₗ[k] V i →ₗ[k] V j
  /-- The enriched identity acts as the identity in every degree. -/
  unit : ∀ {i : ℤ} (x : V i), act (add_zero i) (dgId k (vertex S)) x = x
  /-- Composition acts by successive application, with the second factor acting first. -/
  mul : ∀ {p q r i j t : ℤ} (a : DGHom k p (vertex S) (vertex S))
    (b : DGHom k q (vertex S) (vertex S)) (h : p + q = r) (hi : i + q = j)
    (ht : i + r = t) (x : V i),
    act ht (dgComp k a b h) x = act (show j + p = t by omega) a (act hi b x)

namespace GradedAction

variable (U : GradedAction S)

private def diskD (i : ℤ) :
    ModuleCat.of k (U.V i × U.V (i + 1)) ⟶ ModuleCat.of k (U.V (i + 1) × U.V (i + 1 + 1)) :=
  ModuleCat.ofHom ((LinearMap.snd k _ _).prod 0)

/-- The disk complex of a graded action, with second projection followed by first inclusion
as differential. -/
private def disk : Cochains k :=
  CochainComplex.of (fun i => ModuleCat.of k (U.V i × U.V (i + 1))) U.diskD
    (by intro i; rfl)

private lemma disk_d (i : ℤ) (x : U.disk.X i) :
    U.disk.d i (i + 1) x = (x.2, 0) := by
  change CochainComplex.of.d _ U.diskD i (i + 1) x = _
  rw [CochainComplex.of_d]
  rfl

private def block {p i j : ℤ} (h : i + p = j) (a : DGHom k p (vertex S) (vertex S)) :
    U.disk.X i ⟶ U.disk.X j :=
  ModuleCat.ofHom <|
    ((U.act h a).comp (LinearMap.fst k _ _)).prod
      (((U.act (show i + (p + 1) = j + 1 by omega) (dgDifferential k p a)).comp
        (LinearMap.fst k _ _)) +
        p.negOnePow • (U.act (show i + 1 + p = j + 1 by omega) a).comp (LinearMap.snd k _ _))

private lemma block_apply {p i j : ℤ} (h : i + p = j)
    (a : DGHom k p (vertex S) (vertex S)) (x : U.disk.X i) :
    U.block h a x = (U.act h a x.1, U.act (show i + (p + 1) = j + 1 by omega)
      (dgDifferential k p a) x.1 +
      p.negOnePow • U.act (show i + 1 + p = j + 1 by omega) a x.2) := rfl

private def action (p : ℤ) :
    DGHom k p (vertex S) (vertex S) →ₗ[k] DGHom k p U.disk U.disk where
  toFun a := (Cochain.mk fun _ _ h => U.block h a : Cochain U.disk U.disk p)
  map_add' a b := by
    refine Cochain.ext _ _ fun i j h => ?_
    change U.block h (a + b) = U.block h a + U.block h b
    apply ConcreteCategory.hom_ext
    intro x
    change U.block h (a + b) x = U.block h a x + U.block h b x
    simp only [block_apply, map_add, LinearMap.add_apply, smul_add]
    exact Prod.ext rfl (add_add_add_comm _ _ _ _)
  map_smul' c a := by
    refine Cochain.ext _ _ fun i j h => ?_
    change U.block h (c • a) = c • U.block h a
    apply ConcreteCategory.hom_ext
    intro x
    change U.block h (c • a) x = c • U.block h a x
    simp only [block_apply, map_smul, LinearMap.smul_apply]
    refine Prod.ext rfl ?_
    change _ + _ = c • (_ + _)
    rw [smul_add, smul_comm c p.negOnePow]

private lemma action_v {p i j : ℤ} (a : DGHom k p (vertex S) (vertex S)) (h : i + p = j) :
    (U.action p a : Cochain U.disk U.disk p).v i j h = U.block h a := rfl

private lemma action_id :
    U.action 0 (dgId k (vertex S)) = dgId k U.disk := by
  rw [dgId_linearHomComplex]
  refine Cochain.ext _ _ fun i j h => ?_
  obtain rfl : i = j := by omega
  rw [action_v, Cochain.ofHom_v, HomologicalComplex.id_f]
  apply ConcreteCategory.hom_ext
  intro x
  rw [block_apply, dgDifferential_dgId, map_zero, LinearMap.zero_apply, zero_add,
    Int.negOnePow_zero, one_smul, U.unit, U.unit]
  rfl

private lemma action_comp {p q r : ℤ} (a : DGHom k p (vertex S) (vertex S))
    (b : DGHom k q (vertex S) (vertex S)) (h : p + q = r) :
    U.action r (dgComp k a b h) =
      Cochain.comp (U.action q b) (U.action p a) (show q + p = r by omega) := by
  refine Cochain.ext _ _ fun i t ht => ?_
  rw [action_v, Cochain.comp_v _ _ _ i (i + q) t rfl (by omega), action_v, action_v]
  apply ConcreteCategory.hom_ext
  intro x
  rw [ModuleCat.comp_apply, block_apply, block_apply, block_apply, dgDifferential_dgComp]
  simp only [map_add, LinearMap.add_apply, map_zsmul_unit, LinearMap.smul_apply, smul_add]
  rw [U.mul a b h (j := i + q) rfl, U.mul _ b _ (j := i + q) rfl,
    U.mul a _ _ (j := i + q + 1) (by omega), U.mul a b h (j := i + q + 1) (by omega),
    congrArg Int.negOnePow h.symm, Int.negOnePow_add, mul_smul]
  exact Prod.ext rfl (add_assoc _ _ _)

private lemma action_d (p : ℤ) (a : DGHom k p (vertex S) (vertex S)) :
    U.action (p + 1) (dgDifferential k p a) = dgDifferential k p (U.action p a) := by
  rw [dgDifferential_linearHomComplex]
  refine Cochain.ext _ _ fun i j h => ?_
  obtain rfl : i + p + 1 = j := by omega
  rw [δ_v p _ rfl _ i _ _ (i + p) (i + 1) (by omega) rfl, action_v, action_v, action_v]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [ModuleCat.hom_add, ModuleCat.hom_smul, ModuleCat.hom_comp, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.comp_apply]
  change U.block _ _ x = U.disk.d _ _ (U.block _ _ x) +
    (p + 1).negOnePow • U.block _ _ (U.disk.d _ _ x)
  rw [disk_d, disk_d, block_apply, block_apply, block_apply, dgDifferential_dgDifferential]
  simp only [map_zero, LinearMap.zero_apply, smul_zero, zero_add, add_zero,
    Int.negOnePow_succ]
  apply Prod.ext
  · change _ = (_ : U.V (i + p + 1)) + (-p.negOnePow) • (_ : U.V (i + p + 1))
    simp only [Units.smul_def, Units.val_neg, neg_smul, add_neg_cancel_right]
  · change _ = 0 + _
    rw [zero_add]
    rfl

private lemma action_op {p q r : ℤ} (a : DGHom k p (op (vertex S)) (op (vertex S)))
    (b : DGHom k q (op (vertex S)) (op (vertex S))) (h : p + q = r) :
    U.action r (dgComp (C := (algebraCategory S)ᵒᵖ) k (X := op (vertex S))
      (Y := op (vertex S)) (Z := op (vertex S)) a b h) =
      dgComp k (U.action p a) (U.action q b) h := by
  have e := dgComp_op k (X := vertex S) (Y := vertex S) (Z := vertex S) a b h
  refine (congrArg (U.action r) e).trans ?_
  rw [map_zsmul_unit, dgComp_linearHomComplex, action_comp]

private def diskModule : RightModule k (algebraCategory S) :=
  ⟨EnrichedFunctor.ofDGMap (fun _ => U.disk)
    (fun {_ _} p => U.action p)
    (fun {_ _} p a => U.action_d p a)
    (fun _ => by
      change U.action 0 (dgId k (op (vertex S))) = _
      rw [dgId_op]
      exact U.action_id)
    (fun {_ _ _ _ _ _} a b h => U.action_op a b h)⟩

private lemma disk_exact (i : ℤ) : U.disk.ExactAt i := by
  rw [HomologicalComplex.exactAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  change U.disk.d i (i + 1) x = 0 at hx
  rw [disk_d] at hx
  have h : x.2 = 0 := congrArg Prod.fst hx
  change ∃ y : U.disk.X (i - 1), U.disk.d (i - 1) i y = x
  generalize hj : i - 1 = j
  obtain rfl : j + 1 = i := by omega
  refine ⟨(0, x.1), ?_⟩
  rw [U.disk_d j (0, x.1)]
  exact Prod.ext rfl h.symm

end GradedAction

variable (M : RightModule k (algebraCategory S))

/-- Forget the differential of a native module over the one-object category of `S`,
retaining its full homogeneous action. -/
def graded : GradedAction S where
  V := (M.toEnrichedFunctor.obj (op (vertex S))).X
  act {p i j} h :=
    { toFun a := ((M.toEnrichedFunctor.dgMap p (X := op (vertex S)) (Y := op (vertex S)) a :
        Cochain _ _ p).v i j h).hom
      map_add' a b := by rw [map_add]; rfl
      map_smul' c a := by rw [map_smul]; rfl }
  unit {i} x := by
    change ((M.toEnrichedFunctor.dgMap 0 (X := op (vertex S)) (Y := op (vertex S))
      (dgId k (vertex S)) : Cochain _ _ 0).v i i (add_zero i)).hom x = x
    rw [← dgId_op, EnrichedFunctor.dgMap_dgId, dgId_linearHomComplex]
    rfl
  mul a b h hi ht x := dgMap_dgComp_v_apply (vertex S) M.toEnrichedFunctor a b h x _ _ hi ht

namespace GradedAction

variable {U V : GradedAction S}

/-- A degree-preserving map of graded actions commutes with the action of every
homogeneous element, without any condition on differentials. -/
structure Hom (U V : GradedAction S) where
  /-- The component in each degree. -/
  f : ∀ i, U.V i →ₗ[k] V.V i
  /-- Compatibility with the homogeneous action. -/
  comm : ∀ {p i j : ℤ} (h : i + p = j) (a : DGHom k p (vertex S) (vertex S)) (x : U.V i),
    f j (U.act h a x) = V.act h a (f i x)

variable {M}

private def graph (u : Hom (graded M) V) :
    M.toEnrichedFunctor.obj (op (vertex S)) ⟶ V.disk :=
  CochainComplex.ofHom (fun i => ModuleCat.ofHom <| (u.f i).prod
    ((u.f (i + 1)).comp ((M.toEnrichedFunctor.obj (op (vertex S))).d i (i + 1)).hom)) (by
      intro i
      apply ConcreteCategory.hom_ext
      intro x
      let X := M.toEnrichedFunctor.obj (op (vertex S))
      change X.X i at x
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply, disk_d]
      change (_, (0 : V.V (i + 1 + 1))) = (_, u.f _ (X.d _ _ (X.d _ _ x)))
      rw [← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
      exact Prod.ext rfl (map_zero (u.f (i + 1 + 1))).symm)

private lemma disk_act {p i j : ℤ} (h : i + p = j)
    (a : DGHom k p (op (vertex S)) (op (vertex S))) :
    (V.diskModule.toEnrichedFunctor.dgMap p a : Cochain V.disk V.disk p).v i j h =
      V.block h a := by
  simp only [diskModule, EnrichedFunctor.dgMap_ofDGMap]
  rfl

private lemma graph_comm (u : Hom (graded M) V) (p : ℤ)
    (a : DGHom k p (op (vertex S)) (op (vertex S))) :
    dgComp k (M.toEnrichedFunctor.dgMap p a) (Cochain.ofHom (graph u) : DGHom k 0 _ _)
        (add_zero p) =
      dgComp k (Cochain.ofHom (graph u) : DGHom k 0 _ _)
        (V.diskModule.toEnrichedFunctor.dgMap p a) (zero_add p) := by
  refine Cochain.ext _ _ fun i j h => ?_
  rw [dgComp_v k _ _ _ i j j h (add_zero j), dgComp_v k _ _ _ i i j (add_zero i) h]
  simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul, Cochain.ofHom_v]
  rw [disk_act]
  apply ConcreteCategory.hom_ext
  intro x
  let X := M.toEnrichedFunctor.obj (op (vertex S))
  change (u.f j ((graded M).act h a x), u.f _ (X.d j (j + 1) ((graded M).act h a x))) =
    V.block h a (u.f i x, u.f _ (X.d i (i + 1) x))
  dsimp only [X]
  have hd := MathlibExt.CategoryTheory.PerfectDGModuleModels.StablePart.act_d (M := M) a h x
  rw [Int.negOnePow_succ, Units.neg_smul] at hd
  erw [← eq_add_neg_iff_add_eq.mp hd, map_add, map_zsmul_unit, u.comm, u.comm, u.comm,
    block_apply]
  rfl

private lemma graph_closed (u : Hom (graded M) V) :
    (Cochain.ofHom (graph u) : DGHom k 0 (M.toEnrichedFunctor.obj (op (vertex S))) V.disk) ∈
      dgCycles k (M.toEnrichedFunctor.obj (op (vertex S))) V.disk := by
  rw [mem_dgCycles, dgDifferential_linearHomComplex]
  exact δ_ofHom _

private def toDisk (u : Hom (graded M) V) : M ⟶ V.diskModule :=
  DGNatTrans.ofDGApp (F := M.toEnrichedFunctor) (G := V.diskModule.toEnrichedFunctor)
    (fun _ => (Cochain.ofHom (graph u) : DGHom k 0 _ _))
    (fun _ => graph_closed u)
    (fun {_ _} p a => graph_comm u p a)

private lemma toDisk_component (u : Hom (graded M) V) :
    moduleComponent (toDisk u) (op (vertex S)) = graph u := by
  ext1 i
  rw [moduleComponent_f, toDisk, DGNatTrans.dgApp_ofDGApp]
  rfl

private def projection (u : Hom U V) : Hom (graded U.diskModule) V where
  f i := (u.f i).comp (LinearMap.fst k _ _)
  comm {p i j} h a x := by
    change u.f j (((U.diskModule.toEnrichedFunctor.dgMap p (X := op (vertex S))
      (Y := op (vertex S)) a : Cochain U.disk U.disk p).v i j h).hom x).1 = _
    rw [disk_act]
    exact u.comm h a x.1

private lemma projection_apply (u : Hom U V) (i : ℤ) (x : U.disk.X i) :
    (moduleComponent (toDisk (projection u)) (op (vertex S))).f i x =
      (u.f i x.1, u.f (i + 1) x.2) := by
  rw [toDisk_component]
  change (u.f i x.1, u.f (i + 1) (U.disk.d i (i + 1) x).1) = _
  rw [disk_d]

private lemma projection_trivial (u : Hom U V) (hu : ∀ i, Function.Surjective (u.f i)) :
    IsModuleTrivialFibration (toDisk (projection u)) := by
  intro x
  change QuasiIso (moduleComponent (toDisk (projection u)) (op (vertex S))) ∧
    ∀ i, Function.Surjective ((moduleComponent (toDisk (projection u)) (op (vertex S))).f i)
  constructor
  · constructor
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact Limits.IsZero.isIso
      ((U.disk.exactAt_iff_isZero_homology i).mp (U.disk_exact i))
      ((V.disk.exactAt_iff_isZero_homology i).mp (V.disk_exact i)) _
  · intro i y
    obtain ⟨a, ha⟩ := hu i y.1
    obtain ⟨b, hb⟩ := hu (i + 1) y.2
    refine ⟨(a, b), ?_⟩
    rw [projection_apply, ha, hb]
    rfl

private def firstProjection (g : M ⟶ U.diskModule) : Hom (graded M) U where
  f i := (LinearMap.fst k _ _).comp ((moduleComponent g (op (vertex S))).f i).hom
  comm {p i j} h a x := by
    have e := moduleComponent_dgMap g (x := op (vertex S)) (y := op (vertex S)) a i j h
    rw [disk_act] at e
    exact congrArg (fun z : U.disk.X j => z.1) (ConcreteCategory.congr_hom e x)

/-- For a DG algebra `S` over a commutative ring, given a cofibrant native module `M` and a
degreewise surjective graded action map onto `graded M`, there exists a graded action map back
whose composite with the surjection is the identity in every degree. -/
theorem exists_section (hM : IsCofibrantModule M) (u : Hom U (graded M))
    (hu : ∀ i, Function.Surjective (u.f i)) :
    ∃ s : Hom (graded M) U, ∀ i x, u.f i (s.f i x) = x := by
  let ident : Hom (graded M) (graded M) := ⟨fun _ => LinearMap.id, fun _ _ _ => rfl⟩
  obtain ⟨g, hg⟩ := hM _ _ _ (projection_trivial u hu) (toDisk ident)
  refine ⟨firstProjection g, fun i x => ?_⟩
  have he := (moduleEvaluationFunctor (k := k) (op (vertex S))).congr_map hg
  rw [Functor.map_comp] at he
  change moduleComponent g (op (vertex S)) ≫
    moduleComponent (toDisk (projection u)) (op (vertex S)) =
      moduleComponent (toDisk ident) (op (vertex S)) at he
  rw [toDisk_component ident] at he
  have hx := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom he i) x
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, projection_apply] at hx
  exact congrArg (fun z : (graded M).disk.X i => z.1) hx

end GradedAction

end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison
