/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.PerfectDGModuleModels
import MathlibExt.CategoryTheory.DGModuleStablePart
import MathlibExt.CategoryTheory.DGModuleCone
import MathlibExt.CategoryTheory.Enriched.OfObjectFunction
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# A small DG model for perfect right modules

For a DG category `C` over a commutative ring `k`, `small_perfect_dg_model` gives a small DG
category and a DG functor to the full DG category of cofibrant perfect right `C`-modules.
The functor is a quasi-equivalence: it induces quasi-isomorphisms on all Hom complexes and is
essentially surjective on the degree-zero homotopy category.
-/

noncomputable section

open CategoryTheory Opposite HomologicalComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open CochainComplex.HomComplex

namespace MathlibExt.CategoryTheory.PerfectDGModuleModels

universe u

variable {k : Type u} [CommRing k] {C : DGCat k}

-- The index types of a finite sum themselves live in `Type`, not in a fixed skeleton.
-- Coding the entries instead of the objects works even for `u = 0`.
private abbrev Labels (C : DGCat k) :=
  ℕ → Option (Σ x y : C, Σ p : ℤ, DGHom k p x y)

private theorem encode_matrix (X Y : TwistedCells C) (n : ℤ) :
    Nonempty (DGHom k n X Y ↪ Labels C) := by
  let I := X.obj.ι × Y.obj.ι
  let e := Fintype.equivFin I
  let idx : I → ℕ := fun i => (e i).val
  have hi : Function.Injective idx := Fin.val_injective.comp e.injective
  let entries := (DGTwistedObject.dgHomEquiv k X Y n).trans
    (DGAdditiveClosure.dgHomEquiv k X.obj Y.obj n)
  let repr (f : DGHom k n X Y) (i : I) : Option (Σ x y : C, Σ p : ℤ, DGHom k p x y) :=
    some ⟨_, _, _, DGShiftClosure.dgHomEquiv k (X.obj.X i.1) (Y.obj.X i.2) n
      (entries f i.1 i.2)⟩
  refine ⟨⟨fun f => Function.extend idx (repr f) (fun _ => none), ?_⟩⟩
  intro f g h
  apply entries.injective
  funext i j
  have hij := congrFun h (idx (i, j))
  dsimp only at hij
  rw [hi.extend_apply, hi.extend_apply] at hij
  simpa [repr] using hij

private abbrev scAt (M : RightModule k C) (x : Cᵒᵖ) (i : ℤ) :=
  (M.toEnrichedFunctor.obj x).sc' i (i + 1) (i + 1 + 1)

private theorem encode_classes (M : PerfectDGCategory C) (x : Cᵒᵖ) (i : ℤ) :
    Nonempty ((scAt M.obj x i).homology ↪ Labels C) := by
  obtain ⟨P, a, b, hab⟩ := M.property.2
  let W := moduleWeakEquivalences (fun y : Cᵒᵖ => canonicalEvaluation (k := k) y)
  let F := moduleEvaluationFunctor (k := k) x ⋙
    shortComplexFunctor' (ModuleCat.{u} k) (ComplexShape.up ℤ) i (i + 1) (i + 1 + 1) ⋙
      ShortComplex.homologyFunctor _
  have hF : W.IsInvertedBy F := by
    intro A B f hf
    exact (ShortComplex.quasiIso_iff _).mp ((quasiIsoAt_iff' _ i (i + 1) (i + 1 + 1)
      (by simp) (by simp)).mp ((hf x).quasiIsoAt _))
  let L := Localization.Construction.lift F hF
  let S := scAt (cellModule P) x i
  have hObj (N : RightModule k C) :
      L.obj ((moduleQ (fun y => canonicalEvaluation (k := k) y)).obj N) =
        (scAt N x i).homology :=
    Functor.congr_obj (Localization.Construction.fac F hF) N
  let r : (scAt M.obj x i).homology ⟶ S.homology :=
    eqToHom (hObj M.obj).symm ≫ L.map a ≫ eqToHom (hObj (cellModule P))
  let s : S.homology ⟶ (scAt M.obj x i).homology :=
    eqToHom (hObj (cellModule P)).symm ≫ L.map b ≫ eqToHom (hObj M.obj)
  have hcomp : L.map a ≫ L.map b = 𝟙 _ := by
    rw [← L.map_comp, hab, L.map_id]
  have hr : Function.Injective r := by
    have h : r ≫ s = 𝟙 _ := by
      simp only [r, s, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (L.map a), hcomp, Category.id_comp, eqToHom_trans, eqToHom_refl]
    exact Function.LeftInverse.injective (g := fun v => s v) fun v =>
      congrArg (fun m : (scAt M.obj x i).homology ⟶ (scAt M.obj x i).homology => m v) h
  have surj := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance
  obtain ⟨e⟩ := encode_matrix ((cellEmbedding C).obj x.unop).obj P.obj (i + 1)
  exact ⟨(⟨r, hr⟩ : _ ↪ S.homology).trans
    ((⟨_, (Function.rightInverse_surjInv surj).injective⟩ : _ ↪ S.cycles).trans
      ((⟨_, (ModuleCat.mono_iff_injective S.iCycles).mp inferInstance⟩ : _ ↪ S.X₂).trans e))⟩

private abbrev Seeds (M : RightModule k C) :=
  ∀ x i, Labels C → Fiber M x (i + 1)

private theorem exists_seeds (M : PerfectDGCategory C) :
    ∃ s : Seeds M.obj, ∀ x i (v : (scAt M.obj x i).X₂), (scAt M.obj x i).g v = 0 →
      ∃ (u : (scAt M.obj x i).X₁) (c : Labels C), v - (scAt M.obj x i).f u = s x i c := by
  let e (x : Cᵒᵖ) (i : ℤ) := Classical.choice (encode_classes M x i)
  let lift (S : ShortComplex (ModuleCat.{u} k)) :=
    Function.surjInv ((ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance)
  refine ⟨fun x i => Function.extend (e x i) (fun a => (scAt M.obj x i).iCycles
    (lift (scAt M.obj x i) a)) (fun _ => 0), ?_⟩
  intro x i v hv
  let S := scAt M.obj x i
  let z := S.moduleCatCyclesIso.inv ⟨v, hv⟩
  have hz : S.iCycles z = v := S.moduleCatCyclesIso_inv_iCycles_apply _
  let z' := lift S (S.homologyπ z)
  have eq : S.homologyπ z' = S.homologyπ z := Function.rightInverse_surjInv _ _
  have h (w : S.cycles) : S.pOpcycles (S.iCycles w) = S.homologyι (S.homologyπ w) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, S.homology_π_ι]
  have he : S.pOpcycles v = S.pOpcycles (S.iCycles z') := by
    rw [← hz, h, h, eq]
  obtain ⟨u, hu⟩ := (S.moduleCat_pOpcycles_eq_iff _ _).mp he
  refine ⟨u, e x i (S.homologyπ z), ?_⟩
  dsimp only
  rw [(e x i).injective.extend_apply]
  change v - S.f u = S.iCycles z'
  change S.f u = v - S.iCycles z' at hu
  rw [hu, sub_sub_cancel]

-- A small language for closing the representatives under the operations of a DG module
-- and under a chosen (not necessarily linear) primitive for each boundary.
private inductive Term (C : DGCat k) : Cᵒᵖ → ℤ → Type u
  | zero (x i) : Term C x i
  | seed (x i) (c : Labels C) : Term C x (i + 1)
  | add {x i} (t t' : Term C x i) : Term C x i
  | smul {x i} (c : k) (t : Term C x i) : Term C x i
  | diff {x i} (j : ℤ) (t : Term C x i) : Term C x j
  | action {x y : Cᵒᵖ} {i j p} (a : DGHom k p x y) (h : i + p = j)
      (t : Term C x i) : Term C y j
  | primitive {x i} (t : Term C x (i + 1)) : Term C x i

variable {M N : RightModule k C} (s : Seeds M)

private def eval : ∀ {x i}, Term C x i → Fiber M x i
  | _, _, .zero .. => 0
  | _, _, .seed x i c => s x i c
  | _, _, .add t u => eval t + eval u
  | _, _, .smul c t => c • eval t
  | x, j, .diff (i := i) _ t => (M.toEnrichedFunctor.obj x).d i j (eval t)
  | _, _, .action a h t => act M a h (eval t)
  | x, i, .primitive t => Function.invFun ((M.toEnrichedFunctor.obj x).d i (i + 1)) (eval t)

private def spanPart : StablePart M where
  piece x i := {
    carrier := Set.range (eval s (x := x) (i := i))
    zero_mem' := ⟨.zero x i, rfl⟩
    add_mem' := by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨.add a b, rfl⟩
    smul_mem' := by
      rintro c _ ⟨a, rfl⟩
      exact ⟨.smul c a, rfl⟩ }
  diff := by
    rintro x i j _ ⟨a, rfl⟩
    exact ⟨.diff j a, rfl⟩
  action := by
    rintro x y p i j a h _ ⟨t, rfl⟩
    exact ⟨.action a h t, rfl⟩

private theorem compress (M : PerfectDGCategory C) :
    ∃ (s : Seeds M.obj) (f : M.obj ⟶ M.obj),
      (∀ x i (v : Fiber M.obj x i), ∃ t : Term C x i,
        eval s t = (moduleComponent f x).f i v) ∧
      dgId k M.obj - (DGFunctor.homEquivDGCycles k M.obj M.obj f).val ∈
        dgBoundaries k M.obj M.obj := by
  obtain ⟨s, hs⟩ := exists_seeds M
  refine ⟨s, (spanPart s).exists_endomorphism ?_ M.property.1⟩
  intro x i
  constructor
  · intro v hv
    obtain ⟨u, c, hc⟩ := hs x i v hv
    exact ⟨u, .seed x i c, hc.symm⟩
  · rintro v ⟨t, ht⟩
    refine ⟨⟨eval s (.primitive t), .primitive t, rfl⟩, ?_⟩
    change (scAt M.obj x i).f (Function.invFun (scAt M.obj x i).f (eval s t)) = _
    rw [ht]
    exact Function.invFun_eq ⟨v, rfl⟩

private structure Compression (M : RightModule k C) where
  seeds : Seeds M
  f : M ⟶ M
  hit : ∀ x i (v : Fiber M x i), ∃ t : Term C x i, eval seeds t = (moduleComponent f x).f i v
  homotopic : dgId k M - (DGFunctor.homEquivDGCycles k M M f).val ∈ dgBoundaries k M M

private def compression (M : PerfectDGCategory C) : Compression M.obj :=
  Classical.choice (by
    obtain ⟨s, f, h, e⟩ := compress M
    exact ⟨⟨s, f, h, e⟩⟩)

namespace Compression

variable (A : Compression M) (B : Compression N)

private abbrev Table (C : DGCat k) := ∀ x i, Term C x i → Term C x i → Prop

-- The second table records the effect of the compression on the part, not on the
-- potentially much larger ambient module.
private def code : Table C × Table C :=
  (fun _ _ t u => eval A.seeds t = eval A.seeds u,
   fun x i t u => eval A.seeds t = (moduleComponent A.f x).f i (eval A.seeds u))

private def transfer (x : Cᵒᵖ) (i : ℤ) (v : Fiber M x i) : Fiber N x i :=
  eval B.seeds (A.hit x i v).choose

private theorem transfer_eq (e : A.code = B.code) {x i} {v : Fiber M x i} (t : Term C x i)
    (h : eval A.seeds t = (moduleComponent A.f x).f i v) :
    A.transfer B x i v = eval B.seeds t := by
  have eq := congrArg (fun D : Table C × Table C => D.1 x i (A.hit x i v).choose t) e
  exact Eq.mp eq ((A.hit x i v).choose_spec.trans h.symm)

private def linear (e : A.code = B.code) (x : Cᵒᵖ) (i : ℤ) : Fiber M x i →ₗ[k] Fiber N x i where
  toFun := A.transfer B x i
  map_add' v w := by
    apply A.transfer_eq B e (.add (A.hit x i v).choose (A.hit x i w).choose)
    change eval A.seeds _ + eval A.seeds _ = _
    rw [(A.hit x i v).choose_spec, (A.hit x i w).choose_spec, map_add]
  map_smul' c v := by
    apply A.transfer_eq B e (.smul c (A.hit x i v).choose)
    change c • eval A.seeds _ = _
    rw [(A.hit x i v).choose_spec, map_smul]

private def chainMap (e : A.code = B.code) (x : Cᵒᵖ) :
    M.toEnrichedFunctor.obj x ⟶ N.toEnrichedFunctor.obj x where
  f i := ModuleCat.ofHom (A.linear B e x i)
  comm' i j _ := by
    symm
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    apply A.transfer_eq B e (.diff j (A.hit x i v).choose)
    change (M.toEnrichedFunctor.obj x).d i j (eval A.seeds (A.hit x i v).choose) = _
    rw [(A.hit x i v).choose_spec, ← ConcreteCategory.comp_apply,
      (moduleComponent A.f x).comm, ConcreteCategory.comp_apply]
    rfl

private def compareMap (e : A.code = B.code) : M ⟶ N := by
  refine DGNatTrans.ofDGApp (fun x => Cochain.ofHom (A.chainMap B e x)) ?_ ?_
  · intro x
    exact (mem_dgCycles k).mpr ((dgDifferential_linearHomComplex k 0 _).trans (δ_ofHom _))
  · intro x y p a
    refine Cochain.ext _ _ fun i j h => ?_
    rw [dgComp_v k _ _ _ i j j h (add_zero j), dgComp_v k _ _ _ i i j (add_zero i) h]
    simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul]
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    apply A.transfer_eq B e (.action a h (A.hit x i v).choose)
    change act M a h (eval A.seeds (A.hit x i v).choose) = (moduleComponent A.f y).f j _
    rw [(A.hit x i v).choose_spec]
    exact congrArg (fun m : Fiber M x i ⟶ Fiber M y j => m v)
      (DGModuleConeShiftModels.moduleComponent_dgMap A.f a i j h).symm

private theorem component_compareMap (e : A.code = B.code) (x i) (v : Fiber M x i) :
    (moduleComponent (A.compareMap B e) x).f i v = A.transfer B x i v := by
  change (((A.compareMap B e).dgApp x : Cochain _ _ 0).v i i (add_zero i)) v = _
  unfold compareMap
  generalize_proofs
  rw [DGNatTrans.dgApp_ofDGApp] <;> first | assumption | rfl

private theorem compareMap_comp (e : A.code = B.code) :
    A.compareMap B e ≫ B.compareMap A e.symm = A.f ≫ A.f := by
  refine DGNatTrans.ext_dgApp fun x => ?_
  apply Cochain.ext₀
  intro i
  refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  change (moduleComponent (A.compareMap B e ≫ B.compareMap A e.symm) x).f i v =
    (moduleComponent (A.f ≫ A.f) x).f i v
  rw [moduleComponent_comp, moduleComponent_comp, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    component_compareMap, component_compareMap]
  let t := (A.hit x i v).choose
  let u := (B.hit x i (eval B.seeds t)).choose
  have eq := congrArg (fun D : Table C × Table C => D.2 x i u t) e.symm
  have hu : eval A.seeds u = (moduleComponent A.f x).f i (eval A.seeds t) :=
    Eq.mp eq (B.hit x i (eval B.seeds t)).choose_spec
  exact hu.trans (congrArg ((moduleComponent A.f x).f i) (A.hit x i v).choose_spec)

end Compression

open DGHomotopyCategory

private def homClass {X Y : PerfectDGCategory C} (f : X.obj ⟶ Y.obj) : of k X ⟶ of k Y :=
  homOf k (X := X) (Y := Y) (DGFunctor.homEquivDGCycles k X.obj Y.obj f).val
    (DGFullSubcategory.mem_dgCycles_iff.mpr (DGFunctor.homEquivDGCycles k X.obj Y.obj f).property)

private theorem homClass_comp {X Y Z : PerfectDGCategory C} (f : X.obj ⟶ Y.obj)
    (g : Y.obj ⟶ Z.obj) :
    homClass (X := X) (Y := Y) f ≫ homClass (X := Y) (Y := Z) g =
      homClass (X := X) (Y := Z) (f ≫ g) := by
  apply homOf_comp_eq_homOf_of_dgComp_eq
  rw [DGFunctor.homEquivDGCycles_comp, dgCompZero_def, DGFullSubcategory.dgComp_eq]

private theorem homClass_compression (X : PerfectDGCategory C) (A : Compression X.obj) :
    homClass (X := X) (Y := X) A.f = 𝟙 (of k X) := by
  rw [← homOf_dgId]
  symm
  apply (homOf_eq_iff k _ _).mpr
  obtain ⟨h, hh⟩ := (mem_dgBoundaries k).mp A.homotopic
  refine (mem_dgBoundaries k).mpr ⟨h, ?_⟩
  rw [DGFullSubcategory.dgId_eq, DGFullSubcategory.dgDifferential_eq]
  exact hh

private def invariant (M : PerfectDGCategory C) := (compression M).code

private theorem iso_of_invariant {X Y : PerfectDGCategory C} (e : invariant X = invariant Y) :
    Nonempty (of k X ≅ of k Y) := by
  let A := compression X
  let B := compression Y
  refine ⟨⟨homClass (X := X) (Y := Y) (A.compareMap B e),
    homClass (X := Y) (Y := X) (B.compareMap A e.symm), ?_, ?_⟩⟩
  · rw [homClass_comp, A.compareMap_comp B e, ← homClass_comp (Y := X),
      homClass_compression, Category.id_comp]
  · rw [homClass_comp, B.compareMap_comp A e.symm, ← homClass_comp (Y := Y),
      homClass_compression, Category.id_comp]

private def model (C : DGCat k) : SmallPerfectModel C := by
  let I := Set.range (invariant (C := C))
  let pick : I → PerfectDGCategory C := fun i => i.property.choose
  letI : DGCategory k I := EnrichedCategory.ofObjectFunction pick
  let F : EnrichedFunctor (Cochains k) I (PerfectDGCategory C) :=
    { obj := pick
      map _ _ := 𝟙 _ }
  refine ⟨DGCat.of k I, F, ?_⟩
  apply (EnrichedFunctor.isQuasiEquivalence_iff_isQuasiFullyFaithful_and_essSurj F).mpr
  refine ⟨EnrichedFunctor.isQuasiFullyFaithful_of_isIso_map ?_, ⟨?_⟩⟩
  · intro x y
    change IsIso (𝟙 _)
    infer_instance
  · intro Y
    let i : I := ⟨invariant (underlying k Y), underlying k Y, rfl⟩
    refine ⟨of k i, ?_⟩
    rw [EnrichedFunctor.mapDGHomotopyCategory_obj_of]
    exact iso_of_invariant (X := pick i) (Y := underlying k Y) i.property.choose_spec

end MathlibExt.CategoryTheory.PerfectDGModuleModels

namespace WantedExt.AlgebraicGeometry.PerfectDGModuleModelsWanted

universe u

/-- **A small DG model of the perfect modules over a DG category.** For a commutative ring $k$
and a DG category $C$ over $k$: a small DG category with a DG functor, which is a
quasi-equivalence, to the full DG category of cofibrant perfect right DG $C$-modules: those that
are retracts, in the localization at quasi-isomorphisms, of the modules represented by finite cell
objects (one-sided twisted complexes of finite sums of shifts) (`SmallPerfectModel C`). -/
public def small_perfect_dg_model (k : Type u) [CommRing k] (C : DGCat k) :
    SmallPerfectModel C :=
  model C

end WantedExt.AlgebraicGeometry.PerfectDGModuleModelsWanted
