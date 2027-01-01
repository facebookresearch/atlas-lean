/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of the restricted Yoneda action and the finite-cell induction are adapted from
`library/MathlibExt/CategoryTheory/DGSource/DGYoneda.lean` and
`library/MathlibExt/CategoryTheory/DGSourceMore/DGOneSided.lean`.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Tau Ceti contributors.
-/
module

public import MathlibExt.CategoryTheory.DGScalarExtensionModels

/-!
# Restricted Yoneda realization and induction on finite cells

Restricted representables form a DG functor of the representing object. For a one-sided
twisted object, splitting off a summand of maximal level gives induction by upper-triangular
extensions and strictly inverse closed maps.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open CochainComplex.HomComplex

namespace MathlibExt.DGPerfectExtension
universe u v
variable {k : Type u} [CommRing k] {C : DGCat k} {E : Type v} [DGCategory k E]

/-- The representable at the target object, restricted along the given DG functor. -/
abbrev realization (F : EnrichedFunctor (Cochains k) C E) (P : E) : RightModule k C :=
  ⟨F.op.comp (Cochains k) (dgRepresentable k P)⟩

variable (F : EnrichedFunctor (Cochains k) C E)

/-- Postcomposition on each homogeneous component of the restricted representable. -/
def realizationMap {P Q : E} (n : ℤ) :
    DGHom k n P Q →ₗ[k] DGHom k n (realization F P) (realization F Q) :=
  (DGFunctor.dgHomEquiv k _ _ n).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (DGFunctor.natTransSubmodule _ _ n)
      (LinearMap.pi fun x : Cᵒᵖ => dgPostcomp k (op (F.obj x.unop)) n) (by
        intro a
        apply DGFunctor.mem_natTransSubmodule.mpr
        apply DGFunctor.isNatural_iff.mpr
        intro x y p f
        dsimp only [realization, LinearMap.pi_apply]
        rw [EnrichedFunctor.comp_dgMap, EnrichedFunctor.comp_dgMap]
        exact dgComp_dgMap_dgPostcomp k (F.op.dgMap p (X := x) (Y := y) f) a rfl (add_comm n p))

/-- The component of the restricted Yoneda action is postcomposition at the image object. -/
theorem realizationMap_app {P Q : E} {n : ℤ} (a : DGHom k n P Q) (x : Cᵒᵖ) :
    DGFunctor.dgApp k n x (realizationMap F n a) = dgPostcomp k (op (F.obj x.unop)) n a :=
  DGFunctor.dgApp_dgHomEquiv_symm_apply k _ x

/-- Restricted Yoneda, enriched in the representing object. -/
def realize : EnrichedFunctor (Cochains k) E (RightModule k C) :=
  EnrichedFunctor.ofDGMap (realization F) (fun {P Q} => realizationMap F (P := P) (Q := Q))
    (fun n a => DGFunctor.dgHom_ext k fun x => by
      rw [realizationMap_app, DGFunctor.dgApp_dgDifferential, realizationMap_app,
        dgPostcomp_dgDifferential]
      rfl)
    (fun P => DGFunctor.dgHom_ext k fun x => by
      rw [realizationMap_app, DGFunctor.dgApp_dgId, dgPostcomp_dgId]
      rfl)
    (fun a b h => DGFunctor.dgHom_ext k fun x => by
      rw [realizationMap_app, DGFunctor.dgApp_dgComp, realizationMap_app, realizationMap_app,
        dgPostcomp_dgComp]
      rfl)

/-- The enriched realization sends each homogeneous map to pointwise postcomposition. -/
theorem realize_app {P Q : E} {n : ℤ} (a : DGHom k n P Q) (x : Cᵒᵖ) :
    DGFunctor.dgApp k n x ((realize F).dgMap n a) = dgPostcomp k (op (F.obj x.unop)) n a := by
  unfold realize
  generalize_proofs
  rw [EnrichedFunctor.dgMap_ofDGMap] <;> first | exact realizationMap_app F a x | assumption

/-- Restricting the representable in the one-sided full subcategory gives the same module
as restricting the ambient twisted representable. -/
theorem cellModule_realization (P : FiniteCellDG C) :
    cellModule P = realization (rawCellEmbedding C) P.obj := by
  let F := (cellModule P).toEnrichedFunctor
  let G := (realization (rawCellEmbedding C) P.obj).toEnrichedFunctor
  apply DGFunctor.ext
  refine EnrichedFunctor.ext (Cochains k) (F := F) (G := G) (fun _ => rfl) ?_
  intro x y
  change F.map x y ≫ 𝟙 _ = G.map x y
  rw [Category.comp_id]
  ext1 n
  refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
  refine (F.dgMap_apply a).symm.trans <| Eq.trans ?_ (G.dgMap_apply a)
  let E := cellEmbedding C
  let E' := rawCellEmbedding C
  change ((E.op.comp (Cochains k) (dgRepresentable k P)).dgMap n (X := x) (Y := y) a :
      Cochain _ _ n) = ((E'.op.comp (Cochains k) (dgRepresentable k P.obj)).dgMap n
        (X := x) (Y := y) a : Cochain _ _ n)
  rw [EnrichedFunctor.comp_dgMap, EnrichedFunctor.comp_dgMap, EnrichedFunctor.op_dgMap,
    EnrichedFunctor.op_dgMap]
  change (dgRepresentable k P).dgMap n (X := op (E.obj x.unop)) (Y := op (E.obj y.unop)) _ =
    (dgRepresentable k P.obj).dgMap n (X := op (E'.obj x.unop)) (Y := op (E'.obj y.unop)) _
  rw [dgRepresentable_dgMap, dgRepresentable_dgMap]
  refine Cochain.ext _ _ fun i j hij => ModuleCat.hom_ext (LinearMap.ext fun b => ?_)
  have ea : E.dgMap n (X := y.unop) (Y := x.unop) a = E'.dgMap n a := by
    rw [EnrichedFunctor.dgMap_apply, EnrichedFunctor.dgMap_apply]
    rfl
  refine (dgPrecomp_v k P (E.dgMap n a) i j hij b).trans <| Eq.trans ?_
    (dgPrecomp_v k P.obj (E'.dgMap n a) i j hij b).symm
  rw [DGFullSubcategory.dgComp_eq, ea]
  rfl

open DGTwistedObject

/-- Strong induction on a native one-sided twisted cell. The transport step uses strictly inverse
closed maps, so it is valid for predicates (such as cofibrancy) that need not be invariant under
homotopy equivalence. -/
theorem finiteCellInduction (J : TwistedCells C → Prop)
    (empty : ∀ P : TwistedCells C, IsEmpty P.obj.ι → J P)
    (single : ∀ U : DGAdditiveClosure (DGShiftClosure C), Subsingleton U.ι → J (ofObj k U))
    (attach : ∀ {U V : TwistedCells C} (g : DGHom k 1 V U) (hg : dgDifferential k 1 g = 0),
      J U → J V → J (DGTwistedObject.extension U V g hg))
    (transport : ∀ {U V : TwistedCells C} (a : DGHom k 0 U V) (b : DGHom k 0 V U),
      dgDifferential k 0 a = 0 → dgDifferential k 0 b = 0 → dgComp k a b rfl = dgId k U →
      dgComp k b a rfl = dgId k V → J V → J U) (P : FiniteCellDG C) : J P.obj := by
  classical
  suffices h : ∀ n (T : TwistedCells C), Fintype.card T.obj.ι = n → T.IsOneSided → J T from
    h _ _ rfl P.property
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hn hT
    obtain ⟨level, hlevel⟩ := (isOneSided_iff T).mp hT
    rcases isEmpty_or_nonempty T.obj.ι with hempty | hnonempty
    · exact empty T hempty
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ level Finset.univ_nonempty
    have ht : ∀ i j, i ≠ m → ¬ j ≠ m → DGAdditiveClosure.dgHomEquiv k _ _ 1 T.twist i j = 0 := by
      rintro i j _ hj
      rw [not_not.mp hj]
      exact hlevel i m (hm i (Finset.mem_univ i))
    refine transport (toExtensionRestrict ht) (ofExtensionRestrict ht)
      (dgDifferential_toExtensionRestrict ht) (dgDifferential_ofExtensionRestrict ht)
      (dgComp_toExtensionRestrict_ofExtensionRestrict ht)
      (dgComp_ofExtensionRestrict_toExtensionRestrict ht) (attach _ _ ?_ ?_)
    · refine ih _ ?_ _ rfl ((isOneSided_iff _).mpr ⟨fun i => level i, fun i j hij => ?_⟩)
      · rw [← hn]
        exact Fintype.card_subtype_lt (p := (· ≠ m)) (x := m) (not_not.mpr rfl)
      · rw [dgHomEquiv_twist_restrict]
        exact hlevel i j hij
    · have htwist : (T.restrict _ (dgComp_twist_eq_zero_right ht)).twist = 0 :=
        DGAdditiveClosure.dgHom_ext k fun i j => by
          rw [dgHomEquiv_twist_restrict, map_zero, Pi.zero_apply, Pi.zero_apply]
          exact hlevel i j ((congrArg level ((not_not.mp i.2).trans (not_not.mp j.2).symm)).le)
      rw [eq_ofObj_of_twist_eq_zero k htwist]
      exact single _ ⟨fun i j => Subtype.ext ((not_not.mp i.2).trans (not_not.mp j.2).symm)⟩

end MathlibExt.DGPerfectExtension
