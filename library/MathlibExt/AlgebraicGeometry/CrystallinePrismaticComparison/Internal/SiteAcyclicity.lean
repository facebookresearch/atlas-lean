/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import MathlibExt.AlgebraicGeometry.CrystallinePrismaticComparison.Internal.FrameSystem
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# Čech complexes of powers of an object

A `Nerve` of an object `X₀` consists of the powers of `X₀`, possibly relative to a base. A presheaf
of modules `F` has a Čech complex with terms `F (N.obj a)` and differentials `N.cd F a`. The
Čech complexes of injective presheaves are exact in positive degrees (`Nerve.good_of_injective`).
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Finset

namespace MathlibExt.CrystallineComparison.Internal

variable {C : Type 1} [Category.{0} C]

/-- The powers of an object `X₀`, relative to a base described by an invariant `β` of maps into
`X₀`. -/
structure Nerve (X₀ : C) where
  /-- The possible values of the invariant. -/
  B : C → Type
  /-- The invariant. -/
  β : ∀ {S : C}, (S ⟶ X₀) → B S
  /-- The powers. -/
  obj : ℕ → C
  /-- The projections. -/
  π : ∀ (a : ℕ) (_ : Fin (a + 1)), obj a ⟶ X₀
  /-- The projections of a map to a power have equal invariants. -/
  β_π : ∀ {S : C} (a : ℕ) (f : S ⟶ obj a) (j k : Fin (a + 1)), β (f ≫ π a j) = β (f ≫ π a k)
  /-- The universal property. -/
  lift : ∀ {S : C} (a : ℕ) (f : Fin (a + 1) → (S ⟶ X₀)) (_ : ∀ j k, β (f j) = β (f k)), S ⟶ obj a
  /-- Projecting the lift of a family with constant invariant gives the specified component. -/
  lift_π : ∀ {S : C} (a : ℕ) (f : Fin (a + 1) → (S ⟶ X₀)) (h : ∀ j k, β (f j) = β (f k))
    (j : Fin (a + 1)), lift a f h ≫ π a j = f j
  /-- Two maps to a power agree if all their projections agree. -/
  hom_ext : ∀ {S : C} (a : ℕ) (f g : S ⟶ obj a), (∀ j, f ≫ π a j = g ≫ π a j) → f = g

namespace Nerve

variable {X₀ : C} (N : Nerve X₀)

/-- The map of powers given by a map of indices. -/
def map {a b : ℕ} (θ : Fin (b + 1) → Fin (a + 1)) : N.obj a ⟶ N.obj b :=
  N.lift b (fun j => N.π a (θ j)) fun j k => by
    have h := N.β_π a (𝟙 _) (θ j) (θ k)
    rwa [Category.id_comp, Category.id_comp] at h

/-- Projecting after a reindexing of powers gives the projection at the reindexed position. -/
theorem map_π {a b : ℕ} (θ : Fin (b + 1) → Fin (a + 1)) (j : Fin (b + 1)) :
    N.map θ ≫ N.π b j = N.π a (θ j) := N.lift_π _ _ _ _

/-- The maps between powers induced by consecutive reindexings compose to the map of the
composite. -/
theorem map_map {a b c : ℕ} (θ : Fin (b + 1) → Fin (a + 1))
    (η : Fin (c + 1) → Fin (b + 1)) : N.map θ ≫ N.map η = N.map (θ ∘ η) :=
  N.hom_ext _ _ _ fun j => by rw [Category.assoc, map_π, map_π, map_π]; rfl

variable {Λ : Type} [CommRing Λ]

/-- The Čech differential. -/
def cd (F : Cᵒᵖ ⥤ ModuleCat.{1} Λ) (a : ℕ) :
    F.obj (op (N.obj a)) →ₗ[Λ] F.obj (op (N.obj (a + 1))) :=
  ∑ j : Fin (a + 2), (-1 : ℤ) ^ (j : ℕ) • (F.map (N.map j.succAbove).op).hom

/-- On a module presheaf, the Čech differential for a nerve is the alternating sum of restrictions
omitting one position. -/
theorem cd_apply (F : Cᵒᵖ ⥤ ModuleCat.{1} Λ) (a : ℕ) (x : F.obj (op (N.obj a))) :
    N.cd F a x = ∑ j : Fin (a + 2), (-1 : ℤ) ^ (j : ℕ) • F.map (N.map j.succAbove).op x := by
  rw [cd, LinearMap.sum_apply]
  rfl

/-- Naturality of the Čech differential. -/
theorem cd_naturality {F G : Cᵒᵖ ⥤ ModuleCat.{1} Λ} (ρ : F ⟶ G) (a : ℕ)
    (x : F.obj (op (N.obj a))) : N.cd G a (ρ.app _ x) = ρ.app _ (N.cd F a x) := by
  rw [cd_apply, cd_apply, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  congr 1
  exact (NatTrans.naturality_apply ρ _ x).symm

/-- Consecutive Čech differentials of a module presheaf on a nerve compose to zero. -/
theorem cd_cd (F : Cᵒᵖ ⥤ ModuleCat.{1} Λ) (a : ℕ) (x : F.obj (op (N.obj a))) :
    N.cd F (a + 1) (N.cd F a x) = 0 := by
  rw [cd_apply, ← Gdg.sum_succAbove_succAbove (a := a) fun θ => F.map (N.map θ).op x]
  refine sum_congr rfl fun j _ => ?_
  rw [cd_apply, map_sum, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_zsmul, smul_smul, ← pow_add]
  congr 1
  rw [← N.map_map, op_comp, F.map_comp]
  rfl

/-- The Čech complex is exact in positive degrees. -/
def Good (F : Cᵒᵖ ⥤ ModuleCat.{1} Λ) : Prop :=
  ∀ (a : ℕ) (x : F.obj (op (N.obj (a + 1)))), N.cd F (a + 1) x = 0 → ∃ y, N.cd F a y = x

/-- A coinduced presheaf containing `J`. -/
private def coind (J : Cᵒᵖ ⥤ ModuleCat.{1} Λ) : Cᵒᵖ ⥤ ModuleCat.{1} Λ where
  obj T := ModuleCat.of Λ (∀ S : C, (S ⟶ T.unop) → J.obj (op S))
  map u := ModuleCat.ofHom
    { toFun := fun φ S f => φ S (f ≫ u.unop)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun φ => funext fun S => funext fun f =>
    congrArg (φ S) (Category.comp_id f))
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun φ => funext fun S => funext fun _ =>
    congrArg (φ S) (Category.assoc _ _ _).symm)

/-- The embedding into the coinduced presheaf. -/
private def toCoind (J : Cᵒᵖ ⥤ ModuleCat.{1} Λ) : J ⟶ coind J where
  app T := ModuleCat.ofHom
    { toFun := fun x S f => J.map f.op x
      map_add' := fun x y => by funext S f; exact map_add _ x y
      map_smul' := fun r x => by funext S f; exact map_smul (J.map f.op).hom r x }
  naturality _ _ u := ModuleCat.hom_ext (LinearMap.ext fun x => funext fun S => funext fun f => by
    change J.map f.op (J.map u x) = J.map (f ≫ u.unop).op x
    rw [op_comp, J.map_comp]
    rfl)

private instance instMonoToCoind (J : Cᵒᵖ ⥤ ModuleCat.{1} Λ) : Mono (toCoind J) := by
  have (T : Cᵒᵖ) : Mono ((toCoind J).app T) := by
    rw [ModuleCat.mono_iff_injective]
    intro x y h
    have h1 : J.map (𝟙 T.unop).op x = J.map (𝟙 T.unop).op y := congrFun (congrFun h T.unop) (𝟙 _)
    rwa [op_id, J.map_id] at h1
  exact NatTrans.mono_of_mono_app _

/-- Adding a first point to a map into a power. -/
private theorem exists_cons (S : C) : ∃ c : ∀ a : ℕ, (S ⟶ N.obj a) → (S ⟶ N.obj (a + 1)),
    (∀ a f, c a f ≫ N.map (0 : Fin (a + 2)).succAbove = f) ∧
      ∀ a f (j : Fin (a + 2)), c (a + 1) f ≫ N.map j.succ.succAbove =
        c a (f ≫ N.map j.succAbove) := by
  classical
  let P : N.B S → Prop := fun b => ∃ g : S ⟶ X₀, N.β g = b
  let pt : ∀ b, P b → (S ⟶ X₀) := fun b h => h.choose
  have hpt (b) (h : P b) : N.β (pt b h) = b := h.choose_spec
  have hP {a : ℕ} (f : S ⟶ N.obj a) : P (N.β (f ≫ N.π a 0)) := ⟨_, rfl⟩
  let l : ∀ a (_ : S ⟶ N.obj a), Fin (a + 2) → (S ⟶ X₀) := fun a f =>
    Fin.cons (pt _ (hP f)) fun j => f ≫ N.π a j
  have hl (a) (f : S ⟶ N.obj a) (j) : N.β (l a f j) = N.β (f ≫ N.π a 0) := by
    refine Fin.cases ?_ (fun j => ?_) j
    · exact hpt _ _
    · exact N.β_π a f j 0
  let c : ∀ a (_ : S ⟶ N.obj a), S ⟶ N.obj (a + 1) := fun a f =>
    N.lift (a + 1) (l a f) fun j k => (hl a f j).trans (hl a f k).symm
  have hc (a) (f : S ⟶ N.obj a) (j) : c a f ≫ N.π (a + 1) j = l a f j := N.lift_π _ _ _ _
  refine ⟨c, fun a f => N.hom_ext _ _ _ fun j => ?_, fun a f j => N.hom_ext _ _ _ fun k => ?_⟩
  · rw [Category.assoc, map_π, hc, Fin.zero_succAbove]
    rfl
  · rw [Category.assoc, map_π, hc, hc]
    refine Fin.cases ?_ (fun k => ?_) k
    · rw [Fin.succ_succAbove_zero]
      have h : N.β (f ≫ N.π (a + 1) 0) = N.β ((f ≫ N.map j.succAbove) ≫ N.π a 0) := by
        rw [Category.assoc, map_π]
        exact N.β_π _ _ _ _
      change pt _ (hP f) = pt _ (hP _)
      congr 1
    · rw [Fin.succ_succAbove_succ]
      change f ≫ N.π _ (j.succAbove k) = (f ≫ N.map j.succAbove) ≫ N.π a k
      rw [Category.assoc, map_π]

private theorem good_coind (J : Cᵒᵖ ⥤ ModuleCat.{1} Λ) : N.Good (coind J) := by
  intro a x hx
  choose c hc1 hc2 using fun S => N.exists_cons S
  let y : (coind J).obj (op (N.obj a)) := fun S f => x S (c S a f)
  refine ⟨y, funext fun S => funext fun f => ?_⟩
  have hsum {b : ℕ} {T : Cᵒᵖ} (g : Fin b → (coind J).obj T) (S : C) (f : S ⟶ T.unop) :
      (∑ j, g j) S f = ∑ j, g j S f :=
    (congrFun (Finset.sum_apply S _ _) f).trans (Finset.sum_apply f _ _)
  have h1 : ∑ j : Fin (a + 3), (-1 : ℤ) ^ (j : ℕ) • x S (c S (a + 1) f ≫ N.map j.succAbove) = 0 :=
    (hsum _ _ _).symm.trans (congrFun (congrFun ((N.cd_apply _ _ _).symm.trans hx) S) _)
  refine (congrFun (congrFun (N.cd_apply _ _ _) S) f).trans ((hsum _ _ _).trans ?_)
  change ∑ j : Fin (a + 2), (-1 : ℤ) ^ (j : ℕ) • x S (c S a (f ≫ N.map j.succAbove)) = x S f
  rw [Fin.sum_univ_succ, hc1, Fin.val_zero, pow_zero, one_smul] at h1
  rw [eq_comm, ← sub_eq_zero, sub_eq_add_neg, ← h1, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [hc2, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]

/-- **Injective presheaves** have Čech complexes exact in positive degrees. -/
private theorem good_of_injective (J : Cᵒᵖ ⥤ ModuleCat.{1} Λ) [Injective J] : N.Good J := by
  intro a x hx
  let ρ : coind J ⟶ J := Injective.factorThru (𝟙 J) (toCoind J)
  have hρ {T} (x : J.obj T) : ρ.app T ((toCoind J).app T x) = x := by
    have h : toCoind J ≫ ρ = 𝟙 J := Injective.comp_factorThru _ _
    exact congrArg (fun q : J ⟶ J => q.app T x) h
  obtain ⟨y, hy⟩ := N.good_coind J a ((toCoind J).app _ x) (by rw [cd_naturality, hx, map_zero])
  exact ⟨ρ.app _ y, by rw [cd_naturality, hy, hρ]⟩

end Nerve

/-! ### Fibre powers from fibre products -/

/-- A fibre product. -/
structure FibProd {V Y U : C} (v : V ⟶ U) (f : Y ⟶ U) where
  /-- The object. -/
  W : C
  /-- The first projection. -/
  w₁ : W ⟶ V
  /-- The second projection. -/
  w₂ : W ⟶ Y
  /-- The projections have equal composites to the base. -/
  comm : w₁ ≫ v = w₂ ≫ f
  /-- The universal property. -/
  lift : ∀ {S : C} (a : S ⟶ V) (b : S ⟶ Y), a ≫ v = b ≫ f → (S ⟶ W)
  /-- The first projection of the lift of a compatible pair is its first component. -/
  lift_w₁ : ∀ {S : C} (a : S ⟶ V) (b : S ⟶ Y) (h : a ≫ v = b ≫ f), lift a b h ≫ w₁ = a
  /-- The second projection of the lift of a compatible pair is its second component. -/
  lift_w₂ : ∀ {S : C} (a : S ⟶ V) (b : S ⟶ Y) (h : a ≫ v = b ≫ f), lift a b h ≫ w₂ = b
  /-- Maps to the fibre product agree if both projections agree. -/
  hom_ext : ∀ {S : C} (a b : S ⟶ W), a ≫ w₁ = b ≫ w₁ → a ≫ w₂ = b ≫ w₂ → a = b

/-- A fibre power. -/
structure FibPow {V U : C} (v : V ⟶ U) (a : ℕ) where
  /-- The object. -/
  obj : C
  /-- The map to the base. -/
  base : obj ⟶ U
  /-- The projections. -/
  π : Fin (a + 1) → (obj ⟶ V)
  /-- Each projection followed by `v` is the structure map to the base. -/
  π_v : ∀ j, π j ≫ v = base
  /-- The universal property. -/
  lift : ∀ {S : C} (f : Fin (a + 1) → (S ⟶ V)), (∀ j k, f j ≫ v = f k ≫ v) → (S ⟶ obj)
  /-- Each projection of the lift of a compatible family recovers the corresponding map. -/
  lift_π : ∀ {S : C} (f : Fin (a + 1) → (S ⟶ V)) (h : ∀ j k, f j ≫ v = f k ≫ v) (j),
    lift f h ≫ π j = f j
  /-- Maps to the fibre power agree if all their projections agree. -/
  hom_ext : ∀ {S : C} (f g : S ⟶ obj), (∀ j, f ≫ π j = g ≫ π j) → f = g

namespace FibPow

variable {V U : C} (v : V ⟶ U)

/-- The first power. -/
def zero : FibPow v 0 where
  obj := V
  base := v
  π _ := 𝟙 V
  π_v _ := Category.id_comp v
  lift f _ := f 0
  lift_π f _ j := by
    have hj : j = 0 := Fin.ext (by omega)
    rw [hj, Category.comp_id]
  hom_ext f g h := by
    have h0 := h 0
    rwa [Category.comp_id, Category.comp_id] at h0

variable {v}

/-- The next power. -/
def succ {a : ℕ} (P : FibPow v a) (W : FibProd v P.base) : FibPow v (a + 1) where
  obj := W.W
  base := W.w₂ ≫ P.base
  π := Fin.cons W.w₁ fun j => W.w₂ ≫ P.π j
  π_v j := by
    refine Fin.cases ?_ (fun j => ?_) j
    · exact W.comm
    · rw [Fin.cons_succ, Category.assoc, P.π_v]
  lift f h := W.lift (f 0) (P.lift (fun j => f j.succ) fun j k => h _ _) (by
    rw [← P.π_v 0, ← Category.assoc, P.lift_π]
    exact h _ _)
  lift_π f h j := by
    refine Fin.cases ?_ (fun j => ?_) j
    · exact W.lift_w₁ _ _ _
    · rw [Fin.cons_succ, ← Category.assoc, W.lift_w₂, P.lift_π]
  hom_ext f g h := by
    refine W.hom_ext f g (h 0) (P.hom_ext _ _ fun j => ?_)
    have hj := h j.succ
    rwa [Fin.cons_succ, ← Category.assoc, ← Category.assoc] at hj

variable (v)

/-- All powers. -/
def all (pb : ∀ {Y : C} (f : Y ⟶ U), FibProd v f) : ∀ a, FibPow v a
  | 0 => zero v
  | a + 1 => (all pb a).succ (pb _)

end FibPow

/-- The fibre powers of a map with fibre products. -/
def Nerve.ofFibProd {V U : C} (v : V ⟶ U) (pb : ∀ {Y : C} (f : Y ⟶ U), FibProd v f) :
    Nerve V where
  B S := S ⟶ U
  β f := f ≫ v
  obj a := (FibPow.all v pb a).obj
  π a := (FibPow.all v pb a).π
  β_π a f j k := by
    rw [Category.assoc, Category.assoc, FibPow.π_v, FibPow.π_v]
  lift a f h := (FibPow.all v pb a).lift f h
  lift_π a f h j := (FibPow.all v pb a).lift_π f h j
  hom_ext a f g h := (FibPow.all v pb a).hom_ext f g h

section OfFibProd

variable {V U : C} (v : V ⟶ U) (pb : ∀ {Y : C} (f : Y ⟶ U), FibProd v f)

/-- The fibre product whose object is the next power. -/
def Nerve.step (a : ℕ) : FibProd v (FibPow.all v pb a).base := pb _

/-- For the nerve built from fibre products, omitting position zero is the second projection of the
next fibre product. -/
theorem Nerve.ofFibProd_map_succ (a : ℕ) :
    (Nerve.ofFibProd v pb).map (0 : Fin (a + 2)).succAbove = (Nerve.step v pb a).w₂ := by
  refine (Nerve.ofFibProd v pb).hom_ext _ _ _ fun j => ?_
  rw [Nerve.map_π, Fin.zero_succAbove]
  rfl

/-- Each projection in the nerve built from fibre products gives the base map after composition with
`v`. -/
theorem Nerve.ofFibProd_base (a : ℕ) (j : Fin (a + 1)) :
    (Nerve.ofFibProd v pb).π a j ≫ v = (FibPow.all v pb a).base := FibPow.π_v _ j

end OfFibProd

end MathlibExt.CrystallineComparison.Internal

end

/-!
## Acyclicity of a sheaf from the exactness of its Čech complexes

Consider a site whose covering sieves are those containing one of a class of maps with fibre powers
(`CoverData`). Assume that sheafification of module presheaves exists and that the morphisms
inverted by sheafification are precisely the locally bijective ones. If a module sheaf has Čech
complexes exact in positive degrees for these maps, the sections of its injective resolution over
every object are exact in positive degrees (`CoverData.exact_sections`).
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Finset

namespace MathlibExt.CrystallineComparison.Internal

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) {Λ : Type} [CommRing Λ]

/-- A class of maps with fibre powers which generates the covering sieves. -/
structure CoverData where
  /-- The covering maps. -/
  Cov : ∀ {V U : C}, (V ⟶ U) → Prop
  /-- A sieve containing a covering map is covering. -/
  mem : ∀ {V U : C} (v : V ⟶ U), Cov v → ∀ R : Sieve U, R v → R ∈ J U
  /-- Every covering sieve contains a covering map. -/
  exists_cov : ∀ {U : C} (R : Sieve U), R ∈ J U → ∃ (V : C) (v : V ⟶ U), Cov v ∧ R v
  /-- The fibre powers. -/
  nerve : ∀ {V U : C} (v : V ⟶ U), Cov v → Nerve V
  /-- The invariant of the nerve identifies maps precisely when they have equal composites with the
  covering map. -/
  nerve_β : ∀ {V U : C} (v : V ⟶ U) (hv : Cov v) {S : C} (f g : S ⟶ V),
    (nerve v hv).β f = (nerve v hv).β g ↔ f ≫ v = g ≫ v

variable {J}

section Sheaf

variable (F : Sheaf J (ModuleCat.{1} Λ))

private theorem isSheaf_forget : Presieve.IsSheaf J (F.obj ⋙ forget (ModuleCat.{1} Λ)) :=
  (isSheaf_iff_isSheaf_of_type _ _).mp
    (GrothendieckTopology.HasSheafCompose.isSheaf F.obj F.property)

/-- Sections of a sheaf which agree locally are equal. -/
theorem sheaf_ext {U : C} (R : Sieve U) (hR : R ∈ J U) (x y : F.obj.obj (op U))
    (h : ∀ (V : C) (v : V ⟶ U), R v → F.obj.map v.op x = F.obj.map v.op y) : x = y :=
  ((isSheaf_forget F).isSeparated R hR).ext fun V v hv => h V v hv

/-- Compatible local sections of a sheaf glue. -/
theorem sheaf_glue {U : C} (R : Sieve U) (hR : R ∈ J U)
    (s : ∀ (V : C) (v : V ⟶ U), R v → F.obj.obj (op V))
    (hs : ∀ (V W : C) (v : V ⟶ U) (hv : R v) (w : W ⟶ V),
      F.obj.map w.op (s V v hv) = s W (w ≫ v) (R.downward_closed hv w)) :
    ∃ x : F.obj.obj (op U), ∀ (V : C) (v : V ⟶ U) (hv : R v), F.obj.map v.op x = s V v hv := by
  let x : Presieve.FamilyOfElements (F.obj ⋙ forget (ModuleCat.{1} Λ)) R.arrows :=
    fun V v hv => s V v hv
  have hx : x.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    exact fun V W v w hv => (hs V W v hv w).symm
  obtain ⟨t, ht, -⟩ := isSheaf_forget F R hR x hx
  exact ⟨t, fun V v hv => ht v hv⟩

end Sheaf

/-- **Local exactness.** If sheafification exists and inverts precisely the locally bijective maps,
a section killed by the second map in an exact sequence of module sheaves lies locally in the image
of the first. -/
private theorem exists_local_lift [HasSheafify J (ModuleCat.{1} Λ)]
    [J.WEqualsLocallyBijective (ModuleCat.{1} Λ)]
    (S : ShortComplex (Sheaf J (ModuleCat.{1} Λ))) (hS : S.Exact) {U : C}
    (s : S.X₂.obj.obj (op U)) (hs : S.g.hom.app _ s = 0) :
    ∃ R ∈ J U, ∀ (V : C) (v : V ⟶ U), R v →
      ∃ t : S.X₁.obj.obj (op V), S.f.hom.app _ t = S.X₂.obj.map v.op s := by
  have : Limits.HasLimitsOfSize.{1, 1} (ModuleCat.{1} Λ) := ModuleCat.hasLimitsOfSize.{1, 1, 1, 0}
  let G : Sheaf J (ModuleCat.{1} Λ) ⥤ ModuleCat.{1} Λ :=
    sheafToPresheaf J _ ⋙ (evaluation Cᵒᵖ (ModuleCat.{1} Λ)).obj (op U)
  let S' : ShortComplex (Sheaf J (ModuleCat.{1} Λ)) := ShortComplex.mk S.iCycles S.g S.iCycles_g
  have hS' : S'.Exact := S'.exact_of_f_is_kernel S.cyclesIsKernel
  have h1 : (S'.map G).Exact := hS'.map_of_mono_of_preservesKernel G inferInstance inferInstance
  rw [ShortComplex.moduleCat_exact_iff] at h1
  obtain ⟨c, hc⟩ := h1 s hs
  have : Epi S.toCycles := hS.epi_toCycles
  have h2 : Sheaf.IsLocallySurjective S.toCycles :=
    (Sheaf.isLocallySurjective_iff_epi' _ _).mpr this
  refine ⟨_, h2.imageSieve_mem c, fun V v hv => ?_⟩
  obtain ⟨t, ht⟩ := hv
  refine ⟨t, ?_⟩
  have h3 : S.f = S.toCycles ≫ S.iCycles := S.toCycles_i.symm
  have h4 : S.f.hom.app (op V) t = S.iCycles.hom.app (op V) (S.toCycles.hom.app (op V) t) :=
    congrArg (fun q : S.X₁ ⟶ S.X₂ => q.hom.app (op V) t) h3
  rw [h4]
  have hc' : S.iCycles.hom.app (op U) c = s := hc
  rw [← hc']
  refine (congrArg (S.iCycles.hom.app (op V)) ht).trans ?_
  exact (NatTrans.naturality_apply S.iCycles.hom v.op c)

namespace CoverData

variable (K : CoverData J)

section Descent

variable {V U : C} (v : V ⟶ U) (hv : K.Cov v) (F : Sheaf J (ModuleCat.{1} Λ))

/-- The first power of a covering map, as an object over the base. -/
def toBase : (K.nerve v hv).obj 0 ⟶ U := (K.nerve v hv).π 0 0 ≫ v

/-- The two projections from the second fibre power of a covering map give equal composites to the
base. -/
theorem map_toBase (j k : Fin 2) : (K.nerve v hv).map (fun _ : Fin 1 => j) ≫ K.toBase v hv =
    (K.nerve v hv).map (fun _ : Fin 1 => k) ≫ K.toBase v hv := by
  rw [toBase, ← Category.assoc, ← Category.assoc, Nerve.map_π, Nerve.map_π, ← K.nerve_β v hv]
  have h := (K.nerve v hv).β_π 1 (𝟙 _) j k
  rwa [Category.id_comp, Category.id_comp] at h

/-- A section is determined by its restriction to a covering. -/
private theorem ext_of_cov (x y : F.obj.obj (op U))
    (h : F.obj.map (K.toBase v hv).op x = F.obj.map (K.toBase v hv).op y) : x = y := by
  let R : Sieve U :=
    { arrows := fun W w => F.obj.map w.op x = F.obj.map w.op y
      downward_closed := fun {W W'} w hw w' => by
        rw [op_comp, F.obj.map_comp]
        exact congrArg (F.obj.map w'.op) hw }
  refine sheaf_ext F R (K.mem v hv R ?_) x y fun W w hw => hw
  let l : V ⟶ (K.nerve v hv).obj 0 := (K.nerve v hv).lift 0 (fun _ => 𝟙 V) fun _ _ => rfl
  have hl : l ≫ K.toBase v hv = v := by
    rw [toBase, ← Category.assoc, (K.nerve v hv).lift_π, Category.id_comp]
  change F.obj.map v.op x = F.obj.map v.op y
  rw [← hl, op_comp, F.obj.map_comp]
  exact congrArg (F.obj.map l.op) h

/-- In degree zero the Čech differential is restriction along projection one minus restriction along
projection zero. -/
theorem cd_zero_apply (F : Cᵒᵖ ⥤ ModuleCat.{1} Λ) {X₀ : C} (N : Nerve X₀)
    (x : F.obj (op (N.obj 0))) : N.cd F 0 x = F.map (N.map fun _ : Fin 1 => (1 : Fin 2)).op x -
      F.map (N.map fun _ : Fin 1 => (0 : Fin 2)).op x := by
  rw [Nerve.cd_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
    neg_one_smul, ← sub_eq_add_neg]
  have h0 : (0 : Fin 2).succAbove = fun _ : Fin 1 => (1 : Fin 2) := by decide
  have h1 : (1 : Fin 2).succAbove = fun _ : Fin 1 => (0 : Fin 2) := by decide
  rw [h0, h1]

/-- A section over a covering whose Čech differential vanishes descends. -/
private theorem exists_of_cd (x : F.obj.obj (op ((K.nerve v hv).obj 0)))
    (hx : (K.nerve v hv).cd F.obj 0 x = 0) : ∃ y, F.obj.map (K.toBase v hv).op y = x := by
  let N := K.nerve v hv
  rw [cd_zero_apply, sub_eq_zero] at hx
  have key {S : C} (f g : S ⟶ N.obj 0) (h : f ≫ K.toBase v hv = g ≫ K.toBase v hv) :
      F.obj.map f.op x = F.obj.map g.op x := by
    have h1 : N.β (f ≫ N.π 0 0) = N.β (g ≫ N.π 0 0) := by
      rw [K.nerve_β v hv, Category.assoc, Category.assoc]
      exact h
    let l : S ⟶ N.obj 1 := N.lift 1 (fun j => if j = 0 then f ≫ N.π 0 0 else g ≫ N.π 0 0)
      fun j k => by by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [hj, hk, h1]
    have hf : f = l ≫ N.map fun _ : Fin 1 => (0 : Fin 2) := N.hom_ext _ _ _ fun j => by
      have hj : j = 0 := Fin.ext (by omega)
      rw [Category.assoc, N.map_π, N.lift_π, ite_eq_left rfl, hj]
    have hg : g = l ≫ N.map fun _ : Fin 1 => (1 : Fin 2) := N.hom_ext _ _ _ fun j => by
      have hj : j = 0 := Fin.ext (by omega)
      rw [Category.assoc, N.map_π, N.lift_π, ite_eq_right (by decide), hj]
    rw [hf, hg, op_comp, op_comp, F.obj.map_comp, F.obj.map_comp]
    exact congrArg (F.obj.map l.op) hx.symm
  let R : Sieve U :=
    { arrows := fun W w => ∃ f : W ⟶ N.obj 0, f ≫ K.toBase v hv = w
      downward_closed := fun {W W'} w hw w' => by
        obtain ⟨f, hf⟩ := hw
        exact ⟨w' ≫ f, by rw [Category.assoc, hf]⟩ }
  have hR : R ∈ J U := by
    refine K.mem v hv R ⟨N.lift 0 (fun _ => 𝟙 V) fun _ _ => rfl, ?_⟩
    rw [toBase, ← Category.assoc, (K.nerve v hv).lift_π, Category.id_comp]
  obtain ⟨y, hy⟩ := sheaf_glue F R hR (fun W w hw => F.obj.map hw.choose.op x)
    fun W W' w hw w' => by
      have h1 := hw.choose_spec
      have h2 := (R.downward_closed hw w').choose_spec
      have h3 := key (w' ≫ hw.choose) (R.downward_closed hw w').choose
        (by rw [Category.assoc, h1, h2])
      rw [op_comp, F.obj.map_comp] at h3
      exact h3
  refine ⟨y, ?_⟩
  have h1 : R (K.toBase v hv) := ⟨𝟙 _, Category.id_comp _⟩
  rw [hy _ _ h1, key h1.choose (𝟙 _) (h1.choose_spec.trans (Category.id_comp _).symm), op_id,
    F.obj.map_id]
  rfl

end Descent

section Resolution

variable [HasSheafify J (ModuleCat.{1} Λ)] (I : CochainComplex (Sheaf J (ModuleCat.{1} Λ)) ℕ)

/-- The differential on sections. -/
abbrev sd (q : ℕ) (U : C) : (I.X q).obj.obj (op U) → (I.X (q + 1)).obj.obj (op U) :=
  fun x => (I.d q (q + 1)).hom.app (op U) x

omit [HasSheafify J (ModuleCat.{1} Λ)] in
/-- For an ℕ-indexed complex of module sheaves, successive differentials on sections compose to
zero. -/
theorem sd_sd (q : ℕ) (U : C) (x : (I.X q).obj.obj (op U)) :
    sd I (q + 1) U (sd I q U x) = 0 :=
  congrArg (fun f : I.X q ⟶ I.X (q + 2) => f.hom.app (op U) x) (I.d_comp_d q (q + 1) (q + 2))

omit [HasSheafify J (ModuleCat.{1} Λ)] in
private theorem sd_map (q : ℕ) {U V : C} (f : V ⟶ U) (x : (I.X q).obj.obj (op U)) :
    sd I q V ((I.X q).obj.map f.op x) = (I.X (q + 1)).obj.map f.op (sd I q U x) :=
  NatTrans.naturality_apply (I.d q (q + 1)).hom f.op x

omit [HasSheafify J (ModuleCat.{1} Λ)] in
/-- For an ℕ-indexed complex of module sheaves, the differential on sections commutes with the Čech
differential of a nerve. -/
theorem sd_cd (q : ℕ) {X₀ : C} (N : Nerve X₀) (a : ℕ) (x : (I.X q).obj.obj (op (N.obj a))) :
    sd I q _ (N.cd (I.X q).obj a x) = N.cd (I.X (q + 1)).obj a (sd I q _ x) :=
  (N.cd_naturality (I.d q (q + 1)).hom a x).symm

/-- The Čech complexes of the cocycles are exact in positive degrees. -/
def GoodZ (q : ℕ) : Prop := ∀ {V U : C} (v : V ⟶ U) (hv : K.Cov v) (a : ℕ)
  (x : (I.X q).obj.obj (op ((K.nerve v hv).obj (a + 1)))), sd I q _ x = 0 →
    (K.nerve v hv).cd (I.X q).obj (a + 1) x = 0 →
      ∃ y, sd I q _ y = 0 ∧ (K.nerve v hv).cd (I.X q).obj a y = x

/-- If module sheafification exists, the underlying presheaf of an injective module sheaf has a Čech
complex exact in positive degrees for every nerve. -/
theorem good_of_injective (F : Sheaf J (ModuleCat.{1} Λ)) [Injective F] {X₀ : C}
    (N : Nerve X₀) : N.Good F.obj := by
  have : Injective ((sheafToPresheaf J (ModuleCat.{1} Λ)).obj F) :=
    Injective.injective_of_adjoint (sheafificationAdjunction J _) F
  exact N.good_of_injective ((sheafToPresheaf J (ModuleCat.{1} Λ)).obj F)

variable {K I} [J.WEqualsLocallyBijective (ModuleCat.{1} Λ)]

/-- A single step of the dimension shift. -/
private theorem exists_sd (q : ℕ) (hex : I.ExactAt (q + 1)) (hZ : K.GoodZ I q) {U : C}
    (s : (I.X (q + 1)).obj.obj (op U)) (hs : sd I (q + 1) U s = 0) : ∃ t, sd I q U t = s := by
  rw [I.exactAt_iff' q (q + 1) (q + 2) (by simp) (by simp)] at hex
  obtain ⟨R, hR, h⟩ := exists_local_lift _ hex s hs
  obtain ⟨V, v, hv, hRv⟩ := K.exists_cov R hR
  let N := K.nerve v hv
  obtain ⟨t, ht⟩ : ∃ t : (I.X q).obj.obj (op (N.obj 0)), (I.d q (q + 1)).hom.app _ t =
      (I.X (q + 1)).obj.map (K.toBase v hv).op s :=
    h (N.obj 0) (K.toBase v hv) (R.downward_closed hRv (N.π 0 0))
  have ht' : sd I q _ t = (I.X (q + 1)).obj.map (K.toBase v hv).op s := ht
  have h1 : sd I q _ (N.cd (I.X q).obj 0 t) = 0 := by
    rw [sd_cd, ht', cd_zero_apply, sub_eq_zero]
    have h2 := K.map_toBase v hv 1 0
    have h3 := congrArg (fun f : N.obj 1 ⟶ U => (I.X (q + 1)).obj.map f.op s) h2
    dsimp only at h3
    rw [op_comp, op_comp, (I.X (q + 1)).obj.map_comp, (I.X (q + 1)).obj.map_comp] at h3
    exact h3
  obtain ⟨y, hy, hyt⟩ := hZ v hv 0 _ h1 (N.cd_cd _ _ _)
  obtain ⟨t', ht'⟩ := K.exists_of_cd v hv (I.X q) (t - y) (by rw [map_sub, hyt, sub_self])
  refine ⟨t', K.ext_of_cov v hv (I.X (q + 1)) _ _ ?_⟩
  rw [← sd_map, ht', ← ht]
  exact (map_sub ((I.d q (q + 1)).hom.app _).hom t y).trans (by
    have h2 : ((I.d q (q + 1)).hom.app (op (N.obj 0))).hom y = 0 := hy
    rw [h2, sub_zero])

/-- Under the sheafification hypotheses, `GoodZ` in degree `q`, injectivity of `I.X q` and
exactness at `q + 1` imply `GoodZ` in degree `q + 1`. -/
private theorem goodZ_succ (q : ℕ) (hinj : Injective (I.X q)) (hex : I.ExactAt (q + 1))
    (hZ : K.GoodZ I q) : K.GoodZ I (q + 1) := by
  intro V U v hv a x hdx hx
  let N := K.nerve v hv
  obtain ⟨t, ht⟩ := exists_sd q hex hZ x hdx
  obtain ⟨y, hy, hyt⟩ := hZ v hv (a + 1) (N.cd (I.X q).obj (a + 1) t)
    (by rw [sd_cd, ht, hx]) (N.cd_cd _ _ _)
  obtain ⟨u, hu⟩ := good_of_injective (I.X q) N a (t - y) (by rw [map_sub, hyt, sub_self])
  refine ⟨sd I q _ u, sd_sd I q _ u, ?_⟩
  rw [← sd_cd, hu]
  refine (map_sub ((I.d q (q + 1)).hom.app _).hom t y).trans ?_
  have h2 : ((I.d q (q + 1)).hom.app (op (N.obj (a + 1)))).hom y = 0 := hy
  rw [h2, sub_zero]
  exact ht

/-- **Acyclicity on every object.** Under these sheafification hypotheses, let `I` be a
nonnegatively indexed complex of injective module sheaves which is exact in positive degrees and
whose zeroth cocycles have exact Čech complexes in positive degrees. Then its sections over every
object are exact in positive degrees. -/
theorem exact_sections (hinj : ∀ q, Injective (I.X q)) (hex : ∀ q, I.ExactAt (q + 1))
    (hZ : K.GoodZ I 0) (q : ℕ) {U : C} (s : (I.X (q + 1)).obj.obj (op U))
    (hs : sd I (q + 1) U s = 0) : ∃ t, sd I q U t = s := by
  have h : ∀ q, K.GoodZ I q := fun q => by
    induction q with
    | zero => exact hZ
    | succ q ih => exact goodZ_succ q (hinj q) (hex q) ih
  exact exists_sd q (hex q) (h q) s hs

end Resolution

end CoverData

end MathlibExt.CrystallineComparison.Internal

end
