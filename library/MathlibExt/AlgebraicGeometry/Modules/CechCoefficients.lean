/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
public import MathlibExt.AlgebraicGeometry.Modules.CechOne
public import MathlibExt.RingTheory.Flat.ExactOfFibers
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Tactic

/-!
# Čech cocycles with coefficients in a module over the base

Let `f : X ⟶ S` be a flat morphism of schemes, `V` an affine open subset of `S` whose ring of
functions `A` is Noetherian, and `U` a finite family of open subsets of `X` with union `f⁻¹(V)` such
that the intersections of at most three members of `U` are affine. This file considers sheaves of
modules `F` on `X` whose sections over the affine open subsets `W` of `f⁻¹(V)` are `J ⊗ Γ(X, W)`,
for an `A`-module `J`, through an `A`-linear map `β` from `J` to the sections of `F` over `f⁻¹(V)`.
The Čech classes of degree one of these sheaves for `U` vanish for all `J` if, for every prime ideal
of `A`, they vanish for one such sheaf with `J` an extension `K` of the residue field and `β` a
bijection from `K` to the sections over `f⁻¹(V)`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.SectionsOver`: the sections of a sheaf of modules on `X` over an
  open subset of `f⁻¹(V)`, as a module over the ring of functions on `V`.
* `AlgebraicGeometry.Scheme.Modules.cechD₀` and `AlgebraicGeometry.Scheme.Modules.cechD₁`: the
  first two differentials of the Čech complex.
* `AlgebraicGeometry.Scheme.Modules.coefficientMap`: the map from `J ⊗ Γ(X, W)` to the sections of
  `F` over `W` attached to a linear map from `J` to the sections of `F` over `f⁻¹(V)`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.cechVanishes_iff_exact`: every 1-cocycle is a coboundary if and
  only if the Čech complex is exact in degree one.
* `AlgebraicGeometry.Scheme.Modules.cechVanishes_of_forall_residueField`
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace TensorProduct
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries (structureModule)

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens)

/-- The sections of a sheaf of modules `F` on `X` over an open subset `U` contained in the inverse
image of `V` by `f : X ⟶ S`, regarded as a module over the ring of functions on `V`. -/
@[nolint unusedArguments]
def SectionsOver (F : X.Modules) {U : X.Opens} (_h : U ≤ f ⁻¹ᵁ V) : Type u := Γ(F, U)

namespace SectionsOver

variable (F : X.Modules) {U U' : X.Opens} (h : U ≤ f ⁻¹ᵁ V)

/-- The sections of a sheaf of modules on `X` over an open subset of `f⁻¹(V)` form an additive
group. -/
noncomputable instance instAddCommGroup : AddCommGroup (SectionsOver f V F h) :=
  inferInstanceAs (AddCommGroup Γ(F, U))

/-- The sections of a sheaf of modules on `X` over an open subset `U` of `f⁻¹(V)` form a module over
the ring of functions on `V`: a function on `V` acts as the multiplication by its pullback to
`U`. -/
noncomputable instance instModule : Module Γ(S, V) (SectionsOver f V F h) :=
  Module.compHom Γ(F, U) (f.appLE V U h).hom

variable {f V F}

/-- The identification of the sections of a sheaf of modules on `X` over an open subset of `f⁻¹(V)`
with the elements of `SectionsOver`. -/
noncomputable def ofSection : Γ(F, U) ≃+ SectionsOver f V F h := AddEquiv.refl _

/-- A function on `V` acts on the sections of a sheaf of modules on `X` over an open subset `U` of
`f⁻¹(V)` as the multiplication by its pullback to `U`. -/
theorem smul_ofSection (r : Γ(S, V)) (s : Γ(F, U)) :
    r • (ofSection h s : SectionsOver f V F h) = ofSection h (f.appLE V U h r • s) := rfl

/-- The identification of the elements of `SectionsOver`, for the structure sheaf of `X` and an open
subset of `f⁻¹(V)`, with the functions on this open subset. -/
noncomputable def toFunction : SectionsOver f V (structureModule X) h ≃+ Γ(X, U) := AddEquiv.refl _

/-- A function on `V` acts on the sections of the structure sheaf of `X` over an open subset `U` of
`f⁻¹(V)`, regarded as functions on `U`, as the product with its pullback to `U`. -/
theorem toFunction_smul (r : Γ(S, V)) (s : SectionsOver f V (structureModule X) h) :
    toFunction h (r • s) = f.appLE V U h r * toFunction h s := rfl

variable (f V F) in
/-- The restriction of the sections of a sheaf of modules on `X` from an open subset of `f⁻¹(V)` to
a smaller one, as a map linear over the ring of functions on `V`. -/
noncomputable def restrict (i : U' ≤ U) :
    SectionsOver f V F h →ₗ[Γ(S, V)] SectionsOver f V F (i.trans h) where
  toFun := F.restr i
  map_add' := map_add _
  map_smul' r s := by
    refine (F.restr_smul i _ _).trans ?_
    congr 1
    exact congr($(f.appLE_map h (homOfLE i).op) r)

/-- The linear map `SectionsOver.restrict` sends a section of a sheaf of modules on `X` to its
restriction. -/
theorem restrict_ofSection (i : U' ≤ U) (s : Γ(F, U)) :
    restrict f V F h i (ofSection h s) = ofSection (i.trans h) (F.restr i s) := rfl

/-- On the structure sheaf of `X`, the linear map `SectionsOver.restrict` sends a function to its
restriction. -/
theorem toFunction_restrict (i : U' ≤ U) (s : SectionsOver f V (structureModule X) h) :
    toFunction (i.trans h) (restrict f V (structureModule X) h i s) =
      X.presheaf.map (homOfLE i).op (toFunction h s) := rfl

/-- For open subsets `U'' ≤ U' ≤ U` of `f⁻¹(V)`, the composite of the linear maps
`SectionsOver.restrict` from `U` to `U'` and from `U'` to `U''` is the one from `U` to `U''`. -/
theorem restrict_restrict {U'' : X.Opens} (i : U' ≤ U) (i' : U'' ≤ U')
    (s : SectionsOver f V F h) :
    restrict f V F (i.trans h) i' (restrict f V F h i s) = restrict f V F h (i'.trans i) s := by
  obtain ⟨s, rfl⟩ := (ofSection h).surjective s
  rw [restrict_ofSection, restrict_ofSection, restrict_ofSection, restr_restr]

end SectionsOver

open SectionsOver (ofSection toFunction)

variable {ι : Type u} {U : ι → X.Opens} (hU : ∀ i, U i ≤ f ⁻¹ᵁ V)

section Complex

variable (F : X.Modules)

/-- The differential of degree zero of the Čech complex of a sheaf of modules `F` on `X` for a
family `U` of open subsets of `f⁻¹(V)`, as a map linear over the ring of functions on `V`. It sends
a cochain `y` to the cochain with value `y i - y j` over `U i ⊓ U j`. -/
noncomputable def cechD₀ : (∀ i, SectionsOver f V F (hU i)) →ₗ[Γ(S, V)]
    ∀ p : ι × ι, SectionsOver f V F (inf_le_left.trans (hU p.1) : U p.1 ⊓ U p.2 ≤ f ⁻¹ᵁ V) :=
  LinearMap.pi fun p ↦ SectionsOver.restrict f V F (hU p.1) inf_le_left ∘ₗ LinearMap.proj p.1 -
    SectionsOver.restrict f V F (hU p.2) inf_le_right ∘ₗ LinearMap.proj p.2

/-- The differential of degree one of the Čech complex of a sheaf of modules `F` on `X` for a family
`U` of open subsets of `f⁻¹(V)`, as a map linear over the ring of functions on `V`. It sends a
cochain `m` to the cochain with value `m (i, j) + m (j, k) - m (i, k)` over `U i ⊓ U j ⊓ U k`. -/
noncomputable def cechD₁ : (∀ p : ι × ι, SectionsOver f V F
      (inf_le_left.trans (hU p.1) : U p.1 ⊓ U p.2 ≤ f ⁻¹ᵁ V)) →ₗ[Γ(S, V)]
    ∀ p : ι × ι × ι, SectionsOver f V F ((inf_le_left.trans inf_le_left).trans (hU p.1) :
      U p.1 ⊓ U p.2.1 ⊓ U p.2.2 ≤ f ⁻¹ᵁ V) :=
  LinearMap.pi fun p ↦
    SectionsOver.restrict f V F _ inf_le_left ∘ₗ LinearMap.proj (p.1, p.2.1) +
    SectionsOver.restrict f V F _ (inf_le_inf_right _ inf_le_right) ∘ₗ LinearMap.proj p.2 -
    SectionsOver.restrict f V F _ (inf_le_inf_right _ inf_le_left) ∘ₗ LinearMap.proj (p.1, p.2.2)

variable {f V}

/-- For a family `U` of open subsets, the differential of degree zero of the Čech complex of a sheaf
of modules sends a cochain `y` to the cochain whose value at `(i, j)` is the difference of the
restrictions of `y i` and `y j` to `U i ⊓ U j`. -/
theorem cechD₀_apply (y : ∀ i, SectionsOver f V F (hU i)) (i j : ι) :
    cechD₀ f V hU F y (i, j) =
      SectionsOver.restrict f V F (hU i) inf_le_left (y i) -
        SectionsOver.restrict f V F (hU j) inf_le_right (y j) := rfl

/-- For a family `U` of open subsets, the differential of degree one of the Čech complex of a sheaf
of modules sends a cochain `m` to the cochain whose value at `(i, j, k)` is
`m (i, j) + m (j, k) - m (i, k)`, restricted to `U i ⊓ U j ⊓ U k`. -/
theorem cechD₁_apply (m : ∀ p : ι × ι, SectionsOver f V F
    (inf_le_left.trans (hU p.1) : U p.1 ⊓ U p.2 ≤ f ⁻¹ᵁ V)) (i j k : ι) :
    cechD₁ f V hU F m (i, j, k) = SectionsOver.restrict f V F _ inf_le_left (m (i, j)) +
      SectionsOver.restrict f V F _ (inf_le_inf_right _ inf_le_right) (m (j, k)) -
        SectionsOver.restrict f V F _ (inf_le_inf_right _ inf_le_left) (m (i, k)) := rfl

/-- The composite of the differentials of degrees zero and one of the Čech complex of a sheaf of
modules for a family of open subsets is zero. -/
theorem cechD₁_comp_cechD₀ : cechD₁ f V hU F ∘ₗ cechD₀ f V hU F = 0 := by
  refine LinearMap.ext fun y ↦ funext fun ⟨i, j, k⟩ ↦ ?_
  change cechD₁ f V hU F (cechD₀ f V hU F y) (i, j, k) = 0
  rw [cechD₁_apply, cechD₀_apply, cechD₀_apply, cechD₀_apply]
  simp only [map_sub, SectionsOver.restrict_restrict]
  abel

/-- Every Čech 1-cocycle of `F` for the family `U` is a coboundary if and only if the Čech complex
is exact in degree one. -/
theorem cechVanishes_iff_exact :
    F.CechVanishes U ↔ Function.Exact (cechD₀ f V hU F) (cechD₁ f V hU F) := by
  have key : ∀ m : ∀ i j, Γ(F, U i ⊓ U j), F.IsCechCocycle U m ↔
      cechD₁ f V hU F (fun p ↦ ofSection _ (m p.1 p.2)) = 0 := by
    intro m
    refine Iff.trans ?_ funext_iff.symm
    rw [Prod.forall]
    refine forall_congr' fun i ↦ ?_
    rw [Prod.forall]
    exact forall_congr' fun j ↦ forall_congr' fun k ↦ sub_eq_zero.symm
  constructor
  · intro h m
    constructor
    · intro hm
      obtain ⟨y, hy⟩ := h (fun i j ↦ (ofSection _).symm (m (i, j))) ((key _).mpr hm)
      exact ⟨fun i ↦ ofSection _ (y i), funext fun ⟨i, j⟩ ↦ (hy i j).symm⟩
    · rintro ⟨y, rfl⟩
      exact LinearMap.congr_fun (cechD₁_comp_cechD₀ hU F) y
  · intro h m hm
    obtain ⟨y, hy⟩ := (h _).mp ((key m).mp hm)
    exact ⟨fun i ↦ (ofSection _).symm (y i), fun i j ↦ (congrFun hy (i, j)).symm⟩

end Complex

section Coefficients

variable {J : Type u} [AddCommGroup J] [Module Γ(S, V) J]

section Theta

variable {f V} {F : X.Modules} (β : J →ₗ[Γ(S, V)] SectionsOver f V F (le_refl (f ⁻¹ᵁ V)))
  {W W' : X.Opens} (h : W ≤ f ⁻¹ᵁ V)

/-- For a linear map `β` from a module `J` over the functions on `V` to the sections of `F` over
`f⁻¹(V)` and an open subset `W ≤ f⁻¹(V)`, the linear map that sends `j` to the restriction of `β j`
to `W`. -/
noncomputable def coefficientRestr : J →ₗ[Γ(S, V)] SectionsOver f V F h :=
  SectionsOver.restrict f V F (le_refl _) h ∘ₗ β

/-- For a linear map `β` from a module `J` over the functions on `V` to the sections of `F` over
`f⁻¹(V)` and an open subset `W ≤ f⁻¹(V)`, the map from `J ⊗ Γ(X, W)` to the sections of `F` over
`W` that sends `j ⊗ c` to `c` times the restriction of `β j`. -/
noncomputable def coefficientMap :
    J ⊗[Γ(S, V)] SectionsOver f V (structureModule X) h →ₗ[Γ(S, V)] SectionsOver f V F h :=
  TensorProduct.lift (LinearMap.mk₂ Γ(S, V)
    (fun j c ↦ ofSection h (toFunction h c • (ofSection h).symm (coefficientRestr β h j)))
    (fun j j' c ↦ by rw [map_add, map_add, smul_add, map_add])
    (fun r j c ↦ by
      obtain ⟨s, hs⟩ := (ofSection h).surjective (coefficientRestr β h j)
      rw [(coefficientRestr β h).map_smul, ← hs, SectionsOver.smul_ofSection,
        SectionsOver.smul_ofSection, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
        smul_comm])
    (fun j c c' ↦ by rw [map_add, add_smul, map_add])
    (fun r j c ↦ by rw [SectionsOver.toFunction_smul, mul_smul, SectionsOver.smul_ofSection]))

/-- For a linear map `β` from a module `J` over the functions on `V` to the sections of `F` over
`f⁻¹(V)` and an open subset `W ≤ f⁻¹(V)`, the map `coefficientMap β` sends `j ⊗ c` to `c` times the
restriction of `β j` to `W`. -/
theorem coefficientMap_tmul (j : J) (c : SectionsOver f V (structureModule X) h) :
    coefficientMap β h (j ⊗ₜ c) =
      ofSection h (toFunction h c • (ofSection h).symm (coefficientRestr β h j)) := rfl

/-- For a linear map `β` from a module `J` over the functions on `V` to the sections of `F` over
`f⁻¹(V)`, the maps `coefficientMap β` from `J ⊗ Γ(X, W)` to the sections of `F` over the open
subsets `W ≤ f⁻¹(V)` commute with the restriction to smaller open subsets. -/
theorem restrict_coefficientMap (i : W' ≤ W)
    (x : J ⊗[Γ(S, V)] SectionsOver f V (structureModule X) h) :
    SectionsOver.restrict f V F h i (coefficientMap β h x) =
      coefficientMap β (i.trans h) ((SectionsOver.restrict f V (structureModule X) h i).lTensor J
        x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul j c =>
    rw [LinearMap.lTensor_tmul, coefficientMap_tmul, coefficientMap_tmul,
      SectionsOver.restrict_ofSection, SectionsOver.toFunction_restrict, restr_smul]
    congr 2
    exact F.restr_restr i h ((ofSection _).symm (β j))

end Theta

section Family

variable {f V} {F : X.Modules} (β : J →ₗ[Γ(S, V)] SectionsOver f V F (le_refl (f ⁻¹ᵁ V)))

/-- The map `coefficientMap` for a family of open subsets. -/
private noncomputable def familyMap {κ : Type u} {W : κ → X.Opens} (hW : ∀ k, W k ≤ f ⁻¹ᵁ V) :
    J ⊗[Γ(S, V)] (∀ k, SectionsOver f V (structureModule X) (hW k)) →ₗ[Γ(S, V)]
      ∀ k, SectionsOver f V F (hW k) :=
  LinearMap.pi fun k ↦ coefficientMap β (hW k) ∘ₗ (LinearMap.proj k).lTensor J

private theorem familyMap_apply {κ : Type u} {W : κ → X.Opens} (hW : ∀ k, W k ≤ f ⁻¹ᵁ V)
    (x : J ⊗[Γ(S, V)] (∀ k, SectionsOver f V (structureModule X) (hW k))) (k : κ) :
    familyMap β hW x k = coefficientMap β (hW k) ((LinearMap.proj k).lTensor J x) := rfl

private theorem familyMap_bijective {κ : Type u} [Finite κ] {W : κ → X.Opens}
    (hW : ∀ k, W k ≤ f ⁻¹ᵁ V) (h : ∀ k, Function.Bijective (coefficientMap β (hW k))) :
    Function.Bijective (familyMap β hW) := by
  classical
  have := Fintype.ofFinite κ
  have h1 : ⇑(familyMap β hW) = (fun x k ↦ coefficientMap β (hW k) (x k)) ∘
      TensorProduct.piRight Γ(S, V) Γ(S, V) J
        (fun k ↦ SectionsOver f V (structureModule X) (hW k)) := by
    funext x k
    rw [familyMap_apply, Function.comp_apply]
    congr 1
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy, Pi.add_apply]
    | tmul j c => simp
  rw [h1]
  exact (Function.Bijective.piMap h).comp (LinearEquiv.bijective _)

private theorem cechD₀_familyMap (x : J ⊗[Γ(S, V)] (∀ i, SectionsOver f V (structureModule X)
    (hU i))) : cechD₀ f V hU F (familyMap β hU x) =
      familyMap β (fun p : ι × ι ↦ (inf_le_left.trans (hU p.1) : U p.1 ⊓ U p.2 ≤ f ⁻¹ᵁ V))
        ((cechD₀ f V hU (structureModule X)).lTensor J x) := by
  funext ⟨i, j⟩
  rw [cechD₀_apply, familyMap_apply, familyMap_apply, familyMap_apply, restrict_coefficientMap,
    restrict_coefficientMap, ← map_sub]
  congr 1
  induction x with
  | add x y hx hy => simp only [map_add, ← hx, ← hy]; abel
  | tmul a c =>
    simp only [LinearMap.lTensor_tmul, LinearMap.proj_apply, ← TensorProduct.tmul_sub]
    rfl

private theorem cechD₁_familyMap (x : J ⊗[Γ(S, V)] (∀ p : ι × ι, SectionsOver f V
    (structureModule X) (inf_le_left.trans (hU p.1) : U p.1 ⊓ U p.2 ≤ f ⁻¹ᵁ V))) :
    cechD₁ f V hU F (familyMap β _ x) =
      familyMap β (fun p : ι × ι × ι ↦ ((inf_le_left.trans inf_le_left).trans (hU p.1) :
        U p.1 ⊓ U p.2.1 ⊓ U p.2.2 ≤ f ⁻¹ᵁ V))
          ((cechD₁ f V hU (structureModule X)).lTensor J x) := by
  funext ⟨i, j, k⟩
  rw [cechD₁_apply, familyMap_apply, familyMap_apply, familyMap_apply, familyMap_apply,
    restrict_coefficientMap, restrict_coefficientMap, restrict_coefficientMap, ← map_add, ← map_sub]
  congr 1
  induction x with
  | add x y hx hy => simp only [map_add, ← hx, ← hy]; abel
  | tmul a c =>
    simp only [LinearMap.lTensor_tmul, LinearMap.proj_apply, ← TensorProduct.tmul_sub,
      ← TensorProduct.tmul_add]
    rfl

/-- The unit sections, as a linear map from the functions on `V` to the Čech cochains of degree zero
of the structure sheaf. -/
private noncomputable def unitMap :
    Γ(S, V) →ₗ[Γ(S, V)] ∀ i, SectionsOver f V (structureModule X) (hU i) :=
  LinearMap.toSpanSingleton _ _ fun i ↦ (toFunction (hU i)).symm 1

private theorem unitMap_apply (r : Γ(S, V)) (i : ι) :
    unitMap hU r i = (toFunction (hU i)).symm (f.appLE V (U i) (hU i) r) := by
  rw [AddEquiv.eq_symm_apply]
  change toFunction (hU i) (r • (toFunction (hU i)).symm 1) = _
  rw [SectionsOver.toFunction_smul, AddEquiv.apply_symm_apply, mul_one]

private theorem cechD₀_comp_unitMap :
    cechD₀ f V hU (structureModule X) ∘ₗ unitMap hU = 0 := by
  refine LinearMap.ext fun r ↦ funext fun ⟨i, j⟩ ↦ ?_
  apply (toFunction (inf_le_left.trans (hU i))).injective
  change toFunction _ (cechD₀ f V hU (structureModule X) (unitMap hU r) (i, j)) = _
  rw [cechD₀_apply, map_sub, SectionsOver.toFunction_restrict, SectionsOver.toFunction_restrict,
    unitMap_apply, unitMap_apply, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, f.appLE_map, f.appLE_map,
    sub_self]
  exact (map_zero _).symm

/-- The restrictions of the sections `β j` to the members of the family `U`. -/
private noncomputable def familyRestr : J →ₗ[Γ(S, V)] ∀ i, SectionsOver f V F (hU i) :=
  LinearMap.pi fun i ↦ coefficientRestr β (hU i)

private theorem familyMap_unitMap (x : J ⊗[Γ(S, V)] Γ(S, V)) :
    familyMap β hU ((unitMap hU).lTensor J x) =
      familyRestr hU β (TensorProduct.rid Γ(S, V) J x) := by
  induction x with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul j r =>
    funext i
    rw [familyMap_apply, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, coefficientMap_tmul,
      LinearMap.proj_apply, unitMap_apply, AddEquiv.apply_symm_apply, ← SectionsOver.smul_ofSection,
      AddEquiv.apply_symm_apply, TensorProduct.rid_tmul]
    exact ((coefficientRestr β (hU i)).map_smul r j).symm

/-- Suppose that the maps `coefficientMap β` are bijective over the intersections of at most three
members of the finite family `U`. Then the Čech complex of the structure sheaf, tensored with `J`,
is exact in degree one if and only if every Čech 1-cocycle of `F` for `U` is a coboundary. -/
private theorem exact_lTensor_iff [Finite ι]
    (h₂ : ∀ i j, Function.Bijective (coefficientMap β
      (inf_le_left.trans (hU i) : U i ⊓ U j ≤ f ⁻¹ᵁ V)))
    (h₁ : ∀ i, Function.Bijective (coefficientMap β (hU i)))
    (h₃ : ∀ i j k, Function.Bijective (coefficientMap β
      ((inf_le_left.trans inf_le_left).trans (hU i) : U i ⊓ U j ⊓ U k ≤ f ⁻¹ᵁ V))) :
    Function.Exact ((cechD₀ f V hU (structureModule X)).lTensor J)
      ((cechD₁ f V hU (structureModule X)).lTensor J) ↔ F.CechVanishes U := by
  rw [F.cechVanishes_iff_exact hU]
  exact (Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := LinearEquiv.ofBijective _ (familyMap_bijective β hU h₁))
    (e₂ := LinearEquiv.ofBijective _ (familyMap_bijective β _ fun p : ι × ι ↦ h₂ p.1 p.2))
    (e₃ := LinearEquiv.ofBijective _ (familyMap_bijective β _ fun p : ι × ι × ι ↦
      h₃ p.1 p.2.1 p.2.2))
    (LinearMap.ext fun x ↦ cechD₀_familyMap hU β x)
    (LinearMap.ext fun x ↦ cechD₁_familyMap hU β x)).symm

private theorem familyRestr_injective (hβ : Function.Injective β) (hUV : ⨆ i, U i = f ⁻¹ᵁ V) :
    Function.Injective (familyRestr hU β) := by
  intro j j' h
  apply hβ
  exact F.eq_of_restr_eq U hUV.ge (s := (ofSection _).symm (β j))
    (t := (ofSection _).symm (β j')) hU fun i ↦ congrFun h i

private theorem exact_familyRestr (hβ : Function.Surjective β) (hUV : ⨆ i, U i = f ⁻¹ᵁ V) :
    Function.Exact (familyRestr hU β) (cechD₀ f V hU F) := by
  intro y
  constructor
  · intro hy
    obtain ⟨t, ht⟩ := F.exists_restr_eq U hU hUV.ge (fun i ↦ (ofSection _).symm (y i)) fun i j ↦ by
      have h := congrFun hy (i, j)
      rw [cechD₀_apply] at h
      exact sub_eq_zero.mp h
    obtain ⟨j, hj⟩ := hβ (ofSection _ t)
    refine ⟨j, funext fun i ↦ ?_⟩
    change SectionsOver.restrict f V F (le_refl _) (hU i) (β j) = y i
    rw [hj]
    exact ht i
  · rintro ⟨j, rfl⟩
    funext ⟨i, k⟩
    change SectionsOver.restrict f V F _ _ (SectionsOver.restrict f V F _ _ _) -
      SectionsOver.restrict f V F _ _ (SectionsOver.restrict f V F _ _ _) = 0
    rw [SectionsOver.restrict_restrict, SectionsOver.restrict_restrict]
    exact sub_self _

end Family

private theorem flat_pi {A : Type*} [CommRing A] {κ : Type*} [Finite κ] (M : κ → Type*)
    [∀ k, AddCommGroup (M k)] [∀ k, Module A (M k)] [∀ k, Module.Flat A (M k)] :
    Module.Flat A (∀ k, M k) := by
  classical
  have := Fintype.ofFinite κ
  exact Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype A κ M).symm

private theorem flat_sectionsOver [Flat f] {V : S.Opens} (hV : IsAffineOpen V) {W : X.Opens}
    (hW : IsAffineOpen W) (h : W ≤ f ⁻¹ᵁ V) :
    Module.Flat Γ(S, V) (SectionsOver f V (structureModule X) h) :=
  f.flat_appLE hV hW h

/-- **Čech cocycles with coefficients in a module over the base.** Let `f : X ⟶ S` be a flat
morphism, `V` an affine open subset of `S` whose ring of functions `A` is Noetherian, and `U` a
finite family of open subsets of `X` with union `f⁻¹(V)` such that the intersections of at most
three members of `U` are affine. Suppose that, for every prime ideal `p` of `A`, there are an
extension `K` of the residue field of `p`, a sheaf of modules `F` on `X` and an `A`-linear bijection
`β` from `K` to the sections of `F` over `f⁻¹(V)` such that

* the sections of `F` over an affine open subset `W ≤ f⁻¹(V)` are `K ⊗ Γ(X, W)`, through `β`;
* every Čech 1-cocycle of `F` for `U` is a coboundary.

Let `F'` be a sheaf of modules on `X` whose sections over an affine open subset `W ≤ f⁻¹(V)` are
`J ⊗ Γ(X, W)`, for an `A`-module `J`, through an `A`-linear map from `J` to the sections of `F'`
over `f⁻¹(V)`. Then every Čech 1-cocycle of `F'` for `U` is a coboundary. -/
theorem cechVanishes_of_forall_residueField [Flat f] {V : S.Opens} (hV : IsAffineOpen V)
    [IsNoetherianRing Γ(S, V)] [Finite ι] (hUV : ⨆ i, U i = f ⁻¹ᵁ V)
    (h₁ : ∀ i, IsAffineOpen (U i)) (h₂ : ∀ i j, IsAffineOpen (U i ⊓ U j))
    (h₃ : ∀ i j k, IsAffineOpen (U i ⊓ U j ⊓ U k))
    (h : ∀ p : PrimeSpectrum Γ(S, V), ∃ (K : Type u) (_ : Field K)
      (_ : Algebra p.asIdeal.ResidueField K) (_ : Algebra Γ(S, V) K)
      (_ : IsScalarTower Γ(S, V) p.asIdeal.ResidueField K) (F : X.Modules)
      (β : K →ₗ[Γ(S, V)] SectionsOver f V F (le_refl (f ⁻¹ᵁ V))),
        Function.Bijective β ∧ F.CechVanishes U ∧ ∀ (W : X.Opens) (hW : W ≤ f ⁻¹ᵁ V),
          IsAffineOpen W → Function.Bijective (coefficientMap β hW))
    {J : Type u} [AddCommGroup J] [Module Γ(S, V) J] {F : X.Modules}
    (β : J →ₗ[Γ(S, V)] SectionsOver f V F (le_refl (f ⁻¹ᵁ V)))
    (hβ : ∀ (W : X.Opens) (hW : W ≤ f ⁻¹ᵁ V), IsAffineOpen W →
      Function.Bijective (coefficientMap β hW)) : F.CechVanishes U := by
  have hU : ∀ i, U i ≤ f ⁻¹ᵁ V := fun i ↦ hUV ▸ le_iSup U i
  have := fun i ↦ flat_sectionsOver f hV (h₁ i) (hU i)
  have := fun p : ι × ι ↦ flat_sectionsOver f hV (h₂ p.1 p.2) (inf_le_left.trans (hU p.1))
  have := fun p : ι × ι × ι ↦ flat_sectionsOver f hV (h₃ p.1 p.2.1 p.2.2)
    ((inf_le_left.trans inf_le_left).trans (hU p.1))
  have := flat_pi (A := Γ(S, V)) fun i ↦ SectionsOver f V (structureModule X) (hU i)
  have := flat_pi (A := Γ(S, V)) fun p : ι × ι ↦ SectionsOver f V (structureModule X)
    (inf_le_left.trans (hU p.1) : U p.1 ⊓ U p.2 ≤ f ⁻¹ᵁ V)
  have := flat_pi (A := Γ(S, V)) fun p : ι × ι × ι ↦ SectionsOver f V (structureModule X)
    ((inf_le_left.trans inf_le_left).trans (hU p.1) : U p.1 ⊓ U p.2.1 ⊓ U p.2.2 ≤ f ⁻¹ᵁ V)
  rw [← exact_lTensor_iff hU β (fun i j ↦ hβ _ _ (h₂ i j)) (fun i ↦ hβ _ _ (h₁ i))
    fun i j k ↦ hβ _ _ (h₃ i j k)]
  refine (Module.Flat.exact_lTensor_of_forall_residueField (unitMap hU)
    (cechD₀ f V hU (structureModule X)) (cechD₁ f V hU (structureModule X))
    (cechD₀_comp_unitMap hU) (cechD₁_comp_cechD₀ hU _) (fun p ↦ ?_) J).2.2
  obtain ⟨K, i₁, i₂, i₃, i₄, F, β, hβ, hF, hc⟩ := h p
  refine ⟨K, i₁, i₂, i₃, i₄, ?_, ?_, ?_⟩
  · refine Function.Injective.of_comp (f := familyMap β hU) ?_
    have h1 : familyMap β hU ∘ (unitMap hU).lTensor K =
        familyRestr hU β ∘ TensorProduct.rid Γ(S, V) K := funext (familyMap_unitMap hU β)
    rw [h1]
    exact (familyRestr_injective hU β hβ.1 hUV).comp (LinearEquiv.injective _)
  · exact (Function.Exact.iff_of_ladder_linearEquiv
      (e₁ := TensorProduct.rid Γ(S, V) K)
      (e₂ := LinearEquiv.ofBijective _ (familyMap_bijective β hU fun i ↦ hc _ _ (h₁ i)))
      (e₃ := LinearEquiv.ofBijective _ (familyMap_bijective β _ fun p : ι × ι ↦
        hc _ _ (h₂ p.1 p.2)))
      (LinearMap.ext fun x ↦ (familyMap_unitMap hU β x).symm)
      (LinearMap.ext fun x ↦ cechD₀_familyMap hU β x)).mp (exact_familyRestr hU β hβ.2 hUV)
  · exact (exact_lTensor_iff hU β (fun i j ↦ hc _ _ (h₂ i j)) (fun i ↦ hc _ _ (h₁ i))
      fun i j k ↦ hc _ _ (h₃ i j k)).mpr hF

end Coefficients

end AlgebraicGeometry.Scheme.Modules
