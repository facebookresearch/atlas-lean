/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CurveAdeles.LocalRings
public import MathlibExt.AlgebraicGeometry.Modules.SectionsVanishingAtAllOrders

public import MathlibExt.AlgebraicGeometry.CurveAdeles.Cohomology
import MathlibExt.AlgebraicGeometry.Modules.FrameGerm
import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections
import MathlibExt.AlgebraicGeometry.RationalFunctionModules
import MathlibExt.Topology.KrullDimensionOne
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Tactic

/-!
# The degree of a line bundle on an integral proper curve as the degree of an idele

Let `L` be a line bundle on an integral scheme `C`. An isomorphism of the stalk of `L` at the
generic point with the function field turns a generator of the stalk of `L` at each point `x` into a
nonzero rational function `a x`. When `C` is a proper curve over a field, possibly singular, these
functions form an idele of the family of local rings, and the degree of `L` is the degree of that
idele, `CurveAdeles.IsAdelic.degree`.

As in `MathlibExt.AlgebraicGeometry.CurveAdeles.LocalRings`, the hypothesis `hf` of the statements
says that the `k`-algebra structure of the function field is induced by the structure morphism.

## Main results

* `CurveAdeles.isAdelic_localRings`: the local rings of an integral proper curve satisfy the
  finiteness conditions `CurveAdeles.IsAdelic`.
* `CurveAdeles.exists_degree_eq`: the degree of a line bundle is the degree of the idele of its
  local generators.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus
open MathlibExt.AlgebraicGeometry.RationalFunctionModules

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The specialization maps between the stalks of a sheaf of modules are semilinear over those of
the structure sheaf. -/
private theorem stalkSpecializes_smul {X : Scheme.{u}} (M : X.Modules) {x y : X} (h : x ⤳ y)
    (r : X.presheaf.stalk y) (m : M.presheaf.stalk y) :
    M.presheaf.stalkSpecializes h (r • m) =
      X.presheaf.stalkSpecializes h r • M.presheaf.stalkSpecializes h m := by
  obtain ⟨U, hU, r, rfl⟩ := X.presheaf.exists_germ_eq r
  obtain ⟨V, hV, m, rfl⟩ := M.presheaf.exists_germ_eq m
  have hy : y ∈ U ⊓ V := ⟨hU, hV⟩
  rw [← X.presheaf.germ_res_apply (homOfLE inf_le_left : U ⊓ V ⟶ U) y hy r,
    ← M.presheaf.germ_res_apply (homOfLE inf_le_right : U ⊓ V ⟶ V) y hy m, ← germ_smul,
    TopCat.Presheaf.germ_stalkSpecializes_apply, TopCat.Presheaf.germ_stalkSpecializes_apply,
    TopCat.Presheaf.germ_stalkSpecializes_apply, germ_smul]

end AlgebraicGeometry.Scheme.Modules

namespace CurveAdeles

variable {C : Scheme.{u}} [IsIntegral C]

section Functional

variable (L : C.Modules)

/-- The map from the stalk of a sheaf of modules at a point `x` of an integral scheme to its stalk
at the generic point. -/
private noncomputable abbrev toGenericStalk (x : C) (m : L.presheaf.stalk x) :
    L.presheaf.stalk (genericPoint C) :=
  L.presheaf.stalkSpecializes (genericPoint_specializes x) m

private theorem toGenericStalk_smul (x : C) (r : C.presheaf.stalk x) (m : L.presheaf.stalk x) :
    toGenericStalk L x (r • m) =
      (show C.presheaf.stalk (genericPoint C) from algebraMap _ C.functionField r) •
        toGenericStalk L x m :=
  Scheme.Modules.stalkSpecializes_smul L _ r m

private theorem toGenericStalk_germ {U : C.Opens} {x : C} (hx : x ∈ U) (s : Γ(L, U)) :
    toGenericStalk L x (L.presheaf.germ U x hx s) = L.presheaf.germ U (genericPoint C)
      ((genericPoint_specializes x).mem_open U.isOpen hx) s :=
  TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _

variable (c : L.presheaf.stalk (genericPoint C)
  →ₗ[C.presheaf.stalk (genericPoint C)] C.presheaf.stalk (genericPoint C))

open Classical in
/-- The map on sections underlying `toRationalFunctions`. -/
private noncomputable def functionalApp (U : C.Opens) : Γ(L, U) →+ Γ(rationalFunctions C, U) :=
  if _h : Nonempty U then
    (rationalFunctionsEquiv U).symm.toLinearMap.toAddMonoidHom.comp
      (c.toAddMonoidHom.comp (L.presheaf.germ U (genericPoint C) (genericPoint_mem U)).hom)
  else 0

private theorem functionalApp_apply (U : C.Opens) [Nonempty U] (s : Γ(L, U)) :
    functionalApp L c U s = (rationalFunctionsEquiv U).symm
      (c (L.presheaf.germ U (genericPoint C) (genericPoint_mem U) s)) := by
  rw [functionalApp, dite_eq_left ‹Nonempty U›]
  rfl

private theorem functionalApp_map {U V : C.Opens} (i : U ⟶ V) (s : Γ(L, V)) :
    functionalApp L c U (L.presheaf.map i.op s) =
      (rationalFunctions C).presheaf.map i.op (functionalApp L c V s) := by
  by_cases hU : Nonempty U
  · have hV : Nonempty V := ⟨⟨_, i.le hU.some.2⟩⟩
    rw [functionalApp_apply, functionalApp_apply, map_rationalFunctionsEquiv_symm,
      TopCat.Presheaf.germ_res_apply]
  · exact (subsingleton_rationalFunctions hU).elim _ _

private theorem functionalApp_smul (U : C.Opens) (r : Γ(C, U)) (s : Γ(L, U)) :
    functionalApp L c U (r • s) = r • functionalApp L c U s := by
  by_cases hU : Nonempty U
  · rw [functionalApp_apply, functionalApp_apply, Scheme.Modules.germ_smul, map_smul]
    exact (rationalFunctionsEquiv U).symm.map_smul r _
  · exact (subsingleton_rationalFunctions hU).elim _ _

/-- The morphism from a sheaf of modules `L` on an integral scheme to the sheaf of rational
functions given by a linear functional `c` on the stalk of `L` at the generic point: a section of
`L` over a nonempty open subset is sent to the value of `c` at its germ at the generic point. -/
private noncomputable def toRationalFunctions : L ⟶ rationalFunctions C :=
  ⟨PresheafOfModules.homMk (M₁ := L.val) (M₂ := (rationalFunctions C).val)
    { app := fun U ↦ AddCommGrpCat.ofHom (functionalApp L c U.unop)
      naturality := fun _ _ i ↦ AddCommGrpCat.ext fun s ↦ functionalApp_map L c i.unop s }
    fun U r s ↦ functionalApp_smul L c U.unop r s⟩

private theorem toRationalFunctions_app (U : C.Opens) [Nonempty U] (s : Γ(L, U)) :
    (toRationalFunctions L c).app U s = (rationalFunctionsEquiv U).symm
      (c (L.presheaf.germ U (genericPoint C) (genericPoint_mem U) s)) :=
  functionalApp_apply L c U s

private theorem mem_lattice_toRationalFunctions_iff (x : C) (g : C.functionField) :
    g ∈ lattice (toRationalFunctions L c) x ↔
      ∃ m : L.presheaf.stalk x, c (toGenericStalk L x m) = g := by
  constructor
  · rintro ⟨U, hx, t, ht⟩
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    rw [toRationalFunctions_app] at ht
    refine ⟨L.presheaf.germ U x hx t, ?_⟩
    rw [toGenericStalk_germ]
    exact (rationalFunctionsEquiv U).symm.injective ht
  · rintro ⟨m, rfl⟩
    obtain ⟨U, hx, t, rfl⟩ := L.presheaf.exists_germ_eq m
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    refine ⟨U, hx, t, ?_⟩
    rw [toRationalFunctions_app, toGenericStalk_germ]

end Functional

section Frame

variable {L : C.Modules}

private theorem eq_zero_of_smul_genericStalk_eq_zero {r : C.functionField}
    {m : L.presheaf.stalk (genericPoint C)}
    (h : (show C.presheaf.stalk (genericPoint C) from r) • m = 0) (hm : m ≠ 0) : r = 0 := by
  by_contra hr
  apply hm
  have h1 : (show C.presheaf.stalk (genericPoint C) from r⁻¹) *
      (show C.presheaf.stalk (genericPoint C) from r) = 1 :=
    inv_mul_cancel₀ (G₀ := C.functionField) hr
  rw [← one_smul (C.presheaf.stalk (genericPoint C)) m, ← h1, mul_smul, h, smul_zero]

omit [IsIntegral C] in
/-- A line bundle has, near each point, a section whose germs freely generate the stalks. -/
private theorem exists_forall_existsUnique_smul_germ (hL : IsLineBundle L) (x : C) :
    ∃ (V : C.Opens) (_ : x ∈ V) (s : Γ(L, V)), ∀ y (hy : y ∈ V) (m : L.presheaf.stalk y),
      ∃! r : C.presheaf.stalk y, r • L.presheaf.germ V y hy s = m := by
  obtain ⟨U, hxU, ⟨e⟩⟩ := hL x
  obtain ⟨s, hs⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit U e
  exact ⟨U, hxU, s, fun y hy m ↦
    Scheme.Modules.existsUnique_smul_germ_eq_of_existsUnique_smul_map_eq L s
      (fun W hW m ↦ hs.existsUnique hW hW m) hy m⟩

/-- A generator of a stalk of a line bundle has a nonzero image in the stalk at the generic
point. -/
private theorem toGenericStalk_ne_zero (hL : IsLineBundle L) (x : C) {e : L.presheaf.stalk x}
    (he : Submodule.span (C.presheaf.stalk x) {e} = ⊤) : toGenericStalk L x e ≠ 0 := by
  obtain ⟨V, hxV, s, hs⟩ := exists_forall_existsUnique_smul_germ hL x
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
    (he ▸ Submodule.mem_top : L.presheaf.germ V x hxV s ∈ Submodule.span _ {e})
  have hη := (genericPoint_specializes x).mem_open V.isOpen hxV
  intro h
  have h1 : L.presheaf.germ V (genericPoint C) hη s = 0 := by
    rw [← toGenericStalk_germ L hxV s, ← hr, toGenericStalk_smul, h, smul_zero]
  have h2 := (hs _ hη 0).unique (y₁ := 1) (y₂ := 0) (by rw [h1, smul_zero]) (by rw [zero_smul])
  exact one_ne_zero (α := C.functionField) h2

private theorem eq_zero_of_toGenericStalk_eq_zero (hL : IsLineBundle L) (x : C)
    {m : L.presheaf.stalk x} (hm : toGenericStalk L x m = 0) : m = 0 := by
  obtain ⟨V, hxV, s, hs⟩ := exists_forall_existsUnique_smul_germ hL x
  obtain ⟨r, hr, -⟩ := hs x hxV m
  have hgen : Submodule.span (C.presheaf.stalk x) {L.presheaf.germ V x hxV s} = ⊤ :=
    eq_top_iff.mpr fun m _ ↦ Submodule.mem_span_singleton.mpr (hs x hxV m).exists
  rw [← hr, toGenericStalk_smul] at hm
  have hr0 : r = 0 := by
    apply IsFractionRing.injective (C.presheaf.stalk x) C.functionField
    rw [map_zero]
    exact eq_zero_of_smul_genericStalk_eq_zero hm (toGenericStalk_ne_zero hL x hgen)
  rw [← hr, hr0, zero_smul]

variable (c : L.presheaf.stalk (genericPoint C)
  ≃ₗ[C.presheaf.stalk (genericPoint C)] C.presheaf.stalk (genericPoint C))

/-- Let `L` be a line bundle on an integral scheme and `c` an isomorphism of its stalk at the
generic point with the function field. Then the morphism from `L` to the sheaf of rational functions
given by `c` is a monomorphism. -/
private theorem mono_toRationalFunctions (hL : IsLineBundle L) :
    Mono (toRationalFunctions L c.toLinearMap) := by
  have hinj : ∀ (U : C.Opens) (s : Γ(L, U)),
      (toRationalFunctions L c.toLinearMap).app U s = 0 → s = 0 := by
    intro U s hs
    refine TopCat.Presheaf.section_ext (⟨L.presheaf, L.isSheaf⟩ : TopCat.Sheaf Ab.{u} C) U s 0
      fun x hx ↦ ?_
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    change L.presheaf.germ U x hx s = L.presheaf.germ U x hx 0
    rw [map_zero]
    refine eq_zero_of_toGenericStalk_eq_zero hL x ?_
    rw [toGenericStalk_germ]
    apply c.injective
    rw [map_zero]
    rw [toRationalFunctions_app] at hs
    exact (map_eq_zero_iff _ (rationalFunctionsEquiv U).symm.injective).mp hs
  refine ⟨fun g h hgh ↦ Scheme.Modules.hom_ext _ _ fun U ↦ ?_⟩
  ext t
  rw [← sub_eq_zero]
  refine hinj U _ ?_
  rw [map_sub]
  exact sub_eq_zero.mpr (congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U t) hgh)

/-- A free generator `v` of the stalk of a sheaf of modules at the generic point gives an
isomorphism of that stalk with the function field sending `v` to one. -/
private theorem exists_genericStalk_equiv {v : L.presheaf.stalk (genericPoint C)}
    (hv : ∀ m, ∃! r : C.presheaf.stalk (genericPoint C), r • v = m) :
    ∃ c : L.presheaf.stalk (genericPoint C) ≃ₗ[C.presheaf.stalk (genericPoint C)]
      C.presheaf.stalk (genericPoint C), c v = 1 := by
  let c := LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton (C.presheaf.stalk (genericPoint C)) _ v)
    ((Function.bijective_iff_existsUnique _).mpr hv)
  refine ⟨c.symm, ?_⟩
  rw [LinearEquiv.symm_apply_eq]
  exact (one_smul (C.presheaf.stalk (genericPoint C)) v).symm

end Frame

section Idele

variable {L : C.Modules} {k : Type u} [Field k] [Algebra k C.functionField]
  {f : C ⟶ Spec (.of k)}
  (hf : ∀ c : k, algebraMap k C.functionField c =
    C.germToFunctionField ⊤ (globalScalarMap f c))

/-- Generators of the stalks of a line bundle define an idele, whose multiples by elements of the
local rings are the lattices of the bundle. -/
private theorem exists_idele [NoetherianSpace C] (hdim : topologicalKrullDim C ≤ 1)
    (hL : IsLineBundle L) (c : L.presheaf.stalk (genericPoint C)
      ≃ₗ[C.presheaf.stalk (genericPoint C)] C.presheaf.stalk (genericPoint C))
    (e : ∀ x, L.presheaf.stalk x) (he : ∀ x, Submodule.span (C.presheaf.stalk x) {e x} = ⊤) :
    ∃ a : (adeles (localRings hf))ˣ,
      (∀ x, (a : adeles (localRings hf)).1 x = c (toGenericStalk L x (e x))) ∧
      ∀ x g, g ∈ lattice (toRationalFunctions L c.toLinearMap) x ↔
        ∃ o ∈ localRings hf x, g = (a : adeles (localRings hf)).1 x * o := by
  let α : C → C.functionField := fun x ↦ c (toGenericStalk L x (e x))
  have hα0 : ∀ x, α x ≠ 0 := fun x h ↦
    toGenericStalk_ne_zero hL x (he x) (c.injective (h.trans (map_zero c).symm))
  have hc : ∀ x (r : C.presheaf.stalk x) (m : L.presheaf.stalk x),
      (c (toGenericStalk L x (r • m)) : C.functionField) =
        algebraMap _ C.functionField r * (c (toGenericStalk L x m) : C.functionField) := by
    intro x r m
    rw [toGenericStalk_smul]
    exact c.map_smul _ _
  have hspan : ∀ x (m : L.presheaf.stalk x), ∃ r : C.presheaf.stalk x, r • e x = m := fun x m ↦
    Submodule.mem_span_singleton.mp (he x ▸ Submodule.mem_top : m ∈ Submodule.span _ {e x})
  -- near the generic point, the generators differ by units from the germs of one section
  obtain ⟨V, hV, s, hs⟩ := exists_forall_existsUnique_smul_germ hL (genericPoint C)
  have hfin : (Set.compl (V : Set C)).Finite :=
    finite_of_isClosed_of_ne_univ_of_topologicalKrullDim_le_one hdim V.isOpen.isClosed_compl
      (Set.compl_ne_univ.mpr ⟨_, hV⟩)
  let b : C.functionField := c (L.presheaf.germ V _ hV s)
  have h1 : ∀ x (hx : x ∈ V), (∃ o ∈ localRings hf x, α x = o * b) ∧
      ∃ o ∈ localRings hf x, b = o * α x := by
    intro x hx
    have hb : b = c (toGenericStalk L x (L.presheaf.germ V x hx s)) := by
      rw [toGenericStalk_germ]
    obtain ⟨r, hr, -⟩ := hs x hx (e x)
    obtain ⟨r', hr'⟩ := hspan x (L.presheaf.germ V x hx s)
    refine ⟨⟨_, ⟨r, rfl⟩, ?_⟩, _, ⟨r', rfl⟩, ?_⟩
    · rw [hb]
      exact (congrArg (fun m ↦ c (toGenericStalk L x m)) hr).symm.trans (hc x r _)
    · rw [hb, ← hr']
      exact hc x r' _
  have hb0 : b ≠ 0 := by
    intro h
    obtain ⟨o, -, ho⟩ := (h1 _ hV).1
    exact hα0 _ (by rw [ho, h, mul_zero])
  have hmem : α ∈ adeles (localRings hf) := by
    refine (hfin.union (finite_notMem_localRings hf hdim b)).subset fun x hx ↦ ?_
    by_contra h
    simp only [Set.mem_union, not_or] at h
    obtain ⟨o, ho, h2⟩ := (h1 x (not_not.mp h.1)).1
    exact hx (h2 ▸ mul_mem ho (not_not.mp h.2))
  have hmem' : α⁻¹ ∈ adeles (localRings hf) := by
    refine (hfin.union (finite_notMem_localRings hf hdim b⁻¹)).subset fun x hx ↦ ?_
    by_contra h
    simp only [Set.mem_union, not_or] at h
    obtain ⟨o, ho, h2⟩ := (h1 x (not_not.mp h.1)).2
    have h3 : (α⁻¹) x = o * b⁻¹ := by
      rw [Pi.inv_apply, eq_mul_inv_iff_mul_eq₀ hb0, h2, mul_comm o,
        inv_mul_cancel_left₀ (hα0 x)]
    exact hx (h3 ▸ mul_mem ho (not_not.mp h.2))
  refine ⟨⟨⟨α, hmem⟩, ⟨α⁻¹, hmem'⟩, Subtype.ext (funext fun x ↦ mul_inv_cancel₀ (hα0 x)),
    Subtype.ext (funext fun x ↦ inv_mul_cancel₀ (hα0 x))⟩, fun _ ↦ rfl, fun x g ↦ ?_⟩
  rw [mem_lattice_toRationalFunctions_iff]
  constructor
  · rintro ⟨m, rfl⟩
    obtain ⟨r, rfl⟩ := hspan x m
    exact ⟨_, ⟨r, rfl⟩, (hc x r _).trans (mul_comm _ _)⟩
  · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨r • e x, (hc x r _).trans (mul_comm _ _)⟩

omit [IsIntegral C] in
/-- The unit section freely generates the stalks of the structure sheaf. -/
private theorem existsUnique_smul_germ_one (x : C) (m : (structureModule C).presheaf.stalk x) :
    ∃! r : C.presheaf.stalk x, r • (structureModule C).presheaf.germ ⊤ x (Opens.mem_top x)
      (show Γ(structureModule C, ⊤) from (1 : Γ(C, ⊤))) = m := by
  refine Scheme.Modules.existsUnique_smul_germ_eq_of_existsUnique_smul_map_eq (structureModule C)
    (show Γ(structureModule C, ⊤) from (1 : Γ(C, ⊤))) (fun W hW m ↦ ?_) (Opens.mem_top x) m
  have h : (structureModule C).presheaf.map (homOfLE hW).op
      (show Γ(structureModule C, ⊤) from (1 : Γ(C, ⊤))) =
        (show Γ(structureModule C, W) from (1 : Γ(C, W))) :=
    (C.presheaf.map (homOfLE hW).op).hom.map_one
  rw [h]
  exact ⟨(show Γ(C, W) from m), mul_one (show Γ(C, W) from m),
    fun r hr ↦ (mul_one r).symm.trans hr⟩

-- Adelic index and section-space comparison for the structure module.
theorem Internal.structureModule_index [NoetherianSpace C] (hdim : topologicalKrullDim C ≤ 1) :
    finrankEuler01 f (structureModule C) =
        (adelicMap (finite_notMem_localRings hf hdim) 1).index ∧
      Nonempty (cohomology f (structureModule C) 0 ≃ₗ[k] LinearMap.ker
        (adelicMap (finite_notMem_localRings hf hdim) 1)) := by
  obtain ⟨c, hc⟩ := exists_genericStalk_equiv (existsUnique_smul_germ_one (genericPoint C))
  obtain ⟨a, ha, hla⟩ := exists_idele hf hdim (isLineBundle_structureModule C) c
    (fun x ↦ (structureModule C).presheaf.germ ⊤ x (Opens.mem_top x)
      (show Γ(structureModule C, ⊤) from (1 : Γ(C, ⊤))))
    (fun x ↦ eq_top_iff.mpr fun m _ ↦ Submodule.mem_span_singleton.mpr
      (existsUnique_smul_germ_one x m).exists)
  have ha1 : (a : adeles (localRings hf)) = 1 := by
    refine Subtype.ext (funext fun x ↦ (ha x).trans ?_)
    rw [toGenericStalk_germ]
    exact hc
  have := mono_toRationalFunctions c (isLineBundle_structureModule C)
  rw [← ha1]
  exact ⟨finrankEuler01_eq_index hf hdim _ hla, nonempty_cohomology_zero_equiv hf hdim _ hla⟩

omit [IsIntegral C] [Algebra k C.functionField] in
private theorem isNoetherian_of_isProper [IsProper f] : IsNoetherian C where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian f
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace f

/-- The local rings of an integral proper curve over a field `k`, as `k`-subalgebras of its
function field, satisfy the finiteness conditions `CurveAdeles.IsAdelic`. -/
theorem isAdelic_localRings [IsProperCurve f] : IsAdelic (localRings hf) := by
  have hdim : topologicalKrullDim C ≤ 1 := (IsProperCurve.topologicalKrullDim_eq_one f).le
  have : IsNoetherian C := isNoetherian_of_isProper (f := f)
  refine ⟨finite_notMem_localRings hf hdim, exists_mul_eq_localRings hf,
    finiteDimensional_quotient_localRings hf hdim, ?_, finiteDimensional_coker_localRings hf hdim⟩
  obtain ⟨-, ⟨e⟩⟩ := Internal.structureModule_index hf hdim
  have h1 : (globalScalarMap f).Finite :=
    (finite_appTop_of_universallyClosed k f).comp (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2)
  have h2 : Module.Finite k ((sectionsFunctor f).obj (structureModule C)) := h1
  exact Module.Finite.equiv
    (((sectionsFunctor f).rightDerivedZeroIsoSelf.app _).toLinearEquiv.symm ≪≫ₗ e)

/-- Let `L` be a line bundle on an integral proper curve `C` over a field `k`, and let `e x` be a
generator of its stalk at each point `x`. Then there are an isomorphism `c` of its stalk at the
generic point with the function field and an idele `a` of the family of local rings of `C` such
that, at each `x`, the value `a x` is the image under `c` of the specialization of `e x` to the
generic point, and the degree of `L` is the degree of `a`. -/
theorem exists_degree_eq [IsProperCurve f] (hL : IsLineBundle L) (e : ∀ x, L.presheaf.stalk x)
    (he : ∀ x, Submodule.span (C.presheaf.stalk x) {e x} = ⊤) :
    ∃ (c : L.presheaf.stalk (genericPoint C)
        ≃ₗ[C.presheaf.stalk (genericPoint C)] C.presheaf.stalk (genericPoint C))
      (a : (adeles (localRings hf))ˣ),
      (∀ x, (a : adeles (localRings hf)).1 x =
        c (L.presheaf.stalkSpecializes (genericPoint_specializes x) (e x))) ∧
      degree f L hL = ((isAdelic_localRings hf).degree a).toAdd := by
  have hdim : topologicalKrullDim C ≤ 1 := (IsProperCurve.topologicalKrullDim_eq_one f).le
  have : IsNoetherian C := isNoetherian_of_isProper (f := f)
  obtain ⟨V, hV, s, hs⟩ := exists_forall_existsUnique_smul_germ hL (genericPoint C)
  obtain ⟨c, -⟩ := exists_genericStalk_equiv (hs _ hV)
  obtain ⟨a, ha, hla⟩ := exists_idele hf hdim hL c e he
  have := mono_toRationalFunctions c hL
  refine ⟨c, a, ha, ?_⟩
  rw [degree_eq_finrankEuler01_sub, finrankEuler01_eq_index hf hdim _ hla,
    (Internal.structureModule_index hf hdim).1, IsAdelic.toAdd_degree]

end Idele

end CurveAdeles
