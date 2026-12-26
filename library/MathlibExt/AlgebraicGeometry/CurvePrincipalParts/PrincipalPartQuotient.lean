/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.CurvePointOrders
public import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.CurveRationalSheaf
import MathlibExt.AlgebraicGeometry.SchemeModulesEpi
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Principal parts of a subsheaf of rational functions

Use the same vector space of representatives for all divisors. A family is
integral at all but finitely many points. Modulo the local lattices this
represents a finite family of principal parts. We identify the resulting
quotient with sections of the sheaf cokernel by gluing local lifts. This
identification takes the diagonal to the map from global rational functions.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open MathlibExt.AlgebraicGeometry.RationalFunctionModules
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

noncomputable section

namespace MathlibExt.AlgebraicGeometry.CurvePrincipalParts

universe u

variable {k : Type u} [Field k] {C : Over (Spec (.of k))} [IsProper C.hom]
  [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left]

section Stalks

variable {X : Scheme.{u}} {M N : X.Modules}

private theorem stalk_surjective (q : M ⟶ N) [Epi q] (x : X) :
    Function.Surjective (stalkLinear q x) := by
  intro t
  obtain ⟨U, hx, s, rfl⟩ := N.presheaf.exists_germ_eq t
  obtain ⟨V, i, h, v, hv⟩ := (Scheme.Modules.Hom.epi_iff_locallySurjective q).mp
    inferInstance U s x hx
  exact ⟨M.presheaf.germ V x h v, by
    rw [stalkLinear_germ, hv, TopCat.Presheaf.germ_res_apply]⟩

private theorem stalk_exact (i : M ⟶ N) [Mono i] (x : X) (s : N.presheaf.stalk x) :
    stalkLinear (cokernel.π i) x s = 0 ↔ s ∈ LinearMap.range (stalkLinear i x) := by
  let F : X.Modules ⥤ Ab.{u} :=
    SheafOfModules.toSheaf.{u} X.ringCatSheaf ⋙
      TopCat.Sheaf.forget Ab.{u} X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} x
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hs : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
  have h₁ : PreservesFiniteLimits (SheafOfModules.toSheaf.{u} X.ringCatSheaf) := by infer_instance
  have h₂ : PreservesFiniteLimits (TopCat.Sheaf.forget Ab.{u} X ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} x) := by infer_instance
  have : PreservesFiniteLimits F := by unfold F; infer_instance
  have : F.Additive := F.additive_of_preserves_binary_products
  have he := ((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mp
    inferInstance S hs).1
  exact ((S.map F).ab_exact_iff_function_exact.mp he) s

end Stalks

variable (C) in
/-- Families of rational functions on the nongeneric points of a smooth proper
integral curve, integral at all but finitely many points. -/
@[expose] public def restricted : Submodule k (Point C → C.left.functionField) where
  carrier := {v | Set.Finite {x | v x ∉ lattice x 0}}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    refine (Set.Finite.union hu hv).subset ?_
    intro x hx
    by_contra h
    exact hx ((lattice x 0).add_mem (by by_contra h'; exact h (.inl h'))
      (by by_contra h'; exact h (.inr h')))
  smul_mem' := by
    intro c v hv
    exact Set.Finite.subset hv fun x hx h => hx ((lattice x 0).smul_mem c h)

/-- A restricted family on a smooth proper integral curve meets any finitely
modified system of order bounds outside a finite set. -/
public theorem finite_exceptions (v : restricted C) (d : Point C →₀ ℤ) :
    Set.Finite {x | v.val x ∉ lattice x (-d x)} := by
  refine (Set.Finite.union v.property d.support.finite_toSet).subset fun x hx => ?_
  by_cases h : d x = 0
  · exact .inl (by simpa [h] using hx)
  exact .inr (Finsupp.mem_support_iff.mpr h)

/-- The subspace of restricted families on a smooth proper integral curve whose
nonzero entries have order at least the negative of the corresponding divisor coefficient. -/
@[expose] public def box (d : Point C →₀ ℤ) : Submodule k (restricted C) :=
  (Submodule.pi Set.univ fun x => lattice x (-d x)).comap (restricted C).subtype

/-- Membership in the subspace for a divisor on a smooth proper integral curve
is tested at each nongeneric point. -/
public theorem mem_box {v : restricted C} {d : Point C →₀ ℤ} :
    v ∈ box d ↔ ∀ x, v.val x ∈ lattice x (-d x) := by
  simp [box, Submodule.mem_pi]

variable (C) in
/-- The constant family associated to a rational function on a smooth proper
integral curve, restricted by `finite_orders`. -/
@[expose] public def diagonal : C.left.functionField →ₗ[k] (restricted C) where
  toFun z := ⟨fun _ => z, (finite_orders z).subset fun _ hx h =>
    hx (mem_lattice.mpr (.inr h.ge))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {M : C.left.Modules} {i : M ⟶ rationalFunctions C.left} {d : Point C →₀ ℤ}

/-- A map from a module sheaf to rational functions on a smooth proper integral
curve presents a divisor when its stalk images are the corresponding lattices. -/
public structure Presents (i : M ⟶ rationalFunctions C.left) (d : Point C →₀ ℤ) : Prop where
  /-- The generic stalk maps onto the entire rational stalk. -/
  generic : Function.Surjective (stalkLinear i (genericPoint C.left))
  /-- At a nongeneric point the image consists of zero and the nonzero functions of
  order at least the negative of the divisor coefficient. -/
  point : ∀ (x : Point C) (z : C.left.functionField),
    rationalStalk x.val z ∈ LinearMap.range (stalkLinear i x.val) ↔ z ∈ lattice x (-d x)

namespace Presents

variable [Mono i] (h : Presents i d)

private abbrev germ {X : Scheme.{u}} (N : X.Modules) (x : X) :=
  N.presheaf.germ ⊤ x trivial

include h in
private theorem generic_zero (v : (cokernel i).presheaf.stalk (genericPoint C.left)) :
    v = 0 := by
  obtain ⟨s, rfl⟩ := stalk_surjective (cokernel.π i) _ v
  exact (stalk_exact i _ s).mpr (h.generic s)

include h in
private theorem ext {U : C.left.Opens} {s t : Γ(cokernel i, U)}
    (he : ∀ (x : Point C) (hx : x.val ∈ U),
      (cokernel i).presheaf.germ U x.val hx s = (cokernel i).presheaf.germ U x.val hx t) :
    s = t := by
  apply TopCat.Presheaf.section_ext (⟨_, (cokernel i).isSheaf⟩ : TopCat.Sheaf Ab.{u} C.left)
  intro x hx
  by_cases hx' : x = genericPoint C.left
  · subst x
    exact (h.generic_zero _).trans (h.generic_zero _).symm
  exact he ⟨x, hx'⟩ hx

include h in
private theorem finite_germs (s : Γ(cokernel i, ⊤)) :
    Set.Finite {x : Point C | germ (cokernel i) x.val s ≠ 0} := by
  let y := genericPoint C.left
  have e : germ (cokernel i) y s = germ (cokernel i) y 0 :=
    (h.generic_zero _).trans (h.generic_zero _).symm
  obtain ⟨U, hy, j, l, he⟩ := (cokernel i).presheaf.germ_eq y
    (U := ⊤) (V := ⊤) trivial trivial s 0 e
  let : Nonempty U := ⟨⟨_, hy⟩⟩
  refine (finite_compl U).subset fun x hx hu => hx ?_
  unfold germ
  rw [← (cokernel i).presheaf.germ_res_apply j x.val hu, he, map_zero, map_zero]

include h in
private theorem glue (w : ∀ x : Point C, (cokernel i).presheaf.stalk x.val)
    (hw : Set.Finite {x | w x ≠ 0})
    (hl : ∀ x, ∃ s : Γ(cokernel i, ⊤), germ (cokernel i) x.val s = w x) :
    ∃ s : Γ(cokernel i, ⊤), ∀ x : Point C, germ (cokernel i) x.val s = w x := by
  have local_exists (y : C.left) : ∃ (U : C.left.Opens), y ∈ U ∧
      ∃ s : Γ(cokernel i, U), ∀ (x : Point C) (hx : x.val ∈ U),
        (cokernel i).presheaf.germ U x.val hx s = w x := by
    obtain ⟨s, hs⟩ : ∃ s : Γ(cokernel i, ⊤), ∀ x : Point C, x.val = y →
        germ (cokernel i) x.val s = w x := by
      by_cases hy : y = genericPoint C.left
      · exact ⟨0, fun x e => (x.property (e.trans hy)).elim⟩
      obtain ⟨s, hs⟩ := hl ⟨y, hy⟩
      exact ⟨s, by rintro ⟨x, hx⟩ rfl; exact hs⟩
    have hb : Set.Finite {x : Point C | germ (cokernel i) x.val s ≠ w x} := by
      refine ((h.finite_germs s).union hw).subset fun x hx => ?_
      by_contra e
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at e
      exact hx (e.1.trans e.2.symm)
    let U : C.left.Opens := ⟨_, (hb.isClosed_biUnion fun x _ => point_closed x).isOpen_compl⟩
    refine ⟨U, ?_, (cokernel i).presheaf.map (homOfLE le_top).op s, ?_⟩
    · intro hy
      obtain ⟨x, hx, he⟩ := Set.mem_iUnion₂.mp hy
      exact hx (hs x (Set.mem_singleton_iff.mp he).symm)
    · intro x hx
      rw [TopCat.Presheaf.germ_res_apply]
      by_contra e
      exact hx (Set.mem_iUnion₂.mpr ⟨x, e, rfl⟩)
  choose U hU s hs using local_exists
  let Q : TopCat.Sheaf Ab.{u} C.left := ⟨_, (cokernel i).isSheaf⟩
  have cov : ⊤ ≤ iSup U := fun y _ => Opens.mem_iSup.mpr ⟨y, hU y⟩
  obtain ⟨t, ht, -⟩ := Q.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) cov s
    (by
      intro a b
      apply h.ext
      intro x hx
      rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply, hs, hs])
  refine ⟨t, fun x => ?_⟩
  have e : (cokernel i).presheaf.map (homOfLE le_top).op t = s x.val := ht x.val
  unfold germ
  rw [← (cokernel i).presheaf.germ_res_apply (homOfLE le_top) x.val (hU x.val), e, hs]

private abbrev coord (i : M ⟶ rationalFunctions C.left) (x : Point C)
    (z : C.left.functionField) :=
  stalkLinear (cokernel.π i) x.val (rationalStalk x.val z)

include h in
private theorem coord_zero (x : Point C) (z : C.left.functionField) :
    coord i x z = 0 ↔ z ∈ lattice x (-d x) :=
  (stalk_exact i _ _).trans (h.point x z)

include h in
private theorem realize (v : restricted C) :
    ∃ s : Γ(cokernel i, ⊤), ∀ x : Point C, germ (cokernel i) x.val s = coord i x (v.val x) := by
  refine h.glue _ ((finite_exceptions v d).subset fun x hx he =>
    hx ((h.coord_zero _ _).mpr he)) ?_
  intro x
  refine ⟨(cokernel.π i).app ⊤ (rationalSection C.left (v.val x)), ?_⟩
  exact (stalkLinear_germ (cokernel.π i) (U := ⊤) (x := x.val) trivial _).symm

private def parts (h : Presents i d) :
    restricted C →ₗ[k] (sectionsFunctor C.hom).obj (cokernel i) where
  toFun v := (h.realize v).choose
  map_add' u v := by
    refine h.ext (U := ⊤) (s := (h.realize (u + v)).choose)
      (t := (h.realize u).choose + (h.realize v).choose) fun x _ => ?_
    change germ _ x.val _ = germ _ x.val _
    rw [map_add, (h.realize _).choose_spec, (h.realize _).choose_spec, (h.realize _).choose_spec]
    change coord i x (u.val x + v.val x) = _
    simp only [coord, map_add]
  map_smul' c v := by
    refine h.ext (U := ⊤) (s := (h.realize (c • v)).choose)
      (t := globalScalarMap C.hom c • (h.realize v).choose) fun x _ => ?_
    rw [Scheme.Modules.germ_smul]
    change germ _ x.val _ = _ • germ _ x.val _
    rw [(h.realize _).choose_spec, (h.realize _).choose_spec]
    let a := C.left.presheaf.germ ⊤ x.val trivial (globalScalarMap C.hom c)
    have he : c • v.val x = a • v.val x := by
      rw [Algebra.smul_def, Algebra.smul_def]
      exact congrArg (· * v.val x)
        (C.left.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := x.val) trivial _).symm
    change coord i x (c • v.val x) = a • coord i x (v.val x)
    rw [he, coord, coord, map_smul, map_smul]

private theorem parts_germ (v : restricted C) (x : Point C) :
    germ (cokernel i) x.val (h.parts v) = coord i x (v.val x) :=
  (h.realize v).choose_spec x

private theorem parts_surjective : Function.Surjective h.parts := by
  classical
  intro s
  have he (x : Point C) : ∃ z, coord i x z = germ (cokernel i) x.val s ∧
      (germ (cokernel i) x.val s = 0 → z = 0) := by
    by_cases hx : germ (cokernel i) x.val s = 0
    · exact ⟨0, by simp [coord, hx], fun _ => rfl⟩
    obtain ⟨t, ht⟩ := stalk_surjective (cokernel.π i) x.val (germ (cokernel i) x.val s)
    obtain ⟨z, rfl⟩ := (rationalStalk x.val).surjective t
    exact ⟨z, ht, fun e => (hx e).elim⟩
  choose v hv hz using he
  let u : restricted C := ⟨v, (h.finite_germs s).subset fun x hx he =>
    hx ((hz x he).symm ▸ (lattice x 0).zero_mem)⟩
  refine ⟨u, h.ext (U := ⊤) (s := h.parts u) (t := s) fun x _ => ?_⟩
  exact (h.parts_germ _ x).trans (hv x)

private theorem parts_ker : LinearMap.ker h.parts = box d := by
  ext v
  rw [LinearMap.mem_ker, mem_box]
  change (h.parts v : Γ(cokernel i, ⊤)) = 0 ↔ _
  constructor
  · intro e x
    rw [← h.coord_zero, ← h.parts_germ, e, map_zero]
  · intro hv
    refine h.ext fun x _ => ?_
    exact (h.parts_germ v x).trans (((h.coord_zero x _).mpr (hv x)).trans (map_zero _).symm)

/-- For a monomorphism into rational functions presenting a divisor on a smooth proper
integral curve, restricted families modulo its order lattices give the global
sections of the cokernel by `LinearMap.quotKerEquivOfSurjective`. -/
public def quotientEquiv (h : Presents i d) :
    (restricted C ⧸ box d) ≃ₗ[k] (sectionsFunctor C.hom).obj (cokernel i) :=
  (Submodule.quotEquivOfEq _ _ h.parts_ker.symm).trans
    (h.parts.quotKerEquivOfSurjective h.parts_surjective)

/-- For a monomorphism presenting a divisor on a smooth proper integral curve,
the class of a diagonal rational function gives its image in the sheaf cokernel. -/
public theorem quotientEquiv_diagonal (z : C.left.functionField) :
    h.quotientEquiv (Submodule.Quotient.mk (diagonal C z)) =
      (cokernel.π i).app ⊤ (rationalSection C.left z) := by
  change (h.parts (diagonal C z) : Γ(cokernel i, ⊤)) = _
  refine h.ext fun x _ => ?_
  exact (h.parts_germ _ x).trans
    (stalkLinear_germ (cokernel.π i) (U := ⊤) (x := x.val) trivial _)

end Presents

end MathlibExt.AlgebraicGeometry.CurvePrincipalParts
