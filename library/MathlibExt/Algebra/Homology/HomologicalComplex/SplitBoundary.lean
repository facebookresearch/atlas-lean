/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Authors: @toskua
module
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import MathlibExt.Algebra.Homology.HomComplex.CocycleBoundary
public import MathlibExt.Algebra.Homology.HomologicalComplex.ConeBoundary
public import MathlibExt.Algebra.Homology.HomologySequence.DegreewiseSplitting

/-!
# Boundary representatives for degreewise split sequences

For S=(A→B→D) split at each cochain degree, choose sections s_q and
retractions r_q. A cycle f:Z→D^q lifts to u_q=f s_q in B^q, and its
connecting representative is ρ_q=u_q d_B^q r_{q+1} in A^{q+1}.

The pair (−ρ_q,u_q) is the corresponding cone cocycle. Its descent returns
f, and its cone-triangle boundary returns ρ_q. The same representative
computes the derived short-exact triangle connector under the stated
hypotheses.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
universe u v
namespace HomologicalComplex.SplitBoundary
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {ι : Type*} {c : ComplexShape ι}

/--
Let C be an abelian category and S=(A→B→D) a short complex of complexes of shape c on ι, with
a splitting at each degree. Write rᵢ:Bᵢ→Aᵢ and sᵢ:Dᵢ→Bᵢ for its retractions and sections. For
an object Z and any f:Z→Dᵢ, the chosen degreewise lift is f≫sᵢ:Z→Bᵢ.
-/
def cycleLift (S : ShortComplex (HomologicalComplex C c))
    (s : ∀ i : ι, (S.map (eval C c i)).Splitting)
    {Z : C} (i : ι) (f : Z ⟶ S.X₃.X i) : Z ⟶ S.X₂.X i := f ≫ (s i).s

/--
Let C be an abelian category and S=(A→B→D) a short complex of complexes of shape c on ι, with
a splitting at each degree. Write rᵢ:Bᵢ→Aᵢ and sᵢ:Dᵢ→Bᵢ for its retractions and sections. For
indices i,j and f:Z→Dᵢ, the representative in Aⱼ is f≫sᵢ≫B.d i j≫rⱼ.
-/
def representative (S : ShortComplex (HomologicalComplex C c))
    (s : ∀ i : ι, (S.map (eval C c i)).Splitting)
    {Z : C} (i j : ι) (f : Z ⟶ S.X₃.X i) : Z ⟶ S.X₁.X j :=
  ShortComplex.ShortExact.degreewiseBoundaryLift s i j (cycleLift S s i f)

theorem cycleLift_project (S : ShortComplex (HomologicalComplex C c))
    (s : ∀ i : ι, (S.map (eval C c i)).Splitting)
    {Z : C} (i : ι) (f : Z ⟶ S.X₃.X i) : cycleLift S s i f ≫ S.g.f i = f := by
  have h : (s i).s ≫ S.g.f i = 𝟙 _ := (s i).s_g
  exact (Category.assoc f (s i).s (S.g.f i)).trans
    ((congrArg (fun a => f ≫ a) h).trans (Category.comp_id f))

end HomologicalComplex.SplitBoundary

end

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
universe u v
namespace HomologicalComplex.SplitBoundary
open CochainComplex.HomComplex
variable {C : Type u} [Category.{v} C] [Abelian C]

/--
Let C be an abelian category and S=(A→B→D) a short complex of integer cochain complexes, split
degreewise with maps r_q:B^q→A^q and s_q:D^q→B^q. Fix an object Z, q∈ℤ and f:Z→D^q. Put
u_q=f≫s_q and ρ_q=u_q≫d_B^q≫r_{q+1}. If f≫d_D^q=0, then ρ_q is a cycle in A^{q+1}. It
determines a degree-(q+1) cocycle from the complex concentrated at Z in degree zero to A.
-/
def representativeCocycle (S : ShortComplex (CochainComplex C ℤ))
    (s : ∀ i : ℤ, (S.map (eval C (.up ℤ) i)).Splitting)
    {Z : C} (q : ℤ) (f : Z ⟶ S.X₃.X q) (hf : f ≫ S.X₃.d q (q + 1) = 0) :
    Cocycle ((CochainComplex.singleFunctor C 0).obj Z) S.X₁ (q + 1) :=
  Cocycle.fromSingleMk (representative S s q (q + 1) f) (zero_add _)
    _ (CochainComplex.next ℤ (q + 1)).symm
    (ShortComplex.ShortExact.degreewiseBoundaryLift_closed s q (q + 1) f hf
      (cycleLift S s q f) (cycleLift_project S s q f))

/--
Let C be an abelian category and S=(A→B→D) a short complex of integer cochain complexes, split
degreewise with maps r_q:B^q→A^q and s_q:D^q→B^q. Fix an object Z, q∈ℤ and f:Z→D^q. Put
u_q=f≫s_q and ρ_q=u_q≫d_B^q≫r_{q+1}. The section lift u_q:Z→B^q determines a degree-q Hom
cochain from the complex concentrated at Z in degree zero to B, without requiring f to be
closed.
-/
def middleCochain (S : ShortComplex (CochainComplex C ℤ))
    (s : ∀ i : ℤ, (S.map (eval C (.up ℤ) i)).Splitting)
    {Z : C} (q : ℤ) (f : Z ⟶ S.X₃.X q) :
    Cochain ((CochainComplex.singleFunctor C 0).obj Z) S.X₂ q :=
  Cochain.fromSingleMk (cycleLift S s q f) (zero_add _)

/--
Let C be an abelian category and S=(A→B→D) a short complex of integer cochain complexes, split
degreewise with r_q:B^q→A^q and s_q:D^q→B^q. Fix Z, q∈ℤ and f:Z→D^q. Put u_q=f≫s_q and
ρ_q=u_q≫d_B^q≫r_{q+1}. Assume f≫d_D^q=0. In the Hom complex from the complex Z[0] concentrated
at Z in degree zero, δ(u_q)+((−ρ_q)≫S.f)=0. The negative sign is the shifted-source coordinate
of the cone cocycle.
-/
theorem middleCochain_cone_relation (S : ShortComplex (CochainComplex C ℤ))
    (s : ∀ i : ℤ, (S.map (eval C (.up ℤ) i)).Splitting)
    {Z : C} (q : ℤ) (f : Z ⟶ S.X₃.X q) (hf : f ≫ S.X₃.d q (q + 1) = 0) :
    CochainComplex.HomComplex.δ q (q + 1) (middleCochain S s q f) +
      (-representativeCocycle S s q f hf).val.comp (Cochain.ofHom S.f) (add_zero _) = 0 := by
  change CochainComplex.HomComplex.δ q (q + 1)
      (Cochain.fromSingleMk (cycleLift S s q f) (zero_add q)) +
      (-(Cochain.fromSingleMk (representative S s q (q + 1) f) (zero_add (q + 1)))).comp
        (Cochain.ofHom S.f) (add_zero _) = 0
  rw [Cochain.δ_fromSingleMk, Cochain.neg_comp, ← Cochain.fromSingleMk_postcomp,
    representative, ShortComplex.ShortExact.degreewiseBoundaryLift_comp_f s q (q + 1) f hf
      (cycleLift S s q f) (cycleLift_project S s q f)]
  exact add_neg_cancel _

/--
Let C be an abelian category and S=(A→B→D) a short complex of integer cochain complexes, split
degreewise with maps r_q:B^q→A^q and s_q:D^q→B^q. Fix an object Z, q∈ℤ and f:Z→D^q. Put
u_q=f≫s_q and ρ_q=u_q≫d_B^q≫r_{q+1}. If f is closed, the pair (−ρ_q,u_q) defines a degree-q
cocycle from Z[0] to Cone(S.f), with shifted A-coordinate −ρ_q and middle B-coordinate u_q.
-/
def originalConeCocycle (S : ShortComplex (CochainComplex C ℤ))
    (s : ∀ i : ℤ, (S.map (eval C (.up ℤ) i)).Splitting)
    {Z : C} (q : ℤ) (f : Z ⟶ S.X₃.X q) (hf : f ≫ S.X₃.d q (q + 1) = 0) :
    Cocycle ((CochainComplex.singleFunctor C 0).obj Z) (CochainComplex.mappingCone S.f) q :=
  CochainComplex.mappingCone.liftCocycle S.f (-representativeCocycle S s q f hf)
    (middleCochain S s q f) rfl (middleCochain_cone_relation S s q f hf)

end HomologicalComplex.SplitBoundary

end

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
universe u v
namespace HomologicalComplex.SplitBoundary
open CochainComplex.HomComplex
variable {C : Type u} [Category.{v} C] [Abelian C]

/--
Let C be an abelian category and S=(A→B→D) a short complex of integer cochain complexes, split
degreewise with maps r_q:B^q→A^q and s_q:D^q→B^q. Fix an object Z, q∈ℤ and f:Z→D^q. Put
u_q=f≫s_q and ρ_q=u_q≫d_B^q≫r_{q+1}. For closed f, postcomposing the cone cocycle (−ρ_q,u_q)
with the canonical map Cone(S.f)→D recovers the original degree-q cocycle represented by f.
-/
theorem originalConeCocycle_desc (S : ShortComplex (CochainComplex C ℤ))
    (s : ∀ i : ℤ, (S.map (eval C (.up ℤ) i)).Splitting)
    {Z : C} (q : ℤ) (f : Z ⟶ S.X₃.X q) (hf : f ≫ S.X₃.d q (q + 1) = 0) :
    (originalConeCocycle S s q f hf).postcomp
        (CochainComplex.mappingCone.descShortComplex S) =
      Cocycle.fromSingleMk f (zero_add q) (q + 1) rfl hf := by
  apply Cocycle.ext
  change (CochainComplex.mappingCone.liftCochain S.f
      (-representativeCocycle S s q f hf).val (middleCochain S s q f) rfl).comp
      (Cochain.ofHom (CochainComplex.mappingCone.descShortComplex S)) (add_zero _) =
    Cochain.fromSingleMk f (zero_add q)
  rw [CochainComplex.mappingCone.descShortComplex, CochainComplex.mappingCone.ofHom_desc,
    CochainComplex.mappingCone.liftCochain_descCochain, Cochain.comp_zero, zero_add]
  change (Cochain.fromSingleMk (cycleLift S s q f) (zero_add q)).comp
      (Cochain.ofHom S.g) (add_zero _) = Cochain.fromSingleMk f (zero_add q)
  rw [← Cochain.fromSingleMk_postcomp, cycleLift_project]

end HomologicalComplex.SplitBoundary

end

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
universe u v
namespace HomologicalComplex.SplitBoundary
open CochainComplex.HomComplex
variable {C : Type u} [Category.{v} C] [Abelian C]

/--
Let C be an abelian category and S=(A→B→D) a short complex of integer cochain complexes, split
degreewise with maps r_q:B^q→A^q and s_q:D^q→B^q. Fix an object Z, q∈ℤ and f:Z→D^q. Put
u_q=f≫s_q and ρ_q=u_q≫d_B^q≫r_{q+1}. For closed f, postcomposing (−ρ_q,u_q) with the third
cone-triangle arrow Cone(S.f)→A⟦1⟧ and removing the shift gives the positive connecting
cocycle ρ_q in A^{q+1}.
-/
theorem originalConeCocycle_boundary (S : ShortComplex (CochainComplex C ℤ))
    (s : ∀ i : ℤ, (S.map (eval C (.up ℤ) i)).Splitting)
    {Z : C} (q : ℤ) (f : Z ⟶ S.X₃.X q) (hf : f ≫ S.X₃.d q (q + 1) = 0) :
    ((originalConeCocycle S s q f hf).postcomp
        (CochainComplex.mappingCone.triangle S.f).mor₃).rightUnshift (q + 1) rfl =
      representativeCocycle S s q f hf := by
  have h : (CochainComplex.mappingCone.triangle S.f).mor₃ =
      Cocycle.equivHomShift.symm (-CochainComplex.mappingCone.fst S.f) := rfl
  rw [h]
  have hp := Cocycle.postcomp_equivHomShift_rightUnshift
    (originalConeCocycle S s q f hf) (-CochainComplex.mappingCone.fst S.f)
  apply Cocycle.ext
  refine hp.trans ?_
  change (CochainComplex.mappingCone.liftCochain S.f
      (-representativeCocycle S s q f hf).val (middleCochain S s q f) rfl).comp
      (-(CochainComplex.mappingCone.fst S.f).val) rfl =
    (representativeCocycle S s q f hf).val
  rw [Cochain.comp_neg, CochainComplex.mappingCone.liftCochain_fst]
  exact neg_neg _

end HomologicalComplex.SplitBoundary

end

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
universe u v
namespace HomologicalComplex.SplitBoundary
open CochainComplex.HomComplex
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]

/--
Let C be an abelian category and S=(A→B→D) a short complex of integer cochain complexes, split
degreewise with r_q:B^q→A^q and s_q:D^q→B^q. Fix Z, q∈ℤ and f:Z→D^q. Put u_q=f≫s_q and
ρ_q=u_q≫d_B^q≫r_{q+1}. Assume C has a derived category, S is short exact and f is closed. Let
Z[0] be the complex concentrated at Z in degree zero and Q the canonical derived-category
functor. In the long exact Hom(Q(Z[0]),−) sequence of the derived short-exact triangle, the
connecting map sends the shifted class of f to the shifted class of ρ_q.
-/
theorem derived_SES_original_cocycle_boundary
    (S : ShortComplex (CochainComplex C ℤ)) (hS : S.ShortExact)
    (s : ∀ i : ℤ, (S.map (eval C (.up ℤ) i)).Splitting)
    {Z : C} (q : ℤ) (f : Z ⟶ S.X₃.X q) (hf : f ≫ S.X₃.d q (q + 1) = 0) :
    (preadditiveCoyoneda.obj (op (DerivedCategory.Q.obj
        ((CochainComplex.singleFunctor C 0).obj Z)))).homologySequenceδ
      (DerivedCategory.triangleOfSES hS) q (q + 1) rfl
      (Cocycle.mappedShiftedHom DerivedCategory.Q
        (Cocycle.fromSingleMk f (zero_add q) (q + 1) rfl hf)) =
    Cocycle.mappedShiftedHom DerivedCategory.Q (representativeCocycle S s q f hf) := by
  have hdeg : (1 : ℤ) + q = q + 1 := add_comm 1 q
  let z := originalConeCocycle S s q f hf
  have hp := Cocycle.mappedShiftedHom_postcomp (D := DerivedCategory C) DerivedCategory.Q z
    (CochainComplex.mappingCone.descShortComplex S)
  rw [originalConeCocycle_desc] at hp
  have : IsIso (DerivedCategory.Q.map (CochainComplex.mappingCone.descShortComplex S)) := by
    have := CochainComplex.mappingCone.quasiIso_descShortComplex hS
    infer_instance
  let ψ : DerivedCategory.Q.obj ((CochainComplex.singleFunctor C 0).obj Z) ⟶
      (DerivedCategory.Q.obj S.X₃)⟦q⟧ :=
    Cocycle.mappedShiftedHom (D := DerivedCategory C) DerivedCategory.Q
      (Cocycle.fromSingleMk f (zero_add q) (q + 1) rfl hf)
  have hδ := Pretriangulated.preadditiveCoyoneda_homologySequenceδ_apply
    (C := DerivedCategory C) (DerivedCategory.triangleOfSES hS) q (q + 1) rfl
    (A := op (DerivedCategory.Q.obj ((CochainComplex.singleFunctor C 0).obj Z))) ψ
  refine hδ.trans ?_
  change ψ ≫ (DerivedCategory.triangleOfSESδ hS)⟦q⟧' ≫
    (shiftFunctorAdd' (DerivedCategory C) 1 q (q + 1) hdeg).inv.app
      (DerivedCategory.Q.obj S.X₁) =
        Cocycle.mappedShiftedHom DerivedCategory.Q (representativeCocycle S s q f hf)
  dsimp only [ψ]
  rw [hp]
  dsimp only [DerivedCategory.triangleOfSESδ]
  rw [Functor.map_comp, Functor.map_comp]
  have hc : (shiftFunctor (DerivedCategory C) q).map
      (DerivedCategory.Q.map (CochainComplex.mappingCone.descShortComplex S)) ≫
      (shiftFunctor (DerivedCategory C) q).map
        (CategoryTheory.inv (DerivedCategory.Q.map (CochainComplex.mappingCone.descShortComplex
          S))) =
      𝟙 _ := by
    rw [← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
  dsimp only [CochainComplex.mappingCone.triangle]
  simp only [Category.assoc]
  rw [reassoc_of% hc]
  dsimp only [Triangle.mk_obj₁]
  let x : (CochainComplex.singleFunctor C 0).obj Z ⟶
      (CochainComplex.mappingCone S.f)⟦q⟧ := Cocycle.equivHomShift.symm z
  let d : CochainComplex.mappingCone S.f ⟶ S.X₁⟦(1 : ℤ)⟧ :=
    (CochainComplex.mappingCone.triangle S.f).mor₃
  have hs : ShiftedHom.comp x d hdeg =
      Cocycle.equivHomShift.symm (representativeCocycle S s q f hf) := by
    have hcomp := Cocycle.equivHomShift_symm_postcomp_rightUnshift z d
    have hsource := congrArg (fun t => Cocycle.equivHomShift.symm t)
      (originalConeCocycle_boundary S s q f hf)
    exact hcomp.symm.trans hsource
  let xD : DerivedCategory.Q.obj ((CochainComplex.singleFunctor C 0).obj Z) ⟶
      (DerivedCategory.Q.obj (CochainComplex.mappingCone S.f))⟦q⟧ :=
    ShiftedHom.map (D := DerivedCategory C) x DerivedCategory.Q
  let dD : DerivedCategory.Q.obj (CochainComplex.mappingCone S.f) ⟶
      (DerivedCategory.Q.obj S.X₁)⟦(1 : ℤ)⟧ :=
    ShiftedHom.map (D := DerivedCategory C) d DerivedCategory.Q
  have hm : ShiftedHom.comp xD dD hdeg =
      ShiftedHom.map (D := DerivedCategory C) (ShiftedHom.comp x d hdeg)
        DerivedCategory.Q :=
    (ShiftedHom.map_comp (D := DerivedCategory C) x d hdeg DerivedCategory.Q).symm
  calc
    _ = ShiftedHom.comp xD dD hdeg := by
      dsimp only [xD, dD, x, d, Cocycle.mappedShiftedHom, ShiftedHom.comp, ShiftedHom.map,
        CochainComplex.mappingCone.triangle, Triangle.mk_mor₃]
      simp only [Functor.map_comp, Category.assoc]
    _ = ShiftedHom.map (D := DerivedCategory C) (ShiftedHom.comp x d hdeg)
        DerivedCategory.Q := hm
    _ = _ := congrArg
      (fun t => ShiftedHom.map (D := DerivedCategory C) t DerivedCategory.Q) hs

end HomologicalComplex.SplitBoundary

end
