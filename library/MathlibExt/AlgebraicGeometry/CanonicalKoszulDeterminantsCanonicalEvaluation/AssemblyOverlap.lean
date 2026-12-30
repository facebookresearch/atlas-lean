/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.AssembledBases
public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.Assembly
public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.BaseChange
public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.Coordinates

/-!
# Assembled wedges on overlaps

For two composable ring maps, assume determinant sources and localized assemblies normalized
against the same original term assembly. The transition carries the assembled top wedge for any
free subset bases on the intermediate chart to the assembled wedge for their transported bases
on the direct chart.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory MathlibExt.AlgebraicGeometry BoundedProjectiveDeterminants
    CanonicalKoszulDeterminants
open BoundedScalarDeterminants ProjectiveDeterminantModules GlobalBoundedDeterminantModels
namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

private theorem exterior_naturality {A S : Type} [CommRing A] [CommRing S] (g : A →+* S)
    {M N : ModuleCat.{0} A} {M' N' : ModuleCat.{0} S} (u : M →ₛₗ[g] M') (v : N →ₛₗ[g] N')
    (k : M →ₗ[A] N) (l : M' →ₗ[S] N') (H : ∀ x, v (k x) = l (u x)) (x : ExteriorAlgebra A M) :
    ExteriorAlgebra.mapₛₗ g v (ExteriorAlgebra.map k x) = ExteriorAlgebra.map l
      (ExteriorAlgebra.mapₛₗ g u x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι x => simp [H]
  | mul x y hx hy => simp [hx, hy]
  | add x y hx hy => simp [hx, hy]

variable {R A S : CommRingCat.{0}}
    (derived : AffineDerivedCoefficientModules.HasDerivedScalarExtensions.{0})
  (I : DeterminantSources) (a : R ⟶ A) (g : A ⟶ S) {m : ℕ} (Q : Finset (Fin m) →
    BoundedProjectiveDeterminants.Complex R)

/-- The induced semilinear map from an intermediate scalar cochain term to the direct target term.
-/
abbrev degreeBridge (C : BoundedProjectiveDeterminants.Complex R) := bridge a g (I.scalar a C)
  (I.scalar (a ≫ g) C) (I.scalar g (I.scalar a C).target)

/-- Transport the bases of every subset from an intermediate chart to the direct chart. -/
abbrev pushSubset (U : FreeSubsetBases A (scalarFamily I a Q)) : FreeSubsetBases S (scalarFamily I
    (a ≫ g) Q) :=
  fun t ↦ pushFree a g (I.scalar a (Q t)) (I.scalar (a ≫ g) (Q t)) (I.scalar g (I.scalar a
    (Q t)).target) (U t)

/-- The componentwise transition between the two ordered sums of scalar-extended subset terms. -/
def sumBridge (i : ℤ) : (ss : List (Finset (Fin m))) →
    sumTerms A (scalarFamily I a Q) i ss →ₛₗ[g.hom] sumTerms S (scalarFamily I (a ≫ g) Q) i ss
  | [] => 0
  | t::ss =>
    { toFun := fun x ↦ (degreeBridge derived I a g (Q t) (i - subsetDegree t) x.1, sumBridge
      i ss x.2)
      map_add' := fun _ _ ↦ Prod.ext (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun _ _ ↦ Prod.ext (map_smulₛₗ _ _ _) (map_smulₛₗ _ _ _) }

private theorem sumBridge_unit (i : ℤ) (ss : List (Finset (Fin m))) (x : sumTerms R Q i ss) :
    sumBridge derived I a g Q i ss (sumScalarMap I a Q i ss x) = sumScalarMap I
      (a ≫ g) Q i ss x := by
  induction ss with
  | nil => rfl
  | cons t ss ih => exact Prod.ext (bridge_unit ..) (ih x.2)

variable (C : BoundedProjectiveDeterminants.Complex R) (T : TermAssembly R C Q)

private theorem assembly_commutes (U : LocalizedAssembly I a Q C T) (V : LocalizedAssembly I
    (a ≫ g) Q C T) (i : ℤ)
    (y : (I.scalar a C).target.cochain.X i) : (V.termIso i).hom (degreeBridge derived I a g C i y) =
      sumBridge derived I a g Q i (subsets m) ((U.termIso i).hom y) := by
  have hm : y ∈ Submodule.span A (Set.range (component a C (I.scalar a C) i)) :=
    span_extension a _ ((I.terms a C).scalar i) ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    rw [degreeBridge, bridge_unit, V.normalized, U.normalized, sumBridge_unit]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul s y _ hy => simp [hy]

private def prodSemi {K L : Type} [CommRing K] [CommRing L] {φ : K →+* L}
    {M N : ModuleCat.{0} K} {M' N' : ModuleCat.{0} L} (u : M →ₛₗ[φ] M') (v : N →ₛₗ[φ] N') :
    M × N →ₛₗ[φ] M' × N' where
  toFun x := (u x.1, v x.2)
  map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' _ _ := Prod.ext (map_smulₛₗ _ _ _) (map_smulₛₗ _ _ _)

private theorem prod_wedge {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L)
    {M N : ModuleCat.{0} K} {M' N' : ModuleCat.{0} L} (u : M →ₛₗ[φ] M') (v : N →ₛₗ[φ] N')
    {a b a' b' : ℕ} (p : Module.Basis (Fin a) K M) (q : Module.Basis (Fin b) K N)
    (p' : Module.Basis (Fin a') L M') (q' : Module.Basis (Fin b') L N')
    (h₁ : ExteriorAlgebra.mapₛₗ φ u (ExteriorAlgebra.ιMulti K a p) = ExteriorAlgebra.ιMulti L a' p')
    (h₂ : ExteriorAlgebra.mapₛₗ φ v (ExteriorAlgebra.ιMulti K b q) = ExteriorAlgebra.ιMulti
      L b' q') :
    ExteriorAlgebra.mapₛₗ φ (prodSemi u v) (ExteriorAlgebra.ιMulti K (a + b)
      ((p.prod q).reindex finSumFinEquiv)) =
      ExteriorAlgebra.ιMulti L (a'+b') ((p'.prod q').reindex finSumFinEquiv) := by
  rw [append_wedge, append_wedge, map_mul]
  let F := prodSemi u v
  have e₁ := exterior_naturality φ (N := ModuleCat.of K (M × N)) (N' := ModuleCat.of L (M' × N'))
    u F (LinearMap.inl K M N) (LinearMap.inl L M' N') (fun x ↦ Prod.ext rfl v.map_zero)
      (ExteriorAlgebra.ιMulti K _ p)
  have e₂ := exterior_naturality φ (N := ModuleCat.of K (M × N)) (N' := ModuleCat.of L (M' × N'))
    v F (LinearMap.inr K M N) (LinearMap.inr L M' N') (fun x ↦ Prod.ext u.map_zero rfl)
      (ExteriorAlgebra.ιMulti K _ q)
  exact congrArg₂ (· * ·) (e₁.trans (congrArg (ExteriorAlgebra.map (LinearMap.inl L M' N')) h₁))
    (e₂.trans (congrArg (ExteriorAlgebra.map (LinearMap.inr L M' N')) h₂))

private theorem sum_wedge (B : FreeSubsetBases A (scalarFamily I a Q)) (i : ℤ) (ss : List
    (Finset (Fin m))) :
    ExteriorAlgebra.mapₛₗ g.hom (sumBridge derived I a g Q i ss)
      (ExteriorAlgebra.ιMulti A _ (sumBasis (scalarFamily I a Q) B i ss)) =
      ExteriorAlgebra.ιMulti S _ (sumBasis (scalarFamily I (a ≫ g) Q) (pushSubset derived I
        a g Q B) i ss) := by
  induction ss with
  | nil => exact (map_one (ExteriorAlgebra.mapₛₗ g.hom (sumBridge derived I a g Q i [])))
  | cons t ss ih =>
    exact prod_wedge g.hom (M := (scalarFamily I a Q t).cochain.X (i - subsetDegree t))
      (M' := (scalarFamily I (a ≫ g) Q t).cochain.X (i - subsetDegree t))
      (degreeBridge derived I a g (Q t) _) (sumBridge derived I a g Q i ss) _ _ _ _
      (push_wedge a g _ _ _ (B t) (i - subsetDegree t)) ih

/-- Transporting the subset bases carries the assembled top wedge in each degree to the direct
chart's assembled wedge. -/
theorem assembled_wedge (U : LocalizedAssembly I a Q C T) (V : LocalizedAssembly I (a ≫ g) Q C T)
    (B : FreeSubsetBases A (scalarFamily I a Q)) :
    wedgeRelated a g (I.scalar a C) (I.scalar (a ≫ g) C) (I.scalar g (I.scalar a C).target)
      (assembledFree (scalarFamily I a Q) B _ U.toTermAssembly)
      (assembledFree (scalarFamily I (a ≫ g) Q) (pushSubset derived I a g Q B) _
        V.toTermAssembly) := by
  intro i
  let u := (U.termIso i).symm.toLinearEquiv
  let v := (V.termIso i).symm.toLinearEquiv
  let b := sumBasis (scalarFamily I a Q) B i (subsets m)
  let c := sumBasis (scalarFamily I (a ≫ g) Q) (pushSubset derived I a g Q B) i (subsets m)
  change ExteriorAlgebra.mapₛₗ _ (degreeBridge derived I a g C i) (ExteriorAlgebra.ιMulti A _
    (b.map u)) =
    ExteriorAlgebra.ιMulti S _ (c.map v)
  change ExteriorAlgebra.mapₛₗ _ _ (ExteriorAlgebra.ιMulti A _ (u.toLinearMap ∘ b)) =
    ExteriorAlgebra.ιMulti S _ (v.toLinearMap ∘ c)
  rw [← ExteriorAlgebra.map_apply_ιMulti u.toLinearMap,
    ← ExteriorAlgebra.map_apply_ιMulti v.toLinearMap]
  refine (exterior_naturality g.hom (sumBridge derived I a g Q i (subsets m))
    (degreeBridge derived I a g C i)
    u.toLinearMap v.toLinearMap ?_ _).trans (congrArg (ExteriorAlgebra.map v.toLinearMap)
      (sum_wedge derived I a g Q B i (subsets m)))
  intro x
  apply (V.termIso i).toLinearEquiv.injective
  exact (assembly_commutes derived I a g Q C T U V i (u x)).trans
    ((congrArg (sumBridge derived I a g Q i (subsets m))
      ((U.termIso i).toLinearEquiv.apply_symm_apply x)).trans
      ((V.termIso i).toLinearEquiv.apply_symm_apply _).symm)

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction
