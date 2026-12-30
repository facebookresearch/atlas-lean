/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Free
public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Cone

/-!
# Reduction of the relative shuffle to free simplex covers

Fix a shuffle algebra functor and a cofibrant module identified equivariantly with
the normalization of a levelwise flat simplicial module. For any levelwise surjection
of first factors, cone primitives on the cover and on its kernel one degree higher
give primitives on the quotient. If primitives exist in all consecutive degrees on
all free sums of standard simplices, descending induction gives a quasi-isomorphism
for every first factor.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

open _root_.CategoryTheory _root_.Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} {U V W : Family R}

namespace Family.Hom

variable (f : U.Hom V)

private def restrictKer {n m} (l : n ⟶ m) :
    LinearMap.ker (f.app n) →ₗ[k] LinearMap.ker (f.app m) where
  toFun x := ⟨U.val.map l x.val, by
    change f.val.app m (U.val.map l x.val) = 0
    have hx : f.val.app n x.val = 0 := x.property
    rw [← ModuleCat.comp_apply, f.val.naturality, ModuleCat.comp_apply, hx, map_zero]⟩
  map_add' x y := Subtype.ext (map_add (U.val.map l).hom x.val y.val)
  map_smul' a x := Subtype.ext (_root_.map_smul (U.val.map l).hom a x.val)

private def kernelVal : SimplicialObject (ModuleCat.{u} k) where
  obj n := ModuleCat.of k (LinearMap.ker (f.app n))
  map l := ModuleCat.ofHom (f.restrictKer l)
  map_id n := by
    ext x
    exact ConcreteCategory.congr_hom (U.val.map_id n) x.val
  map_comp {n m p} l g := by
    ext x
    exact ConcreteCategory.congr_hom (U.val.map_comp l g) x.val

/-- For a simplicial map linear over the algebra in each degree, take its levelwise kernel with
restrictions induced by the domain. -/
@[no_expose] def kernel : Family R where
  val := f.kernelVal
  mod n := inferInstanceAs (Module (R.obj n) (LinearMap.ker (f.app n)))
  tower n := inferInstanceAs (IsScalarTower k (R.obj n) (LinearMap.ker (f.app n)))
  map_smul l a x := Subtype.ext (U.map_smul l a x.val)

/-- For a simplicial map linear over the algebra in each degree, include its levelwise kernel
in its domain. -/
@[no_expose] def inclusion : f.kernel.Hom U where
  val :=
    { app := fun n => ModuleCat.ofHom ((LinearMap.ker (f.app n)).subtype.restrictScalars k)
      naturality := fun _ _ _ => rfl }
  linear _ _ _ := rfl

/-- For a simplicial map linear over the algebra in each degree, its kernel inclusion followed
by the map is levelwise exact by `LinearMap.exact_subtype_ker_map`. -/
theorem inclusion_exact (n) :
    Function.Exact (f.inclusion.val.app n).hom (f.val.app n).hom :=
  LinearMap.exact_subtype_ker_map (f.app n)

end Family.Hom

namespace Coefficients

variable {N : ShuffleAlgebraFunctor k} (P : Coefficients N V)

/-- Given a shuffle functor and cofibrant coefficients identified equivariantly with the
normalization of a levelwise flat second factor, let `f` be a levelwise surjection onto `U`. If
comparison cone primitives exist on its domain at `(i,j,t)` and on its kernel at `(j,t,t+1)`,
they exist on `U` at `(i,j,t)`. -/
theorem descend (hV : V.Flat) (f : W.Hom U) (hf : ∀ n, Function.Surjective (f.val.app n))
    (i j t : ℤ) (hw : ConeExact (P.comparison W) i j t)
    (hk : ConeExact (P.comparison f.kernel) j t (t + 1)) :
    ConeExact (P.comparison U) i j t := by
  have hinj (n) : Function.Injective (f.inclusion.val.app n) :=
    (LinearMap.ker (f.app n)).subtype_injective
  refine ConeExact.descend (P.map f.inclusion) (P.map f)
    (Moore.map (f.inclusion.tensor V).val) (Moore.map (f.tensor V).val)
    (P.comparison_natural f.inclusion).symm (P.comparison_natural f).symm
    ?_ ?_ ?_ ?_ ?_ ?_ hw hk
  · exact Balanced.mapLeft_injective P.L P.M.property (f.kernel.right_assoc N)
      (W.right_assoc N) _ (f.inclusion.right_linear N)
      (Moore.map_injective _ hinj)
  · exact Moore.map_injective _ (f.inclusion.tensor_injective hV hinj)
  · exact Balanced.mapLeft_exact P.L P.M.property (f.kernel.right_assoc N) (W.right_assoc N)
      (U.right_assoc N) _ (f.inclusion.right_linear N) _ (f.right_linear N)
      (Moore.map_exact _ _ f.inclusion_exact)
  · exact Moore.map_exact _ _ (f.inclusion.tensor_exact f hV f.inclusion_exact)
  · exact Balanced.mapLeft_surjective P.L P.M.property (U.right_assoc N) _ (f.right_linear N)
      (Moore.map_surjective _ hf)
  · exact Moore.map_surjective _ (f.tensor_surjective V hf)

/-- Given a shuffle functor and cofibrant coefficients identified equivariantly with the
normalization of a levelwise flat second factor, suppose comparison cone primitives exist
at every consecutive triple of degrees on the free module of every small disjoint union
of standard simplices. Then the comparison is a quasi-isomorphism for every simplicial
first factor. -/
theorem quasiIso_of_free (hV : V.Flat)
    (h : ∀ {I : Type u} (d : I → ℕ) (i j t : ℤ), i + 1 = j → j + 1 = t →
      ConeExact (P.comparison (Family.free R (Family.simplices d))) i j t)
    (U : Family R) : QuasiIso (P.comparison U) := by
  have aux (n : ℕ) (L : Family R) (i j t : ℤ) (hi : i + 1 = j) (ht : j + 1 = t)
      (hn : 0 < j + n) : ConeExact (P.comparison L) i j t := by
    induction n generalizing L i j t with
    | zero => exact ConeExact.of_zero (P.tensor_pos (by omega)) (Moore.pos (by omega))
    | succ n ih =>
      exact P.descend hV L.cover L.cover_surjective i j t (h _ _ _ _ hi ht)
        (ih _ j t (t + 1) ht rfl (by omega))
  exact ConeExact.quasiIso fun i j t hi ht => aux ((-j).toNat + 1) U i j t hi ht (by omega)

end Coefficients
end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison
