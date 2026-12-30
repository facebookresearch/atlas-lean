/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.RingTheory.Finiteness.Basic
public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants

/-!
# Cycles and adapted bases

In a bounded acyclic complex of finite projective modules over a commutative ring, every cycle
module is finite projective and each boundary quotient splits. Over a nontrivial base ring, if
the cycles are free in every degree, the complex admits adapted kernel-and-lift bases.
-/

set_option autoImplicit false
@[expose] public noncomputable section

section

namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Wedging any vector on the left of a full ordered basis wedge gives zero. -/
theorem wedge_omega {n : ℕ} (b : Module.Basis (Fin n) R M) (x : M) :
    ExteriorAlgebra.ι R x * ExteriorAlgebra.ιMulti R n b = 0 := by
  let f := (LinearMap.mulRight R (ExteriorAlgebra.ιMulti R n b)).comp (ExteriorAlgebra.ι R)
  suffices h : f = 0 from DFunLike.congr_fun h x
  apply b.ext
  intro j
  have hz := (ExteriorAlgebra.ιMulti R (n + 1)).map_eq_zero_of_eq
    (Fin.cons (b j) b) (i := 0) (j := j.succ) (by simp) (Fin.succ_ne_zero j).symm
  simpa [f, ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail] using hz

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

end

section

namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction
open CategoryTheory CategoryTheory.Limits MathlibExt.AlgebraicGeometry
open BoundedProjectiveDeterminants CanonicalKoszulDeterminants
variable {R : Type} [CommRing R] (C : BoundedProjectiveDeterminants.Complex R)

/-- The finite set of degrees with a nonzero term in a bounded projective complex. -/
abbrev supportFinset := (support_finite R C).toFinset

/-- The kernel of the outgoing differential in a cochain degree. -/
abbrev cycles (i : ℤ) := LinearMap.ker (C.cochain.d i (i + 1)).hom

/-- Identify the boundary target indexed by `i + 2` with the cycles in degree `i + 1`. -/
def boundaryTargetEquiv (i : ℤ) :
    (LinearMap.ker (C.cochain.d (i + 1) (i + 2)).hom) ≃ₗ[R] cycles C (i + 1) :=
  LinearEquiv.ofEq _ _ (by rw [show i + 2 = (i + 1) + 1 by omega])

/-- The boundary map with its codomain identified with the next cycle module. -/
def quotientMap (i : ℤ) : C.cochain.X i →ₗ[R] cycles C (i + 1) :=
  (boundaryTargetEquiv C i).toLinearMap.comp (boundaryMap R C i)

/-- A surjective boundary map is still surjective onto the reindexed cycle module. -/
theorem quotientMap_surj (ac : ∀ i : ℤ, Function.Surjective (boundaryMap R C i)) (i : ℤ) :
    Function.Surjective (quotientMap C i) :=
  (boundaryTargetEquiv C i).surjective.comp (ac i)

/-- If the next cycles are projective, a surjective boundary quotient splits the term as
consecutive cycle modules. -/
theorem splitStep (i : ℤ) (ac : Function.Surjective (quotientMap C i))
    [Module.Projective R (cycles C (i + 1))] :
    ∃ e : C.cochain.X i ≃ₗ[R] cycles C i × cycles C (i + 1),
      (cycles C i).subtype = e.symm.toLinearMap.comp (LinearMap.inl R _ _) ∧
      quotientMap C i = (LinearMap.snd R _ _).comp e.toLinearMap := by
  have hex : Function.Exact (cycles C i).subtype (quotientMap C i) := by
    intro x
    constructor
    · exact fun hx ↦ ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact Subtype.ext x.property
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (quotientMap C i) LinearMap.id ac
  let e := hex.splitSurjectiveEquiv Subtype.val_injective ⟨s, hs⟩
  exact ⟨e.val, e.property⟩

/-- The cycle modules of a bounded acyclic complex of finite projective terms are projective. -/
theorem cycles_projective (ac : ∀ i : ℤ, Function.Surjective (boundaryMap R C i)) (i : ℤ) :
    Module.Projective R (cycles C i) := by
  obtain ⟨a, b, hb⟩ := C.bounded
  have top (j : ℤ) (hj : b < j) : Module.Projective R (cycles C j) := by
    have hZ := ModuleCat.subsingleton_of_isZero (hb j (Or.inr hj))
    have hK : Subsingleton (cycles C j) := inferInstanceAs (Subsingleton ↥(LinearMap.ker _))
    infer_instance
  have step (j : ℤ) (hP : Module.Projective R (cycles C (j + 1))) :
      Module.Projective R (cycles C j) := by
    obtain ⟨e, he, _⟩ := splitStep C j (quotientMap_surj C ac j)
    apply Module.Projective.of_split (cycles C j).subtype ((LinearMap.fst R _ _).comp e.toLinearMap)
    rw [he]
    ext x
    simp
  let P (j : ℤ) := Module.Projective R (cycles C j)
  refine Int.inductionOn' (motive := P) i (b + 1) (top _ (by omega))
    (fun j hj _ ↦ top _ (by omega)) ?_
  intro j _ ih
  exact step (j - 1) (cast (congrArg P (sub_add_cancel j 1).symm) ih)

/-- Each cycle module in the acyclic complex is a quotient of a finitely generated term. -/
theorem cycles_finite (ac : ∀ i : ℤ, Function.Surjective (boundaryMap R C i)) (i : ℤ) :
    Module.Finite R (cycles C i) := by
  have h := Module.Finite.of_surjective (quotientMap C (i - 1)) (quotientMap_surj C ac (i - 1))
  exact cast (congrArg (fun j ↦ Module.Finite R (cycles C j)) (sub_add_cancel i 1)) h

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

end

section

namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction
open MathlibExt.AlgebraicGeometry CanonicalKoszulDeterminants ProjectiveDeterminantModules
variable {R : Type} [CommRing R] [Nontrivial R] (C : BoundedProjectiveDeterminants.Complex R)

/-- Choose ordered finite term bases and their determinant membership proofs when every term is
free over a nontrivial ring. -/
def freeBases (hf : ∀ i, Module.Free R (C.cochain.X i)) : FreeBases R C where
  rank i := Module.finrank R (C.cochain.X i)
  basis i := Module.finBasis R (C.cochain.X i)
  wedge_mem i := by
    simp only [determinantSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
    exact wedge_omega _

/-- Construct ordered kernel bases and their lifts when the cycles of an acyclic complex are free
over a nontrivial ring. -/
def adaptedBases (ac : ∀ i, Function.Surjective (boundaryMap R C i))
    (hf : ∀ i, Module.Free R (cycles C i)) : AdaptedBases R C := by
  have finiteK := cycles_finite C ac
  let b (i : ℤ) := Module.finBasis R (cycles C i)
  choose e he₁ he₂ using fun i ↦ splitStep C i (quotientMap_surj C ac i)
  let lift (i : ℤ) (j : Fin (Module.finrank R (cycles C (i + 1)))) := (e i).symm (0, b (i + 1) j)
  let B (i : ℤ) := (((b i).prod (b (i + 1))).map (e i).symm).reindex finSumFinEquiv
  refine ⟨ac, fun i ↦ Module.finrank R (cycles C i), b, lift, ?_, B, ?_, ?_⟩
  · intro i j
    have h : quotientMap C i (lift i j) = b (i + 1) j := by rw [he₂]; simp [lift]
    exact congrArg Subtype.val h
  · intro i
    funext j
    refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
    · have h := DFunLike.congr_fun (he₁ i) (b i k)
      simpa [B, Module.Basis.reindex_apply, Module.Basis.prod_apply] using h.symm
    · simp [B, lift, Module.Basis.reindex_apply, Module.Basis.prod_apply]
  · intro i
    simp only [determinantSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
    exact wedge_omega _

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

end
