/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RelativeWittLocalLatticeFrames
public import MathlibExt.AlgebraicGeometry.RelativeWittOrbitFibers
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# The general linear loop quotient as a sheaf of lattices

Let $k$ be a perfect field of characteristic $p$ and $B$ a complete DVR finite and totally
ramified over $W(k)$, with residue field $k$ and uniformizer $\pi$. On perfect $k$-algebra
tests, take as inputs the general linear point realization, lattice scalar extension, matrix
action, and orbit coordinates. The orbit map then descends to an injection from the presheaf
quotient. Every lattice has a loop representative on each member of a principal open cover of
the residue test algebra, so fpqc sheafification gives the normalized isomorphism.

Zhu describes the quotient by torsors trivialized on the punctured disc and, in the unramified
general linear case, by lattices. The proof here constructs the comparison from the supplied orbit
coordinates and uses principal opens of the residue algebra for the ramified coefficients as well.

## References

- [X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*
  (§0.5, Lemma 1.3 and §1.2.1, pp. 6–9)][zhu2014affinegrassmannians].
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.AlgebraicGeometry
open RelativeWittLatticeModels RelativeWittCoefficientDVRModels RelativeWittLoopTests
open RelativeWittIndRealizations RelativeWittGeneralLinearOrbits
open NativeGeneralLinearSchemeCoordinates
open RelativeWittPrincipalCovers RelativeWittOrbitFibers RelativeWittLocalLatticeFrames

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
  (B : Type) [CommRing B] [IsDomain B] [Algebra (WittVector p k) B] (pi : B)
  (n : ℕ)
variable (D : ScalarExtension p k B pi n)
variable (P : PointRealization B n) (A : MatrixAction p k B pi n D)

/-- Normalize the fpqc loop quotient to the original finite-projective lattices. -/
public def generalLinearLatticeQuotient
    (C : CoefficientData p k B pi)
    (O : OrbitCoordinates p k B pi n P D A) : QuotientComparison p k B pi n P D A O := by
  let _grp := P.group
  let q := quotientMap p k B pi n P
  let d : quotientPresheaf p k B pi n P ⟶ D.functor := coequalizer.desc O.map (orbit_invariant O)
  have hd : q ≫ d = O.map := coequalizer.π_desc _ _
  have fac (R : PerfectAlgebra p k) (g : (loopPresheaf p k B pi n P).obj R) :
      d.app R (q.app R g) = O.map.app R g := congrArg (fun f ↦ f.app R g) hd
  let d' := Functor.whiskerLeft (opOpEquivalence (PerfectAlgebra p k)).functor d
  let J := fpqcTopology p k
  have hinj : Presheaf.IsLocallyInjective J d' := by
    apply Presheaf.isLocallyInjective_of_injective
    intro X
    let R := X.unop.unop
    have epiQ : Epi q := inferInstanceAs (Epi (coequalizer.π _ _))
    have hs : Function.Surjective (q.app R) := (epi_iff_surjective _).mp inferInstance
    intro x y h
    obtain ⟨g, rfl⟩ := hs x
    obtain ⟨g', rfl⟩ := hs y
    exact quotient_eq O C R g g' ((fac _ _).symm.trans (h.trans (fac _ _)))
  have hsurj : Presheaf.IsLocallySurjective J d' := by
    constructor
    intro X L
    let R := X.unop
    obtain ⟨s, hs, h⟩ := cover_by_loops C O R L
    let F (i : s) := away R i.val
    let f (i : s) : R ⟶ F i := awayMap R i.val
    let T := Presieve.ofArrows (fun i ↦ op (F i)) (fun i ↦ (f i).op)
    have hT : T ∈ (fpqcPrecoverage p k).coverings X :=
      ⟨s, inferInstance, F, f, finite_cover R s hs, rfl⟩
    apply J.superset_covering (S := Sieve.generate T) _ (Precoverage.generate_mem_toGrothendieck hT)
    apply (Sieve.generate_le_iff _ _).mpr
    rintro _ _ ⟨i⟩
    obtain ⟨g, hg⟩ := h i.val i.property
    exact ⟨q.app (F i) g, (fac _ g).trans hg⟩
  have hi : IsIso ((sheafification p k).map d) := (J.W_iff d').mp (J.W_of_isLocallyBijective d')
  exact ⟨@asIso _ _ _ _ ((sheafification p k).map d) hi,
    ((sheafification p k).map_comp q d).symm.trans (congrArg (sheafification p k).map hd)⟩

end WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry
