/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RelativeWittGeneralLinearOrbits
import MathlibExt.AlgebraicGeometry.RelativeWittResidueTests
public import MathlibExt.AlgebraicGeometry.RelativeWittPrincipalCovers
import MathlibExt.LinearAlgebra.LocalizedLatticeFrames

/-!
# Local loop frames of ramified Witt lattices

Let $k$ be a perfect field of characteristic $p$ and $B$ a complete, finite, totally ramified DVR
over $W(k)$ with residue field $k$. Given the coefficient data, point realization, lattice scalar
extension, matrix action, and normalized orbit map, every full rank-$n$ lattice over a perfect
$k$-algebra $R$ has loop representatives on a finite principal cover of $\operatorname{Spec} R$.
-/

public noncomputable section

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry RelativeWittLoopTests RelativeWittLatticeModels
open RelativeWittCoefficientDVRModels NativeGeneralLinearSchemeCoordinates
open RelativeWittGeneralLinearOrbits
open MathlibExt.LinearAlgebra LocalizedLatticeFrames
open RelativeWittResidueTests RelativeWittPrincipalCovers
namespace MathlibExt.AlgebraicGeometry.RelativeWittLocalLatticeFrames
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {B : Type} [CommRing B]
  [Algebra (WittVector p k) B] {pi : B} {n : ℕ} {D : ScalarExtension p k B pi n}
  {P : PointRealization B n} {A : MatrixAction p k B pi n D} {R S : PerfectAlgebra p k}

private theorem frame_after_map (f : R ⟶ S) (a : Integral p k B R)
    (ha : IsUnit (integralMap p k B f a)) (L : Lattice p k B pi R n)
    (v : Fin n → L.module)
    (hv : ∀ l : L.module, a • l ∈ Submodule.span (Integral p k B R) (Set.range v)) :
    ∃ g : GL (Fin n) (Rational p k B pi S), A.act S g (A.standard S) = D.map f L := by
  let w (l : L.module) : Fin n → Rational p k B pi S := fun i ↦ rationalMap p k B pi f (l.val i)
  let U := Submodule.span (Integral p k B S) (Set.range (w ∘ v))
  have hw (c : Integral p k B R) (l : L.module) : w (c • l) = integralMap p k B f c • w l := by
    funext i
    change rationalMap p k B pi f (c • l.val i) =
      integralMap p k B f c • rationalMap p k B pi f (l.val i)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, rationalMap_unit]
  have hmem (l : L.module) (hl : l ∈ Submodule.span (Integral p k B R) (Set.range v)) :
      w l ∈ U := by
    induction hl using Submodule.span_induction with
    | mem z h => obtain ⟨j, rfl⟩ := h; exact Submodule.subset_span ⟨j, rfl⟩
    | zero =>
      rw [show w 0 = 0 from funext fun _ ↦ map_zero _]
      exact U.zero_mem
    | add x y _ _ hx hy =>
      rw [show w (x + y) = w x + w y from funext fun _ ↦ map_add _ _ _]
      exact U.add_mem hx hy
    | smul c l _ ih => rw [hw]; exact U.smul_mem _ ih
  have hgen : U = (D.map f L).module := by
    rw [D.image]
    change U = Submodule.span _ {y | ∃ l : L.module, y = w l}
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨v j, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨l, rfl⟩
      have hl := hmem (a • l) (hv l)
      rw [hw] at hl
      exact (U.smul_mem_iff_of_isUnit ha).mp hl
  obtain ⟨g, hg⟩ := exists_matrix (D.map f L) (w ∘ v) hgen
  refine ⟨g, LocalizedLattices.Lattice.ext _ _ _ _ _ ?_⟩
  rw [A.image]
  change (A.standard S).module.map (g.val.mulVecLin.restrictScalars _) = _
  rw [A.standard_image]
  exact hg

variable [IsDomain B]

/-- **Loop representatives on a principal cover.** Let $R$ be a perfect test algebra and $L$ a
rank-$n$ lattice for the given scalar extension. There are finitely many elements $a$ generating
the unit ideal of $R$ such that, over each $R[1/a]$, the restriction of $L$ is the image of a
loop under the prescribed orbit map. The principal cover for ramified coefficients is derived here;
Zhu describes the quotient using local trivializations.

Source: [X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*
(Lemma 1.3, pp. 8–9)][zhu2014affine]. -/
theorem cover_by_loops (C : CoefficientData p k B pi) (O : OrbitCoordinates p k B pi n P D A)
    (R : PerfectAlgebra p k) (L : D.functor.obj R) :
    ∃ s : Finset R.obj, Ideal.span (s : Set R.obj) = ⊤ ∧ ∀ a ∈ s,
      ∃ g, O.map.app (away R a) g = D.functor.map (awayMap R a) L := by
  let good : Set R.obj := {a | ∃ g, O.map.app (away R a) g = D.functor.map (awayMap R a) L}
  have htop : Ideal.span good = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hle⟩ := (Ideal.span good).exists_le_maximal h
    let x : PrimeSpectrum R.obj := ⟨m, hm.isPrime⟩
    obtain ⟨b, hb, v, hv⟩ := exists_local_generators L.down (x.comap (reduction C R))
    let a := reduction C R b
    let f := awayMap R a
    have localHom := reduction_isLocalHom C (away R a)
    have hu : IsUnit (integralMap p k B f b) := by
      apply IsUnit.of_map (reduction C (away R a))
      rw [reduction_natural]
      exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a
    obtain ⟨g, hg⟩ := frame_after_map (A := A) f b hu L.down v hv
    let t := rationalAlgebra p k B pi (away R a)
    let e := (P.points.app t).groupIsoToMulEquiv
    let u := e.symm g
    apply hb
    apply hle
    apply Ideal.subset_span
    refine ⟨ULift.up u, ULift.ext ?_⟩
    refine (O.normalized (away R a) (ULift.up u)).trans ?_
    change A.act _ (e (e.symm g)) _ = _
    exact (congrArg (fun m ↦ A.act (away R a) m (A.standard (away R a)))
      (e.apply_symm_apply g)).trans hg
  obtain ⟨s, hs, ht⟩ := (Ideal.span_eq_top_iff_finite good).mp htop
  exact ⟨s, ht, fun _ ha ↦ hs ha⟩

end MathlibExt.AlgebraicGeometry.RelativeWittLocalLatticeFrames
