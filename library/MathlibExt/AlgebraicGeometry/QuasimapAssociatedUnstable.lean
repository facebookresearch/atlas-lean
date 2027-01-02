/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Complex.Basic
public import MathlibExt.AlgebraicGeometry.InvariantSectionVanishing
import MathlibExt.AlgebraicGeometry.FppfIdealDescent

/-!
# The unstable subscheme of an associated bundle

The relation isomorphism identifies the kernel pair of the bundle quotient
with the diagonal action diagram. On its second factor, invariance is precisely
the equality of the two inverse images of the unstable ideal.
-/

namespace WantedExt.AlgebraicGeometry.QuasimapNativeSourcesWanted

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open _root_.AlgebraicGeometry Scheme.IdealSheafData
open MathlibExt.AlgebraicGeometry GroupTorsorGeometry LinearizedLineBundles QuasimapBasepointDefects

variable {G W : Over (Spec (.of ℂ))} [GrpObj G] [ModObj G W]

private lemma diagonal_invariance {T : Over (Spec (.of ℂ))}
    (P : QuotientObject G W T) (B : AssociatedBundle G W P) (J : W.left.IdealSheafData)
    (hJ : J.comap (action G W) = J.comap (projection G W)) :
    (J.comap (snd P.torsor.total W).left).comap (pullback.fst B.quotient.left B.quotient.left) =
    (J.comap (snd P.torsor.total W).left).comap (pullback.snd B.quotient.left B.quotient.left) := by
  let v := relation G (diagonalAction G W P) B.quotient B.invariant
  have : IsIso v := B.relation_isIso
  have inj : Function.Injective (fun I ↦ comap I v) := by
    intro I K h
    simpa only [← comap_comp, IsIso.inv_hom_id, comap_id] using
      congrArg (fun H ↦ H.comap (inv v)) h
  apply inj
  dsimp only [v, relation]
  simp only [← comap_comp, pullback.lift_fst, pullback.lift_snd, ← Category.assoc]
  have a : diagonalAction G W P ≫ snd P.torsor.total W =
      (G ◁ snd P.torsor.total W) ≫ γ[G,W] := by simp [diagonalAction]
  have p : snd G (P.torsor.total ⊗ W) ≫ snd P.torsor.total W =
      (G ◁ snd P.torsor.total W) ≫ snd G W := by simp
  rw [← Over.comp_left, ← Over.comp_left, a, p, Over.comp_left, Over.comp_left,
    comap_comp, comap_comp]
  exact congrArg (fun K ↦ K.comap (G ◁ snd P.torsor.total W).left) hJ.symm

variable [IsAffine W.left] {L : CharacterPolarization G W}

/-- The unstable locus descends along the associated-bundle quotient: the
`G`-invariant closed subscheme `P × W^us` of `P × W` is the pullback of a closed
subscheme of the associated bundle (fppf descent of closed subschemes). -/
public noncomputable def nativeAssociatedUnstable {T : Over (Spec (.of ℂ))}
    (P : QuotientObject G W T) (B : AssociatedBundle G W P) : AssociatedUnstable L P B := by
  let m := (snd P.torsor.total W).left
  let q := B.quotient.left
  let I := (unstableInclusion L).ker.comap m
  let K := I.map q
  have hk : K.comap q = I := by
    obtain ⟨J, hJ, -⟩ := existsUnique_comap_eq_of_fppf q I
      (diagonal_invariance P B _ (unstableInclusion_ker_comap_action L))
    unfold K
    rw [← hJ, map_comap_of_fppf]
  -- Compare closed immersions over the product, then restore the requested order of factors.
  have eq : (pullback.fst m (unstableInclusion L)).ker = (pullback.fst q K.subschemeι).ker := by
    rw [ker_fst_of_isClosedImmersion, ker_fst_of_isClosedImmersion, ker_subschemeι, hk]
  have := IsClosedImmersion.isIso_lift _ _ eq
  refine { scheme := K.subscheme, inclusion := K.subschemeι,
           quotientPullback := pullbackSymmetry K.subschemeι q ≪≫
             asIso (IsClosedImmersion.lift _ _ eq.le) ≪≫ pullbackSymmetry m (unstableInclusion L),
           normalized := ?_ }
  simp only [Iso.trans_hom, asIso_hom, Category.assoc]
  rw [pullbackSymmetry_hom_comp_snd, IsClosedImmersion.lift_fac, pullbackSymmetry_hom_comp_fst]

end WantedExt.AlgebraicGeometry.QuasimapNativeSourcesWanted
