/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.RungLadder.Geometry
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeBaseCases
import MathlibExt.AlgebraicTopology.SingularHomology.IntegerTheory
import MathlibExt.AlgebraicTopology.EilenbergSteenrod.MayerVietorisExact
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Tactic

/-!
# Singular homology of the rational-rung ladder

The upper and lower rail neighborhoods are contractible. In positive degrees the
Mayer–Vietoris boundary detects reduced homology of the labels. In degree one we
retain the map into the overlap, using the pairs in the excision construction.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §2.1, Exercise 19, printed p. 132.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex Topology
open scoped unitInterval
namespace AlgebraicTopology.RationalLadder

private abbrev H (G : AddCommGrpCat.{0}) (n : ℕ) :=
  (singularHomologyFunctor.{0} AddCommGrpCat.{0} n).obj G
private abbrev P := excisionTargetPair cover.X cover.left
private abbrev Q := excisionSourcePair cover.X cover.left cover.right

private lemma quotient_iso (G : AddCommGrpCat.{0}) :
    IsIso (homologyMap (relativeSingularChainQuotient AddCommGrpCat.{0} G P) 1) := by
  let S := (singularPairShortComplexFunctor AddCommGrpCat.{0} G).obj P
  have hs : S.ShortExact := singularPairShortComplex_shortExact AddCommGrpCat.{0} G P
  have : ContractibleSpace P.snd := halves.1
  have : PathConnectedSpace P.fst := pathConnected
  have hz : IsZero (S.X₁.homology 1) :=
    isZero_singularHomology_of_contractible AddCommGrpCat.{0} G 1 one_ne_zero P.snd
  have hm : Mono (homologyMap S.g 1) := (hs.homology_exact₂ 1).mono_g_iff.mpr (hz.eq_of_src _ _)
  have h₀ : IsIso (homologyMap S.f 0) :=
    TopCat.isIso_singularHomologyMap_zero_of_pathConnected P.map G
  have hb : hs.δ 1 0 rfl = 0 := (cancel_mono (homologyMap S.f 0)).mp (by
    exact (hs.δ_comp 1 0 rfl).trans (zero_comp ..).symm)
  have he : Epi (homologyMap S.g 1) := (hs.homology_exact₃ 1 0 rfl).epi_f_iff.mpr hb
  exact isIso_of_mono_of_epi (homologyMap S.g 1)

private def overlapReducedIso (G : AddCommGrpCat.{0}) (n : ℕ) :
    reducedSingularHomology AddCommGrpCat.{0} G n (TopCat.of Overlap) ≅
    reducedSingularHomology AddCommGrpCat.{0} G n (TopCat.of (Set.Icc (0 : ℚ) 1)) :=
  reducedSingularHomologyMapIso AddCommGrpCat.{0} n (TopCat.ofHom overlapEquiv.toFun)
    (TopCat.ofHom overlapEquiv.invFun) overlapEquiv.left_inv.some overlapEquiv.right_inv.some G

/-- **First homology of the rational-rung ladder is reduced zeroth homology of the rung labels.**
With any abelian coefficient group, the first singular homology of the two-rail rational
ladder is isomorphic to reduced zeroth homology of the rational interval $[0,1]\cap\mathbb Q$.
The comparison takes a class relative to the lower rail neighborhood, uses inverse excision,
then the boundary in the upper neighborhood and projection to the rung labels.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.1, Exercise 19, printed p. 132, for integral homology. The specified comparison with
arbitrary abelian coefficients is derived here. -/
def firstIso (G : AddCommGrpCat.{0}) :
    ((singularHomologyFunctor AddCommGrpCat.{0} 1).obj G).obj (TopCat.of Space) ≅
    reducedSingularHomology AddCommGrpCat.{0} G 0 (TopCat.of (Set.Icc (0 : ℚ) 1)) := by
  let : ContractibleSpace Q.fst := halves.2
  exact @asIso _ _ _ _ _ (quotient_iso G) ≪≫
    (excisionHomologyIso cover.X cover.left cover.right G cover.interior_cover 1).symm ≪≫
    relativeSingularHomologyReducedIsoOfContractibleAmbient AddCommGrpCat.{0} G Q 0 ≪≫
      overlapReducedIso G 0

/-- **The rational-rung ladder has one zeroth homology summand and no homology above degree one.**
For every abelian coefficient group $G$, zeroth singular homology of the ladder is $G$,
via augmentation. Its singular homology in every degree $n\ge2$ vanishes, even though
the rational rungs accumulate throughout the square.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.1, Exercise 19, printed p. 132, for the integral groups. The coefficient-general
form is derived here. -/
theorem outside_one (G : AddCommGrpCat.{0}) : IsIso ((TopCat.of Space).singularHomology₀ε G) ∧
    ∀ n : ℕ,
      IsZero (((singularHomologyFunctor AddCommGrpCat.{0} (n + 2)).obj G).obj
        (TopCat.of Space)) := by
  let : PathConnectedSpace Space := pathConnected
  refine ⟨inferInstance, fun n => ?_⟩
  let E := singularHomologyIntTheory.{0} G
  let : ContractibleSpace cover.left := halves.1
  let : ContractibleSpace cover.right := halves.2
  let mv := TopPair.OrdinaryHomologyTheory.contractibleCoverMayerVietorisIso E cover
    (n + 1) (Nat.succ_ne_zero _)
  have q : (((n + 2 : ℕ) : ℤ) - 1) = ((n + 1 : ℕ) : ℤ) := by omega
  let e : (H G (n + 2)).obj cover.X ≅ (H G (n + 1)).obj (TopCat.of Overlap) :=
    ((singularHomologyNatToIntIso AddCommGrpCat.{0} G (n + 2)).app cover.X).symm ≪≫ mv ≪≫
    eqToIso (congrArg (fun k => (E.H k).obj (TopCat.of Overlap)) q) ≪≫
    (singularHomologyNatToIntIso AddCommGrpCat.{0} G (n + 1)).app _
  let a := singularHomologyMapIso AddCommGrpCat.{0} (n + 1) (TopCat.ofHom overlapEquiv.toFun)
    (TopCat.ofHom overlapEquiv.invFun) overlapEquiv.left_inv.some overlapEquiv.right_inv.some G
  exact (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace AddCommGrpCat.{0} (n + 1) G
    (TopCat.of (Set.Icc (0 : ℚ) 1)) (Nat.succ_ne_zero _)).of_iso (e ≪≫ a)

end AlgebraicTopology.RationalLadder
