/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ProjectiveSpace.CellStructure
public import MathlibExt.AlgebraicTopology.CellularHomology.SkeletalChains
public import MathlibExt.Algebra.Homology.ZeroDifferential
import MathlibExt.AlgebraicTopology.SingularHomology.IntegerExactness
import MathlibExt.AlgebraicTopology.EilenbergSteenrod.PairSequenceExact

/-!
# Cellular differentials of finite complex projective space

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, Example 0.6, pp. 6–7, and §2.2, pp. 139–140, 153–154.
  Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits Topology Set AlgebraicTopology

namespace Projectivization.CellStructure

attribute [local instance] complex

private lemma iso_of_eq {X : TopCat.{0}} {A B : Set X} (h : A ⊆ B) (e : A = B) :
    IsIso (TopCat.subspaceInclOfSubset h) := by
  subst B; change IsIso (𝟙 (TopCat.of A)); infer_instance

/-- **Vanishing of odd cellular chain groups of finite complex projective space.**
For the coordinate CW structure on the lines in complex $N$-space and any abelian coefficient
group, every odd cellular chain group is zero. Here the chain group in degree $m$ is the
relative singular homology in degree $m$ of the pair of successive skeleta.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Lemma 2.34(a), pp. 137–138, and the calculation on p. 140 for
integral coefficients; p. 153 gives the cellular groups with abelian coefficients. -/
theorem isZero_odd_cellular (N i : ℕ) (G : AddCommGrpCat.{0}) :
    IsZero ((cellularSkeletalChainComplex (lines N) G).X (2 * i + 1)) := by
  let n := 2 * i + 1
  let P := cellularSkeletonPair (lines N) n
  have eq : (CWComplex.skeleton (univ : Set (lines N)) ((2 * i : ℕ) : ℕ∞) : Set (lines N)) =
      (CWComplex.skeleton (univ : Set (lines N)) (n : ℕ∞) : Set (lines N)) := by
    rw [skeleton_eq, skeleton_eq]
    have h : (2 * i) / 2 + 1 = n / 2 + 1 := by dsimp [n]; omega
    simp only [h]
  let : IsIso P.map := iso_of_eq (X := lines N) _ eq
  let H := singularHomologyIntData AddCommGrpCat.{0} G
  have hz := TopPair.HomologyTheoryData.IsExact.isZero_relative_of_isIso_map H (n : ℤ) P
  exact hz.of_iso ((relativeSingularHomologyNatToIntIso AddCommGrpCat.{0} G n).app P).symm

private lemma zero_of_odd (C : ChainComplex AddCommGrpCat.{0} ℕ)
    (ho : ∀ i, IsZero (C.X (2 * i + 1))) : C.ZeroDifferential := by
  intro a b
  by_cases h : (ComplexShape.down ℕ).Rel a b
  · change b + 1 = a at h
    by_cases hb : b % 2 = 0
    · have he : a = 2 * (b / 2) + 1 := by omega
      rw [he]; exact (ho (b / 2)).eq_of_src _ _
    · have he : b = 2 * (b / 2) + 1 := by omega
      generalize hi : b / 2 = i at he
      rw [he]; exact (ho i).eq_of_tgt _ _
  · exact C.shape _ _ h

/-- **Zero cellular differential on finite complex projective space.**
With its coordinate CW structure and any abelian coefficient group, the cellular chain
complex of finite complex projective space has every differential zero. This is the complex
formed from the relative singular homology of successive skeleta, not a replacement complex
specified in advance with zero maps.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, pp. 139–140, for the integral complex with no adjacent cells,
and p. 153 for abelian coefficients. -/
theorem zeroDifferential (N : ℕ) (G : AddCommGrpCat.{0}) :
    (cellularSkeletalChainComplex (lines N) G).ZeroDifferential :=
  zero_of_odd _ (fun i => isZero_odd_cellular N i G)

end Projectivization.CellStructure
