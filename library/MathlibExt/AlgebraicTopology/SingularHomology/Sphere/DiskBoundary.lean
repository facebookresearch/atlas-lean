/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeBaseCases

/-!
# Relative integral homology of the disk and its boundary

For a positive-dimensional disk, relative homology shifts reduced homology of the boundary
sphere down by one degree. The zero-dimensional disk has empty boundary and is treated separately.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.1,
  Example 2.17, p. 118; Proposition 2.8, p. 110; Corollary 2.14, p. 114.
  Page numbers here are those of that edition.
-/

public section

open CategoryTheory Limits ZeroObject Topology Metric

namespace AlgebraicTopology

/-- **The disk and its boundary as a pair.** For $n\ge 0$, take the closed unit disk in
$\mathbb R^n$ with the inclusion of its boundary sphere. When $n=0$ the disk consists of
one point and the boundary is empty.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Example 2.17, p. 118, for the disk-boundary pair. -/
@[expose] noncomputable def diskBoundaryPair (n : ℕ) : TopPair.{0} :=
  TopPair.of (TopCat.diskBoundaryInclusion n) (by
    let V := EuclideanSpace ℝ (Fin n)
    exact (Homeomorph.ulift.symm.isEmbedding.comp
      ((IsEmbedding.inclusion (sphere_subset_closedBall (x := (0 : V)) (ε := 1))).comp
        Homeomorph.ulift.isEmbedding)))

private theorem disk_contractible (n : ℕ) : ContractibleSpace (TopCat.disk.{0} n) := by
  let V := EuclideanSpace ℝ (Fin n)
  have : ContractibleSpace (closedBall (0 : V) 1) := Metric.contractibleSpace_closedBall zero_le_one
  exact (Homeomorph.ulift (X := ↥(closedBall (0 : V) 1))).contractibleSpace

private theorem empty_diskZero_boundary : IsEmpty (diskBoundaryPair 0).snd := by
  constructor
  intro x
  let v : EuclideanSpace ℝ (Fin 0) := x.down.val
  have hv : ‖v‖ = 1 := norm_eq_of_mem_sphere x.down
  rw [Subsingleton.elim v 0, norm_zero] at hv
  exact zero_ne_one hv

private abbrev Zcoeff := AddCommGrpCat.of ℤ
private noncomputable abbrev relH (k : ℤ) (P : TopPair.{0}) :=
  (relativeSingularHomologyIntFunctor _ Zcoeff k).obj P

private noncomputable def diskZeroRelativeIso (k : ℕ) :
    relH k (diskBoundaryPair 0) ≅ singularHomologyℤ k (TopCat.disk 0) := by
  have := empty_diskZero_boundary
  exact (relativeSingularHomologyNatToIntIso _ Zcoeff k).app (diskBoundaryPair 0) ≪≫
    (singularHomologyEmptyPairObjIso _ Zcoeff (diskBoundaryPair 0) k).symm

private noncomputable def diskRelativeShift (n : ℕ) (k : ℤ) :
    relH k (diskBoundaryPair (n + 1)) ≅
      ((singularHomologyIntData _ Zcoeff).reducedH (k - 1)).obj (TopCat.pointedSphere n) := by
  let A := TopCat.pointedSphere.{0} n
  let i := TopCat.diskBoundaryInclusion.{0} (n + 1)
  let D := Under.mk (A.hom ≫ i)
  let f : A ⟶ D := Under.homMk i rfl
  have : ContractibleSpace D.right := disk_contractible _
  exact TopPair.HomologyTheoryData.IsExact.relativeHIsoReducedOfPointedContractibleAmbient
    (singularHomologyIntData _ Zcoeff) k f (diskBoundaryPair (n + 1)).isEmbedding_map

private noncomputable def diskRelativeSuccIso (n j : ℕ) :
    relH ((j + 1 : ℕ) : ℤ) (diskBoundaryPair (n + 1)) ≅
      reducedSingularHomology _ Zcoeff j (TopCat.sphere n) := by
  refine ?_ ≪≫ (reducedSingularHomologyNatToIntObjIso _ Zcoeff j (TopCat.pointedSphere n)).symm
  change relH ((j + 1 : ℕ) : ℤ) (diskBoundaryPair (n + 1)) ≅
    ((singularHomologyIntData _ Zcoeff).reducedH (j : ℤ)).obj (TopCat.pointedSphere n)
  simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
    diskRelativeShift n ((j + 1 : ℕ) : ℤ)

/-- **Relative integral homology of a disk and its boundary.** For each $n\ge 0$ and each
integer $k$, the singular homology group $H_k(D^n,\partial D^n;\mathbb Z)$ is isomorphic
to $\mathbb Z$ if $k=n$ and is trivial otherwise. Here $D^n$ is the closed Euclidean unit
disk; in dimension zero the pair is a point relative to the empty set. Singular chains are
zero in negative degrees.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Example 2.17, p. 118 (disk-boundary computation), and Proposition 2.8,
p. 110 (homology of a point). -/
noncomputable def diskBoundaryIntegralHomologyIso (n : ℕ) (k : ℤ) :
    (relativeSingularHomologyIntFunctor _ (AddCommGrpCat.of ℤ) k).obj (diskBoundaryPair n) ≅
      (if k = (n : ℤ) then AddCommGrpCat.of ℤ else 0) := by
  cases k with
  | negSucc j =>
    simp only [ite_eq_right (show Int.negSucc j ≠ (n : ℤ) by omega)]
    exact (isZero_relativeSingularHomologyIntFunctor_of_neg _ _ _ (by omega) _).isoZero
  | ofNat j =>
    change relH (j : ℤ) (diskBoundaryPair n) ≅ (if (j : ℤ) = (n : ℤ) then Zcoeff else 0)
    simp only [Int.natCast_inj]
    cases n with
    | zero =>
      have := disk_contractible 0
      cases j with
      | zero =>
        rw [ite_eq_left rfl]
        exact diskZeroRelativeIso 0 ≪≫ singularHomologyℤContractibleZeroIso (TopCat.disk 0)
      | succ j =>
        rw [ite_eq_right (by omega)]
        exact diskZeroRelativeIso (j + 1) ≪≫
          (isZero_singularHomologyℤ_of_contractible (j + 1) (by omega) (TopCat.disk 0)).isoZero
    | succ n =>
      cases j with
      | zero =>
        rw [ite_eq_right (by omega)]
        refine diskRelativeShift n 0 ≪≫ ?_
        change relH (-1) (PointedTopCat.pointedPair.obj (TopCat.pointedSphere n)) ≅ 0
        exact (isZero_relativeSingularHomologyIntFunctor_of_neg AddCommGrpCat Zcoeff (-1)
          (by decide) _).isoZero
      | succ j =>
        by_cases h : j = n
        · subst j
          rw [ite_eq_left rfl]
          exact diskRelativeSuccIso n n ≪≫ reducedSphereHomologyIso Zcoeff n
        · rw [ite_eq_right (by omega)]
          exact diskRelativeSuccIso n j ≪≫ (isZero_reducedSphereHomology_of_ne Zcoeff n j h).isoZero

end AlgebraicTopology
