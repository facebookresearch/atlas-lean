/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Category.TopPair.Closure
public import Mathlib.Topology.Category.TopCat.Sphere
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
import Mathlib.Analysis.Normed.Module.Connected

/-! # The boundary and puncture markings of a Euclidean disk -/

public noncomputable section
open CategoryTheory Set Topology ContinuousMap
namespace TopPair.ClosedMark

open Metric AlgebraicTopology
private abbrev Eucl (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

private lemma disk_contract (m : ℕ) : ContractibleSpace (TopCat.disk.{0} (m + 1)) := by
  have := contractibleSpace_closedBall (x := (0 : Eucl m)) (r := 1) zero_le_one
  exact Homeomorph.ulift.contractibleSpace

private lemma disk_nontrivial (m : ℕ) : Nontrivial (TopCat.disk.{0} (m + 1)) := by
  obtain ⟨v, hv⟩ := exists_norm_eq (Eucl m) zero_le_one
  let p : TopCat.disk.{0} (m + 1) := ULift.up ⟨(0 : Eucl m), by simp⟩
  let q : TopCat.disk.{0} (m + 1) := ULift.up ⟨v, mem_closedBall_zero_iff.mpr hv.le⟩
  apply nontrivial_of_ne p q; intro eq
  have hn := congrArg (fun x : TopCat.disk.{0} (m + 1) ↦ ‖(x.down.val : Eucl m)‖) eq
  change ‖(0 : Eucl m)‖ = ‖v‖ at hn; simp [hv] at hn

private lemma not_contract_boundary (m : ℕ) :
    ¬ ContractibleSpace (TopCat.diskBoundary.{0} (m + 1)) := by
  intro h
  have : ContractibleSpace (TopCat.sphere.{0} m) := h
  have z := isZero_reducedSingularHomology_of_contractible AddCommGrpCat (AddCommGrpCat.of ℤ)
    m (TopCat.sphere.{0} m)
  have hz := z.of_iso (reducedSphereHomologyIso (AddCommGrpCat.of ℤ) m).symm
  exact one_ne_zero (ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) (1 : ℤ))

/-- **A disk marked by its boundary is not equivalent to a disk with a dense marking.**
For a positive-dimensional closed Euclidean disk, its boundary pair is not homotopy
equivalent as a pair to the same disk marked by any dense subspace. The marking need
not come from deleting a single point.

Source: Derived here from the punctured-center case posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 27(b), p. 133; Corollary 2.14, p. 114 computes the nonzero
reduced integral homology of the boundary sphere. -/
theorem disk_dense (m : ℕ) (S : Set (TopCat.disk.{0} (m + 1))) (hs : Dense S) :
    ¬ Nonempty (TopPair.HomotopyEquiv
      (TopPair.of (TopCat.diskBoundaryInclusion.{0} (m + 1))
        (IsEmbedding.inclusion (sphere_subset_closedBall
          (x := (0 : EuclideanSpace ℝ (Fin (m + 1)))) (ε := 1))).uliftMap)
      (TopPair.ofSubset (X := TopCat.disk (m + 1)) S)) := by
  rintro ⟨e⟩
  have : T2Space (TopCat.disk.{0} (m + 1)) :=
    inferInstanceAs (T2Space (ULift (closedBall (0 : Eucl m) 1)))
  have hc := (isCompact_range (TopCat.diskBoundaryInclusion.{0} (m + 1)).hom.continuous).isClosed
  have hd : DenseRange (Subtype.val : S → TopCat.disk.{0} (m + 1)) := by
    rwa [DenseRange, Subtype.range_coe]
  have := disk_contract m
  let he : TopCat.diskBoundary.{0} (m + 1) ≃ₕ TopCat.disk.{0} (m + 1) := closedDenseEquiv e hc hd
  exact not_contract_boundary m he.contractibleSpace

/-- **The boundary and puncture markings of a positive-dimensional disk are inequivalent.**
For any point $p$ of $D^{m+1}$ there is no homotopy equivalence of pairs between
$(D^{m+1},S^m)$ and $(D^{m+1},D^{m+1}\setminus\{p\})$. In particular at the center
the boundary inclusion into the punctured subspace cannot have a compatible inverse
on the ambient and marked spaces with inverse homotopies through maps of pairs.

Source: The center case is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 27(b), p. 133. The statement for an arbitrary removed point and
the impossibility of any pair equivalence are derived here. -/
theorem disk_puncture (m : ℕ) (p : TopCat.disk.{0} (m + 1)) :
    ¬ Nonempty (TopPair.HomotopyEquiv
      (TopPair.of (TopCat.diskBoundaryInclusion.{0} (m + 1))
        (IsEmbedding.inclusion (sphere_subset_closedBall
          (x := (0 : EuclideanSpace ℝ (Fin (m + 1)))) (ε := 1))).uliftMap)
      (TopPair.ofSubset (X := TopCat.disk (m + 1)) {p}ᶜ)) := by
  apply disk_dense
  have := disk_contract m
  have := disk_nontrivial m
  have : T2Space (TopCat.disk.{0} (m + 1)) :=
    inferInstanceAs (T2Space (ULift (closedBall (0 : Eucl m) 1)))
  apply dense_compl_singleton_iff_not_open.mpr
  intro ho
  have e := IsClopen.eq_univ ⟨isClosed_singleton, ho⟩ (singleton_nonempty p)
  obtain ⟨q, hq⟩ := exists_ne p
  exact hq (show q ∈ ({p} : Set _) from e ▸ mem_univ q)

end TopPair.ClosedMark
