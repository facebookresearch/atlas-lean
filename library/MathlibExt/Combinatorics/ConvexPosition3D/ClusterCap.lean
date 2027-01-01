/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.GeneralPosition
public import MathlibExt.Combinatorics.ConvexPosition3D.ClusterSeparators
public import MathlibExt.Combinatorics.ConvexPosition3D.ProtectingGroups
import MathlibExt.Combinatorics.ConvexPosition3D.TripleCap

/-!
# Extracting caps from oriented clusters

The three guard planes supply the signs needed by the two-wedge dichotomy. The actual red and
blue protecting sets are the points of the corresponding clusters, not the guard planes.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Set
local notation "Space" => EuclideanSpace ℝ (Fin 3)

/-- **Finite main group.** Given indexed points in $2N+3$ clusters of $m$ points, main group
$r$ is the finite set of points in cluster $2r+2$. -/
@[expose] public noncomputable def mainGroup {N m : ℕ} (w : Fin (2 * N + 3) → Fin m → Space)
    (r : Fin N) : Finset Space := by classical exact Finset.univ.image (w (mainIndex r))

/-- **Points in a main group.** The underlying set of main group $r$ is the range of the
points indexed by cluster $2r+2$. -/
public theorem coe_mainGroup {N m : ℕ} (w : Fin (2 * N + 3) → Fin m → Space) (r : Fin N) :
    (mainGroup w r : Set Space) = range (w (mainIndex r)) := by classical simp [mainGroup]

/-- **Protected-cap alternative for any triple of main groups.** Suppose the groups are
injectively indexed, in general position within each group, and all increasing four-group
transversals have the same strict orientation. If each group has more than
$\binom{a+n}{a}^6$ members, the middle group of every increasing triple contains an $a$-cap
protected by the red or the blue union for that triple, or $n$ points in convex position. -/
public theorem mainGroup_cap_alternative {N m : ℕ} (w : Fin (2 * N + 3) → Fin m → Space)
    (hm : 0 < m) (hu : ∀ i, Function.Injective (w i)) (gp : ∀ i, IsGeneralPosition ℝ 3 (w i))
    (pos : Bool) (hor : ∀ t : Fin 4 → Fin (2 * N + 3), StrictMono t → ∀ q : Fin 4 → Space,
      (∀ i, q i ∈ range (w (t i))) → if pos then 0 < augmentedDet q else augmentedDet q < 0)
    (a n : ℕ) (hsize : ((a + n).choose a ^ 3) ^ 2 < m) {i j k : Fin N} (hij : i < j) (hjk : j < k) :
    HasCap (mainGroup w j : Set Space) (sideUnion (mainGroup w) i j k true) a ∨
      HasCap (mainGroup w j : Set Space) (sideUnion (mainGroup w) i j k false) a ∨
      HasConvex (mainGroup w j : Set Space) n := by
  classical
  obtain ⟨F, hF⟩ := exists_cluster_separators (fun r ↦ range (w r))
    (fun r ↦ ⟨_, mem_range_self (⟨0, hm⟩ : Fin m)⟩) pos hor hij hjk
  rw [coe_mainGroup]
  apply protected_cap_alternative _ (hu _) (gp _) F _ _ _ _ _ a n (by simpa using hsize)
  · intro z hz
    obtain ⟨r, hr, hzr⟩ := mem_sideUnion.mp hz
    have hside : r < i ∨ j < r ∧ r ≤ k := hr
    have hne : r ≠ j := by omega
    have hz' : z ∈ range (w (mainIndex r)) := coe_mainGroup w r ▸ hzr
    simpa only [hne, ite_false, hside, ite_true] using hF r z hz'
  · intro z hz
    obtain ⟨r, hr, hzr⟩ := mem_sideUnion.mp hz
    have hside : r ≠ j ∧ ¬ (r < i ∨ j < r ∧ r ≤ k) := hr
    have hz' : z ∈ range (w (mainIndex r)) := coe_mainGroup w r ▸ hzr
    simpa only [hside.1, ite_false, hside.2] using hF r z hz'
  · intro x
    simpa only [ite_true] using hF j _ (mem_range_self x)

end MathlibExt.Combinatorics.ConvexPosition3D
