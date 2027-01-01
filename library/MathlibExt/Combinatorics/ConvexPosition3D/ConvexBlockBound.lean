/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ConvexPosition3D.ClusterCap
import MathlibExt.Combinatorics.ConvexPosition3D.HomogeneousClusters
import MathlibExt.Combinatorics.ConvexPosition3D.RamseyGluing

/-!
# A binomial upper bound in three dimensions

The number of groups and the constant fraction retained in each depend on the block length,
not on the number of points requested from a single cap.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Set
local notation "Space" => EuclideanSpace ℝ (Fin 3)

/-- **Block bound for convex position in three-space.** For each natural block length $L$ there
is a positive integer $C$ such that, for every $m$, any injective general-position family of
$C(\binom{(L+1)m}{m}^6+3)$ points in real three-space contains $Lm$ points in convex position.
-/
public theorem exists_convex_block_bound (L : ℕ) : ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ,
    ∀ p : Fin (C * ((((L + 1) * m).choose m) ^ 6 + 3)) → Space,
      Function.Injective p → IsGeneralPosition ℝ 3 p → HasConvex (range p) (L * m) := by
  classical
  obtain ⟨N, _, hglue⟩ := exists_ramsey_cap_bound (E := Space) L
  obtain ⟨C, hC, hgroups⟩ := exists_homogeneous_clusters 3 (2 * N + 3) (by decide) (by omega)
  refine ⟨C, hC, ?_⟩
  intro m p hp gp
  let B := ((L + 1) * m).choose m
  let M := B ^ 6 + 3
  obtain ⟨e, pos, hor⟩ := hgroups M (by dsimp [M]; omega) p gp
  let row (i : Fin (2 * N + 3)) : Fin M ↪ Fin (C * M) :=
    ⟨fun a ↦ e (i, a), fun _ _ h ↦ congrArg Prod.snd (e.injective h)⟩
  let w (i : Fin (2 * N + 3)) := p ∘ row i
  have hdis : Pairwise fun i j : Fin N ↦ Disjoint (mainGroup w i) (mainGroup w j) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro z hi hj
    obtain ⟨a, ha⟩ : z ∈ range (w (mainIndex i)) := coe_mainGroup w i ▸ hi
    obtain ⟨b, hb⟩ : z ∈ range (w (mainIndex j)) := coe_mainGroup w j ▸ hj
    have he := e.injective (hp (ha.trans hb.symm))
    have hm := congrArg Fin.val (congrArg Prod.fst he)
    apply hij (Fin.ext ?_)
    change 2 * i.val + 2 = 2 * j.val + 2 at hm; omega
  have hsub (i : Fin N) : (mainGroup w i : Set Space) ⊆ range p := by
    rw [coe_mainGroup]; exact range_comp_subset_range ..
  by_contra hno
  apply hno
  apply HasConvex.mono _ (iUnion_subset hsub)
  apply hglue _ _ hdis
  intro i j k hij hjk
  have alt := mainGroup_cap_alternative w (by dsimp [M]; omega) (fun i ↦ hp.comp (row i).injective)
    (fun i ↦ generalPosition_comp gp (row i)) pos
    (fun t ht q hq ↦ hor t ht q (fun i ↦ subset_convexHull ℝ _ (hq i))) m (L * m) (by
      have he : m + L * m = (L + 1) * m := by ring
      rw [he, ← pow_mul]; change B ^ 6 < B ^ 6 + 3; omega) hij hjk
  exact alt.elim Or.inl (fun h ↦ h.elim Or.inr (fun hconv ↦ (hno (hconv.mono (hsub j))).elim))

end MathlibExt.Combinatorics.ConvexPosition3D
