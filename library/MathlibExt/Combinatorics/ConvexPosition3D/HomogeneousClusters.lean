/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ConvexPosition3D.Transversals
public import MathlibExt.Combinatorics.ConvexPosition3D.TransversalOrientation
import MathlibExt.Combinatorics.ConvexPosition3D.OrderedRamsey
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Positive-fraction groups in homogeneous order type

An arbitrary partition supplies the input groups for simultaneous separation. Finite Ramsey
homogeneity for the representatives then controls the sign of every convex-hull transversal.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Set

/-- **Positive-fraction homogeneous order type.** For every positive dimension $d$ and number
of groups $k>0$ there is $C>0$ such that for every $m\ge d$, any general-position family of
$Cm$ points in $\mathbb R^d$ has $k$ disjoint ordered groups of $m$ indices with the following
property: for every increasing choice of $d+1$ groups, any transversal of their convex hulls
has nonzero augmented determinant, with the same sign for all choices. -/
public theorem exists_homogeneous_clusters (d k : ℕ) (hd : 0 < d) (hk : 0 < k) :
    ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ, d ≤ m → ∀ p : Fin (C * m) → EuclideanSpace ℝ (Fin d),
      IsGeneralPosition ℝ d p → ∃ u : Fin k × Fin m ↪ Fin (C * m), ∃ positive : Bool,
      ∀ t : Fin (d + 1) → Fin k, StrictMono t → ∀ q : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
        (∀ i, q i ∈ convexHull ℝ (range fun j ↦ p (u (t i, j)))) →
        if positive then 0 < augmentedDet q else augmentedDet q < 0 := by
  classical
  obtain ⟨M, hM⟩ := finite_ordered_ramsey Bool (d + 1) k
  obtain ⟨g₀, _, _⟩ := hM (fun _ ↦ false)
  have hMpos : 0 < M := (g₀ ⟨0, hk⟩).isLt.trans_le' (Nat.zero_le _)
  let B := (2 * (d + 1)) ^ Fintype.card ((Fin (d + 1) ↪ Fin M) × (Fin (d + 1) → Bool))
  refine ⟨M * B, Nat.mul_pos hMpos (by dsimp [B]; positivity), ?_⟩
  intro m hm p gp
  let group : Fin M × Fin (B * m) ≃ Fin (M * B * m) := finProdFinEquiv.trans
    (finCongr (Nat.mul_assoc M B m).symm)
  let row (i : Fin M) : Fin (B * m) ↪ Fin (M * B * m) := ⟨fun a ↦ group (i, a),
    fun _ _ h ↦ congrArg Prod.snd (group.injective h)⟩
  obtain ⟨e, he⟩ := exists_independent_transversals hd (fun i ↦ p ∘ row i)
    (fun i ↦ generalPosition_comp gp (row i)) m hm le_rfl
  let point (i : Fin M) (a : Fin m) := p (row i (e i a))
  let a₀ : Fin m := ⟨0, hd.trans_le hm⟩
  let color (s : Fin (d + 1) → Fin M) := decide (0 < augmentedDet (fun i ↦ point (s i) a₀))
  obtain ⟨g, hg, c, hc⟩ := hM color
  let u : Fin k × Fin m ↪ Fin (M * B * m) := ⟨fun z ↦ row (g z.1) (e (g z.1) z.2), by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have heq := group.injective h
    have hij : i = j := hg.injective (congrArg Prod.fst heq)
    subst j
    exact congrArg (Prod.mk i) ((e (g i)).injective (congrArg Prod.snd heq))⟩
  refine ⟨u, c, ?_⟩
  intro t ht q hq
  let s : Fin (d + 1) ↪ Fin M := ⟨g ∘ t, (hg.comp ht).injective⟩
  let K (i : Fin (d + 1)) := convexHull ℝ (range (point (s i)))
  have hind : ∀ q, (∀ i, q i ∈ K i) → AffineIndependent ℝ q := he s
  have href (i) : point (s i) a₀ ∈ K i := subset_convexHull ℝ _ (mem_range_self a₀)
  have hsign := augmentedDet_pos_iff_of_convex_transversals K (fun _ ↦ convex_convexHull ..)
    hind href hq
  rw [← hc t ht]
  change if decide (0 < augmentedDet (fun i ↦ point (s i) a₀)) then _ else _
  split
  · exact hsign.mp (of_decide_eq_true ‹_›)
  · rename_i hneg
    apply lt_of_le_of_ne _ (augmentedDet_ne_zero (hind q hq))
    exact le_of_not_gt fun h ↦ hneg (decide_eq_true (hsign.mpr h))

end MathlibExt.Combinatorics.ConvexPosition3D
