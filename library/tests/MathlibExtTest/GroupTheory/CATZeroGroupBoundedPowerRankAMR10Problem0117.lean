/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CATZeroGroupBoundedPowerRankAMR10Problem0117
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the CAT(0) group whose direct powers have bounded rank

A finite nontrivial group never has direct powers of bounded rank, so the group of
`catZeroGroupWithBoundedPowerRank_holds` is infinite and the space it acts on is not compact.
-/

namespace MathlibExtTest.GroupTheory.CATZeroGroupBoundedPowerRankAMR10Problem0117

open MathlibExt.GroupTheory.CATZeroGroupBoundedPowerRankAMR10Problem0117Wanted
open MathlibExt.Geometry.CATZeroSpaceShared

/-- The rank condition fails for finite nontrivial groups: once `n` exceeds the number of maps from
a generating set to `G`, two coordinates agree on all generators of `Gⁿ`. -/
private theorem infinite_of_bounded_rank {G : Type} [Group G] [Nontrivial G]
    (h : ∃ C : ℕ, ∀ n : ℕ, ∃ s : Finset (Fin n → G),
      s.card ≤ C ∧ Subgroup.closure (s : Set (Fin n → G)) = ⊤) : Infinite G := by
  classical
  by_contra hG
  rw [not_infinite_iff_finite] at hG
  have := Fintype.ofFinite G
  obtain ⟨C, hC⟩ := h
  obtain ⟨s, hs, hgen⟩ := hC (Fintype.card G ^ C + 1)
  have hcard : Fintype.card (s → G) < Fintype.card (Fin (Fintype.card G ^ C + 1)) := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    exact Nat.lt_succ_of_le (Nat.pow_le_pow_right Fintype.card_pos hs)
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun (i : Fin (Fintype.card G ^ C + 1)) (f : s) => f.1 i) hcard
  have hle : Subgroup.closure (s : Set (Fin (Fintype.card G ^ C + 1) → G)) ≤
      (Pi.evalMonoidHom (fun _ => G) i).eqLocus (Pi.evalMonoidHom (fun _ => G) j) :=
    (Subgroup.closure_le _).2 fun f hfs => congrFun hf ⟨f, hfs⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hmem : Pi.mulSingle i g ∈
      (Pi.evalMonoidHom (fun _ => G) i).eqLocus (Pi.evalMonoidHom (fun _ => G) j) :=
    hle (hgen ▸ Subgroup.mem_top _)
  have heq : (Pi.mulSingle i g : Fin (Fintype.card G ^ C + 1) → G) i =
    (Pi.mulSingle i g : Fin (Fintype.card G ^ C + 1) → G) j := hmem
  rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hij.symm] at heq
  exact hg heq

/-- The cyclic group of order two, which acts geometrically on a point, is not an example: its
direct powers have unbounded rank. -/
example : ¬ ∃ C : ℕ, ∀ n : ℕ, ∃ s : Finset (Fin n → Multiplicative (ZMod 2)),
    s.card ≤ C ∧ Subgroup.closure (s : Set (Fin n → Multiplicative (ZMod 2))) = ⊤ :=
  fun h => not_finite_iff_infinite.2 (infinite_of_bounded_rank h) inferInstance

/-- The theorem gives an infinite group, acting on a noncompact proper CAT(0) space, whose direct
powers have bounded rank: the space is not compact because the action is properly discontinuous. -/
example : ∃ (G : Type) (_ : Group G) (X : Type) (_ : MetricSpace X) (_ : ProperSpace X)
    (_ : MulAction G X), Infinite G ∧ IsCATZero X ∧ ¬ CompactSpace X ∧ IsIsometricSMul G X ∧
      ∃ C : ℕ, ∀ n : ℕ, ∃ s : Finset (Fin n → G),
        s.card ≤ C ∧ Subgroup.closure (s : Set (Fin n → G)) = ⊤ := by
  obtain ⟨G, _, X, mX, pX, aX, hcat, hiso, hpd, -, hnt, hrank⟩ :=
    catZeroGroupWithBoundedPowerRank_holds
  have hinf := infinite_of_bounded_rank hrank
  refine ⟨G, _, X, mX, pX, aX, hinf, hcat, fun hX => ?_, hiso, hrank⟩
  obtain ⟨x⟩ := hcat.1
  refine Set.infinite_univ (α := G) ((hpd.finite_disjoint_inter_image
    isCompact_univ isCompact_univ).subset fun g _ => ?_)
  exact ⟨g • x, ⟨x, trivial, rfl⟩, trivial⟩

/-- Cocompactness bounds the distance from every point to a single orbit. -/
example : ∃ (G : Type) (_ : Group G) (X : Type) (_ : MetricSpace X) (_ : MulAction G X),
    Infinite G ∧ ∃ (x₀ : X) (R : ℝ), ∀ x : X, ∃ g : G, dist x (g • x₀) ≤ R := by
  obtain ⟨G, _, X, mX, -, aX, hcat, hiso, -, ⟨K, hK, hcov⟩, hnt, hrank⟩ :=
    catZeroGroupWithBoundedPowerRank_holds
  obtain ⟨x₀⟩ := hcat.1
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall x₀
  refine ⟨G, _, X, mX, aX, infinite_of_bounded_rank hrank, x₀, R, fun x => ?_⟩
  obtain ⟨g, y, hy, rfl⟩ := hcov x
  exact ⟨g, (dist_smul g y x₀).trans_le (hR hy)⟩

end MathlibExtTest.GroupTheory.CATZeroGroupBoundedPowerRankAMR10Problem0117
