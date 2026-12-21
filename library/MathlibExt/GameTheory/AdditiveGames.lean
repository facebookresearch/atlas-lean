/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BondarevaShapley
public import MathlibExt.GameTheory.ShapleyValueAxioms
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Additive, superadditive and cohesive games

A transferable-utility game is *additive* if every finite coalition is worth the sum of fixed
amounts `aᵢ` of its members. The standalone worths `v({i})` can always serve as these amounts, so
the singletons determine the worth of every finite coalition of an additive game, and additivity
is the same as `v(S ∪ T) = v(S) + v(T)` for disjoint finite `S`, `T`. Over a partition of a finite
coalition the worths of an additive game add up exactly to the coalition's worth. On a finite
player set every coalition is finite, so the singletons determine the whole game, an additive game
is cohesive, and it is monotone exactly when every standalone worth is nonnegative. A
*superadditive* game, `v(S) + v(T) ≤ v(S ∪ T)` for disjoint finite `S`, `T`, is cohesive on a
finite player set as well. Neither notion assumes nonnegative worths.

On a finite player set `N`, a game is zero-sum if `v(S) + v(N \ S) = v(N)` for every coalition `S`.
In a zero-sum game every core allocation `x` satisfies `v(S) = x(S)` for all `S`, so a zero-sum game
with a nonempty core is additive, and a zero-sum game that is not additive has an empty core.

## Main definitions

* `ShapleyValue.IsAdditive v`: there are `aᵢ` with `v(S) = ∑_{i ∈ S} aᵢ` for every finite `S`.
* `ShapleyValue.IsSuperadditive v`: `v(S) + v(T) ≤ v(S ∪ T)` for disjoint finite `S`, `T`.

## Main results

* `ShapleyValue.isAdditive_iff_charFun_eq_sum_singleton`: a game is additive exactly when every
  finite coalition is worth the sum of its members' standalone worths.
* `ShapleyValue.isAdditive_iff_charFun_union`: additivity is additivity over disjoint unions.
* `ShapleyValue.IsAdditive.sum_parts_eq`: the worths of the parts of a partition of a finite
  coalition `s` add up to `v(s)`.
* `ShapleyValue.IsAdditive.isCohesive`, `ShapleyValue.IsSuperadditive.isCohesive`: on a finite
  player set, additive and superadditive games are cohesive.
* `ShapleyValue.IsAdditive.monotone_iff`: on a finite player set, an additive game is monotone iff
  every standalone worth is nonnegative.
* `BondarevaShapleyWanted.IsCoreAllocation.charFun_eq_sum_of_zeroSum`,
  `BondarevaShapleyWanted.not_exists_isCoreAllocation_of_zeroSum`: core allocations of zero-sum
  games, and the empty core of a zero-sum game that is not additive.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press (1994), Definition 257.1
  and the discussion on pp. 257–258; Definition 258.1 (cohesive games); Exercise 261.2
  (zero-sum games).
-/

@[expose] public section

namespace MathlibExt.GameTheory

open Finset

namespace ShapleyValue

variable {Player : Type*}

/-- **Additive game.** A game `v` is additive if there are real numbers `aᵢ`, one for each player
and possibly negative, with `v(S) = ∑_{i ∈ S} aᵢ` for every finite coalition `S`. -/
def IsAdditive (v : CoopGame Player) : Prop :=
  ∃ a : Player → ℝ, ∀ S : Finset Player, v.charFun (S : Set Player) = ∑ i ∈ S, a i

/-- **Superadditive game.** A game `v` is superadditive if `v(S) + v(T) ≤ v(S ∪ T)` for all
disjoint finite coalitions `S` and `T`. -/
def IsSuperadditive [DecidableEq Player] (v : CoopGame Player) : Prop :=
  ∀ S T : Finset Player, Disjoint S T →
    v.charFun (S : Set Player) + v.charFun (T : Set Player) ≤ v.charFun ↑(S ∪ T)

/-- **Additivity through standalone worths.** A game is additive exactly when every finite
coalition is worth the sum of its members' standalone worths. -/
theorem isAdditive_iff_charFun_eq_sum_singleton {v : CoopGame Player} :
    IsAdditive v ↔ ∀ S : Finset Player, v.charFun (S : Set Player) = ∑ i ∈ S, v.charFun {i} := by
  refine ⟨fun ⟨a, ha⟩ S => ?_, fun h => ⟨fun i => v.charFun {i}, h⟩⟩
  rw [ha S]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa using (ha {i}).symm

/-- **Additivity is additivity over disjoint unions.** A game is additive exactly when
`v(S ∪ T) = v(S) + v(T)` for all disjoint finite coalitions `S` and `T`. -/
theorem isAdditive_iff_charFun_union [DecidableEq Player] {v : CoopGame Player} :
    IsAdditive v ↔ ∀ S T : Finset Player, Disjoint S T →
      v.charFun ↑(S ∪ T) = v.charFun (S : Set Player) + v.charFun (T : Set Player) := by
  constructor
  · rintro ⟨a, ha⟩ S T hST
    rw [ha, ha, ha, Finset.sum_union hST]
  · intro h
    refine isAdditive_iff_charFun_eq_sum_singleton.mpr fun S => ?_
    induction S using Finset.induction_on with
    | empty => simp [v.empty]
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, ← ih, Finset.insert_eq,
        h {i} S (Finset.disjoint_singleton_left.mpr hi), Finset.coe_singleton]

/-- **Exact partition sums in an additive game.** In an additive game the worths of the parts of a
partition of a finite coalition `s` add up to `v(s)`. -/
theorem IsAdditive.sum_parts_eq [DecidableEq Player] {v : CoopGame Player} (hv : IsAdditive v)
    {s : Finset Player} (P : Finpartition s) :
    ∑ S ∈ P.parts, v.charFun (S : Set Player) = v.charFun (s : Set Player) := by
  obtain ⟨a, ha⟩ := hv
  simp only [ha]
  conv_rhs => rw [← P.biUnion_parts]
  exact (Finset.sum_biUnion P.disjoint).symm

/-- **Additive games are cohesive** (Osborne and Rubinstein 1994, Definition 258.1) on a finite
player set. -/
theorem IsAdditive.isCohesive [DecidableEq Player] [Fintype Player] {v : CoopGame Player}
    (hv : IsAdditive v) : IsCohesive v := fun P => by
  rw [hv.sum_parts_eq P, Finset.coe_univ]

/-- **Monotone additive games on a finite player set.** On a finite player set, an additive game
satisfies `v(S) ≤ v(T)` whenever `S ⊆ T` exactly when `v({i}) ≥ 0` for every player `i`. -/
theorem IsAdditive.monotone_iff [Finite Player] {v : CoopGame Player} (hv : IsAdditive v) :
    Monotone v.charFun ↔ ∀ i, 0 ≤ v.charFun {i} := by
  classical
  have := Fintype.ofFinite Player
  -- A negative standalone worth lies below `v(∅) = 0`; conversely, every coalition is finite and
  -- the worth of a larger coalition adds the nonnegative standalone worths of the new members.
  refine ⟨fun hm i => by simpa [v.empty] using hm (Set.empty_subset {i}), fun h S T hST => ?_⟩
  have hsum := isAdditive_iff_charFun_eq_sum_singleton.mp hv
  rw [← Set.coe_toFinset S, ← Set.coe_toFinset T, hsum, hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Set.toFinset_subset_toFinset.mpr hST)
    fun i _ _ => h i

/-- In a superadditive game, the worths of a finite family of pairwise disjoint finite coalitions
add up to at most the worth of their union. -/
theorem IsSuperadditive.sum_le_charFun_sup [DecidableEq Player] {v : CoopGame Player}
    (hv : IsSuperadditive v) {F : Finset (Finset Player)}
    (hF : (F : Set (Finset Player)).PairwiseDisjoint id) :
    ∑ S ∈ F, v.charFun (S : Set Player) ≤ v.charFun ↑(F.sup id) := by
  induction F using Finset.induction_on with
  | empty => simp [v.empty]
  | insert S F hS ih =>
    have hdisj : Disjoint S (F.sup id) := Finset.disjoint_sup_right.mpr fun T hT =>
      hF (Finset.mem_insert_self S F) (Finset.mem_insert_of_mem hT)
        (fun h => hS (h ▸ hT))
    rw [Finset.sum_insert hS, Finset.sup_insert]
    calc v.charFun (S : Set Player) + ∑ T ∈ F, v.charFun (T : Set Player)
        ≤ v.charFun (S : Set Player) + v.charFun ↑(F.sup id) := by
          gcongr
          exact ih (hF.subset (by simp))
      _ ≤ v.charFun ↑(id S ⊔ F.sup id) := hv S _ hdisj

/-- **Superadditive games are cohesive** in the sense of Osborne and Rubinstein (1994,
Definition 258.1) on a finite player set. -/
theorem IsSuperadditive.isCohesive [DecidableEq Player] [Fintype Player] {v : CoopGame Player}
    (hv : IsSuperadditive v) : IsCohesive v := fun P => by
  -- Merge the parts of the partition of the players one at a time.
  simpa [P.sup_parts] using hv.sum_le_charFun_sup P.disjoint

end ShapleyValue

namespace BondarevaShapleyWanted

open ShapleyValue

variable {Player : Type*} [Fintype Player] [DecidableEq Player]

/-- **Core allocations of a zero-sum game are exact on every coalition** (Osborne and Rubinstein
1994, Exercise 261.2). On a finite player set `N`, if `v(S) + v(N \ S) = v(N)` for every coalition
`S`, a core allocation `x` satisfies `x(S) = v(S)` for every `S`. -/
theorem IsCoreAllocation.charFun_eq_sum_of_zeroSum {v : CoopGame Player} {x : Player → ℝ}
    (hzs : ∀ S : Finset Player,
      v.charFun (S : Set Player) + v.charFun ↑(univ \ S) = v.charFun Set.univ)
    (hx : IsCoreAllocation v x) (S : Finset Player) :
    v.charFun (S : Set Player) = ∑ i ∈ S, x i := by
  -- The core bounds for `S` and `N \ S` add up to an equality.
  have hsplit : ∑ i ∈ univ \ S, x i + ∑ i ∈ S, x i = ∑ i, x i :=
    Finset.sum_sdiff (Finset.subset_univ S)
  have := hx.2 S
  have := hx.2 (univ \ S)
  have := hzs S
  linarith [hx.1]

/-- **A zero-sum game with a nonempty core is additive** (Osborne and Rubinstein 1994,
Exercise 261.2), on a finite player set. -/
theorem IsCoreAllocation.isAdditive_of_zeroSum {v : CoopGame Player} {x : Player → ℝ}
    (hzs : ∀ S : Finset Player,
      v.charFun (S : Set Player) + v.charFun ↑(univ \ S) = v.charFun Set.univ)
    (hx : IsCoreAllocation v x) : IsAdditive v :=
  ⟨x, hx.charFun_eq_sum_of_zeroSum hzs⟩

/-- **A zero-sum game that is not additive has an empty core** (Osborne and Rubinstein 1994,
Exercise 261.2), on a finite player set. -/
theorem not_exists_isCoreAllocation_of_zeroSum {v : CoopGame Player}
    (hzs : ∀ S : Finset Player,
      v.charFun (S : Set Player) + v.charFun ↑(univ \ S) = v.charFun Set.univ)
    (hv : ¬ IsAdditive v) : ¬ ∃ x, IsCoreAllocation v x :=
  fun ⟨_, hx⟩ => hv (hx.isAdditive_of_zeroSum hzs)

end BondarevaShapleyWanted

end MathlibExt.GameTheory
