/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ExpectedUtility.VonNeumannMorgenstern
public import Domains.Economics.Preference.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Topology.Algebra.Monoid.FunOnFinite

/-!
# Finite additive expected utility on lottery menus

Menus are closed nonempty sets of lotteries on finitely many prizes. Each state assigns a
Bernoulli utility to each prize, and values a menu by its maximum expected utility. A finite
additive representation adds the maxima from the positive states and subtracts those from the
negative states. The sign is attached to the state, not to the values of its utility.

## References

* [Dekel, Lipman and Rustichini, *Temptation-driven preferences*
  (§2, pp. 939–940, and §5, p. 952)][dekel2009temptation].
-/

@[expose] public section

namespace TemptationDrivenPreferences

open Convexity MathlibExt.Economics MathlibExt.Economics.ExpectedUtility

/-- A menu is a nonempty closed set of lotteries, with the topology of their probability
coordinates for finite `B`.

Source: [Dekel, Lipman and Rustichini, *Temptation-driven preferences*
(§2, p. 939)][dekel2009temptation]. -/
structure Menu (B : Type*) where
  /-- The lotteries from which the agent can choose. -/
  lotteries : Set (StdSimplex ℝ B)
  /-- The menu contains its limit points. -/
  isClosed_lotteries : IsClosed lotteries
  /-- The menu offers at least one lottery. -/
  nonempty_lotteries : lotteries.Nonempty

/-- The menu that offers all lotteries in either of two menus.

Source: [Dekel, Lipman and Rustichini, *Temptation-driven preferences*
(§5, Axiom 5, p. 952)][dekel2009temptation]. -/
def Menu.union {B : Type*} (x y : Menu B) : Menu B :=
  ⟨x.lotteries ∪ y.lotteries, x.isClosed_lotteries.union y.isClosed_lotteries,
    x.nonempty_lotteries.inl⟩

variable {B : Type*} [Fintype B] {I J : ℕ}

private lemma continuous_expectedUtility (u : B → ℝ) : Continuous (expectedUtility u) := by
  unfold expectedUtility
  exact continuous_finsetSum _ fun b _ =>
    (StdSimplex.continuous_weights_apply ℝ b).mul continuous_const

/- Every state maximum is attained. In particular, none of the suprema below is empty or
unbounded. -/
lemma Menu.expectedUtility_isGreatest (x : Menu B) (u : B → ℝ) :
    IsGreatest (expectedUtility u '' x.lotteries) (sSup (expectedUtility u '' x.lotteries)) := by
  obtain ⟨p, hp, hm⟩ := x.isClosed_lotteries.isCompact.exists_isMaxOn x.nonempty_lotteries
    (continuous_expectedUtility u).continuousOn
  have hg : IsGreatest (expectedUtility u '' x.lotteries) (expectedUtility u p) := by
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact isMaxOn_iff.mp hm q hq
  rw [hg.isLUB.csSup_eq ⟨_, hg.1⟩]
  exact hg

/-- Evaluate a menu by summing the maximum expected utility of each positive state and
subtracting the sum of the corresponding maxima of the negative states. The finite index types
allow empty families. The utility vectors do not have sign restrictions.

Source: [Dekel, Lipman and Rustichini, *Temptation-driven preferences*
(§2, Definition 1 and notes 5–7, p. 940)][dekel2009temptation]. -/
noncomputable def menuValue (w : Fin I → B → ℝ) (v : Fin J → B → ℝ) (x : Menu B) : ℝ :=
  (∑ i, sSup (expectedUtility (w i) '' x.lotteries)) -
    ∑ j, sSup (expectedUtility (v j) '' x.lotteries)

/-- A given pair of finite state families represents the weak preference on menus when the
preference ranks each pair exactly as their menu values do.

Source: [Dekel, Lipman and Rustichini, *Temptation-driven preferences*
(§2, Definition 1, p. 940)][dekel2009temptation]. -/
def IsFiniteAdditiveEURepresentation (P : Preference (Menu B))
    (w : Fin I → B → ℝ) (v : Fin J → B → ℝ) : Prop :=
  ∀ x y, P.R x y ↔ menuValue w v y ≤ menuValue w v x

/-- Positive set betweenness: if `x` is weakly preferred to `y`, then `x` is weakly preferred
to the menu that offers the union of both. It does not require the union to be preferred to `y`.

Source: [Dekel, Lipman and Rustichini, *Temptation-driven preferences*
(§5, Axiom 5, p. 952)][dekel2009temptation]. -/
def PositiveSetBetweenness (P : Preference (Menu B)) : Prop :=
  ∀ x y, P.R x y → P.R x (x.union y)

private lemma maxEU_union (u : B → ℝ) (x y : Menu B) :
    sSup (expectedUtility u '' (x.union y).lotteries) =
      max (sSup (expectedUtility u '' x.lotteries)) (sSup (expectedUtility u '' y.lotteries)) := by
  rw [Menu.union, Set.image_union]
  exact csSup_union ⟨_, (x.expectedUtility_isGreatest u).2⟩ ⟨_, (x.expectedUtility_isGreatest u).1⟩
    ⟨_, (y.expectedUtility_isGreatest u).2⟩ ⟨_, (y.expectedUtility_isGreatest u).1⟩

/- The necessity direction of Lemma 1: the one positive maximum is attained in one menu, and
all corresponding negative maxima are weakly larger in the union. -/
lemma IsFiniteAdditiveEURepresentation.positiveSetBetweenness {P : Preference (Menu B)}
    {w : Fin 1 → B → ℝ} {v : Fin J → B → ℝ} (h : IsFiniteAdditiveEURepresentation P w v) :
    PositiveSetBetweenness P := by
  intro x y hxy
  have hmax : menuValue w v (x.union y) ≤ max (menuValue w v x) (menuValue w v y) := by
    simp only [menuValue, Fin.sum_univ_one, maxEU_union]
    rcases le_total (sSup (expectedUtility (w 0) '' x.lotteries))
        (sSup (expectedUtility (w 0) '' y.lotteries)) with hle | hle
    · rw [max_eq_right hle]
      exact (sub_le_sub_left (Finset.sum_le_sum fun _ _ => le_max_right _ _) _).trans
        (le_max_right _ _)
    · rw [max_eq_left hle]
      exact (sub_le_sub_left (Finset.sum_le_sum fun _ _ => le_max_left _ _) _).trans
        (le_max_left _ _)
  exact (h x (x.union y)).mpr (hmax.trans (max_le le_rfl ((h x y).mp hxy)))

end TemptationDrivenPreferences
