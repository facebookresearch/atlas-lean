/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.RankedGeneTreeMergers

/-! # Checks for the mergers of a ranked history as nodes of its tree -/

@[expose] public section

namespace DomainsTest.Biology.PopulationGenetics.RankedGeneTreeMergers

open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.RankedGeneTree
open Finset

private def pair {n : ℕ} (a b : Fin n) (h : a ≠ b) : LineagePair n := ⟨{a, b}, card_pair h⟩

/-- The genes `0` and `2` merge first. -/
private def ac : RankedHistory 3
  | ⟨0, _⟩ => pair (n := 3) 0 2 (by decide)
  | ⟨1, _⟩ => pair (n := 2) 0 1 (by decide)

/-- The merger of `0` and `2`, node `3`, takes the place of gene `0`, and gene `1` keeps its place;
the last merger, node `4`, has the children `3` and `1`. -/
example : lineageNames ac 1 = [3, 1] ∧ lineageNames ac 2 = [4] ∧
    (fstChild ac 0, sndChild ac 0) = (0, 2) ∧ (fstChild ac 1, sndChild ac 1) = (3, 1) := by
  decide +kernel

example : nodeCluster ac 1 = {1} ∧ nodeCluster ac 3 = {0, 2} ∧ nodeCluster ac 4 = univ := by
  decide +kernel

/-- The second merger needs the first one. -/
example : IsChildClosed ac ∅ ∧ IsChildClosed ac {0} ∧ ¬ IsChildClosed ac {1} ∧
    IsChildClosed ac {0, 1} := by
  unfold IsChildClosed
  decide +kernel

/-- For three genes the bound on the number of child-closed sets is attained: there are three of
them and one ranking. -/
example : #((range 2).powerset.filter fun J => ∀ c ∈ J,
      (3 ≤ fstChild ac c → fstChild ac c - 3 ∈ J) ∧ (3 ≤ sndChild ac c → sndChild ac c - 3 ∈ J)) =
        3 ∧ 3 * #(rankings 3 (topology ac)) = 3 := by
  decide +kernel

/-- Two cherries, merged one after the other: four genes. -/
private def cherries : RankedHistory 4
  | ⟨0, _⟩ => pair (n := 4) 0 1 (by decide)
  | ⟨1, _⟩ => pair (n := 3) 1 2 (by decide)
  | ⟨2, _⟩ => pair (n := 2) 0 1 (by decide)

/-- Either cherry can come first, so that `{1}` is child-closed, but the root needs both. -/
example : IsChildClosed cherries {1} ∧ IsChildClosed cherries {0, 1} ∧
    ¬ IsChildClosed cherries {1, 2} ∧ nodeCluster cherries 5 = {2, 3} := by
  unfold IsChildClosed
  decide +kernel

/-- The child-closed sets of mergers of a history of `n + 1` genes are at most `n + 1` times its
rankings. -/
theorem card_filter_isChildClosed_le {n : ℕ} (hn : 1 ≤ n) (h : RankedHistory (n + 1))
    [DecidablePred (IsChildClosed h)] :
    #((range n).powerset.filter (IsChildClosed h)) ≤
      (n + 1) * #(rankings (n + 1) (topology h)) :=
  card_le_mul_card_rankings (by omega) _ fun J hJ => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hJ
    exact ⟨mem_powerset.1 h1, h2⟩

end DomainsTest.Biology.PopulationGenetics.RankedGeneTreeMergers
