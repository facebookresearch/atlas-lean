/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.CumomerCascadeIsomorphicPaths

/-!
# Tests for isomorphic path copies in the cumomer cascade

On a one-step sequence from `{0, 1, 2}` to `{3, 4, 5}` carrying `{0, 1}`, weight level 1
has the two copies `{0}` and `{1}`, weight level 2 the single copy `{0, 1}`, three copies
in total and none on level 3, with pairwise disjoint nodes. On a closed two-step sequence
through `{0, 1, 2}` and `{3, 4, 5}` back to `{0, 1, 2}`, every copy returns to its start.

Source: M. Weitzel, W. Wiechert, K. Nöh, "The topology of metabolic isotope labeling
networks", BMC Bioinformatics 8 (2007), 315, https://doi.org/10.1186/1471-2105-8-315,
Definitions 5-7, Lemma 3 and its appendix proof.
-/

namespace DomainsTest.Biology.CumomerCascadeIsomorphicPaths

open WantedExt.Biology.CumomerCascadeIsomorphicPathsWanted

private def P : ℕ → Finset ℕ := fun i => if i = 0 then {0, 1, 2} else {3, 4, 5}

private def D : ℕ → Finset ℕ := fun _ => {0, 1}

private theorem shift_injective : Function.Injective (fun x : ℕ => x + 3) := by
  intro a b h
  have h' : a + 3 = b + 3 := h
  omega

private def embShift : ℕ ↪ ℕ := ⟨fun x => x + 3, shift_injective⟩

private def f : ℕ → ℕ ↪ ℕ := fun _ => embShift

private def S : Finset ℕ := {0, 1}

private theorem hl : 0 < 1 := by decide

private theorem hD : ∀ i < 1, D i ⊆ P i := by decide

private theorem hmaps : ∀ i < 1, (D i).map (f i) ⊆ P (i + 1) := by decide

private theorem hS : S = carriedFragment P D f 1 := by decide

private theorem hs : S.card = 2 := by decide

private theorem iso :
    (∀ k, 0 < k → chainStarters P D f 1 k = S.powersetCard k) ∧
    (∀ k, 0 < k → ∀ T ∈ S.powersetCard k, ∀ i ≤ 1,
      copyNode f T i ∈ (P i).powersetCard k) ∧
    (∀ k, 0 < k → ∀ T ∈ S.powersetCard k, ∀ i < 1,
      (copyNode f T i, copyNode f T (i + 1)) ∈ stepEdges D f i k) ∧
    (∀ k, 0 < k → k ≤ 2 → (chainStarters P D f 1 k).card = (2).choose k) ∧
    (allChains P D f 1 = S.powerset.erase ∅ ∧
      (allChains P D f 1).card = 2 ^ 2 - 1) ∧
    (∀ k, 2 < k → chainStarters P D f 1 k = ∅) ∧
    ((∀ i j, i ≤ 1 → j ≤ 1 → i ≠ j → P i ≠ P j) →
      (∀ k, 0 < k → ∀ T ∈ chainStarters P D f 1 k, ∀ i j, i ≤ 1 → j ≤ 1 →
        copyVertex P f T i = copyVertex P f T j → i = j) ∧
      (∀ k, 0 < k → k ≤ 2 → ∀ T ∈ chainStarters P D f 1 k,
        ∀ U ∈ chainStarters P D f 1 k,
        T ≠ U → ∀ i j, i ≤ 1 → j ≤ 1 →
        copyVertex P f T i ≠ copyVertex P f U j)) ∧
    ((P 1 = P 0 ∧ (∀ i j, i < 1 → j < 1 → i ≠ j → P i ≠ P j) ∧
      (∀ x ∈ S, copyNode f {x} 1 = {x})) →
      (∀ k, 0 < k → ∀ T ∈ chainStarters P D f 1 k,
        copyVertex P f T 1 = copyVertex P f T 0) ∧
      (∀ k, 0 < k → ∀ T ∈ chainStarters P D f 1 k, ∀ i j, i < 1 → j < 1 →
        copyVertex P f T i = copyVertex P f T j → i = j) ∧
      (∀ k, 0 < k → k ≤ 2 → ∀ T ∈ chainStarters P D f 1 k,
        ∀ U ∈ chainStarters P D f 1 k,
        T ≠ U → ∀ i j, i < 1 → j < 1 →
        copyVertex P f T i ≠ copyVertex P f U j)) :=
  isomorphic_paths_on_weight_levels 1 P D f S 2 hl hD hmaps hS hs

private theorem mem0 : ({0} : Finset ℕ) ∈ chainStarters P D f 1 1 := by
  rw [iso.1 1 (by decide)]
  decide

private theorem mem1 : ({1} : Finset ℕ) ∈ chainStarters P D f 1 1 := by
  rw [iso.1 1 (by decide)]
  decide

private theorem mem01 : ({0, 1} : Finset ℕ) ∈ chainStarters P D f 1 2 := by
  rw [iso.1 2 (by decide)]
  decide

private theorem hdist : ∀ i j, i ≤ 1 → j ≤ 1 → i ≠ j → P i ≠ P j := by
  intro i j hi hj hne
  have hi01 : i = 0 ∨ i = 1 := by omega
  have hj01 : j = 0 ∨ j = 1 := by omega
  rcases hi01 with rfl | rfl
  · rcases hj01 with rfl | rfl
    · exact absurd rfl hne
    · decide
  · rcases hj01 with rfl | rfl
    · decide
    · exact absurd rfl hne

example : chainStarters P D f 1 1 = ({{0}, {1}} : Finset (Finset ℕ)) := by
  have h := iso.1 1 (by decide)
  rw [h]
  decide

example : chainStarters P D f 1 2 = ({{0, 1}} : Finset (Finset ℕ)) := by
  have h := iso.1 2 (by decide)
  rw [h]
  decide

example : (chainStarters P D f 1 1).card = 2 := by
  have h := iso.2.2.2.1 1 (by decide) (by decide)
  rw [h]
  decide

example : (chainStarters P D f 1 2).card = 1 := by
  have h := iso.2.2.2.1 2 (by decide) (by decide)
  rw [h]
  decide

example : allChains P D f 1 = ({{0}, {1}, {0, 1}} : Finset (Finset ℕ)) := by
  have h := iso.2.2.2.2.1.1
  rw [h]
  decide

example : (allChains P D f 1).card = 3 := by
  have h := iso.2.2.2.2.1.2
  rw [h]
  decide

example : chainStarters P D f 1 3 = ∅ :=
  iso.2.2.2.2.2.1 3 (by decide)

example : (copyNode f {0} 1).card = 1 :=
  (Finset.mem_powersetCard.mp (iso.2.1 1 (by decide) {0} (by decide) 1 (by decide))).2

example : (copyNode f {0, 1} 0, copyNode f {0, 1} 1) ∈ stepEdges D f 0 2 :=
  iso.2.2.1 2 (by decide) {0, 1} (by decide) 0 (by decide)

example : copyNode f {0, 1} 1 = ({3, 4} : Finset ℕ) := by decide

example : copyVertex P f {0} 0 ≠ copyVertex P f {0} 1 := by
  intro hcon
  have h01 : (0 : ℕ) = 1 :=
    (iso.2.2.2.2.2.2.1 hdist).1 1 (by decide) {0} mem0 0 1
      (by decide) (by decide) hcon
  exact absurd h01 (by decide)

example : copyVertex P f {0, 1} 0 ≠ copyVertex P f {0, 1} 1 := by
  intro hcon
  have h01 : (0 : ℕ) = 1 :=
    (iso.2.2.2.2.2.2.1 hdist).1 2 (by decide) {0, 1} mem01 0 1
      (by decide) (by decide) hcon
  exact absurd h01 (by decide)

example : copyVertex P f {0} 0 ≠ copyVertex P f {1} 1 :=
  (iso.2.2.2.2.2.2.1 hdist).2 1 (by decide) (by decide) {0} mem0 {1} mem1
    (by decide) 0 1 (by decide) (by decide)

private def P' : ℕ → Finset ℕ := fun i => if i = 1 then {3, 4, 5} else {0, 1, 2}

private def D' : ℕ → Finset ℕ := fun i => if i = 0 then {0, 1} else {3, 4}

private def embBack : ℕ ↪ ℕ := ((Equiv.swap 0 3).trans (Equiv.swap 1 4)).toEmbedding

private def f' : ℕ → ℕ ↪ ℕ := fun i => if i = 0 then embShift else embBack

private def S' : Finset ℕ := {0, 1}

private theorem hl' : 0 < 2 := by decide

private theorem hD' : ∀ i < 2, D' i ⊆ P' i := by decide

private theorem hmaps' : ∀ i < 2, (D' i).map (f' i) ⊆ P' (i + 1) := by decide

private theorem hS' : S' = carriedFragment P' D' f' 2 := by decide

private theorem hs' : S'.card = 2 := by decide

private theorem iso' :
    (∀ k, 0 < k → chainStarters P' D' f' 2 k = S'.powersetCard k) ∧
    (∀ k, 0 < k → ∀ T ∈ S'.powersetCard k, ∀ i ≤ 2,
      copyNode f' T i ∈ (P' i).powersetCard k) ∧
    (∀ k, 0 < k → ∀ T ∈ S'.powersetCard k, ∀ i < 2,
      (copyNode f' T i, copyNode f' T (i + 1)) ∈ stepEdges D' f' i k) ∧
    (∀ k, 0 < k → k ≤ 2 → (chainStarters P' D' f' 2 k).card = (2).choose k) ∧
    (allChains P' D' f' 2 = S'.powerset.erase ∅ ∧
      (allChains P' D' f' 2).card = 2 ^ 2 - 1) ∧
    (∀ k, 2 < k → chainStarters P' D' f' 2 k = ∅) ∧
    ((∀ i j, i ≤ 2 → j ≤ 2 → i ≠ j → P' i ≠ P' j) →
      (∀ k, 0 < k → ∀ T ∈ chainStarters P' D' f' 2 k, ∀ i j, i ≤ 2 → j ≤ 2 →
        copyVertex P' f' T i = copyVertex P' f' T j → i = j) ∧
      (∀ k, 0 < k → k ≤ 2 → ∀ T ∈ chainStarters P' D' f' 2 k,
        ∀ U ∈ chainStarters P' D' f' 2 k,
        T ≠ U → ∀ i j, i ≤ 2 → j ≤ 2 →
        copyVertex P' f' T i ≠ copyVertex P' f' U j)) ∧
    ((P' 2 = P' 0 ∧ (∀ i j, i < 2 → j < 2 → i ≠ j → P' i ≠ P' j) ∧
      (∀ x ∈ S', copyNode f' {x} 2 = {x})) →
      (∀ k, 0 < k → ∀ T ∈ chainStarters P' D' f' 2 k,
        copyVertex P' f' T 2 = copyVertex P' f' T 0) ∧
      (∀ k, 0 < k → ∀ T ∈ chainStarters P' D' f' 2 k, ∀ i j, i < 2 → j < 2 →
        copyVertex P' f' T i = copyVertex P' f' T j → i = j) ∧
      (∀ k, 0 < k → k ≤ 2 → ∀ T ∈ chainStarters P' D' f' 2 k,
        ∀ U ∈ chainStarters P' D' f' 2 k,
        T ≠ U → ∀ i j, i < 2 → j < 2 →
        copyVertex P' f' T i ≠ copyVertex P' f' U j)) :=
  isomorphic_paths_on_weight_levels 2 P' D' f' S' 2 hl' hD' hmaps' hS' hs'

private theorem htuple : P' 2 = P' 0 ∧
    (∀ i j, i < 2 → j < 2 → i ≠ j → P' i ≠ P' j) ∧
    (∀ x ∈ S', copyNode f' {x} 2 = {x}) := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · intro i j hi hj hne
    have hi01 : i = 0 ∨ i = 1 := by omega
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hi01 with rfl | rfl
    · rcases hj01 with rfl | rfl
      · exact absurd rfl hne
      · decide
    · rcases hj01 with rfl | rfl
      · decide
      · exact absurd rfl hne
  · intro x hx
    simp only [S', Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide

private theorem mem' : ({0, 1} : Finset ℕ) ∈ chainStarters P' D' f' 2 2 := by
  rw [iso'.1 2 (by decide)]
  decide

private theorem mem0' : ({0} : Finset ℕ) ∈ chainStarters P' D' f' 2 1 := by
  rw [iso'.1 1 (by decide)]
  decide

private theorem mem1' : ({1} : Finset ℕ) ∈ chainStarters P' D' f' 2 1 := by
  rw [iso'.1 1 (by decide)]
  decide

example : (chainStarters P' D' f' 2 1).card = 2 := by
  have h := iso'.2.2.2.1 1 (by decide) (by decide)
  rw [h]
  decide

example : copyVertex P' f' {0, 1} 2 = copyVertex P' f' {0, 1} 0 :=
  (iso'.2.2.2.2.2.2.2 htuple).1 2 (by decide) {0, 1} mem'

example : copyVertex P' f' {0} 0 ≠ copyVertex P' f' {0} 1 := by
  intro hcon
  have h01 : (0 : ℕ) = 1 :=
    (iso'.2.2.2.2.2.2.2 htuple).2.1 1 (by decide) {0} mem0' 0 1
      (by decide) (by decide) hcon
  exact absurd h01 (by decide)

example : copyVertex P' f' {0} 1 ≠ copyVertex P' f' {1} 0 :=
  (iso'.2.2.2.2.2.2.2 htuple).2.2 1 (by decide) (by decide) {0} mem0' {1} mem1'
    (by decide) 1 0 (by decide) (by decide)

end DomainsTest.Biology.CumomerCascadeIsomorphicPaths
