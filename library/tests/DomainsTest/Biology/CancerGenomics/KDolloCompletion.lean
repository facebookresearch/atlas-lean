/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.KDolloCompletion

/-!
# k-Dollo completions: forbidden submatrices, a 1-Dollo matrix and its tree

For `k = 0` the forbidden submatrices reduce to the binary obstruction `(1 0; 0 1; 1 1)`; for
`k = 1` there are `16 + 4 + 4 + 1 = 25` of them. The three cells with mutation rows `(1, 0)`,
`(0, 1)` and `(1, 1)` fail the four-gamete test, so they have no perfect phylogeny, but a tree with
one loss of the first mutation is a 1-Dollo phylogeny, matching the 1-Dollo completion
`(1 0; 2 1; 1 1)`. Each of the four forbidden families also gives a 1-completion that is not a
1-Dollo completion.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.KDolloCompletion

open Domains.Biology.CancerGenomics.KDolloCompletion
open Cslib.Bioinformatics.Phylogenetics

/-! ### Forbidden submatrices -/

/-- For `k = 0` the only forbidden submatrix is the binary obstruction `(1 0; 0 1; 1 1)`. -/
theorem forbiddenPatterns_zero : forbiddenPatterns 0 = {!![1, 0; 0, 1; 1, 1]} := by
  rw [Finset.eq_singleton_iff_unique_mem]
  refine ⟨by decide, fun M hM => ?_⟩
  rw [mem_forbiddenPatterns] at hM
  simp only [gainedStates, lossStates, Finset.mem_Icc] at hM
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> omega

/-- The general count `(k + 1) ^ 4 + 2 k ^ 2 (k + 1) ^ 2 + k ^ 4` gives `1` for `k = 0`. -/
theorem card_forbiddenPatterns_zero : (forbiddenPatterns 0).card = 1 := by
  norm_num [card_forbiddenPatterns]

/-- The general count gives `2 ^ 4 + 2 · 1 · 4 + 1 = 25` for `k = 1`. -/
theorem card_forbiddenPatterns_one : (forbiddenPatterns 1).card = 25 := by
  norm_num [card_forbiddenPatterns]

/-- Direct enumeration of the four families for `k = 1`: `16`, `4`, `4` and `1` matrices. -/
theorem card_forbiddenTypes_one : (forbiddenType₁ 1).card = 16 ∧ (forbiddenType₂ 1).card = 4 ∧
    (forbiddenType₃ 1).card = 4 ∧ (forbiddenType₄ 1).card = 1 := by
  decide

/-- Direct enumeration agrees with the count for `k = 1`. -/
theorem card_forbiddenPatterns_one_enumerated : (forbiddenPatterns 1).card = 25 := by
  decide

/-- One member of each family for `k = 1`. -/
theorem forbidden_members_one :
    !![1, 0; 0, 2; 2, 1] ∈ forbiddenType₁ 1 ∧ !![1, 1; 0, 2; 2, 2] ∈ forbiddenType₂ 1 ∧
      !![2, 0; 1, 1; 2, 2] ∈ forbiddenType₃ 1 ∧ !![2, 1; 1, 2; 2, 2] ∈ forbiddenType₄ 1 := by
  decide

/-- Near misses for `k = 1`: the third pattern with `i₁'' = i₂`, the second with `j₁'' = j₂`, and a
state `3` outside `{0, 1, 2}` are not forbidden; the last one is forbidden for `k = 2`. -/
theorem not_forbidden_near_misses :
    !![2, 0; 2, 1; 2, 1] ∉ forbiddenPatterns 1 ∧ !![1, 2; 0, 2; 1, 2] ∉ forbiddenPatterns 1 ∧
      !![3, 0; 0, 1; 1, 1] ∉ forbiddenPatterns 1 ∧ !![3, 0; 0, 1; 1, 1] ∈ forbiddenPatterns 2 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [mem_forbiddenPatterns]
  left
  decide

/-- A forbidden submatrix needs three distinct rows: a repeated row never gives one. -/
theorem repeated_row_not_forbidden {ι μ : Type} (k : ℕ) (B : Matrix ι μ ℕ) (x y : ι)
    (c : Fin 2 → μ) : B.submatrix ![x, x, y] c ∉ forbiddenPatterns k := fun h =>
  absurd ((injective_of_submatrix_mem_forbiddenPatterns h).1 (show ![x, x, y] 0 = ![x, x, y] 1
    from rfl)) (by decide)

/-! ### A 1-Dollo matrix that is not a perfect phylogeny matrix -/

/-- Three cells with mutation rows `(1, 0)`, `(0, 1)` and `(1, 1)`. -/
def threeGametes : Fin 3 → Fin 2 → Bool := ![![true, false], ![false, true], ![true, true]]

/-- A 1-completion of `threeGametes`: the second cell carries the first loss of mutation `0`. -/
def threeGametesCompletion : Fin 3 → Fin 2 → ℕ := ![![1, 0], ![2, 1], ![1, 1]]

theorem threeGametes_isKCompletion : IsKCompletion 1 threeGametes threeGametesCompletion := by
  unfold IsKCompletion
  decide

/-- The completion has no forbidden submatrix, checked over all `27 · 4` row and column maps. -/
theorem threeGametes_isKDolloCompletion :
    IsKDolloCompletion 1 threeGametes threeGametesCompletion := by
  refine ⟨threeGametes_isKCompletion, ?_⟩
  decide

/-- The same verdict through the binary expansion and the four-gamete test. -/
theorem threeGametes_isKDolloCompletion' :
    IsKDolloCompletion 1 threeGametes threeGametesCompletion := by
  rw [isKDolloCompletion_iff_not_fourGametes threeGametes_isKCompletion]
  unfold Splits.FourGametes
  decide

/-- The completion that marks no loss is a k-completion for every `k`, but it keeps the forbidden
submatrix `(1 0; 0 1; 1 1)` of the first family. -/
theorem threeGametes_not_isKDolloCompletion_noLoss (k : ℕ) :
    ¬ IsKDolloCompletion k threeGametes !![1, 0; 0, 1; 1, 1] := by
  rintro ⟨-, h⟩
  refine h ![0, 1, 2] ![0, 1] ?_
  rw [mem_forbiddenPatterns]
  left
  simp [gainedStates]

/-- `threeGametes` fails the four-gamete test with a normal row, so it is not a 0-Dollo phylogeny
matrix. -/
theorem threeGametes_not_isKDolloPhylogenyMatrix_zero :
    ¬ IsKDolloPhylogenyMatrix 0 threeGametes := fun h =>
  (isKDolloPhylogenyMatrix_zero_iff threeGametes).mp h 0 1 (by unfold Splits.FourGametes; decide)

/-- `threeGametes` is a 1-Dollo phylogeny matrix, from its 1-Dollo completion. -/
theorem threeGametes_isKDolloPhylogenyMatrix_one : IsKDolloPhylogenyMatrix 1 threeGametes :=
  (isKDolloPhylogenyMatrix_iff 1 threeGametes).mpr
    ⟨threeGametesCompletion, threeGametes_isKDolloCompletion⟩

/-! ### An explicit 1-Dollo phylogeny -/

/-- Parents of the seven nodes: the root `0`; node `1` gains mutation `0`; node `2`, below it,
gains mutation `1`; node `3`, below `2`, loses mutation `0`; the leaves `4, 5, 6` hang below `1`,
`3` and `2`. -/
def dolloParent : Fin 7 → Fin 7 := ![0, 0, 1, 2, 1, 3, 2]

/-- Mutation labels of the seven nodes. -/
def dolloLabel : Fin 7 → Fin 2 → Bool :=
  ![![false, false], ![true, false], ![true, true], ![false, true], ![true, false], ![false, true],
    ![true, true]]

/-- A 1-Dollo phylogeny of `threeGametes` on seven nodes, with one loss of mutation `0`. -/
def dolloTree : KDolloPhylogeny 1 threeGametes (Fin 7) where
  root := 0
  parent := dolloParent
  parent_root := rfl
  exists_rank := ⟨![0, 1, 2, 3, 2, 4, 3], by decide⟩
  label := dolloLabel
  label_root := by decide
  leaf := ![4, 5, 6]
  leaf_injective := by decide
  isLeaf_iff := by
    unfold RootedTree.IsLeaf
    decide
  label_leaf := by decide
  gains_subsingleton := by
    have h : ∀ (j : Fin 2) (v w : Fin 7),
        (v ≠ 0 ∧ dolloLabel (dolloParent v) j = false ∧ dolloLabel v j = true) →
        (w ≠ 0 ∧ dolloLabel (dolloParent w) j = false ∧ dolloLabel w j = true) → v = w := by
      decide
    exact fun j v hv w hw => h j v w hv hw
  losses_ncard_le := by
    intro j
    have h : ∀ v : Fin 7,
        (v ≠ 0 ∧ dolloLabel (dolloParent v) j = true ∧ dolloLabel v j = false) → v = 3 := by
      revert j
      decide
    calc _ ≤ ({3} : Set (Fin 7)).ncard := Set.ncard_le_ncard (fun v hv => h v hv)
      _ = 1 := Set.ncard_singleton 3

/-- The witness tree gives the same verdict without the characterization. -/
theorem threeGametes_isKDolloPhylogenyMatrix_one' : IsKDolloPhylogenyMatrix 1 threeGametes :=
  ⟨Fin 7, inferInstance, ⟨dolloTree⟩⟩

/-- In the witness tree, mutation `0` is gained on the edge into node `1` and lost on the edge into
node `3`; mutation `1` is only gained, on the edge into node `2`. -/
theorem dolloTree_events :
    (dolloLabel (dolloParent 1) 0, dolloLabel 1 0) = (false, true) ∧
      (dolloLabel (dolloParent 3) 0, dolloLabel 3 0) = (true, false) ∧
      (dolloLabel (dolloParent 2) 1, dolloLabel 2 1) = (false, true) := by
  decide

/-! ### Completions that contain a forbidden submatrix of each family -/

/-- The binary matrix whose ones are the entries `1` of `B`. -/
def presence (B : Matrix (Fin 3) (Fin 2) ℕ) : Matrix (Fin 3) (Fin 2) Bool :=
  fun i j => decide (B i j = 1)

/-- For each of the four families, a 1-completion equal to a forbidden submatrix of that family is
not a 1-Dollo completion. -/
theorem not_isKDolloCompletion_of_each_family :
    ∀ B ∈ ({!![1, 0; 0, 2; 2, 1], !![1, 1; 0, 2; 2, 2], !![2, 0; 1, 1; 2, 2],
        !![2, 1; 1, 2; 2, 2]} : Finset (Matrix (Fin 3) (Fin 2) ℕ)),
      IsKCompletion 1 (presence B) B ∧ ¬ IsKDolloCompletion 1 (presence B) B := by
  intro B hB
  have hK : IsKCompletion 1 (presence B) B := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rw [isKCompletion_iff]
    intro i j
    rcases hB with rfl | rfl | rfl | rfl <;> fin_cases i <;> fin_cases j <;> decide
  refine ⟨hK, fun h => h.2 ![0, 1, 2] ![0, 1] ?_⟩
  have : B.submatrix ![0, 1, 2] ![0, 1] = B := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [this]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hB
  rcases hB with rfl | rfl | rfl | rfl <;> decide

/-- The second-family completion `(1 1; 0 2; 2 2)`: its expansion columns `(0, 0)` (state at least
`1`) and `(1, 1)` (state `2`), with a normal row, show all four gametes. -/
theorem fourGametes_of_family₂ :
    Splits.FourGametes (withNormal (expansion 1 !![1, 1; 0, 2; 2, 2]) · (0, 0))
      (withNormal (expansion 1 !![1, 1; 0, 2; 2, 2]) · (1, 1)) := by
  unfold Splits.FourGametes
  decide

/-! ### The perfect phylogeny case and the matrix with no rows -/

/-- Cells with rows `(1, 0)`, `(1, 1)` and `(0, 0)`: nested mutations. -/
def nested : Fin 3 → Fin 2 → Bool := ![![true, false], ![true, true], ![false, false]]

theorem nested_isKDolloPhylogenyMatrix_zero : IsKDolloPhylogenyMatrix 0 nested :=
  (isKDolloPhylogenyMatrix_zero_iff nested).mpr (by unfold Splits.FourGametes; decide)

/-- With a normal leaf added, `nested` has an unrooted binary perfect phylogeny. -/
theorem nested_exists_isPerfectPhylogeny :
    ∃ T, Splits.IsPerfectPhylogeny T (withNormal nested) :=
  (isKDolloPhylogenyMatrix_zero_iff_exists_isPerfectPhylogeny nested).mp
    nested_isKDolloPhylogenyMatrix_zero

/-- The one-node tree is a k-Dollo phylogeny of the matrix with no rows: the root is not a leaf. -/
def emptyTree (k : ℕ) (A : Matrix (Fin 0) (Fin 2) Bool) : KDolloPhylogeny k A Unit where
  root := ()
  parent := id
  parent_root := rfl
  exists_rank := ⟨fun _ => 0, fun v hv => absurd rfl hv⟩
  label := fun _ _ => false
  label_root := fun _ => rfl
  leaf := Fin.elim0
  leaf_injective := fun i => Fin.elim0 i
  isLeaf_iff := fun v => ⟨fun h => absurd rfl h.1, fun ⟨i, _⟩ => Fin.elim0 i⟩
  label_leaf := fun i => Fin.elim0 i
  gains_subsingleton := fun _ v hv => absurd rfl hv.1
  losses_ncard_le := fun _ => by
    rw [show {v : Unit | v ≠ () ∧ false = true ∧ false = false} = ∅ from
      Set.eq_empty_of_forall_notMem fun v hv => hv.1 rfl, Set.ncard_empty]
    exact Nat.zero_le _

/-- The matrix with no rows is a k-Dollo phylogeny matrix and, as the characterization says, has a
k-Dollo completion. -/
theorem empty_isKDolloPhylogenyMatrix (k : ℕ) (A : Matrix (Fin 0) (Fin 2) Bool) :
    IsKDolloPhylogenyMatrix k A ∧ ∃ B, IsKDolloCompletion k A B :=
  ⟨⟨Unit, inferInstance, ⟨emptyTree k A⟩⟩,
    (isKDolloPhylogenyMatrix_iff k A).mp ⟨Unit, inferInstance, ⟨emptyTree k A⟩⟩⟩

end DomainsTest.Biology.CancerGenomics.KDolloCompletion
