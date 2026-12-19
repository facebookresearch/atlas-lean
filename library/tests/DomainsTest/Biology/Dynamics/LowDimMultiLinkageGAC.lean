/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.LowDimMultiLinkageGAC
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Low-Dimensional Persistence and Global Attractor Theorems

We instantiate `Domains.Biology.Dynamics.LowDimMultiLinkageGAC` and the moved
`WantedExt.Biology.Biophysics.LowDimensionalPersistenceWanted` theorems on three concrete
multi-linkage-class reaction networks:

1. `twoClasses` (`A ⇌ B, 2A ⇌ 2B`): two linkage classes, stoichiometric dimension `1`.
2. `twoDimWR` (`A ⇌ B, C ⇌ D`): two linkage classes, stoichiometric dimension `2`, exercising
   `persistent_of_finrank_two` for arbitrary positive rate constants without assuming complex
   balance.
3. `threeDimTwoClasses` (`A ⇌ B, C ⇌ D, 2A ⇌ C`): two linkage classes, stoichiometric
   dimension `3`, complex balanced at `(1, 1, 1, 1)` for unit rates, exercising
   `tendsto_equilibrium_of_finrank_three` where the single-linkage theorem does not apply.
-/

public section

open MathlibExt.Biology.Dynamics.ComplexBalanced
open ReactionNetwork
open Domains.Biology.Dynamics.LowDimMultiLinkageGAC
open WantedExt.Biology.Biophysics.LowDimensionalPersistenceWanted
open Filter
open scoped Topology

namespace DomainsTest.Biology.Dynamics.LowDimMultiLinkageGAC

/-! ### Example 1: Two linkage classes in dimension 1 (`A ⇌ B, 2A ⇌ 2B`) -/

/-- `A ⇌ B` and `2A ⇌ 2B` (`0 = A`, `1 = B`): two linkage classes. -/
def twoClasses : ReactionNetwork (Fin 2) (Fin 4) where
  src := ![![1, 0], ![0, 1], ![2, 0], ![0, 2]]
  prod := ![![0, 1], ![1, 0], ![0, 2], ![2, 0]]

theorem twoClasses_complexBalanced :
    twoClasses.IsComplexBalanced (fun _ => 1) ![1, 1] := by
  classical
  intro z
  simp only [Finset.sum_filter, Fin.sum_univ_four]
  by_cases h1 : z = ![1, 0] <;> by_cases h2 : z = ![0, 1] <;>
    by_cases h3 : z = ![2, 0] <;> by_cases h4 : z = ![0, 2] <;>
    simp_all [ReactionNetwork.rate, twoClasses, eq_comm]

theorem twoClasses_finrank : Module.finrank ℝ twoClasses.stoichiometricSubspace ≤ 2 :=
  (Submodule.finrank_le _).trans (by simp)

theorem twoClasses_equilibrium_two :
    twoClasses.massActionField (fun _ => 1) ![2, 2] = 0 := by
  ext s
  fin_cases s <;>
    simp [ReactionNetwork.massActionField, twoClasses, Fin.sum_univ_four, Fin.prod_univ_two]

theorem twoClasses_class_31 :
    (![2, 2] : Fin 2 → ℝ) - ![3, 1] ∈ twoClasses.stoichiometricSubspace := by
  have hmem : (fun s => (twoClasses.prod 0 s : ℝ) - twoClasses.src 0 s) ∈
      twoClasses.stoichiometricSubspace := Submodule.subset_span ⟨0, rfl⟩
  convert hmem using 1
  ext s
  fin_cases s <;> norm_num [twoClasses]

/-- Persistence and global attraction to `(2, 2)` for `A ⇌ B, 2A ⇌ 2B` from `(3, 1)`. -/
theorem twoClasses_global_attractor_31 :
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = ![3, 1] ∧
      (∀ t, 0 ≤ t → HasDerivAt x (twoClasses.massActionField (fun _ => 1) (x t)) t) ∧
      (∃ δ > 0, ∀ t, 0 ≤ t → ∀ s, δ ≤ x t s) ∧
      Tendsto x atTop (𝓝 ![2, 2]) := by
  have hk : ∀ r : Fin 4, (0 : ℝ) < (fun _ => (1 : ℝ)) r := by simp
  have hc : ∀ s : Fin 2, (0 : ℝ) < (![1, 1] : Fin 2 → ℝ) s := by intro s; fin_cases s <;> norm_num
  have hx0 : ∀ s : Fin 2, (0 : ℝ) < (![3, 1] : Fin 2 → ℝ) s := by intro s; fin_cases s <;> norm_num
  have hceq : ∀ s : Fin 2, (0 : ℝ) < (![2, 2] : Fin 2 → ℝ) s := by intro s; fin_cases s <;> norm_num
  obtain ⟨x, hx0eq, -, hderiv⟩ :=
    Domains.Biology.Dynamics.AndersonSingleLinkageGAC.exists_global_solution_of_isComplexBalanced
      twoClasses hk hc twoClasses_complexBalanced hx0
  have hpers := persistent_of_finrank_le_two twoClasses twoClasses_finrank hk hc
    twoClasses_complexBalanced hderiv (hx0eq ▸ hx0)
  have htend := tendsto_equilibrium_of_finrank_le_two twoClasses twoClasses_finrank hk hc
    twoClasses_complexBalanced hderiv (hx0eq ▸ hx0) hceq (hx0eq ▸ twoClasses_class_31)
    twoClasses_equilibrium_two
  exact ⟨x, hx0eq, hderiv, hpers, htend⟩

/-! ### Example 2: Two linkage classes in exact dimension 2 (`A ⇌ B, C ⇌ D`), without assuming complex balance -/

/-- `A ⇌ B` and `C ⇌ D` (`0 = A, 1 = B, 2 = C, 3 = D`): two linkage classes, stoichiometric
dimension `2`. -/
def twoDimWR : ReactionNetwork (Fin 4) (Fin 4) where
  src := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  prod := ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]]

theorem twoDimWR_isWeaklyReversible : twoDimWR.IsWeaklyReversible := by
  intro r
  fin_cases r
  · exact Relation.ReflTransGen.single ⟨1, rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨0, rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨3, rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨2, rfl, rfl⟩

theorem twoDimWR_finrank : Module.finrank ℝ twoDimWR.stoichiometricSubspace = 2 := by
  let v : Fin 2 → (Fin 4 → ℝ) := ![
    fun s => (twoDimWR.prod 0 s : ℝ) - twoDimWR.src 0 s,
    fun s => (twoDimWR.prod 2 s : ℝ) - twoDimWR.src 2 s
  ]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congr_fun hg 0
    have h2 := congr_fun hg 2
    simp only [Fin.sum_univ_two, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, twoDimWR] at h0 h2
    norm_num at h0 h2
    fin_cases i
    · simpa using h0
    · simpa using h2
  have hspan : twoDimWR.stoichiometricSubspace = Submodule.span ℝ (Set.range v) := by
    apply le_antisymm
    · rw [ReactionNetwork.stoichiometricSubspace, Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      fin_cases r
      · exact Submodule.subset_span ⟨0, rfl⟩
      · have hneg : (fun s => (twoDimWR.prod 1 s : ℝ) - twoDimWR.src 1 s) = -v 0 := by
          ext s; fin_cases s <;> norm_num [v, twoDimWR]
        change (fun s => (twoDimWR.prod 1 s : ℝ) - twoDimWR.src 1 s) ∈ _
        rw [hneg]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨0, rfl⟩)
      · exact Submodule.subset_span ⟨1, rfl⟩
      · have hneg : (fun s => (twoDimWR.prod 3 s : ℝ) - twoDimWR.src 3 s) = -v 1 := by
          ext s; fin_cases s <;> norm_num [v, twoDimWR]
        change (fun s => (twoDimWR.prod 3 s : ℝ) - twoDimWR.src 3 s) ∈ _
        rw [hneg]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨1, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- Dimension-2 persistence without assuming complex balance: applies
`persistent_of_finrank_two` to `A ⇌ B, C ⇌ D` for arbitrary positive rate constants `k`. -/
theorem twoDimWR_persistent (k : Fin 4 → ℝ) (hk : ∀ r, 0 < k r)
    (x : ℝ → Fin 4 → ℝ) (hx : IsPositiveTrajectory twoDimWR k x)
    (hbdd : ∃ C, ∀ t, 0 ≤ t → ∀ s, |x t s| ≤ C) :
    ∀ s, ∃ δ > 0, ∀ᶠ t in atTop, δ ≤ x t s :=
  persistent_of_finrank_two twoDimWR twoDimWR_isWeaklyReversible twoDimWR_finrank k hk x hx hbdd

/-! ### Example 3: Two linkage classes in exact dimension 3 (`A ⇌ B, C ⇌ D, 2A ⇌ C`) -/

/-- `A ⇌ B`, `C ⇌ D`, and `2A ⇌ C` (`0 = A, 1 = B, 2 = C, 3 = D`): two linkage classes
(`{A, B}` and `{2A, C, D}`), stoichiometric dimension `3`, deficiency `0`. -/
def threeDimTwoClasses : ReactionNetwork (Fin 4) (Fin 6) where
  src := ![
    ![1, 0, 0, 0], ![0, 1, 0, 0],
    ![0, 0, 1, 0], ![0, 0, 0, 1],
    ![2, 0, 0, 0], ![0, 0, 1, 0]
  ]
  prod := ![
    ![0, 1, 0, 0], ![1, 0, 0, 0],
    ![0, 0, 0, 1], ![0, 0, 1, 0],
    ![0, 0, 1, 0], ![2, 0, 0, 0]
  ]

theorem threeDimTwoClasses_complexBalanced :
    threeDimTwoClasses.IsComplexBalanced (fun _ => 1) ![1, 1, 1, 1] := by
  classical
  intro z
  simp only [Finset.sum_filter, Fin.sum_univ_six]
  by_cases h1 : z = ![1, 0, 0, 0] <;> by_cases h2 : z = ![0, 1, 0, 0] <;>
    by_cases h3 : z = ![0, 0, 1, 0] <;> by_cases h4 : z = ![0, 0, 0, 1] <;>
    by_cases h5 : z = ![2, 0, 0, 0] <;>
    simp_all [ReactionNetwork.rate, threeDimTwoClasses, Fin.prod_univ_four, eq_comm]

theorem threeDimTwoClasses_finrank :
    Module.finrank ℝ threeDimTwoClasses.stoichiometricSubspace = 3 := by
  let v : Fin 3 → (Fin 4 → ℝ) := ![
    fun s => (threeDimTwoClasses.prod 0 s : ℝ) - threeDimTwoClasses.src 0 s,
    fun s => (threeDimTwoClasses.prod 2 s : ℝ) - threeDimTwoClasses.src 2 s,
    fun s => (threeDimTwoClasses.prod 4 s : ℝ) - threeDimTwoClasses.src 4 s
  ]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := congr_fun hg 1
    have h3 := congr_fun hg 3
    have h0 := congr_fun hg 0
    simp only [Fin.sum_univ_three, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, threeDimTwoClasses]
      at h0 h1 h3
    norm_num at h0 h1 h3
    fin_cases i
    · change g 0 = 0; linarith
    · change g 1 = 0; linarith
    · change g 2 = 0; linarith
  have hspan : threeDimTwoClasses.stoichiometricSubspace = Submodule.span ℝ (Set.range v) := by
    apply le_antisymm
    · rw [ReactionNetwork.stoichiometricSubspace, Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      fin_cases r
      · exact Submodule.subset_span ⟨0, rfl⟩
      · have hneg : (fun s => (threeDimTwoClasses.prod 1 s : ℝ) - threeDimTwoClasses.src 1 s) =
            -v 0 := by ext s; fin_cases s <;> norm_num [v, threeDimTwoClasses]
        change (fun s => (threeDimTwoClasses.prod 1 s : ℝ) - threeDimTwoClasses.src 1 s) ∈ _
        rw [hneg]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨0, rfl⟩)
      · exact Submodule.subset_span ⟨1, rfl⟩
      · have hneg : (fun s => (threeDimTwoClasses.prod 3 s : ℝ) - threeDimTwoClasses.src 3 s) =
            -v 1 := by ext s; fin_cases s <;> norm_num [v, threeDimTwoClasses]
        change (fun s => (threeDimTwoClasses.prod 3 s : ℝ) - threeDimTwoClasses.src 3 s) ∈ _
        rw [hneg]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨1, rfl⟩)
      · exact Submodule.subset_span ⟨2, rfl⟩
      · have hneg : (fun s => (threeDimTwoClasses.prod 5 s : ℝ) - threeDimTwoClasses.src 5 s) =
            -v 2 := by ext s; fin_cases s <;> norm_num [v, threeDimTwoClasses]
        change (fun s => (threeDimTwoClasses.prod 5 s : ℝ) - threeDimTwoClasses.src 5 s) ∈ _
        rw [hneg]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨2, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
      · exact Submodule.subset_span ⟨4, rfl⟩
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- Dimension-3 multi-linkage Global Attractor Conjecture: every positive trajectory of
`A ⇌ B, C ⇌ D, 2A ⇌ C` with unit rates in the stoichiometric compatibility class of
`(1, 1, 1, 1)` converges to `(1, 1, 1, 1)`. -/
theorem threeDimTwoClasses_global_attractor (x : ℝ → Fin 4 → ℝ)
    (hx : IsPositiveTrajectory threeDimTwoClasses (fun _ => 1) x)
    (hclass : (![1, 1, 1, 1] : Fin 4 → ℝ) - x 0 ∈ threeDimTwoClasses.stoichiometricSubspace) :
    Tendsto x atTop (𝓝 ![1, 1, 1, 1]) := by
  have hk : ∀ r : Fin 6, (0 : ℝ) < (fun _ => (1 : ℝ)) r := by simp
  have hc : ∀ s : Fin 4, (0 : ℝ) < (![1, 1, 1, 1] : Fin 4 → ℝ) s := by
    intro s; fin_cases s <;> norm_num
  have heq : threeDimTwoClasses.massActionField (fun _ => 1) ![1, 1, 1, 1] = 0 :=
    threeDimTwoClasses.massActionField_eq_zero_of_isComplexBalanced
      threeDimTwoClasses_complexBalanced
  exact tendsto_equilibrium_of_finrank_three threeDimTwoClasses threeDimTwoClasses_finrank
    (fun _ => 1) hk ⟨![1, 1, 1, 1], hc, threeDimTwoClasses_complexBalanced⟩ x hx
    ![1, 1, 1, 1] hc heq hclass

/-! ### Axiom guards for the top-level moved theorems -/

/--
info: 'WantedExt.Biology.Biophysics.LowDimensionalPersistenceWanted.persistent_of_finrank_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms persistent_of_finrank_two

/--
info: 'WantedExt.Biology.Biophysics.LowDimensionalPersistenceWanted.tendsto_equilibrium_of_finrank_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_equilibrium_of_finrank_three

end DomainsTest.Biology.Dynamics.LowDimMultiLinkageGAC
