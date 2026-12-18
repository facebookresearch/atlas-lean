/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.RNA.MultiTargetDesign
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tests for treewidth-parameterized Boltzmann sampling of multi-target RNA designs

Concrete checks of `CSLibExt.Bioinformatics.RNA.MultiTargetDesign`, evaluated by the kernel:

* a cluster tree on five positions with two roots and a node with two children, Boolean
  values and rational functions: bags, children, subtrees, messages, the root value against the
  brute-force sum over all 32 assignments, choice probabilities, backtracking probabilities,
  table entries and costs, with and without an admissibility test;
* the elimination form of three tree decompositions (a path of bags, a single bag and a fork),
  including the tie-break between positions with the same top node, and the nodes of hyperedges;
* the design model: canonical pairs, purines, GC content, valid designs, stacks, the features of
  the stacking model, the dependency hypergraph, the design functions, cc-validity, and the
  Boltzmann distribution, expectations, variance, calibration objective and tolerance window of a
  one-position model.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.RNA.MultiTargetDesign

open Finset

/-! ### A cluster tree on five positions -/

/-- The cluster tree `0, 1 → 2 → 3 → r` and `4 → r`, with bags `{0, 2, 3}`, `{1, 2}`, `{2, 3}`,
`{3}` and `{4}`. -/
def T5 : ClusterTree 5 where
  parent := ![some 2, some 2, some 3, none, none]
  rank := fun x => x.val
  rank_lt := by decide
  sep := ![{2, 3}, {2}, {3}, ∅, ∅]
  sep_eq_empty := by decide
  sep_subset := by decide

/-- Five functions of Boolean assignments: `2` if `S₀ ∧ S₃`, `3` if `S₁ ∧ S₂`, `1/2` if `S₂`, `5`
if `S₄` (else `1`), and the constant `7`. -/
def w5 : Fin 5 → (Fin 5 → Bool) → ℚ :=
  ![fun S => if S 0 && S 3 then 2 else 1, fun S => if S 1 && S 2 then 3 else 1,
    fun S => if S 2 then 1 / 2 else 1, fun S => if S 4 then 5 else 1, fun _ => 7]

/-- The functions are assigned to the nodes `0`, `1`, `2`, `4` and the root. -/
def home5 : Fin 5 → Option (Fin 5) := ![some 0, some 1, some 2, some 4, none]

/-- No restriction. -/
def admAll : Fin 5 → (Fin 5 → Bool) → Bool := fun _ _ => true

/-- At node `1`, forbid `S₁ ∧ S₂`. -/
def adm1 : Fin 5 → (Fin 5 → Bool) → Bool := fun x S => if x = 1 then !(S 1 && S 2) else true

/-- The all-true assignment. -/
def allT : Fin 5 → Bool := fun _ => true

/-- The all-false assignment. -/
def allF : Fin 5 → Bool := fun _ => false

/-- The assignment `true, false, true, true, false`. -/
def mixS : Fin 5 → Bool := ![true, false, true, true, false]

-- Extensions of an assignment.
example : (ext ({0, 1} : Finset (Fin 5)) allF).card = 4 := by decide
example : Function.update allF 0 true ∈ ext ({0} : Finset (Fin 5)) allF := by decide
example : allT ∉ ext ({0} : Finset (Fin 5)) allF := by decide
example : ext (∅ : Finset (Fin 5)) mixS = {mixS} := by decide

-- Bags, children, roots and subtrees.
example : T5.bag 0 = {0, 2, 3} := by decide
example : T5.bag 1 = {1, 2} := by decide
example : T5.bag 3 = {3} := by decide
example : T5.bagOf none = ∅ := by decide
example : T5.bagOf (some 2) = {2, 3} := by decide
example : T5.children 2 = {0, 1} := by decide
example : T5.children 3 = {2} := by decide
example : T5.children 0 = ∅ := by decide
example : T5.roots = {3, 4} := by decide
example : T5.subtree 3 = {0, 1, 2, 3} := by decide +kernel
example : T5.subtree 2 = {0, 1, 2} := by decide +kernel
example : T5.subtree 4 = {4} := by decide +kernel
example : T5.subtree 0 = {0} := by decide +kernel

-- The functions at the nodes.
example : homeCount home5 (some 0) = 1 := by decide
example : homeCount home5 (some 3) = 0 := by decide
example : homeCount home5 none = 1 := by decide
example : localWeight w5 home5 none allF = 7 := by decide +kernel
example : localWeight w5 home5 (some 0) allT = 2 := by decide +kernel
example : localWeight w5 home5 (some 0) mixS = 2 := by decide +kernel
example : localWeight w5 home5 (some 3) allT = 1 := by decide +kernel
example : gatedWeight w5 home5 adm1 1 allT = 0 := by decide +kernel
example : gatedWeight w5 home5 adm1 1 mixS = 1 := by decide +kernel
example : gatedWeight w5 home5 adm1 2 allT = 1 / 2 := by decide +kernel
example : gatedWeight w5 home5 admAll 1 allT = 3 := by decide +kernel

-- Messages: `m₀ = 2 + [S₃]`, `m₁ = 2 + 2 [S₂]`, `m₂ = 8` or `12` as `S₃` is false or true.
example : T5.message w5 home5 admAll 0 allT = 3 := by decide +kernel
example : T5.message w5 home5 admAll 0 allF = 2 := by decide +kernel
example : T5.message w5 home5 admAll 1 allT = 4 := by decide +kernel
example : T5.message w5 home5 admAll 2 allF = 8 := by decide +kernel
example : T5.message w5 home5 admAll 2 allT = 12 := by decide +kernel
example : T5.message w5 home5 admAll 3 allF = 20 := by decide +kernel
example : T5.message w5 home5 admAll 4 allF = 6 := by decide +kernel
example : T5.message w5 home5 adm1 1 allT = 1 := by decide +kernel
example : T5.message w5 home5 adm1 2 allF = 5 := by decide +kernel
example : T5.message w5 home5 adm1 2 allT = 15 / 2 := by decide +kernel

-- The root value is the partition function `840` (and `525` under `adm1`), at every assignment.
example : T5.rootValue w5 home5 admAll allT = 840 := by decide +kernel
example : T5.rootValue w5 home5 admAll mixS = 840 := by decide +kernel
example : (∑ S : Fin 5 → Bool, ∏ i, w5 i S) = 840 := by decide +kernel
example : T5.rootValue w5 home5 adm1 allF = 525 := by decide +kernel
example : (∑ S : Fin 5 → Bool, if ∀ x, adm1 x S = true then ∏ i, w5 i S else 0) = 525 := by
  decide +kernel

-- Choice probabilities and backtracking probabilities.
example : T5.choiceProb w5 home5 admAll 2 allT = 1 / 2 := by decide +kernel
example : T5.choiceProb w5 home5 admAll 0 allT = 2 / 3 := by decide +kernel
example : T5.choiceProb w5 home5 admAll 4 allF = 1 / 6 := by decide +kernel
example : (∑ a, T5.choiceProb w5 home5 admAll 2 (Function.update allT 2 a)) = 1 := by
  decide +kernel
example : (∑ a, T5.choiceProb w5 home5 adm1 1 (Function.update allT 1 a)) = 1 := by
  decide +kernel
example : T5.backtrackProb w5 home5 admAll allT = 1 / 8 := by decide +kernel
example : T5.backtrackProb w5 home5 admAll allF = 1 / 120 := by decide +kernel
example : T5.backtrackProb w5 home5 admAll mixS = 1 / 120 := by decide +kernel
example : T5.backtrackProb w5 home5 adm1 allT = 0 := by decide +kernel
example : T5.backtrackProb w5 home5 adm1 allF = 1 / 75 := by decide +kernel
example : (∑ S : Fin 5 → Bool, T5.backtrackProb w5 home5 admAll S) = 1 := by decide +kernel

-- Table entries and costs: `8 + 4 + 12 + 2 + 2 + 3 = 31`, and `14` per sample.
example : T5.entryCount admAll 0 = 8 := by decide +kernel
example : T5.entryCount admAll 1 = 4 := by decide +kernel
example : T5.entryCount admAll 4 = 2 := by decide +kernel
example : T5.entryCount adm1 1 = 3 := by decide +kernel
example : T5.precomputationCost home5 admAll = 31 := by decide +kernel
example : T5.precomputationCost home5 adm1 = 30 := by decide +kernel
example : T5.sampleCost Bool home5 = 14 := by decide +kernel

/-! ### Elimination forms of tree decompositions -/

/-- The path hypergraph `{0, 1}, {1, 2}, {2, 3}` on four positions. -/
def pathH : Set (Finset (Fin 4)) := {{0, 1}, {1, 2}, {2, 3}}

/-- The path decomposition with bags `{0, 1}`, `{1, 2}`, `{2, 3}`, numbered from the leaf. -/
def pathD : TreeDecomposition 4 pathH where
  m := 3
  parent := ![some 1, some 2, none]
  parent_gt := by decide
  bag := ![{0, 1}, {1, 2}, {2, 3}]
  cover := by decide
  connected := by decide
  hyperedge := by
    intro e he
    simp only [pathH, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩

example : (pathD.topNode 0).val = 0 := by decide +kernel
example : (pathD.topNode 1).val = 1 := by decide +kernel
example : (pathD.topNode 3).val = 2 := by decide +kernel
example : pathD.elimRank 1 = 5 := by decide +kernel
example : pathD.elimRank 3 = 11 := by decide +kernel
example : pathD.normalize.parent = ![some 1, some 2, some 3, none] := by decide +kernel
example : pathD.normalize.sep = ![{1}, {2}, {3}, ∅] := by decide +kernel
example : pathD.normalize.bag 1 = {1, 2} := by decide +kernel
example : pathD.normalize.rank 2 = 10 := by decide +kernel
example : pathD.normHome {1, 2} = some 1 := by decide +kernel
example : pathD.normHome {2, 3} = some 2 := by decide +kernel
example : pathD.normHome ∅ = none := by decide +kernel
example : pathD.width = 1 := by decide +kernel
example : pathD.HasWidthAtMost 1 := by unfold TreeDecomposition.HasWidthAtMost; decide
example : ¬ pathD.HasWidthAtMost 0 := by unfold TreeDecomposition.HasWidthAtMost; decide

/-- The hypergraph with the single hyperedge `{0, 1, 2}`. -/
def triH : Set (Finset (Fin 3)) := {{0, 1, 2}}

/-- The one-bag decomposition of `triH`. -/
def triD : TreeDecomposition 3 triH where
  m := 1
  parent := fun _ => none
  parent_gt := by decide
  bag := fun _ => {0, 1, 2}
  cover := by decide
  connected := by decide
  hyperedge := by
    intro e he
    rw [triH, Set.mem_singleton_iff] at he
    exact ⟨0, by rw [he]⟩

-- Positions with the same top node are chained by position.
example : triD.normalize.parent = ![some 1, some 2, none] := by decide +kernel
example : triD.normalize.sep = ![{1, 2}, {2}, ∅] := by decide +kernel
example : triD.normHome {0, 1, 2} = some 0 := by decide +kernel
example : triD.normHome {1, 2} = some 1 := by decide +kernel
example : triD.width = 2 := by decide +kernel

/-- The hypergraph `{0, 1}, {0, 2}`. -/
def forkH : Set (Finset (Fin 3)) := {{0, 1}, {0, 2}}

/-- The decomposition with bags `{0, 1}` and `{0, 2}` below the bag `{0}`. -/
def forkD : TreeDecomposition 3 forkH where
  m := 3
  parent := ![some 2, some 2, none]
  parent_gt := by decide
  bag := ![{0, 1}, {0, 2}, {0}]
  cover := by decide
  connected := by decide
  hyperedge := by
    intro e he
    simp only [forkH, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

example : (forkD.topNode 0).val = 2 := by decide +kernel
example : (forkD.topNode 2).val = 1 := by decide +kernel
example : forkD.elimRank 0 = 6 := by decide +kernel
example : forkD.normalize.parent = ![none, some 0, some 0] := by decide +kernel
example : forkD.normalize.sep = ![∅, {0}, {0}] := by decide +kernel
example : forkD.normHome {0, 2} = some 2 := by decide +kernel

-- The fields of a cluster tree.
example (T : ClusterTree 3) (x p : Fin 3) (h : T.parent x = some p) : T.rank x < T.rank p :=
  T.rank_lt x p h
example (T : ClusterTree 3) (x : Fin 3) (h : T.parent x = none) : T.sep x = ∅ :=
  T.sep_eq_empty x h
example (T : ClusterTree 3) (x p : Fin 3) (h : T.parent x = some p) :
    T.sep x ⊆ insert p (T.sep p) :=
  T.sep_subset x p h

-- The fields of a tree decomposition.
example (D : TreeDecomposition 3 forkH) : ∃ t, ({0, 2} : Finset (Fin 3)) ⊆ D.bag t :=
  D.hyperedge _ (by simp [forkH])
example (D : TreeDecomposition 3 forkH) : ∃ t, (1 : Fin 3) ∈ D.bag t := D.cover 1
example (D : TreeDecomposition 3 forkH) (t t' : Fin D.m) (h : (0 : Fin 3) ∈ D.bag t)
    (h' : (0 : Fin 3) ∈ D.bag t') (ht : ∀ p, D.parent t = some p → (0 : Fin 3) ∉ D.bag p)
    (ht' : ∀ p, D.parent t' = some p → (0 : Fin 3) ∉ D.bag p) : t = t' :=
  D.connected 0 t t' h h' ht ht'
example (D : TreeDecomposition 3 forkH) (t p : Fin D.m) (h : D.parent t = some p) : t < p :=
  D.parent_gt t p h

/-! ### The design model -/

open Nucleotide

-- Canonical pairs, purines and GC.
example : (univ.filter fun p : Nucleotide × Nucleotide => IsCanonical p.1 p.2) =
    {(A, U), (U, A), (G, C), (C, G), (G, U), (U, G)} := by decide
example : (univ.filter IsPurine) = {A, G} := by decide
example : (univ.filter IsGC) = {G, C} := by decide

/-- The hairpin structure `{(0, 3), (1, 2)}` on four positions. -/
def R4 : Fin 1 → Finset (Fin 4 × Fin 4) := ![{(0, 3), (1, 2)}]

example : IsValidDesign R4 ![G, G, C, C] := by decide
example : IsValidDesign R4 ![G, U, G, U] := by decide
example : IsValidDesign R4 ![A, A, U, U] := by decide
example : ¬ IsValidDesign R4 ![A, G, C, C] := by decide
example : ¬ IsValidDesign R4 ![G, A, C, C] := by decide
example : ¬ IsValidDesign R4 ![C, A, U, A] := by decide

-- Stacks.
example : stackPairs ({(0, 5), (1, 4), (2, 3)} : Finset (Fin 6 × Fin 6)) =
    {((0, 5), (1, 4)), ((1, 4), (2, 3))} := by decide
example : stackPairs ({(0, 5), (2, 3)} : Finset (Fin 6 × Fin 6)) = ∅ := by decide
example : stackPairs ({(0, 4), (1, 2)} : Finset (Fin 6 × Fin 6)) = ∅ := by decide
example : stackPairs ({(0, 4), (1, 3)} : Finset (Fin 6 × Fin 6)) = {((0, 4), (1, 3))} := by
  decide
example : stackPairs (R4 0) = {((0, 3), (1, 2))} := by decide
-- Adjacent right ends alone do not make a stack.
example : stackPairs ({(0, 5), (2, 4)} : Finset (Fin 6 × Fin 6)) = ∅ := by decide

/-- A code of the nucleotides. -/
def code : Nucleotide → ℝ
  | A => 0
  | C => 1
  | G => 2
  | U => 3

/-- A stacking table that tells its four arguments apart. -/
noncomputable def ΔGc (a b c d : Nucleotide) : ℝ := code a + 4 * code b + 16 * code c + 64 * code d

-- The GC feature and the stacking energy.
example : (gcFeature : Feature 4).value ![G, A, C, U] = 2 := by
  change ∑ i : Fin 4, (if IsGC (![G, A, C, U] i) then (1 : ℝ) else 0) = 2
  rw [Fin.sum_univ_four]
  simp [IsGC]
  norm_num
example : (gcFeature : Feature 4).value ![A, U, U, A] = 0 := by
  change ∑ i : Fin 4, (if IsGC (![A, U, U, A] i) then (1 : ℝ) else 0) = 0
  rw [Fin.sum_univ_four]
  simp [IsGC]
example : (gcFeature : Feature 4).contribution (2 : Fin 4) =
    ⟨{2}, fun S => if IsGC (S 2) then 1 else 0⟩ := rfl
example : (stackFeature ΔGc (R4 0)).value ![G, A, U, C] = 198 := by
  have h : stackPairs (R4 0) = {((0, 3), (1, 2))} := by decide
  change ∑ s : (stackPairs (R4 0) : Type), ΔGc (![G, A, U, C] s.1.1.1) (![G, A, U, C] s.1.1.2)
    (![G, A, U, C] s.1.2.1) (![G, A, U, C] s.1.2.2) = 198
  rw [Finset.sum_coe_sort (stackPairs (R4 0))
    (fun s => ΔGc (![G, A, U, C] s.1.1) (![G, A, U, C] s.1.2) (![G, A, U, C] s.2.1)
      (![G, A, U, C] s.2.2)), h, Finset.sum_singleton]
  norm_num [ΔGc, code]
example : ((stackFeature ΔGc (R4 0)).contribution ⟨((0, 3), (1, 2)), by decide⟩).dep =
    {0, 1, 2, 3} := by decide
example : stackingModel ΔGc R4 0 = gcFeature := rfl
example : stackingModel ΔGc R4 1 = stackFeature ΔGc (R4 0) := rfl

-- Locality.
example : (gcFeature : Feature 4).IsLocal := by
  intro i S₁ S₂ h
  change (if IsGC (S₁ i) then (1 : ℝ) else 0) = if IsGC (S₂ i) then 1 else 0
  rw [h i (Finset.mem_coe.mpr (Finset.mem_singleton_self _))]
example : ¬ (⟨∅, fun S => if S 0 = A then 1 else 0⟩ : Contribution 1).IsLocal := by
  intro h
  have := @h (fun _ => A) (fun _ => C) (by simp)
  simp at this
example : ¬ ({ ι := Fin 2, contribution := ![⟨{0}, fun S => if S 0 = A then (1 : ℝ) else 0⟩,
    ⟨∅, fun S => if S 0 = A then (1 : ℝ) else 0⟩] } : Feature 1).IsLocal := by
  intro h
  have := @h 1 (fun _ => A) (fun _ => C) (by simp)
  simp at this
example : ({ ι := Fin 1, contribution := ![⟨{0}, fun S => if S 0 = A then (1 : ℝ) else 0⟩] } :
    Feature 1).IsLocal := by
  intro j S₁ S₂ h
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  change (if S₁ 0 = A then (1 : ℝ) else 0) = if S₂ 0 = A then 1 else 0
  rw [h 0 (by simp)]

-- The dependency hypergraph of the hairpin in the stacking model.
example : ({0, 3} : Finset (Fin 4)) ∈ dependencyHypergraph R4 (stackingModel ΔGc R4) :=
  Or.inl ⟨0, (0, 3), by decide, rfl⟩
example : ({0, 1, 2, 3} : Finset (Fin 4)) ∈ dependencyHypergraph R4 (stackingModel ΔGc R4) :=
  Or.inr ⟨1, ⟨((0, 3), (1, 2)), by decide⟩, by decide⟩
example : ({2} : Finset (Fin 4)) ∈ dependencyHypergraph R4 (stackingModel ΔGc R4) :=
  Or.inr ⟨0, (2 : Fin 4), rfl⟩

/-- The hairpin on five positions, the last one unpaired. -/
def R5 : Fin 1 → Finset (Fin 5 × Fin 5) := ![{(0, 3), (1, 2)}]

/-- A decomposition of the dependency hypergraph of `R5` in the stacking model: the bag
`{0, 1, 2, 3}` and the bag `{4}`. -/
def D5 : TreeDecomposition 5 (dependencyHypergraph R5 (stackingModel ΔGc R5)) where
  m := 2
  parent := ![some 1, none]
  parent_gt := by decide
  bag := ![{0, 1, 2, 3}, {4}]
  cover := by decide
  connected := by decide
  hyperedge := by
    rintro e (⟨ℓ, p, hp, rfl⟩ | ⟨ℓ, j, rfl⟩)
    · have hℓ : ℓ = 0 := Subsingleton.elim _ _
      subst hℓ
      have : p ∈ ({(0, 3), (1, 2)} : Finset (Fin 5 × Fin 5)) := hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> exact ⟨0, by decide⟩
    · refine Fin.cases ?_ (fun ℓ' => ?_) ℓ j
      · intro i
        change ∃ t, ({i} : Finset (Fin 5)) ⊆ ![{0, 1, 2, 3}, {4}] t
        fin_cases i
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
      · intro s
        have hℓ : ℓ' = 0 := Subsingleton.elim _ _
        subst hℓ
        obtain ⟨s, hs⟩ := s
        have h : stackPairs (R5 0) = {((0, 3), (1, 2))} := by decide
        change s ∈ stackPairs (R5 0) at hs
        rw [h, Finset.mem_singleton] at hs
        subst hs
        exact ⟨0, fun x hx => hx⟩

example : D5.normalize.parent = ![some 1, some 2, some 3, none, none] := by decide +kernel
example : D5.normalize.sep = ![{1, 2, 3}, {2, 3}, {3}, ∅, ∅] := by decide +kernel
example : designDep (R := R5) (F := stackingModel ΔGc R5) (.inl ⟨0, ⟨(1, 2), by decide⟩⟩) =
    {1, 2} := rfl
example : designHome D5 (.inl ⟨0, ⟨(1, 2), by decide⟩⟩) = some 1 := by decide +kernel
example : designHome D5 (.inr ⟨0, (4 : Fin 5)⟩) = some 4 := by decide +kernel
example : designHome D5 (.inr ⟨1, ⟨((0, 3), (1, 2)), by decide⟩⟩) = some 0 := by
  decide +kernel

-- The design functions.
example : designWeight (R := R5) (F := stackingModel ΔGc R5) (fun _ => 2)
    (.inl ⟨0, ⟨(0, 3), by decide⟩⟩) ![G, G, C, C, A] = 1 := by
  simp [designWeight, IsCanonical]
example : designWeight (R := R5) (F := stackingModel ΔGc R5) (fun _ => 2)
    (.inl ⟨0, ⟨(0, 3), by decide⟩⟩) ![A, G, C, C, A] = 0 := by
  simp [designWeight, IsCanonical]
example : designWeight (R := R5) (F := stackingModel ΔGc R5) ![2, 3]
    (.inr ⟨0, (1 : Fin 5)⟩) ![A, G, C, C, A] = 1 / 2 := by
  simp [designWeight, stackingModel, gcFeature, IsGC, Real.rpow_neg_one]
example : designWeight (R := R5) (F := stackingModel ΔGc R5) ![2, 3]
    (.inr ⟨0, (0 : Fin 5)⟩) ![A, G, C, C, A] = 1 := by
  simp [designWeight, stackingModel, gcFeature, IsGC]

-- Base pairs, purine parity and cc-validity on the hairpin: components `{0, 3}` and `{1, 2}`.
example : PairRel R4 0 3 := by decide
example : PairRel R4 3 0 := by decide
example : PairRel R4 2 1 := by decide
example : ¬ PairRel R4 0 1 := by decide
example : ¬ PairRel R4 0 0 := by decide

/-- The sides of the 2-colouring of the hairpin. -/
def side4 : Fin 4 → Bool := ![false, false, true, true]

/-- Component labels of the hairpin. -/
def comp4 : Fin 4 → Fin 4 := ![0, 1, 1, 0]

example : purineParity side4 ![G, G, C, C] 0 = true := by decide
example : purineParity side4 ![G, G, C, C] 3 = true := by decide
example : purineParity side4 ![G, A, C, A] 3 = false := by decide
example : IsCCValidOn side4 comp4 univ ![G, G, C, C] := by decide
example : IsCCValidOn side4 comp4 univ ![A, G, C, U] := by decide
-- cc-valid but not a valid design: `A` facing `C` in the pair `(1, 2)`.
example : IsCCValidOn side4 comp4 univ ![A, A, C, U] := by decide
example : ¬ IsValidDesign R4 ![A, A, C, U] := by decide
example : ¬ IsCCValidOn side4 comp4 univ ![G, G, C, A] := by decide
example : IsCCValidOn side4 comp4 {0, 1} ![G, G, C, A] := by decide
example : ¬ IsCCValidOn side4 comp4 univ ![G, C, C, C] := by decide
-- Purines on different sides in the two components: cc-valid only with the component labels.
example : IsCCValidOn side4 comp4 univ ![A, C, A, U] := by decide
example : ¬ IsCCValidOn side4 (fun _ => 0) univ ![A, C, A, U] := by decide

/-- The one-bag decomposition of the hairpin in the stacking model. -/
def D4 : TreeDecomposition 4 (dependencyHypergraph R4 (stackingModel ΔGc R4)) where
  m := 1
  parent := fun _ => none
  parent_gt := by decide
  bag := fun _ => univ
  cover := by decide
  connected := by decide
  hyperedge := fun _ _ => ⟨0, subset_univ _⟩

example : ccAdm D4.normalize side4 comp4 0 ![G, G, C, C] = true := by decide +kernel
example : ccAdm D4.normalize side4 comp4 0 ![G, G, C, A] = false := by decide +kernel
example : ccAdm D4.normalize side4 comp4 2 ![G, G, C, A] = true := by decide +kernel
example : ccAdm D4.normalize side4 comp4 3 ![G, G, C, A] = true := by decide +kernel
-- Two components in the full bag: `2 ^ 2 · 2 ^ 4 = 64` of the `256` assignments.
example : D4.normalize.entryCount (ccAdm D4.normalize side4 comp4) 0 = 64 := by decide +kernel
example : D4.normalize.entryCount (σ := Nucleotide) (fun _ _ => true) 0 = 256 := by
  decide +kernel
example : D4.normalize.entryCount (ccAdm D4.normalize side4 comp4) 1 = 32 := by decide +kernel

/-! ### A one-position model: GC content only -/

/-- No structures. -/
def R0 : Fin 0 → Finset (Fin 1 × Fin 1) := fun ℓ => ℓ.elim0

/-- The single feature: the GC content. -/
def F1 : Fin 1 → Feature 1 := fun _ => gcFeature

private theorem sum_one_position (f : (Fin 1 → Nucleotide) → ℝ) :
    ∑ S, f S = f (fun _ => A) + f (fun _ => C) + f (fun _ => G) + f (fun _ => U) := by
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Nucleotide) f (fun a => f fun _ => a)
    fun S => congrArg f (funext fun i => by rw [Subsingleton.elim i default]; rfl)]
  change ∑ a ∈ ({A, C, G, U} : Finset Nucleotide), f (fun _ => a) = _
  simp [Finset.sum_insert, add_assoc]

private theorem valid_R0 (S : Fin 1 → Nucleotide) : IsValidDesign R0 S := fun ℓ => ℓ.elim0

private theorem gc1 (S : Fin 1 → Nucleotide) :
    (gcFeature : Feature 1).value S = if IsGC (S 0) then 1 else 0 := by
  change ∑ i : Fin 1, (if IsGC (S i) then (1 : ℝ) else 0) = _
  rw [Fin.sum_univ_one]

example : boltzmannWeight F1 (fun _ => 2) (fun _ => G) = 1 / 2 := by
  simp [boltzmannWeight, F1, gc1, IsGC, Real.rpow_neg_one]
example : boltzmannWeight F1 (fun _ => 2) (fun _ => A) = 1 := by
  simp [boltzmannWeight, F1, gc1, IsGC]

private theorem Z_R0 : partitionFunction R0 F1 (fun _ => 2) = 3 := by
  unfold partitionFunction
  rw [Finset.filter_true_of_mem fun S _ => valid_R0 S, sum_one_position]
  simp [boltzmannWeight, F1, gc1, IsGC, Real.rpow_neg_one]
  norm_num

example : partitionFunction R0 F1 (fun _ => 2) = 3 := Z_R0
example : designProb R0 F1 (fun _ => 2) (fun _ => G) = 1 / 6 := by
  simp only [designProb, valid_R0, ↓reduceIte, Z_R0]
  simp [boltzmannWeight, F1, gc1, IsGC, Real.rpow_neg_one]
  norm_num
example : designProb R0 F1 (fun _ => 2) (fun _ => U) = 1 / 3 := by
  simp only [designProb, valid_R0, ↓reduceIte, Z_R0]
  simp [boltzmannWeight, F1, gc1, IsGC]
/-- The pair `(0, 0)` on one position: no sequence is a valid design. -/
def R00 : Fin 1 → Finset (Fin 1 × Fin 1) := ![{(0, 0)}]

example : partitionFunction R00 (fun _ => gcFeature) (fun _ => 2) = 0 := by
  unfold partitionFunction
  rw [Finset.filter_false_of_mem fun S _ => by
    simp only [IsValidDesign]
    intro h
    have := h 0 (0, 0) (by simp [R00])
    revert this
    cases S 0 <;> decide, Finset.sum_empty]
example : designProb R4 (fun _ => gcFeature) (fun _ => 2) ![A, G, C, C] = 0 := by
  simp [designProb, show ¬ IsValidDesign R4 ![A, G, C, C] by decide]

private theorem E_R0 : expectedFeature R0 F1 (fun _ => 2) 0 = 1 / 3 := by
  unfold expectedFeature
  rw [sum_one_position]
  simp only [designProb, valid_R0, ↓reduceIte, Z_R0]
  simp [boltzmannWeight, F1, gc1, IsGC, Real.rpow_neg_one]
  norm_num

example : expectedFeature R0 F1 (fun _ => 2) 0 = 1 / 3 := E_R0
example : featureVariance R0 F1 (fun _ => 2) 0 = 2 / 9 := by
  unfold featureVariance
  rw [E_R0, sum_one_position]
  simp only [designProb, valid_R0, ↓reduceIte, Z_R0]
  simp [boltzmannWeight, F1, gc1, IsGC, Real.rpow_neg_one]
  norm_num
example : calibrationObjective R0 F1 (fun _ => 5) (fun _ => 0) = Real.log 4 := by
  unfold calibrationObjective partitionFunction
  rw [Finset.filter_true_of_mem fun S _ => valid_R0 S, sum_one_position]
  simp [boltzmannWeight, F1, gc1, IsGC, Real.rpow_neg_one]
  norm_num
example : calibrationObjective R0 F1 (fun _ => 5) (fun _ => 1) =
    Real.log (2 + 2 * Real.exp (-1)) + 5 := by
  unfold calibrationObjective partitionFunction
  rw [Finset.filter_true_of_mem fun S _ => valid_R0 S, sum_one_position]
  simp [boltzmannWeight, F1, gc1, IsGC, Real.rpow_def_of_pos (Real.exp_pos _)]
  ring_nf

example : WithinTolerance F1 (fun _ => 1) 0 (fun _ => G) := by
  intro ℓ
  simp [F1, gc1, IsGC]
example : ¬ WithinTolerance F1 (fun _ => 1) (1 / 2) (fun _ => A) := by
  intro h
  have := h 0
  simp [F1, gc1, IsGC] at this
  norm_num at this
example : WithinTolerance F1 (fun _ => 1) 1 (fun _ => A) := by
  intro ℓ
  simp [F1, gc1, IsGC]
example : WithinTolerance F1 (fun _ => 2) (1 / 2) (fun _ => G) := by
  intro ℓ
  simp [F1, gc1, IsGC]
  norm_num
example : ¬ WithinTolerance F1 (fun _ => 2) (1 / 3) (fun _ => G) := by
  intro h
  have := h 0
  simp [F1, gc1, IsGC] at this
  norm_num at this

-- A negative target, as for free energies: the window is `[E⋆ (1 + ε), E⋆ (1 − ε)]`.
example : WithinTolerance F1 (fun _ => -1) 1 (fun _ => A) := by
  intro ℓ
  simp [F1, gc1, IsGC]
example : ¬ WithinTolerance F1 (fun _ => -1) (1 / 2) (fun _ => A) := by
  intro h
  have := h 0
  simp [F1, gc1, IsGC] at this
  norm_num at this
-- A value above the target, and a deviation of `2`.
example : ¬ WithinTolerance F1 (fun _ => 1 / 2) (1 / 2) (fun _ => G) := by
  intro h
  have := h 0
  simp [F1, gc1, IsGC] at this
  norm_num at this
example : WithinTolerance F1 (fun _ => 3) (2 / 3) (fun _ => G) := by
  intro ℓ
  simp [F1, gc1, IsGC]
  norm_num

/-- Two features, both the GC content. -/
def F2 : Fin 2 → Feature 1 := fun _ => gcFeature

-- Every feature must be within tolerance: the second target is missed.
example : ¬ WithinTolerance F2 ![1, 2] 0 (fun _ => G) := by
  intro h
  have := h 1
  simp [F2, gc1, IsGC] at this
  norm_num at this

end Cslib.Bioinformatics.RNA.MultiTargetDesign
