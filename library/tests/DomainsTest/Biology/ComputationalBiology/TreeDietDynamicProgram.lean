/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.TreeDietDynamicProgram

/-!
# Tests for the tree-diet coloring dynamic program

Three instances exercising the diet characterization, the decomposition, coloring,
solution, dynamic-program and complexity conclusions. A two-bag boundary instance of width
one over two vertices with a single edge, of maximum child count one and target width zero,
with optimum zero. A triangle instance of width two over three vertices with three edges,
of maximum child count one and target width one, with positive optimum one where some diets
are suboptimal. A branching four-bag instance of width two and target width one over three
vertices with a single edge, whose second bag has two children and whose optimum is one,
with suboptimal diets.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock
FPT algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17:8 (2022),
Definition 1, Proposition 1, Lemma 1, Theorems 6 and 7, and Corollary 1,
https://doi.org/10.1186/s13015-022-00213-z.
-/

set_option linter.privateModule false

namespace DomainsTest.Biology.TreeDiet

open Domains.Biology.ComputationalBiology.TreeDiet
open WantedExt.Biology.TreeDietWanted

private def testParent : Fin 2 → Fin 2 := fun i => if i = 0 then 0 else 0

private def testBag : Fin 2 → Finset (Fin 2) := fun i => if i = 0 then ∅ else {0, 1}

private def testTree : RootedBagTree (Fin 2) :=
  { n := 1
    parent := testParent
    parent_zero := by simp [testParent]
    parent_lt := by decide
    bag := testBag }

private def testGraph : SimpleGraph (Fin 2) := SimpleGraph.completeGraph (Fin 2)

private instance : DecidableRel testGraph.Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y))

private def testCol : Fin (testTree.n + 1) → Fin 2 → Color :=
  fun i v => if i.val = 1 then (if v = 0 then .green else .orange) else .red

private theorem test_hT : testTree.IsTreeDecompositionOf testGraph := by decide

private theorem test_hroot : testTree.bag 0 = ∅ := by decide

private theorem test_hwidth : testTree.width = 1 := by decide

private theorem test_htarget : 0 < 1 := by decide

private theorem test_hdegree : 1 = Finset.univ.sup
    (fun i : Fin (testTree.n + 1) => (testTree.children i).card) := by decide

private theorem test_hpositive : 1 ≤ 1 := le_rfl

private theorem test_main :
    (∀ b : Fin (testTree.n + 1) → Finset (Fin 2),
      testTree.IsDTreeDiet (1 - 0) b ↔
        testTree.IsTreeDiet b ∧ ∀ i, (b i).card ≤ 0 + 1) ∧
    (∀ b : Fin (testTree.n + 1) → Finset (Fin 2), testTree.IsTreeDiet b →
      (testTree.withBags b).IsTreeDecompositionOf
        (testGraph.deleteEdges ((testTree.withBags b).lostEdges testGraph : Set (Sym2 (Fin 2))))) ∧
    (∀ b : Fin (testTree.n + 1) → Finset (Fin 2), testTree.IsDTreeDiet (1 - 0) b →
      ∃ col : Fin (testTree.n + 1) → Fin 2 → Color,
        testTree.IsValidColoring col ∧ testTree.greenBag col = b ∧
          ∀ i, (testTree.greenBag col i).card ≤ 0 + 1) ∧
    (∀ col : Fin (testTree.n + 1) → Fin 2 → Color,
      testTree.IsValidColoring col → (∀ i, (testTree.greenBag col i).card ≤ 0 + 1) →
      testTree.IsDTreeDiet (1 - 0) (testTree.greenBag col) ∧
        (testTree.IsTreeDietSolution testGraph (1 - 0) (testTree.greenBag col) ↔
          ∀ col' : Fin (testTree.n + 1) → Fin 2 → Color,
            testTree.IsValidColoring col' → (∀ i, (testTree.greenBag col' i).card ≤ 0 + 1) →
              (testTree.realizableEdges testGraph col').card ≤
                (testTree.realizableEdges testGraph col).card)) ∧
    (∃ col : Fin (testTree.n + 1) → Fin 2 → Color,
      testTree.IsValidColoring col ∧ (∀ i, (testTree.greenBag col i).card ≤ 0 + 1) ∧
        testTree.IsTreeDietSolution testGraph (1 - 0) (testTree.greenBag col) ∧
          testTree.dp testGraph 0 0 (fun _ => .red) =
            ((testTree.realizableEdges testGraph col).card : WithBot ℕ)) ∧
    testTree.dpWork ≤ 6 * 1 ^ (1 + 2) * 6 ^ 1 * (testTree.n + 1) ∧
    testTree.dpCells ≤ 3 * 3 ^ 1 * (testTree.n + 1) ∧
    ((∀ i, (testTree.children i).card ≤ 2) → testTree.dpWork ≤ 24 * 12 ^ 1 * (testTree.n + 1)) :=
  treeDiet_coloring_dynamicProgram testTree testGraph 1 0 1
    test_hT test_hroot test_hwidth test_htarget test_hdegree test_hpositive

-- Empty bags form a diet: bags have at most one vertex.
example : testTree.IsDTreeDiet (1 - 0) (fun _ => ∅) := by
  have h := test_main.1 (fun _ => ∅)
  have hrhs : testTree.IsTreeDiet (fun _ => ∅) ∧
      ∀ i, ((fun _ : Fin (testTree.n + 1) => (∅ : Finset (Fin 2))) i).card ≤ 0 + 1 := by
    decide
  exact h.mpr hrhs
-- Full bags do not: the second bag has two vertices.
example : ¬ testTree.IsDTreeDiet (1 - 0) testTree.bag := by
  intro hdiet
  have h := (test_main.1 testTree.bag).mp hdiet
  have hcard : (testTree.bag 1).card = 2 := by decide
  have hle := h.2 1
  omega
-- The empty diet decomposes the graph minus its lost edges.
example : (testTree.withBags (fun _ => ∅)).IsTreeDecompositionOf
    (testGraph.deleteEdges
      (((testTree.withBags (fun _ => ∅)).lostEdges testGraph : Set (Sym2 (Fin 2))))) := by
  have hdiet : testTree.IsTreeDiet (fun _ => ∅) := by decide
  exact test_main.2.1 _ hdiet
-- The empty diet is the green part of a valid coloring with small green bags.
example : ∃ col : Fin (testTree.n + 1) → Fin 2 → Color,
    testTree.IsValidColoring col ∧ testTree.greenBag col = (fun _ => ∅) ∧
      ∀ i, (testTree.greenBag col i).card ≤ 0 + 1 := by
  have hdiet : testTree.IsDTreeDiet (1 - 0) (fun _ => ∅) := by
    have h := test_main.1 (fun _ => ∅)
    have hrhs : testTree.IsTreeDiet (fun _ => ∅) ∧
        ∀ i, ((fun _ : Fin (testTree.n + 1) => (∅ : Finset (Fin 2))) i).card ≤ 0 + 1 := by
      decide
    exact h.mpr hrhs
  exact test_main.2.2.1 _ hdiet
-- A concrete valid coloring with at most one green vertex per bag.
example : testTree.IsValidColoring testCol := by decide
example : (∀ i, (testTree.greenBag testCol i).card ≤ 0 + 1) := by decide
-- Its green bags form a diet.
example : testTree.IsDTreeDiet (1 - 0) (testTree.greenBag testCol) := by
  have hcol : testTree.IsValidColoring testCol := by decide
  have hb : (∀ i, (testTree.greenBag testCol i).card ≤ 0 + 1) := by decide
  exact (test_main.2.2.2.1 testCol hcol hb).1
-- No valid bounded coloring keeps the edge.
example : ∀ col : Fin (testTree.n + 1) → Fin 2 → Color,
    testTree.IsValidColoring col → (∀ i, (testTree.greenBag col i).card ≤ 0 + 1) →
    (testTree.realizableEdges testGraph col).card ≤ 0 := by decide
-- The dynamic program returns the optimum, zero realizable edges.
example : testTree.dp testGraph 0 0 (fun _ => .red) = 0 := by
  obtain ⟨col, hcol, hb, -, hdp⟩ := test_main.2.2.2.2.1
  have hle : (testTree.realizableEdges testGraph col).card ≤ 0 := by
    have hall : ∀ col' : Fin (testTree.n + 1) → Fin 2 → Color,
        testTree.IsValidColoring col' →
          (∀ i, (testTree.greenBag col' i).card ≤ 0 + 1) →
          (testTree.realizableEdges testGraph col').card ≤ 0 := by decide
    exact hall col hcol hb
  have hzero : (testTree.realizableEdges testGraph col).card = 0 := by omega
  rw [hdp, hzero]
  rfl
-- Concrete work and table-size bounds.
example : testTree.dpWork ≤ 72 := by decide
example : testTree.dpCells ≤ 18 := by decide
example : testTree.dpWork ≤ 6 * 1 ^ (1 + 2) * 6 ^ 1 * (testTree.n + 1) :=
  test_main.2.2.2.2.2.1
example : testTree.dpCells ≤ 3 * 3 ^ 1 * (testTree.n + 1) := test_main.2.2.2.2.2.2.1
-- The binary bound applies: every bag has at most two children.
example : testTree.dpWork ≤ 24 * 12 ^ 1 * (testTree.n + 1) := by
  have h2 : (∀ i, (testTree.children i).card ≤ 2) := by decide
  exact test_main.2.2.2.2.2.2.2 h2

-- A triangle instance of width two over three vertices with three edges, reduced to
-- target width one: the optimum keeps one edge, and some diets are suboptimal.
private def triParent : Fin 2 → Fin 2 := fun i => if i = 0 then 0 else 0

private def triBag : Fin 2 → Finset (Fin 3) := fun i => if i = 0 then ∅ else {0, 1, 2}

private def triTree : RootedBagTree (Fin 3) :=
  { n := 1
    parent := triParent
    parent_zero := by simp [triParent]
    parent_lt := by decide
    bag := triBag }

private def triGraph : SimpleGraph (Fin 3) := SimpleGraph.completeGraph (Fin 3)

private instance : DecidableRel triGraph.Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y))

private theorem tri_hT : triTree.IsTreeDecompositionOf triGraph := by decide

private theorem tri_hroot : triTree.bag 0 = ∅ := by decide

private theorem tri_hwidth : triTree.width = 2 := by decide

private theorem tri_htarget : 1 < 2 := by decide

private theorem tri_hdegree : 1 = Finset.univ.sup
    (fun i : Fin (triTree.n + 1) => (triTree.children i).card) := by decide

private theorem tri_hpositive : 1 ≤ 1 := le_rfl

private theorem tri_main :
    (∀ b : Fin (triTree.n + 1) → Finset (Fin 3),
      triTree.IsDTreeDiet (2 - 1) b ↔
        triTree.IsTreeDiet b ∧ ∀ i, (b i).card ≤ 1 + 1) ∧
    (∀ b : Fin (triTree.n + 1) → Finset (Fin 3), triTree.IsTreeDiet b →
      (triTree.withBags b).IsTreeDecompositionOf
        (triGraph.deleteEdges ((triTree.withBags b).lostEdges triGraph : Set (Sym2 (Fin 3))))) ∧
    (∀ b : Fin (triTree.n + 1) → Finset (Fin 3), triTree.IsDTreeDiet (2 - 1) b →
      ∃ col : Fin (triTree.n + 1) → Fin 3 → Color,
        triTree.IsValidColoring col ∧ triTree.greenBag col = b ∧
          ∀ i, (triTree.greenBag col i).card ≤ 1 + 1) ∧
    (∀ col : Fin (triTree.n + 1) → Fin 3 → Color,
      triTree.IsValidColoring col → (∀ i, (triTree.greenBag col i).card ≤ 1 + 1) →
      triTree.IsDTreeDiet (2 - 1) (triTree.greenBag col) ∧
        (triTree.IsTreeDietSolution triGraph (2 - 1) (triTree.greenBag col) ↔
          ∀ col' : Fin (triTree.n + 1) → Fin 3 → Color,
            triTree.IsValidColoring col' → (∀ i, (triTree.greenBag col' i).card ≤ 1 + 1) →
              (triTree.realizableEdges triGraph col').card ≤
                (triTree.realizableEdges triGraph col).card)) ∧
    (∃ col : Fin (triTree.n + 1) → Fin 3 → Color,
      triTree.IsValidColoring col ∧ (∀ i, (triTree.greenBag col i).card ≤ 1 + 1) ∧
        triTree.IsTreeDietSolution triGraph (2 - 1) (triTree.greenBag col) ∧
          triTree.dp triGraph 1 0 (fun _ => .red) =
            ((triTree.realizableEdges triGraph col).card : WithBot ℕ)) ∧
    triTree.dpWork ≤ 6 * 1 ^ (2 + 2) * 6 ^ 2 * (triTree.n + 1) ∧
    triTree.dpCells ≤ 3 * 3 ^ 2 * (triTree.n + 1) ∧
    ((∀ i, (triTree.children i).card ≤ 2) → triTree.dpWork ≤ 24 * 12 ^ 2 * (triTree.n + 1)) :=
  treeDiet_coloring_dynamicProgram triTree triGraph 2 1 1
    tri_hT tri_hroot tri_hwidth tri_htarget tri_hdegree tri_hpositive

private def bTriStar : Fin (triTree.n + 1) → Finset (Fin 3) :=
  fun i => if i = 0 then ∅ else {0, 1}

private def bTriSub : Fin (triTree.n + 1) → Finset (Fin 3) :=
  fun i => if i = 0 then ∅ else {0}

private theorem hbTriStarDiet : triTree.IsDTreeDiet (2 - 1) bTriStar := by decide

private theorem hbTriStarLost :
    ((triTree.withBags bTriStar).lostEdges triGraph).card = 2 := by decide

private theorem hbTriSubDiet : triTree.IsDTreeDiet (2 - 1) bTriSub := by decide

private theorem hbTriSubLost :
    ((triTree.withBags bTriSub).lostEdges triGraph).card = 3 := by decide

-- Every diet loses at least two edges: at most one edge fits in two vertices.
private theorem hubTri : ∀ b, triTree.IsDTreeDiet (2 - 1) b →
    2 ≤ ((triTree.withBags b).lostEdges triGraph).card := by decide

-- The singleton diet is suboptimal: it loses three edges, the optimum two.
example : ¬ triTree.IsTreeDietSolution triGraph (2 - 1) bTriSub := by
  intro h
  have hle := h.2 bTriStar hbTriStarDiet
  rw [hbTriSubLost, hbTriStarLost] at hle
  omega

private def triColStar : Fin (triTree.n + 1) → Fin 3 → Color :=
  fun i v => if i = 0 then .red else (if v = 2 then .orange else .green)

example : triTree.IsValidColoring triColStar := by decide

example : (∀ i, (triTree.greenBag triColStar i).card ≤ 1 + 1) := by decide

example : triTree.greenBag triColStar = bTriStar := by decide

example : (triTree.realizableEdges triGraph triColStar).card = 1 := by decide

-- The dynamic program returns the positive optimum, one realizable edge.
example : triTree.dp triGraph 1 0 (fun _ => .red) = 1 := by
  obtain ⟨col, hcol, hb, hsol, hdp⟩ := tri_main.2.2.2.2.1
  have hge : 2 ≤ ((triTree.greenTree col).lostEdges triGraph).card := hubTri _ hsol.1
  have hle : ((triTree.greenTree col).lostEdges triGraph).card ≤ 2 := by
    have h := hsol.2 bTriStar hbTriStarDiet
    rw [hbTriStarLost] at h
    exact h
  have hpart := (triTree.greenTree col).card_visibleEdges_add_card_lostEdges triGraph
  have hedge : triGraph.edgeFinset.card = 3 := by decide
  have hvis : ((triTree.greenTree col).visibleEdges triGraph).card = 1 := by omega
  have hdp2 : triTree.dp triGraph 1 0 (fun _ => .red) =
      (((triTree.greenTree col).visibleEdges triGraph).card : WithBot ℕ) := hdp
  rw [hdp2, hvis]
  rfl

example : triTree.dpWork ≤ 6 * 1 ^ (2 + 2) * 6 ^ 2 * (triTree.n + 1) :=
  tri_main.2.2.2.2.2.1
example : triTree.dpCells ≤ 3 * 3 ^ 2 * (triTree.n + 1) := tri_main.2.2.2.2.2.2.1
example : triTree.dpWork ≤ 24 * 12 ^ 2 * (triTree.n + 1) := by
  have h2 : (∀ i, (triTree.children i).card ≤ 2) := by decide
  exact tri_main.2.2.2.2.2.2.2 h2

-- A branching instance of width two and target width one over three vertices with a
-- single edge: the second bag has two children, the optimum keeps the edge, and some
-- diets lose it.
private def branchParent : Fin 4 → Fin 4 :=
  fun i => if i = 0 then 0 else if i = 1 then 0 else 1

private def branchBag : Fin 4 → Finset (Fin 3) :=
  fun i => if i = 0 then ∅ else if i = 1 then {0, 1, 2} else if i = 2 then {0, 1} else {1, 2}

private def branchTree : RootedBagTree (Fin 3) :=
  { n := 3
    parent := branchParent
    parent_zero := by simp [branchParent]
    parent_lt := by decide
    bag := branchBag }

private def branchGraph : SimpleGraph (Fin 3) where
  Adj x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
  symm := ⟨fun x y h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨rfl, h01⟩ | ⟨h1, h0⟩
    · exact absurd h01 (by decide)
    · rw [h1] at h0
      exact absurd h0 (by decide)⟩

private instance : DecidableRel branchGraph.Adj :=
  fun x y => inferInstanceAs (Decidable (((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))))

private theorem branch_hT : branchTree.IsTreeDecompositionOf branchGraph := by decide

private theorem branch_hroot : branchTree.bag 0 = ∅ := by decide

private theorem branch_hwidth : branchTree.width = 2 := by decide

private theorem branch_htarget : 1 < 2 := by decide

private theorem branch_hdegree : 2 = Finset.univ.sup
    (fun i : Fin (branchTree.n + 1) => (branchTree.children i).card) := by decide

private theorem branch_hpositive : 1 ≤ 2 := by decide

private theorem branch_main :
    (∀ b : Fin (branchTree.n + 1) → Finset (Fin 3),
      branchTree.IsDTreeDiet (2 - 1) b ↔
        branchTree.IsTreeDiet b ∧ ∀ i, (b i).card ≤ 1 + 1) ∧
    (∀ b : Fin (branchTree.n + 1) → Finset (Fin 3), branchTree.IsTreeDiet b →
      (branchTree.withBags b).IsTreeDecompositionOf
        (branchGraph.deleteEdges
          ((branchTree.withBags b).lostEdges branchGraph : Set (Sym2 (Fin 3))))) ∧
    (∀ b : Fin (branchTree.n + 1) → Finset (Fin 3), branchTree.IsDTreeDiet (2 - 1) b →
      ∃ col : Fin (branchTree.n + 1) → Fin 3 → Color,
        branchTree.IsValidColoring col ∧ branchTree.greenBag col = b ∧
          ∀ i, (branchTree.greenBag col i).card ≤ 1 + 1) ∧
    (∀ col : Fin (branchTree.n + 1) → Fin 3 → Color,
      branchTree.IsValidColoring col → (∀ i, (branchTree.greenBag col i).card ≤ 1 + 1) →
      branchTree.IsDTreeDiet (2 - 1) (branchTree.greenBag col) ∧
        (branchTree.IsTreeDietSolution branchGraph (2 - 1) (branchTree.greenBag col) ↔
          ∀ col' : Fin (branchTree.n + 1) → Fin 3 → Color,
            branchTree.IsValidColoring col' → (∀ i, (branchTree.greenBag col' i).card ≤ 1 + 1) →
              (branchTree.realizableEdges branchGraph col').card ≤
                (branchTree.realizableEdges branchGraph col).card)) ∧
    (∃ col : Fin (branchTree.n + 1) → Fin 3 → Color,
      branchTree.IsValidColoring col ∧ (∀ i, (branchTree.greenBag col i).card ≤ 1 + 1) ∧
        branchTree.IsTreeDietSolution branchGraph (2 - 1) (branchTree.greenBag col) ∧
          branchTree.dp branchGraph 1 0 (fun _ => .red) =
            ((branchTree.realizableEdges branchGraph col).card : WithBot ℕ)) ∧
    branchTree.dpWork ≤ 6 * 2 ^ (2 + 2) * 6 ^ 2 * (branchTree.n + 1) ∧
    branchTree.dpCells ≤ 3 * 3 ^ 2 * (branchTree.n + 1) ∧
    ((∀ i, (branchTree.children i).card ≤ 2) →
      branchTree.dpWork ≤ 24 * 12 ^ 2 * (branchTree.n + 1)) :=
  treeDiet_coloring_dynamicProgram branchTree branchGraph 2 1 2
    branch_hT branch_hroot branch_hwidth branch_htarget branch_hdegree branch_hpositive

-- The branching: the second bag has two children.
example : branchTree.children 1 = {2, 3} := by decide

private def bBranchStar : Fin (branchTree.n + 1) → Finset (Fin 3) :=
  fun i => if i = 0 then ∅ else if i = 1 then {0, 1} else if i = 2 then {0, 1} else {1, 2}

private def bBranchSub : Fin (branchTree.n + 1) → Finset (Fin 3) :=
  fun i => if i = 1 then {0} else if i = 2 then {0} else ∅

private theorem hbBranchStarDiet : branchTree.IsDTreeDiet (2 - 1) bBranchStar := by decide

private theorem hbBranchStarLost :
    ((branchTree.withBags bBranchStar).lostEdges branchGraph).card = 0 := by decide

private theorem hbBranchSubDiet : branchTree.IsDTreeDiet (2 - 1) bBranchSub := by decide

private theorem hbBranchSubLost :
    ((branchTree.withBags bBranchSub).lostEdges branchGraph).card = 1 := by decide

-- The singleton diet is suboptimal: it loses the single edge, the optimum none.
example : ¬ branchTree.IsTreeDietSolution branchGraph (2 - 1) bBranchSub := by
  intro h
  have hle := h.2 bBranchStar hbBranchStarDiet
  rw [hbBranchSubLost, hbBranchStarLost] at hle
  omega

private def branchColStar : Fin (branchTree.n + 1) → Fin 3 → Color := fun i v =>
  if i = 0 then .red
  else if i = 1 then (if v = 2 then .orange else .green)
  else if i = 2 then (if v = 2 then .red else .green)
  else (if v = 0 then .red else .green)

example : branchTree.IsValidColoring branchColStar := by decide

example : (∀ i, (branchTree.greenBag branchColStar i).card ≤ 1 + 1) := by decide

example : branchTree.greenBag branchColStar = bBranchStar := by decide

example : (branchTree.realizableEdges branchGraph branchColStar).card = 1 := by decide

-- The dynamic program returns the positive optimum, one realizable edge.
example : branchTree.dp branchGraph 1 0 (fun _ => .red) = 1 := by
  obtain ⟨col, hcol, hb, hsol, hdp⟩ := branch_main.2.2.2.2.1
  have hle : ((branchTree.greenTree col).lostEdges branchGraph).card ≤ 0 := by
    have h := hsol.2 bBranchStar hbBranchStarDiet
    rw [hbBranchStarLost] at h
    exact h
  have hpart := (branchTree.greenTree col).card_visibleEdges_add_card_lostEdges branchGraph
  have hedge : branchGraph.edgeFinset.card = 1 := by decide
  have hvis : ((branchTree.greenTree col).visibleEdges branchGraph).card = 1 := by omega
  have hdp2 : branchTree.dp branchGraph 1 0 (fun _ => .red) =
      (((branchTree.greenTree col).visibleEdges branchGraph).card : WithBot ℕ) := hdp
  rw [hdp2, hvis]
  rfl

example : branchTree.dpWork ≤ 6 * 2 ^ (2 + 2) * 6 ^ 2 * (branchTree.n + 1) :=
  branch_main.2.2.2.2.2.1
example : branchTree.dpCells ≤ 3 * 3 ^ 2 * (branchTree.n + 1) := branch_main.2.2.2.2.2.2.1
example : branchTree.dpWork ≤ 24 * 12 ^ 2 * (branchTree.n + 1) := by
  have h2 : (∀ i, (branchTree.children i).card ≤ 2) := by decide
  exact branch_main.2.2.2.2.2.2.2 h2

end DomainsTest.Biology.TreeDiet
