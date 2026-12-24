/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.ParsimonyStateBound

/-!
# Maximum parsimony distance: metric, convexity, regrafts and diameter

We use unrooted split equality, also for trees given with a root. A character's number of
states is the size of its image. The six-leaf example has two cherries and a central vertex
of degree four on one tree and a single internal vertex on the other.

Page credit: M. Fischer and S. Kelk, *On the Maximum Parsimony distance between phylogenetic
trees*, arXiv:1402.1553 (2014), §3 (not read; unverified).
-/

public section

namespace Phylogenetics.ParsimonySplits

open Finset Cslib.Bioinformatics.Phylogenetics.Splits
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted

/-- On six taxa numbered from zero, the character with first state on `0,1,4` and second
state on `2,3,5` scores two on the tree with cherries `0,1` and `4,5`, but three on the
star. Every character convex on that star has equal scores on these trees. -/
theorem parsimony_six_taxa :
    ∃ T U : ParsimonyTopology (Fin 6),
      (∀ A, A ∈ U.val ↔ A = ∅ ∨ A = univ ∨ ∃ x, A = {x} ∨ A = {x}ᶜ) ∧
      T.val = U.val ∪ {{0, 1}, {0, 1}ᶜ, {4, 5}, {4, 5}ᶜ} ∧
      splitParsimony T (fun x => decide (x ∈ ({0, 1, 4} : Finset (Fin 6)))) = 2 ∧
      splitParsimony U (fun x => decide (x ∈ ({0, 1, 4} : Finset (Fin 6)))) = 3 ∧
      ∀ (S : Type) (g : Fin 6 → S),
        IsConvexCharacter U g → splitParsimony T g = splitParsimony U g := by
  let P : Finset (Finset (Fin 6)) := insert ∅ (insert univ
    ((univ.image fun x => {x}) ∪ (univ.image fun x => {x}ᶜ)))
  let Q : Finset (Finset (Fin 6)) := {{0, 1}, {0, 1}ᶜ, {4, 5}, {4, 5}ᶜ}
  have hp (A) : A ∈ P ↔ A = ∅ ∨ A = univ ∨ ∃ x, A = {x} ∨ A = {x}ᶜ := by
    simp [P, eq_comm (a := A), exists_or]
  have hsingle (x : Fin 6) (A : Finset (Fin 6)) : Compatible {x} A := by
    by_cases hx : x ∈ A
    · exact Or.inr (Or.inl (disjoint_compl_right_iff.mpr (singleton_subset_iff.mpr hx)))
    exact Or.inl (disjoint_singleton_left.mpr hx)
  have hcomp (A) (ha : A ∈ P) (B) : Compatible A B := by
    rcases (hp A).mp ha with rfl | rfl | ⟨x, rfl | rfl⟩
    · simp [Compatible]
    · simp [Compatible]
    · exact hsingle x B
    · exact compatible_compl_left.mpr (hsingle x B)
  let U : ParsimonyTopology (Fin 6) := ⟨P, (hp _).mpr (.inl rfl),
    fun x => (hp _).mpr (.inr (.inr ⟨x, .inl rfl⟩)), by
      intro A ha
      rw [hp] at ha ⊢
      rcases ha with rfl | rfl | ⟨x, rfl | rfl⟩
      · simp
      · simp
      · exact Or.inr (Or.inr ⟨x, Or.inr rfl⟩)
      · rw [compl_compl]; exact Or.inr (Or.inr ⟨x, Or.inl rfl⟩),
    fun A ha B _ => hcomp A ha B⟩
  have hq : ∀ A ∈ Q, ∀ B ∈ Q, Compatible A B := by
    simp only [Q, mem_insert, mem_singleton]
    intro A ha B hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      unfold Compatible <;> decide
  let T : ParsimonyTopology (Fin 6) := ⟨P ∪ Q, mem_union_left _ U.property.1,
    fun x => mem_union_left _ (U.property.2.1 x), by
      intro A ha
      rcases mem_union.mp ha with ha | ha
      · exact mem_union_left _ (U.property.2.2.1 _ ha)
      · exact mem_union_right _ ((by decide : ∀ B ∈ Q, Bᶜ ∈ Q) A ha), by
      intro A ha B hb
      rcases mem_union.mp ha with ha | ha
      · exact hcomp A ha B
      rcases mem_union.mp hb with hb | hb
      · exact (hcomp B hb A).symm
      · exact hq A ha B hb⟩
  let A : Finset (Fin 6) := {0, 1, 4}
  let f := fun x => decide (x ∈ A)
  refine ⟨T, U, hp, rfl, ?_, ?_, ?_⟩
  · have hh := mt (parsimony_binary_iff T A).mp (by change A ∉ P ∪ Q; decide)
    have he : splitParsimony T f ≤ 2 := by
      apply (splitParsimony_le_iff T f _).mpr
      refine ⟨{{0, 1}, {4}}, ?_, by decide, by decide⟩
      change _ ⊆ P ∪ Q
      decide
    exact le_antisymm he (not_le.mp hh)
  · apply le_antisymm
    · apply (splitParsimony_le_iff U f _).mpr
      exact ⟨{{0}, {1}, {4}}, by change _ ⊆ P; decide, by decide, by decide⟩
    · obtain ⟨D, hd, hc, hf⟩ := (splitParsimony_le_iff U f _).mp le_rfl
      have hex (x y) (hne : f x ≠ f y) : ∃ B ∈ D, ¬ (x ∈ B ↔ y ∈ B) := by
        by_contra! h
        exact hne (hf x y h)
      obtain ⟨B, hb, hb'⟩ := hex 0 2 (by decide)
      obtain ⟨C, hc', hc''⟩ := hex 1 3 (by decide)
      obtain ⟨E, he, he'⟩ := hex 4 5 (by decide)
      have hbc : B ≠ C := by
        rintro rfl
        exact hc'' ((by decide : ∀ Z ∈ P, ¬ (0 ∈ Z ↔ 2 ∈ Z) → (1 ∈ Z ↔ 3 ∈ Z)) _ (hd hb) hb')
      have hbe : B ≠ E := by
        rintro rfl
        exact he' ((by decide : ∀ Z ∈ P, ¬ (0 ∈ Z ↔ 2 ∈ Z) → (4 ∈ Z ↔ 5 ∈ Z)) _ (hd hb) hb')
      have hce : C ≠ E := by
        rintro rfl
        exact he' ((by decide : ∀ Z ∈ P, ¬ (1 ∈ Z ↔ 3 ∈ Z) → (4 ∈ Z ↔ 5 ∈ Z)) _ (hd hc') hc'')
      have hsub : ({B, C, E} : Finset _) ⊆ D := insert_subset hb
        (insert_subset hc' (singleton_subset_iff.mpr he))
      change 3 ≤ splitParsimony U f
      simpa [hbc, hbe, hce] using (card_le_card hsub).trans hc
  · intro S g hg
    obtain ⟨D, hd, hc, hf⟩ := (splitParsimony_le_iff U g _).mp le_rfl
    have hle := (splitParsimony_le_iff T g _).mpr ⟨D, hd.trans subset_union_left, hc, hf⟩
    apply le_antisymm hle
    exact ((isConvexCharacter_iff U g).mp hg).trans
      (Nat.sub_le_iff_le_add.mpr (parsimony_card_le T g))

local notation "shape" T:arg => ofBinaryRestriction T (Function.Embedding.refl _)

/-- Maximum parsimony on finite nonempty taxa is a metric on unrooted split topologies,
including multifurcations. For rooted inputs, equality means equality after forgetting the
root. Refinement to convexity on the lower-scoring tree never needs to decrease the state
count or absolute gap. An optimum is convex on one tree, but not necessarily on a prescribed
tree, as witnessed on six leaves. For each `r > 1` some binary pair on `(r + 1)²` leaves
requires more than `r` states for optimality. Character gaps and the maximum are bounded
by binary SPR distance. On root-marked binary trees the maximum over characters on retained
leaves equals that of the unrooted restrictions, whose SPR distance is at most rooted SPR
distance. The diameter bound on `n` taxa is `n - 2 √n + 1`.

Source: [M. Fischer and S. Kelk, *On the Maximum Parsimony distance between phylogenetic
trees* (§3, Definition 3.1, Theorems 3.2, 3.6, 3.8, 3.11, 3.15–3.16 and
Corollary 3.12)][fischerKelk2014mp] (not read; unverified). -/
theorem maximumParsimonyDistance_properties {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (T U W : ParsimonyTopology X) :
    (0 ≤ maximumParsimonyDistance T U ∧ (maximumParsimonyDistance T U = 0 ↔ T = U) ∧
      maximumParsimonyDistance T U = maximumParsimonyDistance U T ∧
      maximumParsimonyDistance T W ≤ maximumParsimonyDistance T U +
        maximumParsimonyDistance U W) ∧
    (∀ (S : Type) (f : X → S),
      (splitParsimony U f ≤ splitParsimony T f →
        ∃ (R : Type) (g : X → R), (Set.range f).ncard ≤ (Set.range g).ncard ∧
          IsConvexCharacter U g ∧ Nat.dist (splitParsimony T f) (splitParsimony U f) ≤
            Nat.dist (splitParsimony T g) (splitParsimony U g)) ∧
      (splitParsimony T f ≤ splitParsimony U f →
        ∃ (R : Type) (g : X → R), (Set.range f).ncard ≤ (Set.range g).ncard ∧
          IsConvexCharacter T g ∧ Nat.dist (splitParsimony T f) (splitParsimony U f) ≤
            Nat.dist (splitParsimony T g) (splitParsimony U g))) ∧
    (∃ (S : Type) (f : X → S), (IsConvexCharacter T f ∨ IsConvexCharacter U f) ∧
      Nat.dist (splitParsimony T f) (splitParsimony U f) = maximumParsimonyDistance T U) ∧
    (∃ V Z : ParsimonyTopology (Fin 6),
      (∀ A, A ∈ Z.val ↔ A = ∅ ∨ A = univ ∨ ∃ x, A = {x} ∨ A = {x}ᶜ) ∧
      V.val = Z.val ∪ {{0, 1}, {0, 1}ᶜ, {4, 5}, {4, 5}ᶜ} ∧
      splitParsimony V (fun x => decide (x ∈ ({0, 1, 4} : Finset (Fin 6)))) = 2 ∧
      splitParsimony Z (fun x => decide (x ∈ ({0, 1, 4} : Finset (Fin 6)))) = 3 ∧
      ∀ (S : Type) (g : Fin 6 → S),
        IsConvexCharacter Z g → splitParsimony V g = splitParsimony Z g) ∧
    (∀ r : ℕ, 1 < r → ∃ (V Z : UnrootedBinaryTree (Fin (r + 1) × Fin (r + 1)))
      (f : Fin (r + 1) × Fin (r + 1) → Fin (r + 1)), Function.Surjective f ∧
      ∀ (S : Type) (g : Fin (r + 1) × Fin (r + 1) → S), (Set.range g).ncard ≤ r →
        Nat.dist (splitParsimony (shape V) g) (splitParsimony (shape Z) g) <
          Nat.dist (splitParsimony (shape V) f) (splitParsimony (shape Z) f)) ∧
    ((∀ (S : Type) (f : X → S), (Nat.dist (splitParsimony T f) (splitParsimony U f) : ℕ∞) ≤
      splitRegraftDistance T U) ∧
      (maximumParsimonyDistance T U : ℕ∞) ≤ splitRegraftDistance T U) ∧
    (∀ (Y : Type) [Fintype Y] [DecidableEq Y] (ρ : Y) (V Z : UnrootedBinaryTree Y) (i : X ↪ Y),
      IsGreatest {d | ∃ (S : Type) (f : X → S),
        Nat.dist (charLength V.G (fun x => (V.label (i x)).val) f)
          (charLength Z.G (fun x => (Z.label (i x)).val) f) = d}
        (maximumParsimonyDistance (ofBinaryRestriction V i) (ofBinaryRestriction Z i)) ∧
      (maximumParsimonyDistance (ofBinaryRestriction V i) (ofBinaryRestriction Z i) : ℕ∞) ≤
        splitRegraftDistance (ofBinaryRestriction V i) (ofBinaryRestriction Z i) ∧
      splitRegraftDistance (ofBinaryRestriction V i) (ofBinaryRestriction Z i) ≤
        rsprDistExtended ρ V Z) ∧
    (maximumParsimonyDistance T U : ℝ) ≤
      Fintype.card X - 2 * Real.sqrt (Fintype.card X) + 1 := by
  refine ⟨parsimony_metric T U W, ?_, exists_convex_maximiser T U, parsimony_six_taxa, ?_,
    parsimony_spr_bound T U, ?_, parsimony_diameter_bound T U⟩
  · intro S f
    constructor
    · intro h
      obtain ⟨R, g, -, hc, hg, -, he⟩ := exists_convex_refinement T U f h
      exact ⟨R, g, hc, hg, he⟩
    · intro h
      obtain ⟨R, g, -, hc, hg, -, he⟩ := exists_convex_refinement U T f h
      rw [Nat.dist_comm, Nat.dist_comm (splitParsimony U g)] at he
      exact ⟨R, g, hc, hg, he⟩
  · intro r hr
    obtain ⟨V, Z, f, hf, -, hg⟩ := parsimony_state_gap r hr
    exact ⟨V, Z, f, hf, hg⟩
  · intro Y _ _ ρ V Z i
    exact ⟨isGreatest_ofBinaryRestriction V Z i, parsimony_rspr_bound ρ V Z i⟩

end Phylogenetics.ParsimonySplits
