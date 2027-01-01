/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Deletion of matched couples and covers of blocking edges -/

@[expose] public section
namespace MathlibExt.GameTheory.StablePairRemoval

open Finset

/-- **Blocking after removal of matched couples.** Indices label couples in the original
perfect assignment: the two persons with index $i$ are matched. The left person's score
for a right partner $j$ is $L_{ij}$; the right person's score for a left partner $i$ is
$R_{ji}$. Larger scores are preferred. Both sides of a deleted couple leave, and surviving
partners remain matched as before. Stability excludes two strict improvements, so this test
also defines weak stability in the presence of ties.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §10.1, p. 180, defines instability by a blocking
pair. The restriction by whole couples is defined here. -/
def Stable {I : Type*} (L R : I → I → ℕ) (D : Finset I) :=
  ∀ i ∉ D, ∀ j ∉ D, ¬(L i i < L i j ∧ R j j < R j i)

/-- **Minimum deletion cost is a blocking-edge cover cost.** In a finite market, form an undirected
conflict between two couples if either crossing of their partners would block the original
assignment. A deletion set leaves a stable restriction exactly when it meets every conflict.
Consequently for arbitrary nonnegative couple costs one can minimize total removal cost over vertex
covers without rescoring any surviving partners. Both optima are attained and coincide, including in
a market with no blocking pairs.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §10.1, p. 180, gives the mutual preference test.
The deletion and weighted cover equivalence is proved here. -/
theorem cover {I : Type*} [Finite I] (L R : I → I → ℕ) (cost : I → ℕ) :
    let edge := fun i j => (L i i < L i j ∧ R j j < R j i) ∨ (L j j < L j i ∧ R i i < R i j)
    let covers := fun D : Finset I => ∀ i j, edge i j → i ∈ D ∨ j ∈ D
    (∀ D, Stable L R D ↔ covers D) ∧ ∃ D : Finset I, covers D ∧ Stable L R D ∧
      ∀ S, covers S ∨ Stable L R S → (∑ i ∈ D, cost i) ≤ ∑ i ∈ S, cost i := by
  classical
  let _ := Fintype.ofFinite I
  intro edge covers
  have eq (D : Finset I) : Stable L R D ↔ covers D := by
    dsimp [Stable, covers, edge]; constructor
    · intro h i j e; by_contra! no; rcases e with ij|ji
      · exact h i no.1 j no.2 ij
      · exact h j no.2 i no.1 ji
    · intro h i ni j nj pair; exact (h i j (Or.inl pair)).elim ni nj
  let pool := univ.powerset.filter covers
  have mem (D) : D ∈ pool ↔ covers D := by simp [pool]
  have full : covers univ := fun i _ _ => Or.inl (mem_univ i)
  obtain ⟨D, ok, minimal⟩ := exists_min_image pool (fun S => ∑ i ∈ S, cost i) ⟨univ, (mem _).2 full⟩
  have v := (mem _).1 ok
  exact ⟨eq, D, v, (eq D).2 v, fun S h => minimal S ((mem S).2 (h.elim id (eq S).1))⟩

/-- **Every finite simple graph occurs under strict rankings.** Given any loop-free symmetric
relation on $n$ vertices, there exist strict preferences on both sides of an $n$-couple
market for which the identity matching has precisely those conflicts. In fact the left
person in $i$ and right person in $j$ strictly prefer one another exactly on the directed
copies of those edges. Hence deleting any prescribed couples leaves a stable restriction
precisely when their vertices cover the given graph. This realizes arbitrary finite simple
graphs, not only bipartite graphs on the couple indices.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §10.1, p. 180, formulates the stable matching
problem with ordered preferences. The conflict graph realization is proved here. -/
theorem realize (n : ℕ) (E : Fin n → Fin n → Prop) (symm : ∀ i j, E i j → E j i)
    (irr : ∀ i, ¬E i i) : ∃ s : Fin n → Fin n → ℕ, (∀ i, Function.Injective (s i)) ∧
      (∀ i j, s i i < s i j ∧ s j j < s j i ↔ E i j) ∧
      ∀ D, Stable s s D ↔ ∀ i j, E i j → i ∈ D ∨ j ∈ D := by
  classical
  let s := fun i j : Fin n => if i=j then n else if E i j then n + 1 + j.val else j.val
  have eq (i j) : s i i < s i j ↔ E i j := by
    dsimp [s]; by_cases a : i=j
    · subst j; simp [irr]
    · by_cases b : E i j <;> simp [a, b]; omega
  have both (i j) : s i i < s i j ∧ s j j < s j i ↔ E i j := by
    rw [eq, eq]; exact ⟨And.left, fun h => ⟨h, symm _ _ h⟩⟩
  refine ⟨s, ?_, both, ?_⟩
  · intro i j k e; dsimp [s] at e; apply Fin.ext; split_ifs at e <;> grind [Fin.isLt]
  · intro D; rw [(cover s s (fun _ => 1)).1 D]; simp only [both]; constructor
    · intro h i j e; exact h i j (Or.inl e)
    · intro h i j e; exact h i j (e.elim id (symm j i))

end MathlibExt.GameTheory.StablePairRemoval
