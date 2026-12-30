/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.DisjointQuadrilateralsMinDegreeErdosProblem577

/-!
# Tests for vertex-disjoint quadrilaterals in dense graphs

The `k` cycles cover all `4k` vertices. We apply this to a graph on twelve vertices whose degrees
are all equal to the bound, and we check that the bound `2k` cannot be lowered to `2k - 1`.
-/

namespace MathlibExtTest.GraphTheory.DisjointQuadrilateralsMinDegreeErdosProblem577

open MathlibExt.GraphTheory.DisjointQuadrilateralsMinDegreeErdosProblem577Wanted

private lemma ncard_neighborSet {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : (G.neighborSet v).ncard = (Finset.univ.filter fun w => G.Adj v w).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

-- The disjoint cycles use every vertex, so each vertex lies on a `4`-cycle of the family.
private lemma exists_cover (k : ℕ) (G : SimpleGraph (Fin (4 * k)))
    (h : ∀ v, 2 * k ≤ (G.neighborSet v).ncard) :
    ∃ f : Fin k × Fin 4 → Fin (4 * k), Function.Bijective f ∧
      ∀ i : Fin k, ∀ j : Fin 4, G.Adj (f (i, j)) (f (i, j + 1)) := by
  obtain ⟨f, hf, hadj⟩ := disjointQuadrilateralsMinDegree_holds k G h
  exact ⟨f, (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp [mul_comm]⟩, hadj⟩

/-- The circulant graph on twelve vertices with differences `1`, `4` and `5`. -/
private def circulant : SimpleGraph (Fin 12) where
  Adj i j := i - j ∈ ({1, 4, 5, 7, 8, 11} : Finset (Fin 12))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableRelCirculant : DecidableRel circulant.Adj := fun i j =>
  inferInstanceAs (Decidable (i - j ∈ ({1, 4, 5, 7, 8, 11} : Finset (Fin 12))))

-- Every degree is exactly `6`, so the hypothesis holds with equality.
private lemma circulant_degree (v : Fin 12) : (circulant.neighborSet v).ncard = 6 := by
  rw [ncard_neighborSet]
  revert v
  decide

example : ∃ f : Fin 3 × Fin 4 → Fin 12, Function.Bijective f ∧
    ∀ i j, circulant.Adj (f (i, j)) (f (i, j + 1)) :=
  exists_cover 3 circulant fun v => (circulant_degree v).ge

-- For `k = 1` the four vertices themselves form a `4`-cycle.
example (G : SimpleGraph (Fin 4)) (h : ∀ v, 2 ≤ (G.neighborSet v).ncard) :
    ∃ f : Fin 4 → Fin 4, Function.Injective f ∧ ∀ j, G.Adj (f j) (f (j + 1)) := by
  obtain ⟨f, hf, hadj⟩ := disjointQuadrilateralsMinDegree_holds 1 G h
  exact ⟨fun j => f (0, j), fun i j hij => congrArg Prod.snd (hf hij), hadj 0⟩

/-- The complete bipartite graph with parts `{0, 1, 2}` and `{3, 4, 5, 6, 7}`. -/
private def unbalanced : SimpleGraph (Fin 8) where
  Adj i j := i.val < 3 ∧ 3 ≤ j.val ∨ 3 ≤ i.val ∧ j.val < 3
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableRelUnbalanced : DecidableRel unbalanced.Adj := fun i j =>
  inferInstanceAs (Decidable (i.val < 3 ∧ 3 ≤ j.val ∨ 3 ≤ i.val ∧ j.val < 3))

-- Degree `2k - 1` is not enough: two disjoint `4`-cycles would need four vertices of `{0, 1, 2}`.
example : (∀ v, 3 ≤ (unbalanced.neighborSet v).ncard) ∧
    ¬ ∃ f : Fin 2 × Fin 4 → Fin 8, Function.Injective f ∧
      ∀ i j, unbalanced.Adj (f (i, j)) (f (i, j + 1)) := by
  refine ⟨fun v => ?_, ?_⟩
  · rw [ncard_neighborSet]
    revert v
    decide
  · rintro ⟨f, hf, hadj⟩
    have ne : ∀ x y, x ≠ y → (f x).val ≠ (f y).val := fun x y h h' => h (hf (Fin.ext h'))
    have side : ∀ i, ((f (i, 0)).val < 3 ∧ (f (i, 2)).val < 3) ∨
        ((f (i, 1)).val < 3 ∧ (f (i, 3)).val < 3) := by
      intro i
      have h0 : (f (i, 0)).val < 3 ∧ 3 ≤ (f (i, 1)).val ∨
        3 ≤ (f (i, 0)).val ∧ (f (i, 1)).val < 3 := hadj i 0
      have h1 : (f (i, 1)).val < 3 ∧ 3 ≤ (f (i, 2)).val ∨
        3 ≤ (f (i, 1)).val ∧ (f (i, 2)).val < 3 := hadj i 1
      have h2 : (f (i, 2)).val < 3 ∧ 3 ≤ (f (i, 3)).val ∨
        3 ≤ (f (i, 2)).val ∧ (f (i, 3)).val < 3 := hadj i 2
      omega
    have four : ∀ a b c d : Fin 2 × Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (f a).val < 3 → (f b).val < 3 → (f c).val < 3 → (f d).val < 3 → False := by
      intro a b c d h1 h2 h3 h4 h5 h6 _ _ _ _
      have := ne a b h1
      have := ne a c h2
      have := ne a d h3
      have := ne b c h4
      have := ne b d h5
      have := ne c d h6
      omega
    rcases side 0 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases side 1 with ⟨c, d⟩ | ⟨c, d⟩ <;>
      exact four _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        a b c d

end MathlibExtTest.GraphTheory.DisjointQuadrilateralsMinDegreeErdosProblem577
