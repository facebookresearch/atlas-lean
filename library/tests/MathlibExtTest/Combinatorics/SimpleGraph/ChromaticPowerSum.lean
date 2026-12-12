/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.Combinatorics.SimpleGraph.ChromaticPowerSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination

open SimpleGraph SimpleGraph.ChromaticPowerSum Finset MvPolynomial

-- P₄ and K₁,₃: both have three edges and four vertices. Their two-component
-- contributions distinguish the partitions (3,1) and (2,2).
private abbrev path : SimpleGraph (Fin 4) := fromRel fun i j => i.val + 1 = j.val
private instance : DecidableRel path.Adj := fun i j => inferInstanceAs
  (Decidable (i ≠ j ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)))
private abbrev star : SimpleGraph (Fin 4) := fromRel fun i _ => i = 0
private instance : DecidableRel star.Adj := fun i j => inferInstanceAs
  (Decidable (i ≠ j ∧ (i = 0 ∨ j = 0)))
private abbrev types : Finset (Multiset ℕ) := {{1, 1, 1, 1}, {2, 1, 1}, {3, 1}, {2, 2}, {4}}
example : signedCount star {3, 1} = 3 ∧ signedCount path {3, 1} = 2 ∧
    signedCount star {2, 2} = 0 ∧ signedCount path {2, 2} = 1 := by decide +kernel
example : ¬ path.SameChromaticSymmetricFunction star := by
  rw [← compareTypes_spec]; decide +kernel
example : path.chromaticProfileCount 2 ![2, 2] = 2 ∧ star.chromaticProfileCount 2 ![2, 2] = 0 ∧
    path.chromaticProfileCount 2 ![3, 1] = 0 ∧ star.chromaticProfileCount 2 ![3, 1] = 1 := by
  simp only [count_filter]; decide +kernel
private lemma ordinary (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] (k : ℕ)
    (cover : ∀ A ∈ G.edgeFinset.powerset, (componentType A).parts ∈ types)
    (a : signedCount G {1, 1, 1, 1} = 1) (b : signedCount G {2, 1, 1}= -3)
    (c : signedCount G {3, 1} + signedCount G {2, 2} = 3) (d : signedCount G {4}= -1) :
    (Nat.card (G.Coloring (Fin k)) : ℤ) = (k : ℤ) * (k - 1 : ℤ) ^ 3 := by
  rw [principal_grouped G k types cover]
  simp only [types,
    sum_insert (by decide : ({1, 1, 1, 1} : Multiset ℕ) ∉
      ({{2, 1, 1}, {3, 1}, {2, 2}, {4}} : Finset _)),
    sum_insert (by decide : ({2, 1, 1} : Multiset ℕ) ∉ ({{3, 1}, {2, 2}, {4}} : Finset _)),
    sum_insert (by decide : ({3, 1} : Multiset ℕ) ∉ ({{2, 2}, {4}} : Finset _)),
    sum_insert (by decide : ({2, 2} : Multiset ℕ) ∉ ({{4}} : Finset _)),
    sum_singleton, a, b, d, Multiset.card_singleton]
  change 1 * (k : ℤ) ^ 4 + (-3 * k ^ 3 + (signedCount G {3, 1} * k ^ 2 +
    (signedCount G {2, 2} * k ^ 2 + -1 * k ^ 1))) = _
  linear_combination (k : ℤ) ^ 2 * c
example (k : ℕ) : Nat.card (path.Coloring (Fin k)) = Nat.card (star.Coloring (Fin k)) := by
  have p := ordinary path k (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have s := ordinary star k (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact_mod_cast p.trans s.symm
example : colorSum path (fun _ => 1) (![2, 3] : Fin 2 → ℤ) = 72 ∧
    colorSum star (fun _ => 1) (![2, 3] : Fin 2 → ℤ) = 78 := by decide +kernel
-- A zero exponent does not remove the properness constraint. For two adjacent vertices
-- of exponents 0 and 2 at color weights 2,3, the two assignments contribute 4 and 9.
example : colorSum (⊤ : SimpleGraph (Fin 2)) ![0, 2] (![2, 3] : Fin 2 → ℤ) = 13 := by decide +kernel
example : colorSum (⊥ : SimpleGraph (Fin 0)) (fun _ => 1) (Fin.elim0 : Fin 0 → ℤ) = 1 ∧
    colorSum (⊥ : SimpleGraph (Fin 1)) (fun _ => 1) (Fin.elim0 : Fin 0 → ℤ) = 0 := by decide +kernel

-- In the two-vertex weighted deletion–contraction example, the deletion contributes
-- (2+3)(2²+3²) = 65; the edge contributes 30 and the correctly weighted single vertex 35.
example : colorSum (⊥ : SimpleGraph (Fin 2)) ![1, 2] (![2, 3] : Fin 2 → ℤ) = 65 ∧
    colorSum (⊤ : SimpleGraph (Fin 2)) ![1, 2] (![2, 3] : Fin 2 → ℤ) = 30 ∧
    colorSum (⊥ : SimpleGraph (Fin 1)) (fun _ => 3) (![2, 3] : Fin 2 → ℤ) = 35 := by
  decide +kernel
example : polynomial path 4 ≠ polynomial star 4 := by
  intro eq
  have h := (sufficient_palette path star (N := 4) (by decide) (by decide)).mpr eq
  exact (by decide +kernel : ¬compareTypes path star = true) ((compareTypes_spec ..).mpr h)
