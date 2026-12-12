/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Matroid.LorentzianShared

open MvPolynomial
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials

namespace MathlibExt.Combinatorics.LorentzianToolboxWanted.LorentzianSharedTest

-- `{0, 1}` takes one element from each parity class of `{0, 1, 2}`.
example : ({0, 1} : Finset ℕ) ∈ selections ({0, 1, 2} : Finset ℕ) (· % 2) := by
  rw [mem_selections]
  simp [Set.injOn_pair]

-- `{0, 2}` takes two elements from the even class, so it is not a selection.
example : ({0, 2} : Finset ℕ) ∉ selections ({0, 1, 2} : Finset ℕ) (· % 2) := by
  rw [mem_selections]
  simp [Set.injOn_pair]

-- A subset outside `U` is not a selection from `U`.
example : ({3} : Finset ℕ) ∉ selections ({0, 1, 2} : Finset ℕ) (· % 2) := by
  rw [mem_selections]
  simp

-- In the free matroid on two elements both elements are independent together, so the
-- closures of the two singletons, which identify their parallel classes, differ.
example : (Matroid.freeOn (Set.univ : Set (Fin 2))).closure {0} ≠
    (Matroid.freeOn (Set.univ : Set (Fin 2))).closure {1} := by
  have h := (small_indep (Matroid.freeOn (Set.univ : Set (Fin 2))) Finset.univ (by simp)).mp
    (by simp)
  intro he
  exact absurd (h.2 (by simp) (by simp) he) (by decide)

-- A loop is never independent on its own.
example (M : Matroid (Fin 3)) (h : ¬ M.IsNonloop 0) :
    ¬ M.Indep (({0} : Finset (Fin 3)) : Set (Fin 3)) := by
  rw [small_indep M {0} (by decide)]
  exact fun ⟨hn, _⟩ => h (hn 0 (by simp))

-- The zero polynomial is in `L m d` in every degree, including the recursive degrees `d ≥ 3`.
example (m d : ℕ) : (⟨0, Submodule.zero_mem _⟩ : H m d) ∈ L m d :=
  zero_mem_L m d _ rfl

example : (⟨0, Submodule.zero_mem _⟩ : H 2 5) ∈ L 2 5 :=
  zero_mem_L 2 5 _ rfl

end MathlibExt.Combinatorics.LorentzianToolboxWanted.LorentzianSharedTest
