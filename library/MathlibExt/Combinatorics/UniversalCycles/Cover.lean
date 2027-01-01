/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin

/-!
# Exact enumeration from a cover of the prescribed length
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Exact enumeration from a cover.** Let $W$ be a family of $\binom nk$ subsets of an
$n$-element set, with $n$ and $k$ natural numbers. If every $k$-subset occurs in $W$, then
every member of $W$ has size $k$, and every $k$-subset occurs exactly once.

Source: [F. Chung, P. Diaconis and R. Graham, *Universal cycles for combinatorial structures*
(original work)][chungDiaconisGraham1992], as cited in [S. Glock, F. Joos, D. Kühn and D. Osthus,
*Euler tours in hypergraphs* (arXiv:1808.07720v2, §1.1, Conjecture 1 and reference 6; this
formulation is derived here)][glockJoosKuhnOsthus2020]. -/
public theorem exact_enumeration_of_cover {n k : ℕ} (W : Fin (n.choose k) → Finset (Fin n))
    (h : ∀ S : Finset (Fin n), S.card = k → ∃ i, W i = S) :
    (∀ i, (W i).card = k) ∧ ∀ S : Finset (Fin n), S.card = k → ∃! i, W i = S := by
  classical
  let U := (Finset.univ : Finset (Fin n)).powersetCard k
  have size (S : ↥U) : S.val.card = k := (Finset.mem_powersetCard.mp S.property).2
  let pos (S : ↥U) := (h S (size S)).choose
  have hit (S : ↥U) : W (pos S) = S := (h S (size S)).choose_spec
  have hinj : Function.Injective pos := fun A B hab ↦ Subtype.ext <|
    (hit A).symm.trans ((congrArg W hab).trans (hit B))
  have eqcard : Fintype.card ↥U = Fintype.card (Fin (n.choose k)) := by simp [U]
  have hs := (Fintype.bijective_iff_injective_and_card pos).2 ⟨hinj, eqcard⟩ |>.2
  constructor
  · intro i
    obtain ⟨S, rfl⟩ := hs i
    rw [hit, size]
  · intro S hS
    let T : ↥U := ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩⟩
    refine ⟨pos T, hit T, ?_⟩
    intro i hi
    obtain ⟨A, rfl⟩ := hs i
    exact congrArg pos (Subtype.ext ((hit A).symm.trans hi))

end MathlibExt.Combinatorics.UniversalCycles
