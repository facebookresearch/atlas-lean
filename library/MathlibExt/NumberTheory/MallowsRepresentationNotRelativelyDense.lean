/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MallowsRepresentation

/-!
# Unbounded gaps in Mallows representations

Full factor complexity gives both an occurrence of the letter `M` and arbitrarily long
blocks consisting entirely of `L`.
-/

namespace MetaMathlibExt

/-- **Words without bounded gaps in almost every Mallows representation.** For Lebesgue-almost
every $\alpha \in (0, 1)$, if $\alpha$ is irrational, then there is a finite word $w$ over
$\{L, M, R\}$ that occurs in the Mallows representation $M(\alpha) = M_1(\alpha) M_2(\alpha) \cdots$
but does not occur relatively densely in it: there is no $\ell > 0$ such that, for every $i \ge 0$,
the window $M_{i+1}(\alpha) \cdots M_{i+\ell}(\alpha)$ contains an occurrence of $w$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Corollary 6 (`integers-2025-A78-cor-6`). -/
public theorem mallowsRep_ae_not_relativelyDense :
    ∀ᵐ α ∂(MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)), Irrational α →
      ∃ w : List MallowsLetter, InfiniteWord.IsFactor w (mallowsRep α) ∧
        ¬ ∃ ℓ, 0 < ℓ ∧ ∀ i, ∃ j, i ≤ j ∧ j + w.length ≤ i + ℓ ∧
          InfiniteWord.factorList (mallowsRep α) w.length j = w := by
  filter_upwards [mallowsRep_ae_factorComplexity] with α hα hirr
  have occurs (n : ℕ) (v : Fin n → MallowsLetter) :
      v ∈ InfiniteWord.factorSet (mallowsRep α) n := by
    have hfull : InfiniteWord.factorSet (mallowsRep α) n = Set.univ := by
      rw [Set.eq_univ_iff_ncard, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
        show Fintype.card MallowsLetter = 3 by decide]
      exact hα hirr n
    rw [hfull]
    exact Set.mem_univ _
  refine ⟨[.M], ?_, ?_⟩
  · simpa [List.ofFn_succ] using
      (InfiniteWord.isFactor_ofFn_iff_mem_factorSet _ _).mpr (occurs 1 fun _ => .M)
  rintro ⟨ℓ, -, hℓ⟩
  obtain ⟨i, hi⟩ := InfiniteWord.mem_factorSet.mp (occurs ℓ fun _ => .L)
  obtain ⟨j, hij, hj, hM⟩ := hℓ i
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  change i + d + 1 ≤ i + ℓ at hj
  have hL : mallowsRep α (i + d) = .L := congrFun hi ⟨d, by omega⟩
  simp [InfiniteWord.factorList, List.ofFn_succ, hL] at hM

end MetaMathlibExt
