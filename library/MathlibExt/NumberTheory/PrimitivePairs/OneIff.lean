/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimitivePairs.Certificates
import Mathlib.FieldTheory.Finite.GaloisField

namespace MetaMathlibExt

open PrimitivePairs

private lemma excluded {q : ℕ} (p d : ℕ) (ps : List ℕ) (hp : p.Prime) (hd : d ≠ 0)
    (he : p ^ d = q) (ho : obstruction p q ps = true)
    (ha : ∀ (L : Type) [Field L] [Fintype L], Fintype.card L = q →
      ∃ α : L, IsPrimitiveRoot α (Fintype.card L - 1) ∧
        IsPrimitiveRoot (α + α⁻¹) (Fintype.card L - 1)) : False := by
  let : Fact p.Prime := ⟨hp⟩
  let := Fintype.ofFinite (GaloisField p d)
  have hq : Fintype.card (GaloisField p d) = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p d hd, he]
  have h := ha (GaloisField p d) hq
  rw [hq] at h
  exact no_pair_of_obstruction hq ho h

private theorem obstruction_large : obstruction 11 121 [2, 3, 5] = true := by
  decide +kernel

private lemma not_exceptional {q : ℕ}
    (ha : ∀ (L : Type) [Field L] [Fintype L], Fintype.card L = q →
      ∃ α : L, IsPrimitiveRoot α (Fintype.card L - 1) ∧
        IsPrimitiveRoot (α + α⁻¹) (Fintype.card L - 1)) :
    q ∉ ({2, 3, 4, 5, 7, 9, 13, 25, 121} : Finset ℕ) := by
  intro hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded 2 1 [] (by decide) (by decide) rfl (by decide +kernel) ha
  · exact excluded 3 1 [2] (by decide) (by decide) rfl (by decide +kernel) ha
  · exact excluded 2 2 [3] (by decide) (by decide) rfl (by decide +kernel) ha
  · exact excluded 5 1 [2] (by decide) (by decide) rfl (by decide +kernel) ha
  · exact excluded 7 1 [2, 3] (by decide) (by decide) rfl (by decide +kernel) ha
  · exact excluded 3 2 [2] (by decide) (by decide) rfl (by decide +kernel) ha
  · exact excluded 13 1 [2, 3] (by decide) (by decide) rfl (by decide +kernel) ha
  · exact excluded 5 2 [2, 3] (by decide) (by decide) rfl (by decide +kernel) ha
  · exact excluded 11 2 [2, 3, 5] (by decide) (by decide) rfl obstruction_large ha

/-- **Finite fields with a primitive element sum.** For every natural number $q$, we have
$q \notin \{2, 3, 4, 5, 7, 9, 13, 25, 121\}$ if and only if every finite field $L$ with $q$
elements contains an element $\alpha$ such that both $\alpha$ and $\alpha + \alpha^{-1}$ generate
the multiplicative group $L^\times$.

Source: Gustav Kjærbye Bagger, *Hybrid Bounds for Prime Divisors*, INTEGERS 26 (2026),
Article A95, Proposition 11 (`integers-2026-A95-prop-11`), quoting Cohen, Oliveira e Silva,
Sutherland and Trudgian, Corollary 2. -/
public theorem mem_primitiveSum_one_iff {q : ℕ} :
    q ∉ ({2, 3, 4, 5, 7, 9, 13, 25, 121} : Finset ℕ) ↔
      ∀ (L : Type) [Field L] [Fintype L], Fintype.card L = q →
        ∃ α : L, IsPrimitiveRoot α (Fintype.card L - 1) ∧
          IsPrimitiveRoot (α + α⁻¹) (Fintype.card L - 1) := by
  refine ⟨?_, not_exceptional⟩
  intro he L _ _ hL
  subst q
  have hq : 4 ≤ Fintype.card L := by
    have h := Fintype.one_lt_card (α := L)
    have h₂ : Fintype.card L ≠ 2 := fun e => he (e ▸ by simp)
    have h₃ : Fintype.card L ≠ 3 := fun e => he (e ▸ by simp)
    omega
  by_contra h
  obtain ⟨_, ht, hp, hc, ha⟩ := pair_of_card_ge_four
  exact h (search_sound hq h ht hp hc ha he (Finset.sort_toFinset _ _) L rfl)

end MetaMathlibExt
