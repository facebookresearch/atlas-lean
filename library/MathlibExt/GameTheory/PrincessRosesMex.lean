/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PrincessAndRosesSimplification

/-!
# The mex rule for Princess and the Roses

## References

Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*, INTEGERS 26 (2026),
Article G4, pp. 1–40, Corollary 4 and Section 2.1.

The converse compares the two mex candidates as in `size_eq_pileValue` in
`MathlibExt.GameTheory.PrincessRosesTwoPiles`, using the public rule
`spragueGrundyValue_eq_mex_options` from `MathlibExt.GameTheory.SpragueGrundy`.
-/

namespace MetaMathlibExt

open SpragueGrundy

/-- **Mex characterization for Princess and the Roses.** For any number of labelled piles and
starting position $p$, the game is equivalent to $*n$ exactly when no move from $p$ leads to a
position equivalent to $*n$, and every $m < n$ occurs as an option value. The option games are
written as Princess and the Roses games started at the new positions. A legal move decreases
one or two piles by one each, as expressed by the coordinate and total bounds. -/
public theorem princessRoses_equiv_nimHeap_iff_mex_options {k : ℕ} (p : Fin k → ℕ) (n : ℕ) :
    Equiv (princessRoses p) (nimHeap n) ↔
      let legal (q : Fin k → ℕ) := (∀ i, q i ≤ p i ∧ p i ≤ q i + 1) ∧
        (∑ i, q i) < (∑ i, p i) ∧ (∑ i, p i) ≤ (∑ i, q i) + 2
      (∀ q, legal q → ¬ Equiv (princessRoses q) (nimHeap n)) ∧
      ∀ m < n, ∃ q, legal q ∧ Equiv (princessRoses q) (nimHeap m) := by
  dsimp only
  simp_rw [← mem_princessRoses_moves_iff (s := p)]
  have options (v : ℕ) (hv : Equiv (princessRoses p) (nimHeap v)) :
      (∀ q ∈ (princessRoses p).moves p, ¬ Equiv (princessRoses q) (nimHeap v)) ∧
      ∀ m < v, ∃ q ∈ (princessRoses p).moves p, Equiv (princessRoses q) (nimHeap m) :=
    spragueGrundyValue_eq_mex_options (princessRoses p) v hv
  refine ⟨options n, ?_⟩
  rintro ⟨havoid, hreach⟩
  obtain ⟨v, hv⟩ := sprague_grundy (princessRoses p)
  obtain ⟨havoid', hreach'⟩ := options v hv
  have hnv : n = v := by
    rcases lt_trichotomy n v with h | h | h
    · obtain ⟨q, hq, hqn⟩ := hreach' n h
      exact (havoid q hq hqn).elim
    · exact h
    · obtain ⟨q, hq, hqv⟩ := hreach v h
      exact (havoid' q hq hqv).elim
  exact hnv.symm ▸ hv

end MetaMathlibExt
