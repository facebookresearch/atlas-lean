/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Order.Fin.Clamp

/-!
# Until on a finite interval with a constant tail
-/

@[expose] public section

namespace Fin

/-- For predicates `P` and `Q` on the positions `0, …, n`, start at `i` and read position
`min (i + t) n` at offset `t`. Some offset satisfies `Q` with `P` at all strictly earlier
offsets if and only if some position `j ≥ i` satisfies `Q` with `P` on `[i, j)`.

Sources: Derived here from the finite-trace until clause in A. Rizk, G. Batt, F. Fages and
S. Soliman, *A general computational method for robustness analysis with applications to synthetic
gene networks*, §2.1 (2009), https://doi.org/10.1093/bioinformatics/btp200. -/
theorem exists_clamp_until_iff {n : ℕ} (i : Fin (n + 1)) (P Q : Fin (n + 1) → Prop) :
    (∃ t : ℕ, Q (clamp (i.val + t) n) ∧ ∀ u < t, P (clamp (i.val + u) n)) ↔
      ∃ j : Fin (n + 1), i ≤ j ∧ Q j ∧ ∀ k, i ≤ k → k < j → P k := by
  have back (k : Fin (n + 1)) (hik : i ≤ k) : clamp (i.val + (k.val - i.val)) n = k := by
    apply Fin.ext
    change min _ n = k.val
    have := k.isLt
    change i.val ≤ k.val at hik
    omega
  constructor
  · rintro ⟨t, ht, hu⟩
    refine ⟨clamp (i.val + t) n, ?_, ht, ?_⟩
    · change i.val ≤ min _ n
      have := i.isLt
      omega
    · intro k hik hk
      rw [← back k hik]
      apply hu
      change k.val < min _ n at hk
      omega
  · rintro ⟨j, hij, hj, hk⟩
    refine ⟨j.val - i.val, (back j hij).symm ▸ hj, ?_⟩
    intro u hu
    apply hk
    · change i.val ≤ min _ n
      have := i.isLt
      omega
    · change min _ n < j.val
      omega

end Fin
