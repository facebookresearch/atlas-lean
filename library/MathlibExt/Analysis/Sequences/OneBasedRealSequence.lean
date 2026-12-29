/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.PNat.Equiv

/-!
# Real sequences indexed from one

Real sequences in the one-based convention are functions on the positive naturals. The
indexing equivalence allows using results about the usual `ℕ → ℝ` representation without
changing which real number is the first term.

## References

* [J. Lebl, *Basic Analysis I* (§2.1, Definition 2.1.1, p. 51)][lebl2026basic1]
-/

@[expose] public section

namespace Real

/-- **Real sequences indexed from one.** A one-based real sequence assigns a real number to
each positive natural number `n`; its term at `n` is the function value `x n`.

Source: [J. Lebl, *Basic Analysis I* (§2.1, Definition 2.1.1, p. 51, version 6.3)]
[lebl2026basic1]. -/
abbrev OneBasedSequence := ℕ+ → ℝ

namespace OneBasedSequence

/-- Reindex a one-based real sequence as a sequence on `ℕ` using Mathlib's positive-natural
equivalence. Index `n` represents the positive index `n + 1`, so the first term is preserved. -/
def equivNat : OneBasedSequence ≃ (ℕ → ℝ) :=
  Equiv.arrowCongr Equiv.pnatEquivNat (Equiv.refl ℝ)

/-- The term at zero-based index `n` comes from the one-based term at `n + 1`. -/
@[simp] theorem equivNat_apply (x : OneBasedSequence) (n : ℕ) :
    equivNat x n = x n.succPNat := rfl

/-- The one-based term at positive index `n` comes from zero-based index `n - 1`. -/
@[simp] theorem equivNat_symm_apply (x : ℕ → ℝ) (n : ℕ+) :
    equivNat.symm x n = x n.natPred := rfl

end OneBasedSequence
end Real
