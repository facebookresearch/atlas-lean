/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.HessenbergModular
public import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.Module

/-!
# Interpolation along chains of modular triples

A modular invariant has constant first differences along a string of consecutive modular
triples. Two such strings with the same first two values give a relation between their
endpoints after clearing an integer denominator.

## References

* [A. Abreu and A. Nigro, *Chromatic symmetric functions from the modular law*
  (Propositions 2.2–2.4)][abreuNigro2021modular].
-/

namespace StanleyStembridge.Hessenberg

/-- A rational vector-valued invariant satisfies the modular law if the sum of the two
endpoint values is twice the middle value on both kinds of modular triple. -/
@[expose] public def SatisfiesModularLaw {n : ℕ} {A : Type*} [Add A]
    (F : Hessenberg n → A) : Prop :=
  ∀ lo mid hi, ModularTriple lo mid hi → F mid + F mid = F lo + F hi

/-- Values on a chain of modular triples vary linearly with the index, so long as the requested
index stays between zero and the specified final index. -/
public theorem interpolate_chain {n : ℕ} {A : Type*} [AddCommGroup A] (F : Hessenberg n → A)
    (hF : SatisfiesModularLaw F) {N : ℕ} (u : ℕ → Hessenberg n)
    (ht : ∀ k, k + 2 ≤ N → ModularTriple (u (k + 2)) (u (k + 1)) (u k))
    (k : ℕ) (hk : k ≤ N) : F (u k) = F (u 0) + k • (F (u 1) - F (u 0)) := by
  have he (i : ℕ) (hi : i + 2 ≤ N) : F (u (i + 2)) - F (u (i + 1)) =
      F (u (i + 1)) - F (u i) := by
    have h := hF _ _ _ (ht i hi)
    abel_nf at h ⊢
    grind only
  have hd (i : ℕ) (hi : i + 1 ≤ N) : F (u (i + 1)) - F (u i) = F (u 1) - F (u 0) := by
    induction i with
    | zero => rfl
    | succ i ih => exact (he i hi).trans (ih (by omega))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, ← add_assoc, ← ih (by omega), ← hd k hk]
    abel

end StanleyStembridge.Hessenberg
