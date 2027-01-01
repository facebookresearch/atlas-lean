/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.MonomialGenerators
import Mathlib.Data.ZMod.Basic

/-!
# Tests for irredundant monomial lists

The empty generating set needs no terms. Over a ring with zero divisors the principal up-set
of an exponent still has just that exponent as its minimal generator.
-/

namespace MvPolynomial

example (A : Type*) [CommRing A] [Nontrivial A] {d : ℕ} (K : List (Fin d →₀ ℕ))
    (h : Ideal.span ((fun m => monomial m (1 : A)) '' {m | m ∈ K}) = ⊥)
    (hk : ∀ i : Fin K.length,
      Ideal.span ((fun m => monomial m (1 : A)) '' {m | m ∈ K.eraseIdx i.val}) ≠ ⊥) :
    K = [] := by
  obtain ⟨L, hL, _, hu⟩ := exists_unique_irredundant_monomial_generators A
    (∅ : Set (Fin d →₀ ℕ))
  have he : L = [] := List.eq_nil_iff_forall_not_mem.mpr fun m hm =>
    (show m ∈ (∅ : Set (Fin d →₀ ℕ)) from (hL ▸ (show m ∈ {x | x ∈ L} from hm)).1).elim
  subst L
  exact (hu K (by simpa using And.intro h hk)).eq_nil

example {d : ℕ} (r : Fin d →₀ ℕ) :
    ∃ L : List (Fin d →₀ ℕ), {m | m ∈ L} = {r} ∧
      Ideal.span ((fun m => monomial m (1 : ZMod 4)) '' {m | m ∈ L}) =
        Ideal.span ((fun m => monomial m (1 : ZMod 4)) '' Set.Ici r) := by
  have : Nontrivial (ZMod 4) := ⟨0, 1, by decide⟩
  obtain ⟨L, hL, ⟨hg, _⟩, _⟩ := exists_unique_irredundant_monomial_generators (ZMod 4) (Set.Ici r)
  refine ⟨L, hL.trans ?_, hg⟩
  ext m
  change (r ≤ m ∧ ∀ n, r ≤ n → n ≤ m → m = n) ↔ m = r
  exact ⟨fun h => h.2 r le_rfl h.1, by rintro rfl; exact ⟨le_rfl, fun _ => le_antisymm⟩⟩

end MvPolynomial
