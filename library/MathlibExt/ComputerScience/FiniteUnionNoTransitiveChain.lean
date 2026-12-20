/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Function.Defs
import Mathlib.Order.OrderIsoNat


/-!
# No infinite transitive chains in a finite union of well-founded relations

For a finite family of relations whose swaps are well-founded, no sequence relates every
earlier term to every later term in their union. The proof inducts on the family size,
using an increasing subsequence that either forms an adjacent chain in the first relation
or avoids that relation on every ordered pair. No transitivity assumption is required.

## Main results

- `MathlibExt.ComputerScience.FiniteUnionNoTransitiveChain.
no_infinite_transitive_chain_of_finite_union_wellFounded`
  excludes infinite all-pairs chains in a finite union of relations with well-founded swaps.

## References

S. Berardi, P. Oliva and S. Steila, "Proving termination of programs having
transition invariants of height ω", _Proceedings of the 15th Italian Conference on
Theoretical Computer Science (ICTCS 2014)_, CEUR Workshop Proceedings 1231, 2014,
pp. 237–240, https://ceur-ws.org/Vol-1231/short1.pdf, §3; R. Diestel, _Graph Theory_,
5th edition, Graduate Texts in Mathematics 173, Springer, 2017, §9.1, Theorem 9.1.2.
-/

public section

namespace MathlibExt.ComputerScience.FiniteUnionNoTransitiveChain

/-- **No infinite transitive chains in a finite union of well-founded relations.** Let
$T_1, \dots, T_k$ be well-founded relations on $S$ and $T = T_1 \cup \dots \cup T_k$.
Then there is no infinite sequence $s_0, s_1, \dots$ in $S$ with $(s_i, s_j) \in T$ for
all $i < j$. Each relation is swapped in `WellFounded` because Lean excludes chains with
the later term as the first argument. This is the Ramsey step that turns a disjunctively
well-founded transition invariant into a termination proof.

Sources: S. Berardi, P. Oliva and S. Steila, "Proving termination of programs having
transition invariants of height ω", _Proceedings of the 15th Italian Conference on
Theoretical Computer Science (ICTCS 2014)_, CEUR Workshop Proceedings 1231, 2014,
pp. 237–240, https://ceur-ws.org/Vol-1231/short1.pdf, §3; R. Diestel, _Graph Theory_,
5th edition, Graduate Texts in Mathematics 173, Springer, 2017, §9.1, Theorem 9.1.2. -/
public theorem no_infinite_transitive_chain_of_finite_union_wellFounded
    {S : Type*} (k : ℕ) (T : Fin k → S → S → Prop)
    (hT : ∀ l, WellFounded (Function.swap (T l))) :
    ¬ ∃ s : ℕ → S, ∀ i j : ℕ, i < j → ∃ l, T l (s i) (s j) := by
  induction k with
  | zero =>
    rintro ⟨s, hs⟩
    obtain ⟨l, _⟩ := hs 0 1 Nat.zero_lt_one
    exact Fin.elim0 l
  | succ k ih =>
    rintro ⟨s, hs⟩
    obtain ⟨g, hg | hg⟩ := exists_increasing_or_nonincreasing_subseq' (T 0) s
    · exact (wellFounded_iff_isEmpty_descending_chain.mp (hT 0)).false ⟨s ∘ g, hg⟩
    · apply ih (fun l => T l.succ) (fun l => hT l.succ)
      refine ⟨s ∘ g, ?_⟩
      intro i j hij
      obtain ⟨l, hl⟩ := hs (g i) (g j) (g.strictMono hij)
      refine Fin.cases ?_ (fun l hl => ⟨l, hl⟩) l hl
      exact fun hl => (hg i j hij hl).elim

end MathlibExt.ComputerScience.FiniteUnionNoTransitiveChain
