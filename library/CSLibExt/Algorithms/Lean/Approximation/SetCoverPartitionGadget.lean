/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Tactic.Push

/-!
# Set Cover partition gadgets

A gadget is an indexed family of subsets of a finite universe. A label names a side and its
complement; the two sides are not stored separately. Separation means every compatible request
on at most `t` labels is witnessed. Equivalently, no family of at most `t` sides, choosing at most
one side per label, covers the universe. This is the binary no-cover condition, not the more
general many-way partition system or the hardness reduction itself.

## References

* Carsten Lund and Mihalis Yannakakis, *On the Hardness of Approximating Minimization Problems*,
  J. ACM 41(5) (1994), 960–981, [§3.1 and §3.2, Lemma 3.2](https://doi.org/10.1145/185675.306789).
* Uriel Feige, *A Threshold of ln n for Approximating Set Cover*, J. ACM 45(4) (1998), 634–652,
  [Definition 3.1(4)](https://doi.org/10.1145/285055.285059), for the related many-way system.
-/

public section

namespace Cslib.Algorithms.Approximation

variable {Γ U : Type*}

/-- **Separation up to `t` labels for a Set Cover partition gadget.** Let `side` be the family of
subsets `S_b` of the finite universe `U` indexed by the finite label type `Γ`. For every pair of
disjoint finite sets of labels `P` and `Q` with `P.card + Q.card ≤ t`, some point lies in every
`S_b` for `b ∈ P` and in no `S_b` for `b ∈ Q`. At `t = 0` only the empty request is tested, so this
requires a point of `U` even if there are no labels. See Lund–Yannakakis, §3.1 before Lemma 3.2,
for the equivalent no-cover condition. -/
def SeparatesUpTo [Finite Γ] [Finite U] (side : Γ → Set U) (t : ℕ) : Prop :=
  ∀ P Q : Finset Γ, Disjoint P Q → P.card + Q.card ≤ t →
    ∃ u : U, (∀ b ∈ P, u ∈ side b) ∧ (∀ b ∈ Q, u ∉ side b)

/-- **Separation and the signed no-cover condition.** For a finite label type and universe, the
gadget separates up to `t` labels exactly when taking the union of positive sides indexed by `P`
and complementary sides indexed by `Q` never covers the universe for disjoint `P` and `Q` of
combined size at most `t`. This includes `t = 0`: the empty union must not cover the universe. -/
theorem separatesUpTo_iff_no_cover [Finite Γ] [Finite U] (side : Γ → Set U) (t : ℕ) :
    SeparatesUpTo side t ↔
      ∀ P Q : Finset Γ, Disjoint P Q → P.card + Q.card ≤ t →
        (⋃ b ∈ P, side b) ∪ (⋃ b ∈ Q, (side b)ᶜ) ≠ Set.univ := by
  classical
  have noncover (P Q : Finset Γ) :
      (⋃ b ∈ P, side b) ∪ (⋃ b ∈ Q, (side b)ᶜ) ≠ Set.univ ↔
        ∃ u : U, (∀ b ∈ Q, u ∈ side b) ∧ (∀ b ∈ P, u ∉ side b) := by
    simp only [ne_eq, Set.eq_univ_iff_forall, Set.mem_union, Set.mem_iUnion, Set.mem_compl_iff]
    push Not
    exact exists_congr fun _ => and_comm
  constructor
  · intro h P Q hd hc
    exact (noncover P Q).2 (h Q P hd.symm (by simpa [Nat.add_comm] using hc))
  · intro h P Q hd hc
    exact (noncover Q P).1 (h Q P hd.symm (by simpa [Nat.add_comm] using hc))

end Cslib.Algorithms.Approximation
