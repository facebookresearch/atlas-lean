/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Order.Atoms

/-!
# Minimal ring extensions

An inclusion of rings `R ⊂ S` is a minimal ring extension when it is proper and no ring lies
strictly between `R` and `S`; the sources define this for commutative rings. Inside `S` this says
that the subring `R` is a coatom of the lattice of subrings of `S`: a maximal proper subring.

## Main definitions

* `Subring.IsMinimalRingExtension`: a subring `R` of a ring `S` such that `R ⊂ S` is a minimal
  ring extension.

## Main statements

* `Subring.isMinimalRingExtension_iff`: `R ≠ ⊤`, and every subring containing `R` is `R` or `⊤`.

## References

* [M. Ben Nasr and N. Jarboui, *A simple proof of the Ferrand–Olivier classification of the
  minimal ring extensions of a field* (§1, p. 31)][bennasr2022simple]
* [R. Kumar and A. Gaur, *On minimal ring extensions* (§1, pp. 1–2)][kumar2020minimal]
-/

@[expose] public section

namespace Subring

variable {S : Type*} [Ring S]

/-- **Minimal ring extension.** Let $S$ be a ring, not necessarily commutative, and $R$ a subring of
$S$. A subring contains the identity of $S$, so $R$ and $S$ have the same identity. The
inclusion $R \subseteq S$ is a minimal ring extension when $R \ne S$ and the only subrings $T$ of
$S$ with $R \subseteq T$ are $R$ and $S$: no subring of $S$ lies strictly between $R$ and $S$.
The zero ring has no proper subring, so it is no minimal extension of any of its subrings.

Source: introduced here, for the minimal ring extensions of [M. Ben Nasr and N. Jarboui, *A simple
proof of the Ferrand–Olivier classification of the minimal ring extensions of a field* (§1,
p. 31)][bennasr2022simple], the definition before Theorem 1, and of [R. Kumar and A. Gaur, *On
minimal ring extensions* (§1, pp. 1–2)][kumar2020minimal], which are defined there for commutative
rings with identity. -/
def IsMinimalRingExtension (R : Subring S) : Prop :=
  IsCoatom R

-- The definition spelled out: `R` is proper, and every subring containing `R` is `R` or `⊤`.
theorem isMinimalRingExtension_iff {R : Subring S} :
    R.IsMinimalRingExtension ↔ R ≠ ⊤ ∧ ∀ T : Subring S, R ≤ T → T = R ∨ T = ⊤ := by
  refine ⟨fun h => ⟨h.1, fun T hRT => ?_⟩, fun h => ⟨h.1, fun T hRT => ?_⟩⟩
  · rcases eq_or_lt_of_le hRT with hRT | hRT
    · exact Or.inl hRT.symm
    · exact Or.inr (h.2 T hRT)
  · exact (h.2 T hRT.le).resolve_left (ne_of_gt hRT)

-- A minimal ring extension is proper.
theorem IsMinimalRingExtension.ne_top {R : Subring S} (h : R.IsMinimalRingExtension) : R ≠ ⊤ :=
  h.1

end Subring
