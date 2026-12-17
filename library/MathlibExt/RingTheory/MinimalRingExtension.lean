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
that the subring `R` is a coatom of the lattice of subrings of `S`, a maximal proper subring, so
Mathlib's `IsCoatom R` expresses it.

## Main statements

* `Subring.isCoatom_iff_eq_or_eq_top`: `R` is a coatom exactly when `R ≠ ⊤` and every subring
  containing `R` is `R` or `⊤`.

## References

* [M. Ben Nasr and N. Jarboui, *A simple proof of the Ferrand–Olivier classification of the
  minimal ring extensions of a field* (§1, p. 31)][bennasr2022simple]
* [R. Kumar and A. Gaur, *On minimal ring extensions* (§1, pp. 1–2)][kumar2020minimal]
-/

@[expose] public section

namespace Subring

variable {S : Type*} [Ring S]

/-- **Minimal ring extensions are coatoms.** Let $S$ be a ring, not necessarily commutative, and $R$
a subring of $S$. A subring contains the identity of $S$, so $R$ and $S$ have the same identity. The
inclusion $R \subseteq S$ is a minimal ring extension when $R \ne S$ and the only subrings $T$ of
$S$ with $R \subseteq T$ are $R$ and $S$: no subring of $S$ lies strictly between $R$ and $S$.
This holds exactly when $R$ is a coatom of the lattice of subrings of $S$.
The zero ring has no proper subring, so it is no minimal extension of any of its subrings.

Source: the statement is derived here, for the minimal ring extensions of [M. Ben Nasr and
N. Jarboui, *A simple proof of the Ferrand–Olivier classification of the minimal ring extensions of
a field* (§1, p. 31)][bennasr2022simple], the definition before Theorem 1, and of [R. Kumar and
A. Gaur, *On minimal ring extensions* (§1, pp. 1–2)][kumar2020minimal], which are defined there for
commutative rings with identity. -/
theorem isCoatom_iff_eq_or_eq_top {R : Subring S} :
    IsCoatom R ↔ R ≠ ⊤ ∧ ∀ T : Subring S, R ≤ T → T = R ∨ T = ⊤ :=
  ⟨fun h => ⟨h.1, fun _ hRT => (h.le_iff.1 hRT).symm⟩,
    fun h => ⟨h.1, fun T hRT => (h.2 T hRT.le).resolve_left hRT.ne'⟩⟩

end Subring
