/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Pi
public import CSLibExt.Complexity.Hastad.LongCode.Encoding

/-!
# Local equations of Håstad's long-code test on one edge

For one edge of a projection game with projection `π : Fin LA → Fin LB`, Håstad's test reads a
folded long code `A` of the right label at `g : Fin LB → Bool` and a folded long code `B` of the
left label at `f` and at `h = f · (g ∘ π) · μ`, where `μ` flips each coordinate independently
with probability `ρ = p / q`, and accepts when `A(g) · B(f) = B(h)`.

`localTests p q LA LB π` lists these tests as linear equations over GF(2) on local variables:
an entry `(j, i₁, i₂, b)` stands for the equation `A[j] ⊕ B[i₁] ⊕ B[i₂] = b`, where
`j < 2 ^ (LB - 1)` and `i₁, i₂ < 2 ^ (LA - 1)` index the folded tables and the folding signs are
absorbed into `b`. Each test appears with multiplicity proportional to its probability, and tests
with `i₁ = i₂` are omitted.

## References

* [J. Håstad, *Some optimal inapproximability results* (§5, Theorem 5.4)][hastad2001optimal]: the
  test.
* [J. Håstad, *Some optimal inapproximability results* (§2.5, Definition 2.31)][hastad2001optimal]:
  folding.
-/

@[expose] public section

namespace Cslib.Complexity.Hastad

/-- **Local equations of Håstad's test.** For a projection `π : Fin LA → Fin LB` and noise rate
`p / q`, the list of local equations `(j, i₁, i₂, b)`, read `A[j] ⊕ B[i₁] ⊕ B[i₂] = b`, of
Håstad's long-code test on an edge with projection `π`, as described in the module docstring. -/
def localTests (p q LA LB : ℕ) (π : Fin LA → Fin LB) : List (ℕ × ℕ × ℕ × Bool) :=
  (List.finRange (2 ^ LB)).flatMap fun ky => (List.finRange (2 ^ LA)).flatMap fun ku =>
    (List.finRange (2 ^ LA)).flatMap fun kz =>
      LongCode.localBlock p q π ((LongCode.cube LB).symm ky) ((LongCode.cube LA).symm ku)
        ((LongCode.cube LA).symm kz)

end Cslib.Complexity.Hastad
