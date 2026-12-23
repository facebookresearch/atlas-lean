/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Zayn Blore

Adapted from `CsdLean4/Mathlib/Analysis/InnerProductSpace/Gleason/Core.lean` of
https://github.com/zblore/csd-lean4 at revision 1cd5cbe8aa660f1611cf5705a19b37bd3596df2c.
Changes: module paths and the namespace moved under `MathlibExt`; documentation edited.
-/
module

public import MathlibExt.Analysis.InnerProductSpace.Gleason.Reduction
public import MathlibExt.Analysis.InnerProductSpace.Gleason.General

/-!
# Gleason's theorem, finite-dimensional: the core lemma discharged, the theorem proved

`Gleason/General.lean` proves the core lemma (`frameFunction_regular_sphere`) and
`Gleason/Reduction.lean` proves the theorem from it. This file joins the two.

* `coreLemma` — the core lemma in the form `Gleason/Reduction.lean` consumes: `CoreLemma` holds.
* `ProjectionPackage.gleason_representation` — **Gleason's theorem for `ℂᴺ`, `N ≥ 3`:** for
  every projection package `OP` there is a unique density matrix `ρ` with `OP.p P = Re Tr(ρ P)`
  for every orthogonal projection `P`. No hypothesis beyond `N ≥ 3`; the proof uses no axioms
  beyond `propext`, `Classical.choice` and `Quot.sound`.

What is and is not claimed. This is the finite-dimensional theorem (`ℂᴺ`, `N ≥ 3`) for probability
assignments on orthogonal projections. The infinite-dimensional theorem, dimension `2` (where the
statement fails) and Busch's generalisation to effects (POVMs) (not read; unverified) are not proved
here.

## Source

Gleason 1957, *J. Math. Mech.* **6**, 885 (Theorem 2.8, the nonnegative core lemma; Theorem 3.5,
regularity in dimension at least three; Theorem 4.1, the trace representation); Cooke, Keane, Moran
1985, *Math. Proc. Cambridge Philos. Soc.* **98**, 117 (not read; unverified), the elementary proof
of the core lemma followed in `Gleason/Sphere.lean` through `Gleason/General.lean`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace MathlibExt.Analysis.Gleason

-- The core lemma, in the form `Gleason/Reduction.lean` consumes.
theorem coreLemma : CoreLemma := fun f _ hf h0 => frameFunction_regular_sphere f hf h0

variable {N : ℕ}

/-- **Gleason's theorem for $\mathbb{C}^N$.** Let $N \ge 3$ be a natural number and $p$ a projection
package on $\mathbb{C}^N$: a function $p$ from $N \times N$ complex matrices to $\mathbb{R}$ with
$p(P) \ge 0$ for every orthogonal projection $P$ (a matrix with $P^2 = P$ and $P^* = P$, where $P^*$
is the conjugate transpose), $p(I) = 1$ for the identity matrix $I$, and $p(P + Q) = p(P) + p(Q)$
for all orthogonal projections $P$, $Q$ with $PQ = 0$. Then there is exactly one $N \times N$
complex matrix $\rho$ that is positive semidefinite (Hermitian, with $v^* \rho v \ge 0$ for every
$v \in \mathbb{C}^N$), has $\operatorname{tr} \rho = 1$, and satisfies
$p(P) = \operatorname{Re} \operatorname{tr}(\rho P)$ for every orthogonal projection $P$.

Source: A. M. Gleason, *Measures on the closed subspaces of a Hilbert space*, J. Math. Mech. 6
(1957), 885-893, Theorems 3.5 and 4.1, in the finite-dimensional complex case; the uniqueness is
derived here. -/
theorem ProjectionPackage.gleason_representation (OP : ProjectionPackage N) (hN : 3 ≤ N) :
    ∃! ρ : Matrix (Fin N) (Fin N) ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      ∀ P, IsStarProjection P → OP.p P = ((ρ * P).trace).re :=
  OP.gleason_representation_of_core coreLemma hN

end MathlibExt.Analysis.Gleason

end
