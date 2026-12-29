/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Notation

/-!
# Van der Waerden numbers `W(3, k)`: definitions

Monochromatic progressions in an initial interval (`HasMonoAP`) and the intervals that force
`W(3, k)` (`ForcesThreeK`). These are definitions of
`WantedExt.Combinatorics.VanDerWaerdenThreeKErdosProblem721Wanted`, moved here unchanged (names
included) so that proofs can import them.

Source: T. F. Bloom, Erdős Problems, Problem #721, https://www.erdosproblems.com/721 (status
SOLVED). UnsolvedMath record UM-30006993 (`EP-721`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.VanDerWaerdenThreeKErdosProblem721Wanted

/-- **Monochromatic arithmetic progressions in an initial interval.** Let $c$ be a red/blue
colouring of the natural numbers, given as a map to the Booleans ($\mathrm{true}$ is red,
$\mathrm{false}$ is blue), let $b$ be a colour and let $\ell$ and $N$ be natural numbers. Then $c$
has an $\ell$-term arithmetic progression of colour $b$ inside $\{1, \dots, N\}$ if there are
natural numbers $a$ and $d > 0$ such that for every $i < \ell$ we have $1 \le a + id \le N$ and
$c(a + id) = b$. -/
def HasMonoAP (c : ℕ → Bool) (b : Bool) (ℓ N : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i < ℓ, 1 ≤ a + i * d ∧ a + i * d ≤ N ∧ c (a + i * d) = b

/-- **Intervals forcing the van der Waerden number $W(3, k)$.** For natural numbers $N$ and $k$,
the interval $\{1, \dots, N\}$ forces $W(3, k)$ if every red/blue colouring of the natural numbers
has, inside $\{1, \dots, N\}$, a red $3$-term arithmetic progression or a blue $k$-term arithmetic
progression (progressions have common difference $d > 0$). Equivalently $W(3, k) \le N$, where the
van der Waerden number $W(3, k)$ is the least $n$ such that every red/blue colouring of
$\{1, \dots, n\}$ has a red $3$-term or a blue $k$-term arithmetic progression. -/
def ForcesThreeK (N k : ℕ) : Prop :=
  ∀ c : ℕ → Bool, HasMonoAP c true 3 N ∨ HasMonoAP c false k N

end MathlibExt.Combinatorics.VanDerWaerdenThreeKErdosProblem721Wanted
