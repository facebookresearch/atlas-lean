/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Soluble groups with a splitting automorphism of prime order (Kourovka Notebook Problem 1.10)

Kourovka Notebook, Archive of Solved Problems, Problem 1.10 (Yu. M. Gorchakov): an automorphism `φ`
of a group `G` is splitting if `g g^φ ⋯ g^(φ^(n-1)) = 1` for every `g ∈ G`, where `n` is the order
of `φ`. Is a soluble group admitting a regular splitting automorphism of prime order necessarily
nilpotent?
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.SplittingAutomorphismSolubleNilpotentKourovka1Problem10

@[expose] public section

namespace MathlibExt.GroupTheory.SplittingAutomorphismSolubleNilpotentKourovka1Problem10Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 1.10 (Yu. M.
Gorchakov). UnsolvedMath record UM-00700008 (`KOU-1.10`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Automorphisms are elements of `MulAut G`; `φ` has prime order `p` (`orderOf φ = p`), so the
splitting product has `p` factors `(φ ^ i) g`, `i < p`. Regular means fixed-point-free: `φ g = g`
only for `g = 1`. Soluble is `Group.IsSolvable` (finite derived length) and nilpotent is
`Group.IsNilpotent`; `G` may be infinite. The second target drops the regularity condition, as the
Archive records.
-/

/--
Resolved true: the Kourovka Archive adds that the answer is yes "even without the regularity
condition on the automorphism" (Khukhro 1980): a soluble group with a splitting automorphism of
prime order is nilpotent. This implies the first target. Source: E. I. Khukhro and V. D. Mazurov
(eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49
(2026), Archive of Solved Problems, Problem 1.10 (Yu. M. Gorchakov); resolution: E. I. Khukhro,
Algebra and Logic 17 (1978), 402-406; E. I. Khukhro, Algebra and Logic 19 (1980), 77-84, Kourovka
Archive, Problem 1.10 (yes, and even without the regularity condition).
-/
public theorem_wanted splittingAutSolubleNilpotent_holds : splittingAutSolubleNilpotent

end MathlibExt.GroupTheory.SplittingAutomorphismSolubleNilpotentKourovka1Problem10Wanted
