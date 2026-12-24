/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.AsymmetricTropicalFermatWeber
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Asymmetric tropical Fermat–Weber sets of equidistant trees: target statements

Target statements about the asymmetric tropical Fermat–Weber set `FW(V)` of equidistant trees,
from Comăneci and Joswig: its dimension bound and the position of the tropical median consensus
tree.
-/

public section

namespace WantedExt.Biology.Phylogenetics.AsymmetricTropicalFermatWeber

open MathlibExt.Combinatorics.Optimization.AsymmetricTropicalFermatWeber
open Domains.Biology.Phylogenetics.AsymmetricTropicalFermatWeber

/-- For `m ≥ 1` sites on `N ≥ 2` leaves that satisfy the ultrametric inequality, the dimension of
the Fermat–Weber set `FW(V)`, that of its affine span, is at most
`min(N - 1, gcd(m, N choose 2)) - 1`. Without sites `FW(V)` is the whole hyperplane of coordinate
sum zero, and with fewer than two leaves there are no coordinates.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), Corollary 19 (p. 13). -/
public theorem_wanted finrank_vectorSpan_fermatWeberSet_leafPair_add_one_le {N m : ℕ}
    (hN : 2 ≤ N) (hm : 0 < m) (v : Fin m → LeafPair N → ℝ) (hv : ∀ s, IsUltrametricVector (v s)) :
    Module.finrank ℝ (vectorSpan ℝ (fermatWeberSet v)) + 1 ≤ min (N - 1) (Nat.gcd m (N.choose 2))

/-- For `m ≥ 1` sites that satisfy the ultrametric inequality, the tropical median consensus tree
lies in their Fermat–Weber set `FW(V)`. With no sites `FW(V)` is the whole hyperplane of
coordinate sum zero and has no tropical vertices; the source's consensus methods take at least one
tree.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), Definition 20 and the paragraph after it (p. 13). -/
public theorem_wanted medianConsensus_mem_fermatWeberSet {N m : ℕ} (hm : 0 < m)
    (v : Fin m → LeafPair N → ℝ) (hv : ∀ s, IsUltrametricVector (v s)) :
    medianConsensus v ∈ fermatWeberSet v

end WantedExt.Biology.Phylogenetics.AsymmetricTropicalFermatWeber
