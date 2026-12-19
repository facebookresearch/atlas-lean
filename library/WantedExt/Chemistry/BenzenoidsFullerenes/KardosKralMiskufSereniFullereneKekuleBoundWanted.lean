/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Domains.Chemistry.BenzenoidsFullerenes.BenzenoidFullereneModels

/-!
# Kardoš–Král'–Miškuf–Sereni exponential Kekulé count theorem for fullerenes

Every fullerene with $n$ vertices has at least $2^{(n - 380)/61}$ perfect matchings (Kekulé
structures).

## References

F. Kardoš, D. Král', J. Miškuf and J.-S. Sereni, *Fullerene graphs have exponentially many perfect
matchings*, Journal of Mathematical Chemistry 46 (2009), 443–447,
https://doi.org/10.1007/s10910-008-9471-7, read as arXiv:0801.1438v2; J. Petersen, *Die Theorie der
regulären graphs*, Acta Mathematica 15 (1891), 193–220, https://doi.org/10.1007/BF02392606 (not
read; unverified); P. Žigert Pleteršek, *Equivalence of the generalized Zhang–Zhang polynomial and
the generalized cube polynomial*, arXiv:1612.02986v1 (2016).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Chemistry.BenzenoidsFullerenes

open Domains.Chemistry.BenzenoidsFullerenes

/-- Every fullerene graph $F$ with $n$ vertices has $\Phi(F) \ge 1$ and
$\Phi(F) \ge 2^{(n - 380)/61}$, a real power, where $\Phi(F)$ is its number of Kekulé structures
(perfect matchings).

Source: J. Petersen, *Die Theorie der regulären graphs*, Acta Mathematica 15 (1891), 193–220,
https://doi.org/10.1007/BF02392606 (not read; unverified), as cited in P. Žigert Pleteršek,
*Equivalence of the generalized Zhang–Zhang polynomial and the generalized cube polynomial*,
arXiv:1612.02986v1 (2016), §2, p. 3, for $\Phi(F) \ge 1$: it states Petersen's theorem, that every
bridgeless $3$-regular graph has a perfect matching, and concludes that every fullerene graph has
one; F. Kardoš, D. Král', J. Miškuf and J.-S. Sereni, *Fullerene graphs have exponentially many
perfect matchings*, Journal of Mathematical Chemistry 46 (2009), 443–447,
https://doi.org/10.1007/s10910-008-9471-7, read as arXiv:0801.1438v2 (Corollary 2.2, p. 6), for
$\Phi(F) \ge 2^{(n - 380)/61}$. -/
public theorem_wanted fullerene_kekuleCount_exponential {V : Type*} (F : FullereneGraph V) :
    1 ≤ kekuleCount F.graph ∧
      (2 : ℝ) ^ (((Nat.card V : ℝ) - 380) / 61) ≤ (kekuleCount F.graph : ℝ)

end WantedExt.Chemistry.BenzenoidsFullerenes
