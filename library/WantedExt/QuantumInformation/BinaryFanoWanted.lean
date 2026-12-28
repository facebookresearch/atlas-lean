/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
import MathlibExt.InformationTheory.ConditionalMutualInformation
import WantedExt.InformationTheory.HammingJohnsonVariationalRateWanted

/-!
# Binary Fano inequality
-/

namespace InformationTheory

/-- **Binary Fano inequality.** Let $q$ be a joint probability mass function for two bits
$X,Y$, with $X$ uniform. For the agreement probability $p = q(0,0) + q(1,1) \in [0,1]$,
the bound attributed to Watrous is $I(X;Y) \ge 1 - h_2(p)$, where mutual information and
binary entropy $h_2(p) = H(p,1-p)$ are in bits. Zero masses are allowed, with
$0 \log_2 0 = 0$, including when $p = 0$ or $p = 1$.

Source: [J. Watrous, *The Theory of Quantum Information* (§5.3, Lemma 5.54,
(5.300)–(5.305), pp. 304–305)][watrous2018theory] (not read; unverified). -/
theorem_wanted binary_fano_inequality (q : PMF (Fin 2 × Fin 2))
    (hX : ∀ a, ((q.map Prod.fst) a).toReal = 1 / 2) (p : Set.Icc (0 : ℝ) 1)
    (hp : (q (0, 0)).toReal + (q (1, 1)).toReal = p) :
    1 - binaryEntropyBits p ≤ finiteMutualInformation q

end InformationTheory
