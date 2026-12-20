/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Basic
public import MathlibExt.Analysis.Complex.InjectiveDiskMapExtremalDeriv

@[expose] public section

namespace WantedExt.Analysis.HartogsFigureWanted

open MathlibExt.Analysis.Complex.InjectiveDiskMapExtremalDerivWanted

/-- **Two-block Hartogs figure.** For integers $m, k \ge 1$ and reals $0 < a < 1$ and $0 < b < 1$,
the Hartogs figure $H_{a,b}^{m,k}$ is the subset of the unit polydisc
$\mathbb{D}^m \times \mathbb{D}^k$, where $\mathbb{D} = \{s \in \mathbb{C} : |s| < 1\}$ is the
open unit disc, consisting of the points $(z, w)$ for which at least one of the following holds:
$|z_j| > a$ for every $j$, or $|w_j| < b$ for every $j$.

Source: Jiří Lebl, *Tasty Bits of Several Complex Variables*, v4.5 (December 9, 2026), §2.1,
Theorem 2.1.4 and Figure 2.2, p. 49; §1.1, Definition 1.1.1, p. 13, for the unit polydisc
(https://www.jirka.org/scv/scv.pdf). -/
def_wanted hartogsFigure (m k : ℕ) (_hm : 1 ≤ m) (_hk : 1 ≤ k)
    (a b : ℝ) (_ha : 0 < a ∧ a < 1) (_hb : 0 < b ∧ b < 1) :
    { H : Set ((Fin m → ℂ) × (Fin k → ℂ)) //
      ∀ (z : Fin m → ℂ) (w : Fin k → ℂ), (z, w) ∈ H ↔
        ((∀ j : Fin m, z j ∈ unitDisk) ∧ (∀ j : Fin k, w j ∈ unitDisk) ∧
          ((∀ j : Fin m, a < ‖z j‖) ∨ ∀ j : Fin k, ‖w j‖ < b)) }

end WantedExt.Analysis.HartogsFigureWanted
