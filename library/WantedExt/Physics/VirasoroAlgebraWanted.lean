/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.Int.Notation

@[expose] public noncomputable section

namespace WantedExt.Physics.VirasoroAlgebraWanted

/-- **Virasoro algebra.** The Virasoro algebra $\mathrm{Vir}$ is the complex vector space with
basis $\{L_m : m \in \mathbb{Z}\} \cup \{c\}$, with the bilinear, antisymmetric bracket determined
by $[L_m, L_n] = (m-n)\,L_{m+n} + \frac{c}{12}\,m(m^2-1)\,\delta_{m+n,0}$ and $[c, L_m] = 0$ for
$m, n \in \mathbb{Z}$, where $\delta_{m+n,0}$ is $1$ when $m + n = 0$ and $0$ otherwise.

Source: D. Tong, *Lectures on String Theory*, University of Cambridge Part III lecture notes
(arXiv:0908.0333v3), §4.5.2, p. 95. -/
public def_wanted virasoroAlgebra :
    { B : (Option ℤ →₀ ℂ) →ₗ[ℂ] (Option ℤ →₀ ℂ) →ₗ[ℂ] (Option ℤ →₀ ℂ) //
      (∀ x y, B x y = -(B y x)) ∧
      (∀ m n : ℤ,
        B (Finsupp.single (some m) (1 : ℂ)) (Finsupp.single (some n) (1 : ℂ)) =
          ((m - n : ℤ) : ℂ) • Finsupp.single (some (m + n)) (1 : ℂ) +
            (if m + n = 0
              then ((m : ℂ) * ((m : ℂ) ^ 2 - 1) / 12) • Finsupp.single none (1 : ℂ)
              else 0)) ∧
      (∀ m : ℤ,
        B (Finsupp.single none (1 : ℂ)) (Finsupp.single (some m) (1 : ℂ)) = 0) }

end WantedExt.Physics.VirasoroAlgebraWanted
