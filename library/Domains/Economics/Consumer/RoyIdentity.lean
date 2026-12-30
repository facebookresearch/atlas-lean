/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Consumer.ExpenditureDuality
public import Mathlib.Analysis.Calculus.FDeriv.Prod
import Domains.Economics.Consumer.Roy

@[expose] public section

open Filter Topology

namespace Economics.Consumer

/-- **Roy's identity.** For finitely many goods, let `u` be utility on the nonnegative
orthant `Set.Ici 0`, and let `v(p, w) = indirectUtility u (Set.Ici 0) p w` be the supremum
of utility over affordable nonnegative bundles. At any price vector `p₀` and wealth `w₀`, suppose
`x₀` attains this supremum. If `v` is jointly differentiable
at `(p₀, w₀)` with derivative `v'` and nonzero wealth partial `v' (0, 1)`, then for every
good `i`, `x₀ i = -v' (Pi.single i 1, 0) / v' (0, 1)`. Every Marshallian demand at
`(p₀, w₀)` equals `x₀`, so demand there is single-valued.

Utility outside the nonnegative orthant is unused. The neighborhood boundedness
hypothesis makes the real-valued supremum in the statement explicit, excluding the
default value of real `sSup` on an unbounded set; attainment supplies nonemptiness
at the optimum. No budget-exhaustion assumption is imposed on competing demands.

Riley's Proposition 4.3-3 assumes strictly positive prices `p₀ > 0` and budget exhaustion
`p₀ ⬝ᵥ x₀ = w₀`; the general case without those two assumptions is proved here.

Source: J. G. Riley, *Essential Microeconomics*, Chapter 4.3 (Consumer choice and
duality), Proposition 4.3-3 (Roy's Identity),
http://www.econ.ucla.edu/riley/ESSMICRO/R4/R4-3.pdf. -/
public theorem roy_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : (ι → ℝ) → ℝ) (p₀ x₀ : ι → ℝ) (w₀ : ℝ)
    (v' : ((ι → ℝ) × ℝ) →L[ℝ] ℝ)
    (hbdd : ∀ᶠ q : (ι → ℝ) × ℝ in 𝓝 (p₀, w₀),
      BddAbove (u '' budgetSet (Set.Ici 0) q.1 q.2))
    (hx : IsMarshallianDemand u (Set.Ici 0) p₀ w₀ x₀)
    (hdiff : HasFDerivAt (fun q : (ι → ℝ) × ℝ =>
      indirectUtility u (Set.Ici 0) q.1 q.2) v' (p₀, w₀))
    (hwealth : v' (0, 1) ≠ 0) :
    (∀ i, x₀ i = -v' (Pi.single i 1, 0) / v' (0, 1)) ∧
      ∀ y : ι → ℝ, IsMarshallianDemand u (Set.Ici 0) p₀ w₀ y → y = x₀ :=
  ⟨fun i => roys_identity hbdd hx hdiff hwealth i,
    fun _ hy => isMarshallianDemand_unique_of_hasFDerivAt hbdd hy hx hdiff hwealth⟩

end Economics.Consumer
