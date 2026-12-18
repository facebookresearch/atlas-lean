/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import MathlibExt.Analysis.Complex.HaymanAdmissibility

/-!
# Angular Taylor expansion of the logarithm
-/

@[expose] public section

namespace MetaMathlibExt

open scoped Topology

/-- **Angular Taylor expansion of the logarithm.** Let $G$ be holomorphic on the disc
$|z| < \rho$, let $0 < r < \rho$, and suppose $G$ takes positive real values on a real
neighbourhood of $r$. For fixed $r$ and real $\theta \to 0$,
$$\log G(re^{i\theta}) = \log G(r) + i\theta a(r)
  - \tfrac12\theta^2 b(r) + O(\theta^3),$$
where $a$ and $b$ are the Hayman auxiliary functions. The complex-valued remainder is
bounded in norm by a constant times $|\theta|^3$ near zero.

Here `Complex.log` represents the local holomorphic logarithm normalized by the real
logarithm of $G(r)$: positivity at $r$ and continuity keep $G$ in the slit plane locally.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge
University Press (2009), §VIII.5.1, equations (46)–(48), p. 564,
https://ac.cs.princeton.edu/home/AC.pdf. -/
public theorem_wanted hayman_angular_logarithm_taylor
    (G : ℂ → ℂ) (ρ r : ℝ)
    (hG : AnalyticOn ℂ G (Metric.ball (0 : ℂ) ρ))
    (hr : 0 < r) (hrρ : r < ρ)
    (hpos : ∀ᶠ x : ℝ in 𝓝 r, 0 < (G (x : ℂ)).re ∧ (G (x : ℂ)).im = 0) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun θ : ℝ =>
        Complex.log (G ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) -
          (Complex.log (G (r : ℂ)) + Complex.I * (θ : ℂ) *
            (haymanAuxiliaryA G r : ℂ) - ((θ ^ 2 * haymanAuxiliaryB G r / 2 : ℝ) : ℂ)))
      (fun θ : ℝ => θ ^ 3)

end MetaMathlibExt
