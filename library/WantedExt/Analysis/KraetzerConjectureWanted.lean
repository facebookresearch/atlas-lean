/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Analysis.BrennanIntegralMeansSpectrumWanted

/-!
# Kraetzer's conjecture

The integral means spectrum of a conformal map of the unit disk measures how fast the integral
means of `|f'|^t` on circles of radius `r` grow as `r → 1⁻`. Kraetzer's conjecture asserts that
the universal spectrum of bounded normalized univalent maps is `t² / 4` for `-2 ≤ t ≤ 2`.

## References

* [D. Bertilsson, *On Brennan's conjecture in conformal mapping* (§1.1)][bertilsson1999brennan]
-/

@[expose] public section

open MathlibExt.Analysis.HadamardProductCircleBoundWanted

namespace MathlibExt.Analysis.KraetzerConjectureWanted

/-- **Universal integral means spectrum for bounded maps.** For real `t`, `B_b(t)` is the
supremum, in the extended reals, of `β_f(t)` over the maps `f` of the class `S` of normalized
univalent functions on the unit disk (`ClassS`) whose image of the open unit disk is bounded.

Source: [D. Bertilsson, *On Brennan's conjecture in conformal mapping* (§1.1)]
[bertilsson1999brennan]. Bertilsson defines the bounded spectrum by a common growth bound. -/
noncomputable def boundedSpectrum (t : ℝ) : EReal :=
  ⨆ (S : ClassS) (_ : Bornology.IsBounded (S.f '' Metric.ball (0 : ℂ) 1)),
    BrennanIntegralMeansSpectrumWanted.integralMeansSpectrum S.f t

/-- **Kraetzer's conjecture.** The proposition that the universal integral means spectrum for
bounded normalized univalent maps of the unit disk is `B_b(t) = t² / 4` for every real `t` with
`-2 ≤ t ≤ 2`.

Source: [D. Bertilsson, *On Brennan's conjecture in conformal mapping* (§1.1)]
[bertilsson1999brennan]. Bertilsson reports the conjecture based on numerical experiments. -/
def kraetzerConjecture : Prop :=
  ∀ t : ℝ, -2 ≤ t → t ≤ 2 → boundedSpectrum t = ((t ^ 2 / 4 : ℝ) : EReal)

/-- **Kraetzer's conjecture, as a target statement.** For every real `t` with `-2 ≤ t ≤ 2`, the
universal integral means spectrum for bounded normalized univalent maps of the unit disk is
`B_b(t) = t² / 4`. The name records the target statement, not its status; Bertilsson (1999, §1.1)
records it as a conjecture.

Source: [D. Bertilsson, *On Brennan's conjecture in conformal mapping* (§1.1)]
[bertilsson1999brennan]. -/
public theorem_wanted kraetzerConjecture_holds : kraetzerConjecture

end MathlibExt.Analysis.KraetzerConjectureWanted
