/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BeardwoodHaltonHammersley

@[expose] public section

namespace MathlibExt.Probability.BeardwoodHaltonHammersleyConstantWanted

/-- **Statement of the Gaudio–Jaillet lower bound.** The proposition that the
Beardwood–Halton–Hammersley constant $\beta_2$ of the unit square is at least $0.6277$, that is,
$0.6277 \le \beta_2$. -/
def gaudioJaillet2020LowerBound : Prop :=
  (6277 : ℝ) / 10000 ≤ β₂

end MathlibExt.Probability.BeardwoodHaltonHammersleyConstantWanted
