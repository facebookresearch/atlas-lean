/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.ContextPlusPlusComponents

/-!
# Context++ regression model of microRNA site efficacy

`contextPlusPlusScore` combines feature preprocessing, a separate fitted regression for each
canonical site type, a cap at each site, and addition on one fixed transcript. A singleton gives
the score of one site. The inputs are measured features and supplied model parameters; the model
neither extracts features from sequences nor estimates coefficients. The isoform-weighted score
is a different quantity: see `cumulativeWeightedScore`.

Source: Agarwal, Bell, Nam and Bartel, “Predicting effective microRNA target sites in mammalian
mRNAs”, *eLife* **4** (2015), e05005, doi:10.7554/eLife.05005, Tables 1 and 3, Figure 4 and
“Improvement over previous methods”.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Omics.ContextPlusPlusScore

/-- For a finite set `H` of sites for one microRNA on a fixed transcript, the total context++ score
is `S = ∑ h ∈ H, s(h)` in log₂ fold-change units. For a site of type `t`,
`s(h) = min (β₀(t) + ∑ ℓ, β(t,ℓ) · z(h,ℓ)) (cap t)`. The caps for 8mer, 7mer-m8, 7mer-A1
and 6mer are −0.03, −0.02, −0.01 and 0, respectively; the minimum is taken **before** summing.
For a scaled feature, let `y = log₁₀(x)` if it is log-transformed (requiring raw `x > 0`),
otherwise `y = x`. Then `z = (y − q05(t,ℓ)) / (q95(t,ℓ) − q05(t,ℓ))`, without clipping,
using percentiles on the transformed scale with `q05 < q95`. An already encoded coordinate has
`z = x`. A singleton gives `s(h)`; distinct sites with equal scores count separately. -/
def contextPlusPlusScore {p : ℕ} {ι : Type*} (m : Regression p) (features : Fin p → FeatureScale)
    (sites : Finset ι) (siteType : ι → SiteType)
    (raw : ι → (ℓ : Fin p) → (features ℓ).Input) : ℝ :=
  transcriptScore sites fun h => m.scoreFromFeatures features (siteType h) (raw h)

end Domains.Biology.Omics.ContextPlusPlusScore
