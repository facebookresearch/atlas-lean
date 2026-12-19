/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.TestingSufficientLikelihood

open InformationTheory MathlibExt.Probability.Statistics.Sufficiency

-- Perfectly distinguishable hypotheses give an infinite likelihood at the first atom.
example : IsSufficientPMF (fun b : Bool => if b then PMF.pure true else PMF.pure false)
    (fun x => PMF.pure true x / PMF.pure false x) :=
  likelihood_ratio_sufficient _ _
