/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.DiscreteSingleDelay

open WantedExt.Biology.DiscreteSingleDelayWanted

namespace DomainsTest.Biology.Physiology.DiscreteSingleDelay

#check @discrete_single_delay_model

-- The characterization read off the bundle: a model trajectory starts at the bolus value.
example (p : Params) (G I : ℝ → ℝ) (h : (discrete_single_delay_model p).1 G I) :
    G 0 = p.G_b + p.G_Δ :=
  (((discrete_single_delay_model p).2 G I).1 h).2.2.1

end DomainsTest.Biology.Physiology.DiscreteSingleDelay
