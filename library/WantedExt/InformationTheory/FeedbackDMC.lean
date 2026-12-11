/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.FeedbackDMC

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace InformationTheory.FeedbackDMC

variable {A B : Type*} [Fintype B]

/-- **Feedback does not increase the capacity of a discrete memoryless channel.** For a stationary
channel on nonempty finite alphabets, the vanishing-error capacities of fixed-length codes with
and without noiseless causal output feedback both equal $\sup_{P_X} I(X;Y)$ in bits per use.
At each error tolerance the rate is the blocklength liminf of the supremum of achievable log
message sizes divided by blocklength, with average error for a uniform message. Neither zero-error
capacity nor variable-length feedback coding is asserted.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of
August 16, 2024, §23.1, Definitions 23.1–23.2 and Theorem 23.3, pp. 442–443. The stationary
memoryless capacity identity is stated here as a proof target for finite alphabets, with rates in
bits per channel use.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem_wanted feedback_dmc_capacity [Fintype A] [Nonempty A] (W : A → PMF B) :
    let C := ENNReal.ofReal (⨆ p : PMF A,
      finiteMutualInformation (p.bind fun a => (W a).map (Prod.mk a)))
    Tendsto (rate W true) (𝓝[>] (0 : ℝ)) (𝓝 C) ∧ Tendsto (rate W false) (𝓝[>] (0 : ℝ)) (𝓝 C)

end InformationTheory.FeedbackDMC
