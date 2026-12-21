/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.CommunicationComplexity.PublicSimulation

open MathlibExt.Computability.CommunicationComplexity

-- The singleton seed case incurs no extra communication and no extra error.
example (p : Protocol (Bool × Unit) (Bool × Unit)) :
    ∃ P : PublicCoinProtocol Bool Bool (Unit × Unit), P.cost = p.depth ∧
      ∀ x y, P.errorProb (· && ·) x y = privateErrorProb p (· && ·) x y := by
  obtain ⟨P, hcost, herr⟩ := exists_public_simulation_private p
  exact ⟨P, hcost, herr _⟩
