/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SignedWiringCalibrationFibers

namespace InformationTheory

open SignedWiring

-- One extra pilot is enough on two wires, no matter how large the future bank is.
example {J : Type*} (z : Bool → Bool) (w : J → Bool → Bool) :
    ∃ p : Fin 1 → Bool → Bool, controls z (Sum.elim (fun a : Empty => a.elim) p) w := by
  classical
  apply (signed_wiring_calibration_fibers 1 z _ w).2
  intro s
  unfold keys
  apply Finset.card_image_le.trans
  apply Finset.card_le_card (fun i hi => Finset.mem_univ i) |>.trans
  decide


end InformationTheory
