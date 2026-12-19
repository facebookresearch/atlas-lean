/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeSignedPellOrbitsAtNineteenOfNormThirtySix

open MetaMathlibExt

example : (⟨44,-10⟩ : Zsqrtd 19) * ⟨170,39⟩ = ⟨70,16⟩ :=
  three_signed_pell_orbits_at_nineteen_of_norm_thirty_six.2
