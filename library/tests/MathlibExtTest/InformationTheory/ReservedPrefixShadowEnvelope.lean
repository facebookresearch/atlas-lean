/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ReservedPrefixShadowEnvelope
import Mathlib.Tactic

open InformationTheory

-- Two reserved leaves at depth two may initially share their whole first edge. The envelope
-- instead occupies both first-level prefixes, without changing either terminal depth.
example : PrefixReservation {[]} [0,0,2] [1,2,2] := by
  let U : Finset (List Bool) := {[]}; let V : Finset (List Bool) := {[false]}
  let W : Finset (List Bool) := {[false,false],[true,false]}
  have last : PrefixReservation W [2] [2] := by
    have t := @PrefixReservation.grow W W ∅ ∅ [] [] (by rfl) (by simp) (by simp; exact .done)
    simpa [W] using t
  have next : PrefixReservation V [0,2] [1,2] := by
    have t := @PrefixReservation.grow V ∅ V V [2] [2] (by simp) (by simp) (by
      simpa [V,W] using last)
    simpa [V] using t
  have old : PrefixReservation U [0,0,2] [1,1,2] := by
    have t := @PrefixReservation.grow U ∅ U ∅ [0,2] [1,2] (by simp) (by simp)
      (by simpa [U,V] using next)
    simpa [U] using t
  simpa [prefixShadow,U] using (reserved_prefix_shadow_envelope U U _ _ old le_rfl (by decide)).1
