/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Distributed.PerfectChannelSystems
import Mathlib.Data.Finset.Insert

open Cslib.Distributed.LossyChannelSystems Cslib.Distributed.PerfectChannelSystems

private abbrev readTrue : Finset (Bool × Operation Empty Unit Bool × Bool) :=
  {(false, .receive () true, true)}

-- The initial and final words can both be nonempty.
example : StateReachable readTrue (false, [true, false]) true := by
  rw [stateReachable_iff]
  exact ⟨[false], .single ⟨.receive () true, Finset.mem_singleton_self _, rfl⟩⟩

-- A requested message behind the head cannot be taken. An empty channel also blocks.
example (w : List Bool) : ¬(lts readTrue).UnlabelledTr (false, [false, true]) (true, w) := by
  simp [unlabelledTr_iff, readTrue]

example (w : List Bool) : ¬(lts readTrue).UnlabelledTr (false, []) (true, w) := by
  simp [unlabelledTr_iff, readTrue]

-- Sending appends on the right.
example : (lts {(false, .send () true, true)}).UnlabelledTr
    (false, [false]) (true, [false, true]) :=
  ⟨.send () true, Finset.mem_singleton_self _, rfl⟩

-- A skip can change the control state while preserving the entire word.
example : (lts {(false, .action none, true)}).UnlabelledTr
    (false, [true, false]) (true, [true, false]) :=
  ⟨.action none, Finset.mem_singleton_self _, rfl⟩

-- With no table edges there is no step, even to idle or drop the message.
example (y : Bool × List Bool) : ¬(lts ∅).UnlabelledTr (false, [true]) y := by
  simp [unlabelledTr_iff]

-- A path of length zero still witnesses reachability.
example : StateReachable ∅ (false, [true]) false :=
  ⟨[true], [], .refl⟩

-- The reliable FIFO model takes the same receive step from a nonempty channel.
example : (toChandyLamport readTrue false).lts.UnlabelledTr
    ⟨fun _ => false, fun _ => [true, false]⟩ ⟨fun _ => true, fun _ => [false]⟩ :=
  (unlabelledTr_iff_chandyLamport readTrue (false, [true, false]) (true, [false])).mp
    ⟨.receive () true, Finset.mem_singleton_self _, rfl⟩
