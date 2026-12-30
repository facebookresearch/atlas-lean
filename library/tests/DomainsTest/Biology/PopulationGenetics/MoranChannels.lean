/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.MoranChannels

open WantedExt.Biology.MoranGraphicalRepresentationWanted

example (e : Channel 0) : False := by
  cases e <;> exact Fin.elim0 ‹Fin 0›

example : Channel.neutral (0 : Fin 1) 0 ≠ Channel.selective 0 0 := by decide

example (N : ℕ) (s : Set (Channel N)) : MeasurableSet s := trivial
