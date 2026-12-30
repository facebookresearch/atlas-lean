/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GobelSequenceFirstNonintegral2600725

/-! # Integrality on either side of the Göbel sequence cutoff -/

open MetaMathlibExt

example : (∃ z : ℤ, gobelSequence 2600725 2 9010 = z) ∧
    ¬∃ z : ℤ, gobelSequence 2600725 2 9011 = z := by
  obtain ⟨h, hprev⟩ := gobelSequence_first_nonintegral_2600725
  exact ⟨hprev 9010 (by decide) (by decide), h⟩
