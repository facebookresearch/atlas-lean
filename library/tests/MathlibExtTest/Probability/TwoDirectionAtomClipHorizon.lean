/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TwoDirectionAtomClipHorizon
import Mathlib.Tactic

/-! # Finite clipping time for two-sided atom caps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, *Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011), §6.1.2, Definition 6.9, p. 173. Vadhan characterizes a weak source by an atom ceiling. The simultaneous conditional caps and the finite stopping bound for deletion are local. -/

namespace TwoDirectionAtomClipHorizonTest
open MathlibExt.Probability.TwoDirectionAtomClipHorizon

example : let L := fun i : Bool × Bool ↦ {(i.1, !i.2)}
    let R := fun i : Bool × Bool ↦ {(!i.1, i.2)}
    clip (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) L R 3 (false, true) = 1 / 8 := by
  have h := (four_cells (1 / 2) (by norm_num) (by norm_num)).1 3 (false, true)
  norm_num at h
  exact h

end TwoDirectionAtomClipHorizonTest
