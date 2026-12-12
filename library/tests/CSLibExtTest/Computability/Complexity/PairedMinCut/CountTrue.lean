/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PairedMinCut.CountTrue

open MetaMathlibExt.TM2Program
open CSLibExt.Complexity.NPComplete.PairedMinCut.CountTrue

example : Run prog 2 ⟨some .scan, true, st [] [] 5⟩
    ⟨some .done, false, st [] [] 5⟩ := by
  simpa using run [] 5 true

example : Run prog 4 ⟨some .scan, false, st [true] [] 0⟩
    ⟨some .done, false, st [true] [] 1⟩ := by
  simpa using run [true] 0 false

example : Run prog 4 ⟨some .scan, true, st [false] [] 2⟩
    ⟨some .done, false, st [false] [] 2⟩ := by
  simpa using run [false] 2 true

example : Run prog 8 ⟨some .scan, false, st [true, false, true] [] 3⟩
    ⟨some .done, false, st [true, false, true] [] 5⟩ := by
  simpa using run [true, false, true] 3 false
