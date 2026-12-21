/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Transducers.SequentialImage

open Cslib.Automata Cslib.Automata.SequentialTransducerImageWanted

-- Empty transition outputs and an infinite ambient output alphabet are both allowed.
example (L : Language Bool) (h : L.IsRegular) :
    let S : SequentialTransducer Unit Bool ℕ :=
      ⟨fun _ _ => ((), []), (), Set.univ, [1], fun _ => [2]⟩
    Language.IsRegular ({w | ∃ x ∈ L, S.Translates x w} : Language ℕ) :=
  sequential_transducer_image_isRegular _ h
