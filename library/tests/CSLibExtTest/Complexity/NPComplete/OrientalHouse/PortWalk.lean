/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.OrientalHouse.PortWalk

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Net Track PortWalk

variable {A : Type} [DecidableEq A] (N : Net A) (a : A)

-- A single seam has no spacer. The west track returns on the left track.
example :
    let hop := turn N (fun _ => 1) (fun _ => by decide) ∘ mate (fun _ => 1)
    hop (.jack a 0 0 false) = .jack a 1 0 true := by
  rfl

-- A private circle skips the physical link altogether.
example (len : A → ℕ) (live : ∀ a, 0 < len a) :
    (turn N len live ∘ mate len) (.outlet (a, dummy)) = .mouth (a, before) := by
  rfl
