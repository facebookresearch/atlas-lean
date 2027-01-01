/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Distributed.ReadyRead

/-! # Interleavings around a ready check -/

namespace Cslib.Distributed.OverwriteNewestRegister

open Cslib.Semantics.Peripheral.SampleReadyProtocol

-- Another reader takes the first publication. The driver reads the second, not the third
-- publication that arrives before delivery.
example {α : Type*} (a b c : α) :
    let ops := [Operation.publish a, .read, .publish b, .read, .publish c]
    let events := [DriverLabel.env (.publish 1 a), .poll true, .env (.read (some (1, a))),
      .env (.publish 2 b), .read (some (2, b)), .env (.publish 3 c), .deliver 2 b]
    (∃ j, j < 6 ∧ events[j]? = some (.read (some (2, b))) ∧
      ∀ k, j < k → k < 6 → ∃ μ, events[k]? = some (.env μ)) ∧
    0 < 2 ∧ (publications ops)[2 - 1]? = some b := by
  intro ops events
  apply ready_read_correct ops events (.idle, some (3, c)) _ rfl 6 2 b rfl
  exact .stepL (.env _ (.publish _ _ _)) (.stepL (.poll _)
    (.stepL (.env _ (.read _)) (.stepL (.env _ (.publish _ _ _))
      (.stepL (.read (.read _)) (.stepL (.env _ (.publish _ _ _))
        (.stepL (.deliver _ _ _) .refl))))))

-- Without a replacement publication, the same intervening read forces a retry, not delivery.
example {α : Type*} (a : α) (next : DriverLabel α) (hnext : ∀ μ, next ≠ .env μ) :
    (driverLTS α).MTr (.idle, none)
      [.env (.publish 1 a), .poll true, .env (.read (some (1, a))), .read none, next]
      (.idle, none) ↔ next = .retry := by
  constructor
  · intro h
    exact Option.some.inj (retry_of_read_none _ _ h 3 4 rfl (by decide)
      (by intro l hl hu; omega) ⟨next, rfl, hnext⟩)
  · rintro rfl
    exact .stepL (.env _ (.publish _ _ _)) (.stepL (.poll _) (.stepL (.env _ (.read _))
      (.stepL (.read (.read _)) (.stepL (.retryEmpty _) .refl))))

end Cslib.Distributed.OverwriteNewestRegister
