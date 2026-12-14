/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.NisanGenerator

open Cslib.NisanGeneratorWanted

-- Two levels on natural numbers with `h 0 = (· + 1)` and `h 1 = (· * 2)`: the four blocks
-- are `x`, `2x`, `x + 1` and `2(x + 1)`, in binary order of the index.
example : nisanBlock 2 3 ![(· + 1), (· * 2)] ![false, false] = 3 := rfl
example : nisanBlock 2 3 ![(· + 1), (· * 2)] ![false, true] = 6 := rfl
example : nisanBlock 2 3 ![(· + 1), (· * 2)] ![true, false] = 4 := rfl
example : nisanBlock 2 3 ![(· + 1), (· * 2)] ![true, true] = 8 := rfl

-- The order of application matters: `h 0` is applied first.
example : nisanBlock 2 3 ![(· * 2), (· + 1)] ![true, true] = 7 := rfl

-- The closed form agrees on a three-level instance.
example : nisanBlock 3 1 ![(· + 1), (· * 3), (· + 5)] ![true, false, true] =
    (List.ofFn fun i : Fin 3 => (![true, false, true] i, ![(· + 1), (· * 3), (· + 5)] i)).foldl
      (fun y p => if p.1 then p.2 y else y) 1 := by
  decide

-- The generator's block function is `nisanBlock` on the seed's functions.
example (b : ℕ) (H : Finset (Block b → Block b)) (hH : H.Nonempty)
    (hpair : ∀ x y : Block b, x ≠ y → ∀ u v : Block b,
      (H.filter fun h => h x = u ∧ h y = v).card * (2 ^ b) ^ 2 = H.card)
    (k : ℕ) (s : Seed b H k) (β : Fin k → Bool) :
    (nisanGenerator b H hH hpair).val k s β = nisanBlock k s.1 (fun i => (s.2 i).val) β :=
  rfl
