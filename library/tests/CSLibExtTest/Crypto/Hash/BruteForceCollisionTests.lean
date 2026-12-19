/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Hash.BruteForceCollision

/-!
# Tests for brute-force collision search

* **Five messages, four digests.** `mod4 : Fin 5 → Fin 4` is reduction modulo `4`. The search over
  `[0, 1, 2, 3, 4]` queries the five messages in order and returns the collision `(0, 4)`; by
  `search_spec`, with `D` all of `Fin 4`, its collision finder wins with probability `1`.
* **Two-bit digests.** `twoBits : Fin 5 → BitVec 2` keeps the two low bits, and `5 = 2 ^ 2 + 1`
  distinct messages suffice.
* **The counting hypothesis is needed.** For the identity of `Fin 4`, four distinct messages give
  no collision: the search fails, and its collision finder loses whatever its fallback message
  (`collAdvantage_eq_zero_of_injective`).
* **Repeated messages.** Against a constant function, the search over `[0, 0]` fails: it never
  returns a pair of equal messages. Over `[0, 1]` it returns `(0, 1)`.
-/

@[expose] public section

namespace Cslib.Crypto.BruteForceCollisionTests

open Cslib.Crypto.Framework Cslib.Crypto.BruteForceCollision

/-! ### Five messages, four digests -/

/-- Reduction modulo `4`, from `Fin 5` to `Fin 4`. -/
def mod4 (i : Fin 5) : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩

/-- The five elements of `Fin 5`, in order. -/
def five : List (Fin 5) := [0, 1, 2, 3, 4]

example : (search five).queries mod4 = five := by decide

example : (search five).run mod4 = some (0, 4) := by decide

example : IsCollision mod4 (0, 4) :=
  (search_spec five (by decide)).2.1 mod4 (0, 4) (by decide)

/-- The collision finder for `mod4` over `five` wins with probability `1`. -/
theorem collAdvantage_finder_mod4 (m₀ : Fin 5) :
    collAdvantage ⟨PMF.pure (), fun _ => mod4⟩ (finder mod4 five m₀) = 1 :=
  ((search_spec five (by decide)).2.2.1 Finset.univ mod4 (fun _ => Finset.mem_univ _)
    (by simp [five])).2 m₀

/-! ### Two-bit digests -/

/-- The two low bits of an element of `Fin 5`. -/
def twoBits (i : Fin 5) : BitVec 2 := BitVec.ofNat 2 i.val

example : (search five).run twoBits = some (0, 4) := by decide

/-- `2 ^ 2 + 1 = 5` distinct messages suffice for two-bit digests. -/
theorem collAdvantage_finder_twoBits (m₀ : Fin 5) :
    collAdvantage ⟨PMF.pure (), fun _ => twoBits⟩ (finder twoBits five m₀) = 1 :=
  ((search_spec (T := BitVec 2) five (by decide)).2.2.2 2 twoBits rfl).2 m₀

/-! ### The counting hypothesis is needed -/

example : (search ([0, 1, 2, 3] : List (Fin 4))).run (id : Fin 4 → Fin 4) = none := by decide

/-- With as many messages as digests, an injective function defeats the search. -/
theorem collAdvantage_finder_id (m₀ : Fin 4) :
    collAdvantage ⟨PMF.pure (), fun _ => id⟩ (finder (id : Fin 4 → Fin 4) [0, 1, 2, 3] m₀) = 0 :=
  collAdvantage_eq_zero_of_injective _ (fun _ => Function.injective_id) _

/-! ### Repeated messages -/

example : (search ([0, 0] : List (Fin 2))).run (fun _ => (0 : Fin 1)) = none := by decide

example : (search ([0, 1] : List (Fin 2))).run (fun _ => (0 : Fin 1)) = some (0, 1) := by
  decide

end Cslib.Crypto.BruteForceCollisionTests
