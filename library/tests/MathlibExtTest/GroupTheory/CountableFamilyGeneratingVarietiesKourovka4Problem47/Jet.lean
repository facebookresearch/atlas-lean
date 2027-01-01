/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CountableFamilyGeneratingVarietiesKourovka4Problem47.Jet

namespace GroupLawSeparation

example (b : ℕ → F) :
    observe b (H (-5) (1, 0)) + observe b (H (-1) (1, 0)) = b 5 := by
  simpa [gate, show Odd (-1 : ℤ) from ⟨-1, by decide⟩, χ_prime b (show Nat.Prime 5 by decide)]
    using jet b (show Odd 5 from ⟨2, rfl⟩) (-1) (1, 0)

example (b : ℕ → F) (a : A) : observe b (H 6 a) + observe b (H 2 a) = 0 := by
  simpa [gate, show ¬Odd (2 : ℤ) by decide] using jet b (show Odd 3 from ⟨1, rfl⟩) 2 a

example (b : ℕ → F) (d : ℤ) (y : K) :
    observe b (H (3 * d) (0, y)) + observe b (H d (0, y)) = 0 := by
  simpa [gate] using jet b (show Odd 3 from ⟨1, rfl⟩) d (0, y)

example (B : (Bool →₀ F) →ₗ[F] (Bool →₀ F) →ₗ[F] F)
    (hs : ∀ i j, B (Finsupp.single i 1) (Finsupp.single j 1) =
      B (Finsupp.single j 1) (Finsupp.single i 1))
    (hd : ∀ i, B (Finsupp.single i 1) (Finsupp.single i 1) = 1) :
    let v : Bool →₀ F := Finsupp.single false 1 + Finsupp.single true 1
    B v v = 0 := by
  intro v
  simpa [v, Finsupp.linearCombination_single, CharTwo.add_self_eq_zero]
    using diag B LinearMap.id (fun _ => 1) 1 hs (by simpa using hd) v

end GroupLawSeparation
