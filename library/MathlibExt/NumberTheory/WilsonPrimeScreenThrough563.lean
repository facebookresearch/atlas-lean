/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.NormNum

/-! # The Wilson prime screen through 563 -/

namespace MetaMathlibExt

/-- **The Wilson primes through 563 are 5, 13, and 563, and none passes the cube test.**
The square of each of these primes divides $(p-1)!+1$ and there are no others in this
range. Dividing by $p^2$ and reducing modulo $p$ gives $1,4,290$, respectively.

Source: K. Conrad, [*When is −1 a square modulo primes?*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/minus1squaremodp.pdf),
Appendix A, p. 3. This checks a bounded portion of the reported list. The cube digits and
bounded enumeration certificate are derived here. -/
public theorem wilson_prime_screen_through_563 :
    (∀ p : ℕ, p ≤ 563 → (p.Prime ∧ p^2 ∣ (p-1).factorial+1 ↔ p ∈ [5,13,563])) ∧
    ([5,13,563].map (fun p : ℕ ↦ ((p-1).factorial+1)/p^2%p)) = [1,4,290] ∧
    ∀ p ∈ [5,13,563], ¬p^3 ∣ (p-1).factorial+1 := by
  have table : ((List.range 564).filter fun p ↦ p.Prime ∧ p^2 ∣ (p-1).factorial+1)=[5,13,563] := by
    decide +kernel
  refine ⟨?_,by decide +kernel,?_⟩
  · intro p hp; rw [← table,List.mem_filter]; simp [List.mem_range,show p<564 by omega]
  · intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> decide +kernel

end MetaMathlibExt
