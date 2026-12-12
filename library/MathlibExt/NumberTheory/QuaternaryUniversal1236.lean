/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Universality of the diagonal form with coefficients 1, 2, 3, 6

## References

* A. Dujella, [*Number Theory*, §5.3](https://web.math.pmf.unizg.hr/~duje/pdf/section5-3.pdf),
  Example 5.16, p. 124.
-/

namespace MetaMathlibExt

private def cyc {α : Type*} (i : Fin 4) (a b c d : α) : α × α × α × α :=
  match i with
  | 0 => (a,b,c,d)
  | 1 => (b,c,d,a)
  | 2 => (c,d,a,b)
  | 3 => (d,a,b,c)

private def signed {α : Type*} [Neg α] (b : Bool) (x : α) := if b then -x else x

private lemma triple_mod_three (a b c d : ℤ) : ∃ A B C D : ℤ,
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 ∧ 3 ∣ A + B + C := by
  have tab : ∀ a b c d : ZMod 3, ∃ i : Fin 4, ∃ j k : Bool,
      let v := cyc i a b c d
      v.1 + signed j v.2.1 + signed k v.2.2.1 = 0 := by decide
  obtain ⟨i,j,k,he⟩ := tab a b c d
  let v := cyc i a b c d
  refine ⟨v.1, signed j v.2.1, signed k v.2.2.1, v.2.2.2, ?_, ?_⟩
  · fin_cases i <;> cases j <;> cases k <;> simp [v,cyc,signed] <;> ring
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    fin_cases i <;> cases j <;> cases k <;> simpa [v,cyc,signed] using he

private lemma convert_three {a b c : ℤ} (h : 3 ∣ a + b + c) (hp : a % 2 = b % 2) :
    ∃ y z t : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = 2 * y ^ 2 + 3 * z ^ 2 + 6 * t ^ 2 := by
  obtain ⟨z,hz⟩ := h
  let k := (a + b) / 2
  let y := (a - b) / 2
  let t := (k - c) / 3
  have h₁ : a + b = 2 * k := by dsimp [k]; omega
  have h₂ : a - b = 2 * y := by dsimp [y]; omega
  have h₃ : k - c = 3 * t := by dsimp [t]; omega
  refine ⟨y,z,t,?_⟩
  have e₁ : a = z + t + y := by omega
  have e₂ : b = z + t - y := by omega
  have e₃ : c = z - 2 * t := by omega
  rw [e₁,e₂,e₃]; ring

/-- **Universality of the form $(1,2,3,6)$.** Every natural number $n$ can be written
as $n=x^2+2y^2+3z^2+6t^2$ with $x,y,z,t$ integers.

Source: A. Dujella, [*Number Theory*, §5.3](https://web.math.pmf.unizg.hr/~duje/pdf/section5-3.pdf),
Example 5.16, p. 124; zero is included by taking all coordinates zero. -/
public theorem quaternary_universal_1236 (n : ℕ) :
    ∃ x y z t : ℤ, (n : ℤ) = x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + 6 * t ^ 2 := by
  obtain ⟨a,b,c,d,hn⟩ := Nat.sum_four_squares n
  have h : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = n := by exact_mod_cast hn
  obtain ⟨A,B,C,D,he,h₃⟩ := triple_mod_three a b c d
  have hh : ∃ y z t : ℤ, A ^ 2 + B ^ 2 + C ^ 2 = 2 * y ^ 2 + 3 * z ^ 2 + 6 * t ^ 2 := by
    rcases (show A % 2 = B % 2 ∨ A % 2 = C % 2 ∨ B % 2 = C % 2 by omega) with hp|hp|hp
    · exact convert_three h₃ hp
    · obtain ⟨y,z,t,hy⟩ := convert_three (a := A) (b := C) (c := B)
        (by convert h₃ using 1; ring) hp
      exact ⟨y,z,t,by linarith⟩
    · obtain ⟨y,z,t,hy⟩ := convert_three (a := B) (b := C) (c := A)
        (by convert h₃ using 1; ring) hp
      exact ⟨y,z,t,by linarith⟩
  obtain ⟨y,z,t,hy⟩ := hh
  exact ⟨D,y,z,t,by linarith⟩

end MetaMathlibExt
