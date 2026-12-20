/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PrincessRosesHelperValueFive
import MathlibExt.GameTheory.SpragueGrundyValues

/-!
# Sprague–Grundy values of P&R Helper on region L

Let `x ≤ y ≤ z` be natural numbers with `z ≥ x + y` and `y ≤ 2x` (the region `L`). Theorem 13 of
Friedman's paper gives the Sprague–Grundy value of the P&R Helper position `[x, y, z]`: zero if
`x`, `y`, `z` are all even, one if `x` and `y` are even and `z` is odd, two if
`y + 2z - 2x ≡ 3 (mod 4)`, three if `y + 2z - 2x ≡ 1 (mod 4)`, four if `x` and `z` are odd and `y`
is even, and five if `x` is odd and `y` and `z` are even.

The modules for the values zero to five prove each of these criteria on `L`. Every triple of `L`
meets one of them: for odd `y`, `y + 2z - 2x` is odd, so it is `≡ 1` or `≡ 3 (mod 4)`, and for even
`y`, the parities of `x` and `z` choose one of the other four. A position equivalent to one Nim
heap is equivalent to no other (`equiv_nimHeap_iff_eq_of_equiv_nimHeap`), so each triple of `L`
has the value that its criterion gives, and no other.

## Main results

* `MetaMathlibExt.princessRosesHelper_equiv_nimHeap_iff_of_mem_L`: for `x ≤ y ≤ z` in `L` and
  every `n`, the position `[x, y, z]` of P&R Helper is equivalent to `*n` exactly when Theorem 13
  gives it the value `n`.

## References

* Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*, INTEGERS 26 (2026),
  Article G4, Section 3.2, Theorem 13 (pp. 11–13).
  <https://math.colgate.edu/~integers/aag4/aag4.pdf>
-/

namespace MetaMathlibExt

open SpragueGrundy

/-- **Sprague–Grundy values of P&R Helper on region L.** Let $x \le y \le z$ be natural numbers
with $z \ge x + y$ and $y \le 2x$ (the region $L$). For every natural number $n$, the P&R Helper
game started at $[x, y, z]$ is equivalent to the Nim heap of size $n$ (that is, has
Sprague–Grundy value $n$) if and only if one of the following holds: $n = 0$ and $x$, $y$, $z$
are all even; $n = 1$, $x$ and $y$ are even and $z$ is odd; $n = 2$ and
$y + 2z - 2x \equiv 3 \pmod 4$; $n = 3$ and $y + 2z - 2x \equiv 1 \pmod 4$; $n = 4$, $x$ and $z$
are odd and $y$ is even; $n = 5$, $x$ is odd and $y$ and $z$ are even.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Theorem 13 (`integers-2026-G4-thm-13`), region `L`. -/
public theorem princessRosesHelper_equiv_nimHeap_iff_of_mem_L (x y z n : ℕ)
    (hxy : x ≤ y) (hyz : y ≤ z) (hL : x + y ≤ z ∧ y ≤ 2 * x) :
    Equiv (princessRosesHelper (x, y, z)) (nimHeap n) ↔
      (n = 0 ∧ Even x ∧ Even y ∧ Even z) ∨
        (n = 1 ∧ Even x ∧ Even y ∧ Odd z) ∨
        (n = 2 ∧ (y + 2 * z - 2 * x) % 4 = 3) ∨
        (n = 3 ∧ (y + 2 * z - 2 * x) % 4 = 1) ∨
        (n = 4 ∧ Odd x ∧ Even y ∧ Odd z) ∨
        (n = 5 ∧ Odd x ∧ Even y ∧ Even z) := by
  have h0 := princessRosesHelper_equiv_nimHeap_zero_iff x y z hxy hyz
  have h1 := princessRosesHelper_equiv_nimHeap_one_iff_of_add_le x y z hxy hyz hL.1
  have h2 := princessRosesHelper_equiv_nimHeap_two_iff_of_mem_L x y z hxy hyz hL
  have h3 := princessRosesHelper_equiv_nimHeap_three_iff_of_mem_L x y z hxy hyz hL
  have h4 := princessRosesHelper_equiv_nimHeap_four_iff_of_mem_L x y z hxy hyz hL
  have h5 := princessRosesHelper_equiv_nimHeap_five_iff_of_mem_L x y z hxy hyz hL
  constructor
  · intro h
    -- The triple meets one of the six criteria, and a position equivalent to that Nim heap is
    -- equivalent to no other, so `n` is the value of that criterion.
    have eq_of {m : ℕ} (hm : Equiv (princessRosesHelper (x, y, z)) (nimHeap m)) : n = m :=
      (equiv_nimHeap_iff_eq_of_equiv_nimHeap hm n).1 h
    rcases Nat.even_or_odd y with hy | hy
    · rcases Nat.even_or_odd x with hx | hx <;> rcases Nat.even_or_odd z with hz | hz
      · exact .inl ⟨eq_of (h0.2 ⟨hx, hy, hz⟩), hx, hy, hz⟩
      · exact .inr (.inl ⟨eq_of (h1.2 ⟨hx, hy, hz⟩), hx, hy, hz⟩)
      · exact .inr (.inr (.inr (.inr (.inr ⟨eq_of (h5.2 ⟨hx, hy, hz⟩), hx, hy, hz⟩))))
      · exact .inr (.inr (.inr (.inr (.inl ⟨eq_of (h4.2 ⟨hx, hy, hz⟩), hx, hy, hz⟩))))
    · -- For odd `y`, `y + 2z - 2x` is odd.
      rw [Nat.odd_iff] at hy
      rcases (by omega : (y + 2 * z - 2 * x) % 4 = 3 ∨ (y + 2 * z - 2 * x) % 4 = 1) with
        ht | ht
      · exact .inr (.inr (.inl ⟨eq_of (h2.2 ht), ht⟩))
      · exact .inr (.inr (.inr (.inl ⟨eq_of (h3.2 ht), ht⟩)))
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact h0.2 h
    · exact h1.2 h
    · exact h2.2 h
    · exact h3.2 h
    · exact h4.2 h
    · exact h5.2 h

end MetaMathlibExt
