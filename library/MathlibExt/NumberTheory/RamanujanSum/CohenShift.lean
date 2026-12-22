/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RamanujanSum.Identities

/-!
# Cohen's shifted Ramanujan sum

## References

* L. Tóth, *Proofs, generalizations and analogs of Menon's identity: a survey*, §1.1 (1.2).
-/

namespace MetaMathlibExt
open Finset

/-- **Cohen's shifted Ramanujan sum.** For $n>0$ and $s\in\mathbb Z$, the sum of $c_n(a-s)$
over the units $a$ modulo $n$ equals $\mu(n)c_n(s)$.

Source: L. Tóth, [*Proofs, generalizations and analogs of Menon's identity*](https://arxiv.org/pdf/2110.07271v1), §1.1, (1.2), p. 3. -/
public theorem sum_ramanujanSum_sub_units (n : ℕ) [NeZero n] (s : ℤ) :
    ∑ a : (ZMod n)ˣ, ramanujanSum n (((a : ZMod n).val : ℤ) - s) =
      (ArithmeticFunction.moebius n : ℂ) * ramanujanSum n s := by
  classical
  have hunit (b : (ZMod n)ˣ) : ∑ a : (ZMod n)ˣ, ZMod.stdAddChar ((b*a : (ZMod n)ˣ) : ZMod n) =
      (ArithmeticFunction.moebius n : ℂ) := by
    rw [← ramanujanSum_one]
    simpa [ramanujanSum] using Fintype.sum_equiv (Equiv.mulLeft b)
      (fun a : (ZMod n)ˣ => ZMod.stdAddChar ((b*a : (ZMod n)ˣ) : ZMod n))
      (fun a : (ZMod n)ˣ => ZMod.stdAddChar (a : ZMod n)) (fun _ => rfl)
  simp only [ramanujanSum, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
  simp only [sub_eq_add_neg, mul_add, AddChar.map_add_eq_mul]
  rw [sum_comm, mul_sum]
  calc
    _ = ∑ b : (ZMod n)ˣ, (ArithmeticFunction.moebius n : ℂ) *
        ZMod.stdAddChar ((b : ZMod n) * -(s : ZMod n)) := by
      apply sum_congr rfl
      intro b _
      rw [← sum_mul, ← hunit b]
      rfl
    _ = _ := Fintype.sum_equiv (Equiv.neg _) _ _ (by intro b; simp)

end MetaMathlibExt
