/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SolvableLERFBaumslagSolitarKourovka16Problem2
import MathlibExt.GroupTheory.BaumslagSolitarGenerators
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Data.Rat.Cast.CharZero

/-!
# Exponential scaling in a Baumslag–Solitar group

Conjugation by the stable letter multiplies exponents by the base. The action on the
rationals by translation and dilation distinguishes the resulting powers.
-/

public section

namespace MathlibExt.GroupTheory.SolvableLERFBaumslagSolitarKourovka16Problem2Wanted.BS1

open MetaMathlibExt

/-- **Exponential scaling by conjugation.** For a natural number $q \ge 2$, let $a$ and $t$
be the generators of $\mathrm{BS}(1,q)$ labelled $0$ and $1$, respectively, so $tat^{-1}=a^q$.
For all $x,y,z \in \mathbb{N}$ (including zero), $xq^y=z$ if and only if
$t^y a^x(t^{-1})^y(a^{-1})^z=1$.

Source: [M. Ganardi, M. Lohrey and G. Zetzsche, *Knapsack and the power word problem in
solvable Baumslag–Solitar groups* (arXiv:2002.03837v3, §5, proof of Theorem 5.1,
p. 14) (not read; unverified)][ganardi2023knapsack]. -/
theorem mul_pow_eq_iff {q : ℕ} (hq : 2 ≤ q) (x y z : ℕ) :
    x * q ^ y = z ↔
      (PresentedGroup.of 1 : BS1 q) ^ y * PresentedGroup.of 0 ^ x *
        (PresentedGroup.of 1)⁻¹ ^ y * (PresentedGroup.of 0)⁻¹ ^ z = 1 := by
  let n : ℕ+ := ⟨q, by omega⟩
  let a := BaumslagSolitar.of 1 n 0
  let t := BaumslagSolitar.of 1 n 1
  change x * q ^ y = z ↔ t ^ y * a ^ x * t⁻¹ ^ y * a⁻¹ ^ z = 1
  have hrel : MulAut.conj t a = a ^ q := by
    simpa [MulAut.conj_apply, a, t, n] using BaumslagSolitar.conj_pow 1 n
  have hscale : MulAut.conj (t ^ y) a = a ^ (q ^ y) := by
    induction y with
    | zero => simp
    | succ y ih =>
      rw [pow_succ, map_mul, MulAut.mul_apply, hrel, map_pow, ih, ← pow_mul, pow_succ]
  rw [inv_pow, inv_pow, mul_inv_eq_one, ← MulAut.conj_apply, map_pow, hscale, ← pow_mul,
    Nat.mul_comm (q ^ y)]
  refine ⟨fun h ↦ congrArg (a ^ ·) h, fun h ↦ ?_⟩
  let d := Equiv.mulLeft₀ (q : ℚ) (by exact_mod_cast (show q ≠ 0 by omega))
  obtain ⟨f, ⟨hf, -⟩, -⟩ := BaumslagSolitar.existsUnique_hom (m := 1) (n := n)
    (x := Equiv.addLeft (1 : ℚ)) (y := d) (by
      rw [mul_inv_eq_iff_eq_mul]
      ext r
      simp [d, n, mul_add])
  apply Nat.cast_injective (R := ℚ)
  simpa [a, hf] using congrArg (fun b ↦ f b 0) h

end MathlibExt.GroupTheory.SolvableLERFBaumslagSolitarKourovka16Problem2Wanted.BS1
