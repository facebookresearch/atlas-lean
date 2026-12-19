/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.LinearCombination

/-!
# A short representative of a primitive cyclic orbit

Map the small square grid into the residue ring by taking the determinant with the given
vector. Two grid points have the same image. Their difference is a multiple of the
primitive vector by Bézout's identity, without requiring a prime modulus.

## References

* A. Granville and Z. Rudnick, *Torsion Points on Curves*, §2, exercise on p. 4,
  <https://dms.umontreal.ca/~andrew/PDF/torsion.pdf>.
-/

namespace ZMod

/-- **A small signed multiple of a primitive residue pair.**
Let $n>1$ be an integer, and let $a,b$ be residues generating the unit ideal modulo $n$.
There is a nonzero scalar $m$ modulo $n$ for which $(ma,mb)$ is nonzero and has integer
representatives $r,s$ with $|r|,|s|\leq\lfloor\sqrt n\rfloor$. The representatives may
be negative; neither input coordinate needs to be a unit by itself.

Source: posed as an exercise in A. Granville and Z. Rudnick, *Torsion Points on Curves*, §2,
exercise on p. 4,
<https://dms.umontreal.ca/~andrew/PDF/torsion.pdf>. The square-root bound for signed
representatives is derived here. -/
public theorem exists_small_signed_multiple {n : ℕ} (hn : 1 < n) (a b : ZMod n)
    (hab : IsCoprime a b) : ∃ (m : ZMod n) (r s : ℤ), m ≠ 0 ∧
      (m*a ≠ 0 ∨ m*b ≠ 0) ∧ r.natAbs ≤ n.sqrt ∧ s.natAbs ≤ n.sqrt ∧
      (r : ZMod n) = m*a ∧ (s : ZMod n) = m*b := by
  have : NeZero n := ⟨by omega⟩
  let t := n.sqrt
  let F := fun v : Fin (t+1) × Fin (t+1) ↦ a * (v.2.val : ZMod n) - b * (v.1.val : ZMod n)
  obtain ⟨x,y,hxy,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    simpa [Fintype.card_prod,t,pow_two] using Nat.lt_succ_sqrt' n)
  let r : ℤ := (x.1.val : ℤ) - y.1.val; let s : ℤ := (x.2.val : ℤ) - y.2.val
  have hdet : a * (s : ZMod n) = b * (r : ZMod n) := by
    dsimp [F] at he; dsimp [r,s]; push_cast; linear_combination he
  obtain ⟨u,v,huv⟩ := hab
  let m := u*(r : ZMod n)+v*(s : ZMod n)
  have hr : m*a = (r : ZMod n) := by dsimp [m]; linear_combination (r : ZMod n)*huv+v*hdet
  have hs : m*b = (s : ZMod n) := by dsimp [m]; linear_combination (s : ZMod n)*huv-u*hdet
  have hsmall := Nat.sqrt_lt_self hn
  have hb (i j : Fin (t+1)) : ((i.val : ℤ)-j.val).natAbs ≤ n.sqrt := by
    have := i.isLt; have := j.isLt; dsimp [t] at *; omega
  have hinj {i j : Fin (t+1)} (h : (((i.val : ℤ)-j.val : ℤ) : ZMod n) = 0) : i = j := by
    push_cast at h; rw [sub_eq_zero] at h; apply Fin.ext
    have hi : i.val < n := lt_of_lt_of_le i.isLt (by omega)
    have hj : j.val < n := lt_of_lt_of_le j.isLt (by omega)
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using congrArg ZMod.val h
  have hne : m*a ≠ 0 ∨ m*b ≠ 0 := by
    by_contra! H; exact hxy (Prod.ext (hinj (hr ▸ H.1)) (hinj (hs ▸ H.2)))
  exact ⟨m,r,s,fun h ↦ by simp [h] at hne,hne,hb ..,hb ..,hr.symm,hs.symm⟩

end ZMod
