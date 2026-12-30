/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The integer square root of a binary natural number is polynomial-time

This module proves that the integer square root $n \mapsto \lfloor \sqrt{n} \rfloor$
(`Nat.sqrt`) is raw polynomial-time for the binary encoding of natural numbers
(`Cslib.Complexity.PolynomialEncoding.BinaryNatSqrt.polyRaw_natSqrt`) and polynomial-time
(`isPolyTime_natSqrt`).

The algorithm is binary search: the state $(n, \ell, h)$ keeps $\ell^2 \le n < h^2$, and a step
replaces $\ell$ or $h$ by $m = \lfloor (\ell + h)/2 \rfloor$ according to whether $m^2 \le n$.
From $(n, 0, n + 1)$ the width $h - \ell$ is at most $2^{s(n)}$, for $s(n)$ the bit length of $n$,
and each step halves it, so $s(n)$ steps reach $h = \ell + 1$ and then $\ell = \lfloor \sqrt{n}
\rfloor$. The steps are run as a left fold over the bits of $n$.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.BinaryNatSqrt

set_option autoImplicit false

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.BinaryNatArith
open Cslib.Complexity.PolynomialEncoding.BinaryNatGcd

/-! ### Binary search -/

/-- **One step of the binary search for the square root.** For the state $(n, \ell, h)$ and
$m = \lfloor (\ell + h)/2 \rfloor$: $(n, m, h)$ when $m^2 \le n$ and $(n, \ell, m)$ otherwise. -/
def sqrtStep (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if (s.2.1 + s.2.2) / 2 * ((s.2.1 + s.2.2) / 2) ≤ s.1 then (s.1, (s.2.1 + s.2.2) / 2, s.2.2)
  else (s.1, s.2.1, (s.2.1 + s.2.2) / 2)

/-- **Binary search finds the square root.** If $\ell < h$, $h - \ell \le 2^j$ and
$\ell^2 \le n < h^2$, then $j$ steps from $(n, \ell, h)$ give a state whose middle component is
$\lfloor \sqrt{n} \rfloor$. -/
theorem iterate_sqrtStep (n : ℕ) : ∀ (j lo hi : ℕ), lo < hi → hi - lo ≤ 2 ^ j → lo * lo ≤ n →
    n < hi * hi → (sqrtStep^[j] (n, lo, hi)).2.1 = Nat.sqrt n := by
  intro j
  induction j with
  | zero =>
    intro lo hi h1 h2 h3 h4
    simp only [Function.iterate_zero, id]
    simp only [pow_zero] at h2
    exact Nat.eq_sqrt.mpr ⟨h3, by rw [show lo + 1 = hi by omega]; exact h4⟩
  | succ j ih =>
    intro lo hi h1 h2 h3 h4
    rw [Function.iterate_succ_apply]
    by_cases hw : hi = lo + 1
    · have hs : sqrtStep (n, lo, hi) = (n, lo, hi) := by
        subst hw
        have hm : (lo + (lo + 1)) / 2 = lo := by omega
        simp [sqrtStep, hm, h3]
      rw [hs]
      exact ih lo hi h1 (by rw [hw]; simpa using Nat.one_le_two_pow) h3 h4
    · have hP : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      unfold sqrtStep
      simp only
      split_ifs with hm
      · exact ih _ _ (by omega) (by omega) hm h4
      · exact ih _ _ (by omega) (by omega) h3 (not_le.mp hm)

-- The first component is fixed and the others never exceed the larger initial one.
private theorem iterate_sqrtStep_le (j : ℕ) (s : ℕ × ℕ × ℕ) :
    (sqrtStep^[j] s).1 = s.1 ∧ (sqrtStep^[j] s).2.1 ≤ max s.2.1 s.2.2 ∧
      (sqrtStep^[j] s).2.2 ≤ max s.2.1 s.2.2 := by
  induction j generalizing s with
  | zero => exact ⟨rfl, le_max_left _ _, le_max_right _ _⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    have hs : (sqrtStep s).1 = s.1 ∧
        max (sqrtStep s).2.1 (sqrtStep s).2.2 ≤ max s.2.1 s.2.2 := by
      unfold sqrtStep
      have hm : (s.2.1 + s.2.2) / 2 ≤ max s.2.1 s.2.2 := by
        rcases le_total s.2.1 s.2.2 with h | h
        · rw [max_eq_right h]; omega
        · rw [max_eq_left h]; omega
      split_ifs
      · exact ⟨rfl, max_le hm (le_max_right _ _)⟩
      · exact ⟨rfl, max_le (le_max_left _ _) hm⟩
    obtain ⟨a, b, c⟩ := ih (sqrtStep s)
    exact ⟨a.trans hs.1, b.trans hs.2, c.trans hs.2⟩

private theorem length_encode_triple (s : ℕ × ℕ × ℕ) :
    (bitEncode s).length = 2 * s.1.size + 2 * s.2.1.size + s.2.2.size + 2 := by
  rw [PolyRaw.encode_prod, List.length_append, length_delimit,
    BinaryNatEncoding.length_bitEncode, BinaryNatEncoding.bitEncode_pair_nat_length]
  omega

/-! ### Polynomial time -/

private theorem raw_sqrtStep : PolyRaw sqrtStep := by
  have hn : PolyRaw (fun s : ℕ × ℕ × ℕ => s.1) := PolyRaw.fst
  have hlo : PolyRaw (fun s : ℕ × ℕ × ℕ => s.2.1) := pcomp PolyRaw.snd PolyRaw.fst
  have hhi : PolyRaw (fun s : ℕ × ℕ × ℕ => s.2.2) := pcomp PolyRaw.snd PolyRaw.snd
  have hm : PolyRaw (fun s : ℕ × ℕ × ℕ => (s.2.1 + s.2.2) / 2) :=
    pcomp (PolyRaw.pair (pcomp (PolyRaw.pair hlo hhi) raw_natAdd) (PolyRaw.const 2)) raw_natDiv
  have ht : PolyRaw (fun s : ℕ × ℕ × ℕ =>
      decide ((s.2.1 + s.2.2) / 2 * ((s.2.1 + s.2.2) / 2) ≤ s.1)) :=
    pcomp (PolyRaw.pair (pcomp (PolyRaw.pair hm hm) raw_natMul) hn) raw_natLe
  exact (PolyRaw.ite ht (PolyRaw.pair hn (PolyRaw.pair hm hhi))
    (PolyRaw.pair hn (PolyRaw.pair hlo hm))).congr fun s => by
      by_cases h : (s.2.1 + s.2.2) / 2 * ((s.2.1 + s.2.2) / 2) ≤ s.1 <;> simp [sqrtStep, h]

-- The search steps as a fold over a list of bits.
private theorem raw_sqrtFold :
    PolyRaw (fun p : (ℕ × ℕ × ℕ) × List Bool =>
      p.2.foldl (fun c a => sqrtStep (c, a).1) p.1) := by
  refine PolyRaw.foldl (pcomp PolyRaw.fst raw_sqrtStep) (Polynomial.C 3 * Polynomial.X +
    Polynomial.C 2) fun c l => ?_
  simp only
  rw [foldl_const_eq_iterate]
  obtain ⟨h0, h1, h2⟩ := iterate_sqrtStep_le l.length c
  have s1 := Nat.size_le_size h1
  have s2 := Nat.size_le_size h2
  have sm := size_max_le c.2.1 c.2.2
  rw [length_encode_triple, h0, PolyRaw.encode_pair c l, List.length_append, length_delimit,
    length_encode_triple]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- **The integer square root is raw polynomial-time.** The map $n \mapsto \lfloor \sqrt{n}
\rfloor$ on natural numbers in binary is computed on encodings by a polynomial-time map of bit
strings.

Source: derived here. -/
theorem polyRaw_natSqrt : PolyRaw Nat.sqrt := by
  have hs : PolyRaw (fun n : ℕ => (n, 0, n + 1)) :=
    PolyRaw.pair PolyRaw.id (PolyRaw.pair (PolyRaw.const 0) PolyRaw.succ)
  refine (pcomp (pcomp (PolyRaw.pair hs polyRaw_bits) raw_sqrtFold)
    (pcomp PolyRaw.snd PolyRaw.fst)).congr fun n => ?_
  simp only
  rw [foldl_const_eq_iterate, BinaryNatEncoding.length_encodeNat]
  refine iterate_sqrtStep n n.size 0 (n + 1) (Nat.succ_pos n) ?_ (by simp) (by nlinarith)
  have := Nat.lt_size_self n
  omega

/-- **The integer square root is polynomial-time.** The map $n \mapsto \lfloor \sqrt{n} \rfloor$
on natural numbers is polynomial-time computable for the binary encoding.

Source: derived here. -/
theorem isPolyTime_natSqrt : IsPolyTime Nat.sqrt := polyRaw_natSqrt.isPolyTime

end Cslib.Complexity.PolynomialEncoding.BinaryNatSqrt
