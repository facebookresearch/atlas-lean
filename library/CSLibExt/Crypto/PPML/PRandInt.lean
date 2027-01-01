/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.PNat.Defs
public import MathlibExt.Probability.IIDRepeatProbability
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The ideal integer output of PRandInt

For positive integers $n, \ell$ and an integer $0 \le t \le n$, put $N = \binom{n}{t}$ and
$\nu = \lceil\log_2 N\rceil$. `idealSumLaw` gives the distribution of the sum of $N$ independent
uniform draws from $\{0,\ldots,2^\ell-1\}$. For each integer in its support, `idealSumLaw_bounds`
proves the range bounds and shows that reduction modulo any integer $q > 2^{\ell+\nu}$ leaves it
unchanged. This models the ideal law, not the shares.
-/

@[expose] public section

namespace Cslib.Crypto.PPML.PRandInt

/-- **Ideal sum-of-uniforms output law of PRandInt.** For positive integers $n, \ell$ and an
integer $0 \le t \le n$, draw $\binom{n}{t}$ mutually independent samples, each uniform on
$\{0,\ldots,2^\ell-1\}$. The output law is the distribution of their sum in $\mathbb Z$.

Source: ATLAS roadmap, *Ideal sum-of-uniforms output law of PRandInt* (definition). -/
noncomputable def idealSumLaw (n : ℕ+) (t : Fin (n.val + 1)) (ℓ : ℕ+) : PMF ℤ :=
  ((PMF.uniformFintype (Fin (2 ^ ℓ.val))).iidTuple (n.val.choose t.val)).map
    fun x => ∑ j, ((x j).val : ℤ)

/-- **Range and residue of the ideal PRandInt sum.** For positive integers $n, \ell$ and an
integer $0 \le t \le n$, let $N = \binom{n}{t}$ and $\nu = \lceil\log_2 N\rceil$. If the integer
$s$ has positive probability as the sum of $N$ independent uniform draws from
$\{0,\ldots,2^\ell-1\}$, then $0 \le s \le N(2^\ell-1) < 2^{\ell+\nu}$. For every integer
$q > 2^{\ell+\nu}$ the least nonnegative residue of $s$ modulo $q$ is $s$.

Source: ATLAS roadmap, *Ideal sum-of-uniforms output law of PRandInt* (final sentence). -/
theorem idealSumLaw_bounds {n : ℕ+} {t : Fin (n.val + 1)} {ℓ : ℕ+} {s : ℤ}
    (hs : s ∈ (idealSumLaw n t ℓ).support) :
    let N := n.val.choose t.val
    let ν := Nat.clog 2 N
    0 ≤ s ∧ s ≤ (N : ℤ) * (2 ^ ℓ.val - 1) ∧
      (N : ℤ) * (2 ^ ℓ.val - 1) < 2 ^ (ℓ.val + ν) ∧
      ∀ q : ℤ, 2 ^ (ℓ.val + ν) < q → s % q = s := by
  intro N ν
  rw [idealSumLaw, PMF.mem_support_map_iff] at hs
  obtain ⟨x, _, rfl⟩ := hs
  have h₀ : 0 ≤ ∑ j, ((x j).val : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hsum : ∑ j, ((x j).val : ℤ) ≤ (N : ℤ) * (2 ^ ℓ.val - 1) := by
    have hterm (j : Fin N) : ((x j).val : ℤ) ≤ 2 ^ ℓ.val - 1 :=
      Int.le_sub_one_of_lt (by exact_mod_cast (x j).isLt)
    simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ _ _ (fun j _ => hterm j)
  have hbound : (N : ℤ) * (2 ^ ℓ.val - 1) < 2 ^ (ℓ.val + ν) := by
    have hpos : 0 < (N : ℤ) := Int.ofNat_lt.mpr (Nat.choose_pos (Nat.le_of_lt_succ t.isLt))
    have hN : (N : ℤ) ≤ 2 ^ ν := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) N
    calc
      (N : ℤ) * (2 ^ ℓ.val - 1) < N * (2 : ℤ) ^ ℓ.val :=
        mul_lt_mul_of_pos_left (sub_lt_self _ zero_lt_one) hpos
      _ ≤ 2 ^ ν * (2 : ℤ) ^ ℓ.val := mul_le_mul_of_nonneg_right hN (pow_nonneg (by decide) _)
      _ = 2 ^ (ℓ.val + ν) := by rw [mul_comm, pow_add]
  exact ⟨h₀, hsum, hbound, fun _ hq => Int.emod_eq_of_lt h₀ (hsum.trans_lt (hbound.trans hq))⟩

end Cslib.Crypto.PPML.PRandInt
