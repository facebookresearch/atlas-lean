/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SierpinskiRieselRepdigits
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import MathlibExt.NumberTheory.RepintegerCongruences

/-!
# Infinitely many Sierpiński repintegers from a covering

If a Sierpiński number $k$ has finite Sierpiński covering data, then in every base $b \ge 2$
there are infinitely many positive repetition counts $t$ for which repeating $k$ gives another
Sierpiński number. Along an arithmetic progression of counts, the repinteger has the same parity
and the same residues modulo the covering primes as $k$. For sufficiently large counts, those
primes are proper divisors of the corresponding terms. Primitivity of the covering primes is
not needed once the covering data are given.

## References

* Chris Bispels, Matthew Cohen, Joshua Harrington, Joshua Lowrance, Kaelyn Pontes,
  Leif Schaumann, and Tony W. H. Wong, *On Sierpiński and Riesel Repdigits and Repintegers*,
  INTEGERS 26 (2026), [Article A12](https://math.colgate.edu/~integers/aa12/aa12.pdf), pp. 1–13,
  Section 2, Equation (2) (p. 4), and Theorem 3.3 (p. 5).
* The construction of a sufficiently large repetition count follows `infinite_riesel_repintegers`
  in `MathlibExt.NumberTheory.InfiniteRieselRepintegers`.
-/

namespace MetaMathlibExt

/-- **Covering-produced Sierpiński numbers give infinitely many Sierpiński repintegers.** Let $k$
be a Sierpiński number that has Sierpiński covering data, so that $k$ is produced as a Sierpiński
number by the covering system method. Then for every natural number $b \ge 2$ there are infinitely
many $t \ge 1$ such that the $b$-repinteger $k_b^{(t)} = k\,(b^{\ell t} - 1)/(b^{\ell} - 1)$, where
$\ell$ is the number of base-$b$ digits of $k$ (so $k_b^{(t)}$ is $k$ written $t$ times in base
$b$), is a Sierpiński number.

Source: Bispels, Cohen, Harrington, Lowrance, Pontes, Schaumann and Wong, *On Sierpiński and
Riesel Repdigits and Repintegers*, INTEGERS 26 (2026), Article A12, Theorem 3.3
(`integers-2026-A12-thm-3-3`). -/
public theorem infinite_sierpinski_repintegers {k : ℕ} (hk : IsSierpinskiNumber k)
    {S : Finset (ℕ × ℕ × ℕ)} (hS : IsSierpinskiCoveringData k S) {b : ℕ} (hb : 2 ≤ b) :
    {t : ℕ | 1 ≤ t ∧ IsSierpinskiNumber (repstring b k 0 t)}.Infinite := by
  have hkpos : 0 < k := by obtain ⟨a, ha⟩ := hk.1; omega
  have hlen : 0 < (Nat.digits b k).length :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hkpos.ne')
  have hB : 2 ≤ b ^ (Nat.digits b k).length := hb.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ b) hlen)
  let L := 2 * ∏ s ∈ S, s.2.2 * (s.2.2 - 1)
  have hL : 0 < L := by
    refine Nat.mul_pos (by decide) (Finset.prod_pos fun s hs => ?_)
    have hp := (hS.2.2 s hs).2.1
    exact Nat.mul_pos hp.pos (by have := hp.two_le; omega)
  apply Set.infinite_of_forall_exists_gt
  intro M
  -- Choose a length above both M and every covering prime.
  let P := ∑ s ∈ S, s.2.2
  let t := 1 + L * (M + P)
  let N := repstring b k 0 t
  have hstep : M + P ≤ L * (M + P) := Nat.le_mul_of_pos_left _ hL
  have ht : 1 ≤ t := by dsimp [t]; omega
  have htL : L ∣ t - 1 := ⟨M + P, by simp [t]⟩
  refine ⟨t, ⟨ht, ?_⟩, by dsimp [t]; omega⟩
  refine ⟨?_, fun n _ => ?_⟩
  · have hmod := repinteger_modEq Nat.prime_two hB ht
      ((dvd_mul_right 2 _).trans htL) (one_dvd _)
    exact Nat.odd_iff.mpr (by simpa [Nat.ModEq, Nat.odd_iff.mp hk.1] using hmod)
  · obtain ⟨c, hc, hclass⟩ := hS.1 (n : ℤ)
    obtain ⟨⟨r, m, p⟩, hs, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨_, hp, hperiod, hfactor⟩ := hS.2.2 (r, m, p) hs
    have hdiv : p * (p - 1) ∣ t - 1 :=
      (Finset.dvd_prod_of_mem (fun s : ℕ × ℕ × ℕ => s.2.2 * (s.2.2 - 1)) hs).trans
        ((dvd_mul_left _ _).trans htL)
    have hN : N ≡ k [MOD p] := repinteger_modEq hp hB ht
      ((dvd_mul_right _ _).trans hdiv) ((dvd_mul_left _ _).trans hdiv)
    have hnr : n ≡ r [MOD m] := Int.natCast_modEq_iff.mp hclass
    have hper : 2 ^ m ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).2 hperiod).symm
    have hpow : 2 ^ n ≡ 2 ^ r [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff] at hper ⊢
      push_cast at hper ⊢
      exact pow_eq_pow_of_modEq hnr hper
    have hdvd : p ∣ N * 2 ^ n + 1 := (((hN.mul hpow).add_right 1).dvd_iff dvd_rfl).mpr hfactor
    have htN : t ≤ N := by
      dsimp [N]
      rw [repinteger_eq_sum hB]
      calc
        t = ∑ _i ∈ Finset.range t, 1 := by simp
        _ ≤ ∑ i ∈ Finset.range t, (b ^ (Nat.digits b k).length) ^ i :=
          Finset.sum_le_sum fun i _ => Nat.one_le_pow i _ (by omega)
        _ ≤ _ := Nat.le_mul_of_pos_left _ hkpos
    have hpP : p ≤ P := Finset.single_le_sum (f := fun s => s.2.2) (fun _ _ => Nat.zero_le _) hs
    have hPt : P < t := by dsimp [t]; omega
    have hpN : p < N := (hpP.trans_lt hPt).trans_le htN
    have hNn : N ≤ N * 2 ^ n := Nat.le_mul_of_pos_right _ (by positivity)
    exact Nat.not_prime_of_dvd_of_lt hdvd hp.two_le (by omega : p < N * 2 ^ n + 1)

end MetaMathlibExt
