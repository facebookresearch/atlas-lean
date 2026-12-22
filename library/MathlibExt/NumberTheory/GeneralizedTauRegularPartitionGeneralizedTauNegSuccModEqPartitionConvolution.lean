/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import MathlibExt.NumberTheory.GeneralizedTau
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.PowerSeries.Expand
import MathlibExt.Combinatorics.Enumerative.PentagonalNumber

/-!
# Tau-minus-k and partition convolutions modulo a prime

For any prime `l`, a natural number `k < l`, and a natural number `n`,
`τ_{-k}(n + 1)` is congruent modulo `l` to the convolution of `τ_{l-k}` against the partition
numbers over the multiples of `l`, and the `k`-fold composition sum of partition numbers of `n`
is congruent modulo `l` to the same convolution (Sriram and David Christopher state Theorem 21 for
odd prime `l` and `2 ≤ k < l`; the cases `l = 2` and `k ∈ {0, 1}` are derived here). The
partition generating series is the inverse
of Euler's pentagonal series, and Frobenius identifies its `l`-th power with its `l`-dilation.

## References

* S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
  Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
  Article A39, Theorem 21 (`integers-2024-A39-thm-21`).
-/

namespace MetaMathlibExt

open PowerSeries

/-- In the product with an `l`-dilated series, only multiples of `l` contribute from it. -/
private theorem coeff_mul_expand_prime (l : ℕ) (hl : l.Prime) (A B : ℤ⟦X⟧) (n : ℕ) :
    coeff n (A * expand l hl.ne_zero B) =
      ∑ s ∈ Finset.range (n / l + 1), coeff (n - l * s) A * coeff s B := by
  rw [coeff_mul]
  symm
  apply Finset.sum_of_injOn (fun s : ℕ => (n - l * s, l * s))
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hl.pos (congrArg Prod.snd h)
  · intro s hs
    apply Finset.mem_antidiagonal.mpr
    have hslt : s < n / l + 1 := Finset.mem_range.mp hs
    have hsd : s ≤ n / l := Nat.lt_succ_iff.mp hslt
    have hmul : s * l ≤ n := (Nat.le_div_iff_mul_le hl.pos).mp hsd
    have hle : l * s ≤ n := by rw [mul_comm]; exact hmul
    exact Nat.sub_add_cancel hle
  · rintro ⟨i, j⟩ hij hout
    have hsum : i + j = n := Finset.mem_antidiagonal.mp hij
    have hj : ¬ l ∣ j := by
      rintro ⟨s, rfl⟩
      apply hout
      have hles : l * s ≤ n := by
        rw [← hsum]
        exact Nat.le_add_left _ _
      have hsd : s ≤ n / l :=
        (Nat.le_div_iff_mul_le hl.pos).mpr (by rw [mul_comm]; exact hles)
      have hsub : n - l * s = i := by rw [← hsum, Nat.add_sub_cancel]
      exact ⟨s, Finset.mem_range.mpr (Nat.lt_succ_of_le hsd), Prod.ext hsub rfl⟩
    simp [coeff_expand_of_not_dvd l hl.ne_zero B hj]
  · intro s _
    simp

/-- A coefficient of a finite product of series is the sum over index tuples. -/
private theorem coeff_prod_tuple {k : ℕ} (f : Fin k → ℤ⟦X⟧) (n : ℕ) :
    coeff n (∏ j, f j) =
      ∑ a ∈ Finset.Nat.antidiagonalTuple k n, ∏ j, coeff (a j) (f j) := by
  rw [PowerSeries.coeff_prod]
  refine Finset.sum_bij (fun l _ => (l : Fin k → ℕ)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro l hl
    exact Finset.Nat.mem_antidiagonalTuple.mpr (Finset.mem_finsuppAntidiag.mp hl).1
  · intro l _ m _ h
    exact Finsupp.ext fun j => congrFun h j
  · intro a ha
    refine ⟨Finsupp.equivFunOnFinite.symm a,
      Finset.mem_finsuppAntidiag.mpr ⟨?_, Finset.subset_univ _⟩, rfl⟩
    exact Finset.Nat.mem_antidiagonalTuple.mp ha

@[expose] public section

/-- **$\tau_{-k}$ and partition convolutions modulo a prime.** Let $l$ be a prime, let $k$ be a
natural number with $k < l$, let $n$ be a natural number, and write $p(s)$ for the number of
partitions of $s$. Then
$$\tau_{-k}(n + 1) \equiv \sum_{s=0}^{\lfloor n/l \rfloor} \tau_{l-k}(n - ls + 1)\, p(s) \pmod{l},$$
and the composition sum $\sum p(a_1) p(a_2) \cdots p(a_k)$, taken over all $k$-tuples
$(a_1, \dots, a_k)$ of natural numbers with $a_1 + \cdots + a_k = n$, is congruent modulo $l$ to
the same right-hand side.

The record prints $\tau_{l-k}(t)$ in place of $\tau_{l-k}(t + 1)$, writing $n = t + ls$; that is
false. The proof's identity
$\prod (1 - q^m)^{-k} \equiv \prod (1 - q^m)^{l-k} (1 - q^{lm})^{-1} \pmod{l}$ together with
Definition 1.1 ($\prod (1 - q^m)^j = \sum \tau_j(t + 1) q^t$) gives $\tau_{l-k}(t + 1)$;
Corollary 4.3 (the record's Corollary 6) uses this shifted form, $\omega(t) = \tau_1(t + 1)$.

Source: S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
Article A39, Theorem 21 (`integers-2024-A39-thm-21`).
The source assumes $l$ is an odd prime and $2 \le k < l$; the cases $l = 2$ and $k \in \{0, 1\}$
(with empty-tuple sum $1$ at $k = n = 0$ and $0$ at $k = 0, n > 0$) are derived here. -/
public theorem generalizedTau_neg_succ_modEq_partition_convolution (k : ℕ)
    (l : ℕ) (hl : l.Prime) (hkl : k < l) (n : ℕ) :
    generalizedTau (-(k : ℤ)) (n + 1) ≡
        ∑ s ∈ Finset.range (n / l + 1),
          generalizedTau ((l : ℤ) - k) (n - l * s + 1)
              * (Fintype.card (Nat.Partition s) : ℤ) [ZMOD l] ∧
      (∑ a ∈ Finset.Nat.antidiagonalTuple k n,
          ∏ i, (Fintype.card (Nat.Partition (a i)) : ℤ)) ≡
        ∑ s ∈ Finset.range (n / l + 1),
          generalizedTau ((l : ℤ) - k) (n - l * s + 1)
              * (Fintype.card (Nat.Partition s) : ℤ) [ZMOD l] := by
  have hprime : Fact l.Prime := ⟨hl⟩
  have hne : NeZero l := ⟨hl.ne_zero⟩
  let P : ℤ⟦X⟧ := PowerSeries.mk fun i => ((partitionFunction i : ℕ) : ℤ)
  let E : ℤ⟦X⟧ := pentagonalSeries ℤ
  let f := PowerSeries.map (Int.castRingHom (ZMod l))
  have hPE : f P * f E = 1 := by
    rw [← map_mul]
    exact (congrArg f mk_partitionFunction_mul_pentagonalSeries).trans (map_one f)
  have hFrob : PowerSeries.expand l hl.ne_zero (f P) = (f P) ^ l := by
    simpa only [ZMod.card] using FiniteField.PowerSeries.expand_card (f P)
  have hR : f (E ^ (l - k) * PowerSeries.expand l hl.ne_zero P) * (f E) ^ k = 1 := by
    rw [map_mul, map_pow, map_expand, hFrob]
    have hpow : (f E) ^ (l - k) * (f E) ^ k = (f E) ^ l := by
      rw [← pow_add, Nat.sub_add_cancel hkl.le]
    have hEP : f E * f P = 1 := by
      rw [mul_comm]
      exact hPE
    calc (f E) ^ (l - k) * (f P) ^ l * (f E) ^ k
        = ((f E) ^ (l - k) * (f E) ^ k) * (f P) ^ l := by ring
      _ = (f E) ^ l * (f P) ^ l := by rw [hpow]
      _ = (f E * f P) ^ l := by rw [mul_pow]
      _ = 1 := by rw [hEP, one_pow]
  have hTau : f (PowerSeries.mk fun n => generalizedTau (-(k : ℤ)) (n + 1)) * (f E) ^ k = 1 := by
    have h := congrArg f (generalizedTau_neg_natCast_mul_pentagonalSeries_pow k)
    rwa [map_mul, map_pow, map_one] at h
  have hPpow : f (P ^ k) * (f E) ^ k = 1 := by
    rw [map_pow]
    calc (f P) ^ k * (f E) ^ k = (f P * f E) ^ k := by rw [mul_pow]
      _ = 1 := by rw [hPE, one_pow]
  have hcancel : ∀ X : (ZMod l)⟦X⟧, X * (f E) ^ k = 1 →
      X = f (E ^ (l - k) * PowerSeries.expand l hl.ne_zero P) := by
    intro X hX
    calc X = X * (f (E ^ (l - k) * PowerSeries.expand l hl.ne_zero P) * (f E) ^ k) := by
            rw [hR, mul_one]
      _ = f (E ^ (l - k) * PowerSeries.expand l hl.ne_zero P) * (X * (f E) ^ k) := by ring
      _ = f (E ^ (l - k) * PowerSeries.expand l hl.ne_zero P) := by rw [hX, mul_one]
  have htau : ∀ t, coeff t (E ^ (l - k)) = generalizedTau ((l : ℤ) - (k : ℤ)) (t + 1) := by
    intro t
    rw [← Int.ofNat_sub hkl.le, generalizedTau_natCast, coeff_succ_X_mul]
  have hRcoeff : coeff n (E ^ (l - k) * PowerSeries.expand l hl.ne_zero P)
      = ∑ s ∈ Finset.range (n / l + 1),
        generalizedTau ((l : ℤ) - (k : ℤ)) (n - l * s + 1) * ((partitionFunction s : ℕ) : ℤ) := by
    rw [coeff_mul_expand_prime l hl]
    apply Finset.sum_congr rfl
    intro s _
    simp only [P, coeff_mk, htau]
  have hPcoeff : coeff n (P ^ k)
      = ∑ a ∈ Finset.Nat.antidiagonalTuple k n, ∏ i, ((partitionFunction (a i) : ℕ) : ℤ) := by
    have hPk : P ^ k = ∏ _ : Fin k, P := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hPk, coeff_prod_tuple]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.prod_congr rfl
    intro i _
    simp only [P, coeff_mk]
  have hc1 := congrArg (coeff n) (hcancel _ hTau)
  rw [coeff_map, coeff_map, hRcoeff] at hc1
  simp only [coeff_mk] at hc1
  have hc2 := congrArg (coeff n) (hcancel _ hPpow)
  rw [coeff_map, coeff_map, hPcoeff, hRcoeff] at hc2
  refine ⟨(ZMod.intCast_eq_intCast_iff _ _ l).mp hc1,
    (ZMod.intCast_eq_intCast_iff _ _ l).mp hc2⟩

end

end MetaMathlibExt
