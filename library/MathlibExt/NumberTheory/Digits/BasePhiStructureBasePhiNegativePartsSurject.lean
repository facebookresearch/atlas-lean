/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.BasePhiRepresentations
import Mathlib.Data.Nat.Fib.Zeckendorf
import MathlibExt.NumberTheory.Digits.BasePhiConjugate

/-!
# Every even-length Zeckendorf word ending in 1 is a negative part

The base phi expansion of a natural number `N` is its expansion `N = ∑ dᵢ φ ^ i` with digits `0`
and `1` and no two adjacent digits `1`, given as the finite set of positions of its digits `1`.
`basePhi_negative_parts_surject` shows that every finite set `T ⊆ [-2n, -1]` with `-2n ∈ T` and
no two consecutive elements is the set of negative positions of the expansion of some `N`.

## Implementation notes

The paper proves this by counting the negative parts on the intervals `[L_{2n-1} + 1, L_{2n+1}]`.
Here the expansion is built directly. Write `∑_{i ∈ T} φ ^ i = p + qφ` with integers `p` and `q`;
its conjugate `p + qψ`, with `ψ = 1 - φ`, is larger than `φ ^ (2n - 1)` because the lowest
position of `T` is `-2n` (`BasePhiConjugate.conj_factor_gt`), while `p + qφ < 1`; so `q < 0`.
Let `P` be the set of positions `k ≥ 2` of the Zeckendorf representation of `-q`. Since
`φ ^ k = F_{k-1} + F_k φ`, the value of `P` is `A - qφ` for a natural number `A`, so `P ∪ T` has no
two adjacent positions and the integer value `A + p`, and its negative positions are `T`.

## References

* F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24 (2024), Article A24
  (arXiv:2305.08349), Theorem 9.
-/

open scoped goldenRatio

namespace MetaMathlibExt

@[expose] public section

/-- **Every even-length Zeckendorf word ending in $1$ is a negative part.** Let $n \ge 1$ and let
$T$ be a finite set of integers with $T \subseteq [-2n, -1]$ and $-2n \in T$ that contains no
two consecutive integers. Then there are a natural number $N$ and a base phi expansion $S$ of $N$
(the set of positions of its digits $1$) with $\{i \in S : i < 0\} = T$. In words, every
Zeckendorf word of even length $2n \ge 2$ ending in $1$ is the negative part $\beta^-(N)$ of
some $N$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Theorem 9 (`integers-2024-A24-thm-9`). -/
public theorem basePhi_negative_parts_surject (n : ℕ) (hn : 1 ≤ n) (T : Finset ℤ)
    (hT : T ⊆ Finset.Icc (-(2 * n : ℤ)) (-1)) (hlast : -(2 * n : ℤ) ∈ T)
    (hB : IsBergmanExpansion T) :
    ∃ N S, IsBasePhiExpansion N S ∧ S.filter (· < 0) = T := by
  classical
  have hφ := Real.one_lt_goldenRatio
  have hTneg : ∀ i ∈ T, i < 0 := fun i hi => by
    have := Finset.mem_Icc.mp (hT hi)
    omega
  -- The value of `T` is `p + qφ`, with conjugate `p + qψ`.
  choose ra rb hr using fun i : ℤ => BasePhiConjugate.pow_repr i
  set p : ℤ := ∑ i ∈ T, ra i with hp
  set q : ℤ := ∑ i ∈ T, rb i with hq
  have hv : basePhiValue T = p + q * φ := by
    simp only [basePhiValue_eq_sum, hp, hq, Int.cast_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (hr i).1
  have hc : ∑ i ∈ T, ψ ^ i = p + q * ψ := by
    simp only [hp, hq, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (hr i).2
  have hv1 : basePhiValue T < 1 := by
    simpa using BasePhiRepresentations.bergman_value_lt hB (k := 0) hTneg
  -- The conjugate exceeds `φ`, because the lowest position of `T` is `-2n` with `n ≥ 1`.
  have hcg : φ < ∑ i ∈ T, ψ ^ i := by
    have hmin : ∀ i ∈ T, -(2 * n : ℤ) ≤ i := fun i hi => (Finset.mem_Icc.mp (hT hi)).1
    have key := BasePhiConjugate.conj_factor_gt hB hlast hmin
    have hfac : ∑ i ∈ T, ψ ^ i = ψ ^ (-(2 * n : ℤ)) * ∑ i ∈ T, ψ ^ (i - -(2 * n : ℤ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← zpow_add₀ Real.goldenConj_ne_zero]
      congr 1
      ring
    have hev : ψ ^ (-(2 * n : ℤ)) = φ ^ (2 * n : ℤ) := by
      rw [BasePhiConjugate.even_pow_eq ⟨-(n : ℤ), by ring⟩, neg_neg]
    have hpow : φ ≤ φ ^ (2 * n : ℤ) * φ⁻¹ := by
      rw [← zpow_neg_one, ← zpow_add₀ Real.goldenRatio_ne_zero]
      calc φ = φ ^ (1 : ℤ) := (zpow_one φ).symm
        _ ≤ φ ^ ((2 * n : ℤ) + -1) := zpow_le_zpow_right₀ hφ.le (by omega)
    have hpos : 0 < φ ^ (2 * n : ℤ) := zpow_pos Real.goldenRatio_pos _
    rw [hfac, hev]
    calc φ ≤ φ ^ (2 * n : ℤ) * φ⁻¹ := hpow
      _ = φ ^ (2 * n : ℤ) * (-ψ) := by rw [Real.inv_goldenRatio]
      _ < φ ^ (2 * n : ℤ) * ∑ i ∈ T, ψ ^ (i - -(2 * n : ℤ)) :=
        mul_lt_mul_of_pos_left key hpos
  -- Hence `q < 0`.
  have hqneg : q < 0 := by
    have h1 : (q : ℝ) * (φ - ψ) = basePhiValue T - ∑ i ∈ T, ψ ^ i := by
      rw [hv, hc]
      ring
    have h2 : 0 < φ - ψ := by linarith [Real.goldenConj_neg]
    have h3 : (q : ℝ) < 0 := by
      by_contra h
      have h' : 0 ≤ (q : ℝ) := not_lt.mp h
      nlinarith
    exact_mod_cast h3
  -- The positive part: the Zeckendorf representation of `-q`.
  set b : ℕ := (-q).toNat with hb
  have hbq : (b : ℤ) = -q := Int.toNat_of_nonneg (by omega)
  set L := Nat.zeckendorf b with hL
  have htrans : Trans (fun x y : ℕ => y + 2 ≤ x) (fun x y : ℕ => y + 2 ≤ x)
      (fun x y : ℕ => y + 2 ≤ x) := ⟨fun h1 h2 => by omega⟩
  have hpw : (L ++ [0]).Pairwise (fun x y : ℕ => y + 2 ≤ x) :=
    List.isChain_iff_pairwise.mp (Nat.isZeckendorfRep_zeckendorf b)
  obtain ⟨hpwL, -, hpw0⟩ := List.pairwise_append.mp hpw
  have hge : ∀ k ∈ L, 2 ≤ k := fun k hk => by
    simpa using hpw0 k hk 0 (List.mem_singleton_self 0)
  have hnd : L.Nodup := hpwL.imp fun h => by omega
  have hsymm : Std.Symm (fun x y : ℕ => y + 2 ≤ x ∨ x + 2 ≤ y) := ⟨fun _ _ h => h.symm⟩
  have hgap : ∀ k ∈ L, k + 1 ∉ L := by
    intro k hk hk1
    have := (hpwL.imp fun {x y} (h : y + 2 ≤ x) => (Or.inl h : y + 2 ≤ x ∨ x + 2 ≤ y)).forall
      hk hk1 (by omega)
    omega
  set P : Finset ℤ := L.toFinset.map ⟨fun k : ℕ => (k : ℤ), Nat.cast_injective⟩ with hP
  have hPmem : ∀ i, i ∈ P ↔ ∃ k ∈ L, (k : ℤ) = i := fun i => by
    simp [hP]
  have hPge : ∀ i ∈ P, 2 ≤ i := fun i hi => by
    obtain ⟨k, hk, rfl⟩ := (hPmem i).mp hi
    exact_mod_cast hge k hk
  have hPB : IsBergmanExpansion P := by
    intro i hi hi1
    obtain ⟨k, hk, rfl⟩ := (hPmem i).mp hi
    obtain ⟨k', hk', hk'e⟩ := (hPmem _).mp hi1
    have : k' = k + 1 := by omega
    exact hgap k hk (this ▸ hk')
  -- The value of `P` is `A + bφ`.
  set A : ℕ := ∑ k ∈ L.toFinset, Nat.fib (k - 1) with hA
  have hfib : ∑ k ∈ L.toFinset, Nat.fib k = b := by
    rw [List.sum_toFinset _ hnd]
    exact Nat.sum_zeckendorf_fib b
  have hvP : basePhiValue P = A + b * φ := by
    rw [basePhiValue_eq_sum, hP, Finset.sum_map]
    have hterm : ∀ k ∈ L.toFinset, φ ^ ((k : ℕ) : ℤ) = (Nat.fib (k - 1) : ℝ) + Nat.fib k * φ := by
      intro k hk
      have hk2 := hge k (List.mem_toFinset.mp hk)
      rw [zpow_natCast]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [← Real.goldenRatio_mul_fib_succ_add_fib j, Nat.add_sub_cancel]
      ring
    simp only [Function.Embedding.coeFn_mk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hA]
    push_cast
    rw [← hfib]
    push_cast
    ring
  -- The expansion `P ∪ T`.
  have hdisj : Disjoint P T := Finset.disjoint_left.mpr fun i hiP hiT => by
    have := hPge i hiP
    have := hTneg i hiT
    omega
  have hval : basePhiValue (P ∪ T) = ((A : ℤ) + p : ℤ) := by
    rw [basePhiValue_eq_sum, Finset.sum_union hdisj, ← basePhiValue_eq_sum, ← basePhiValue_eq_sum,
      hvP, hv]
    have : (b : ℝ) = -(q : ℝ) := by exact_mod_cast hbq
    rw [this]
    push_cast
    ring
  have hnonneg : 0 ≤ (A : ℤ) + p := by
    have h0 : (0 : ℝ) ≤ basePhiValue (P ∪ T) :=
      Finset.sum_nonneg fun i _ => (zpow_pos Real.goldenRatio_pos _).le
    rw [hval] at h0
    exact_mod_cast h0
  refine ⟨((A : ℤ) + p).toNat, P ∪ T, ⟨?_, ?_⟩, ?_⟩
  · intro i hi hi1
    rcases Finset.mem_union.mp hi with hiP | hiT <;> rcases Finset.mem_union.mp hi1 with h1P | h1T
    · exact hPB i hiP h1P
    · have := hPge i hiP
      have := hTneg _ h1T
      omega
    · have := hTneg i hiT
      have := hPge _ h1P
      omega
    · exact hB i hiT h1T
  · rw [hval]
    have : ((((A : ℤ) + p).toNat : ℕ) : ℤ) = (A : ℤ) + p := Int.toNat_of_nonneg hnonneg
    exact_mod_cast this.symm
  · ext i
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hiP | hiT, hi⟩
      · have := hPge i hiP
        omega
      · exact hiT
    · intro hiT
      exact ⟨Or.inr hiT, hTneg i hiT⟩

end

end MetaMathlibExt
