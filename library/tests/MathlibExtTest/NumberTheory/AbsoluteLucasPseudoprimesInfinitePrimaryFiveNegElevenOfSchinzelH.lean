/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesInfinitePrimaryFiveNegElevenOfSchinzelH

/-!
# Arbitrarily large simultaneous primary $5$- and $(-11)$-Carmichael numbers

Under the stated form of Schinzel's Hypothesis H, there are witnesses above every bound that are
primary $5$-Carmichael and primary $(-11)$-Carmichael, have exactly three prime factors counted
with multiplicity, and carry the two prescribed Jacobi signatures. Each such witness is an odd
composite absolute Lucas pseudoprime for both discriminants.
-/

namespace MathlibExtTest.NumberTheory.AbsoluteLucasPseudoprimesInfinitePrimaryFiveNegElevenOfSchinzelH

open MetaMathlibExt

/-- Witnesses exceed every bound, satisfy all four conjuncts, and have exactly three prime
factors counted with multiplicity. -/
public theorem exists_gt
    (hH : ∀ fs : Finset (Polynomial ℤ), (∀ f ∈ fs, Polynomial.BunyakovskyCondition f) →
      Polynomial.SchinzelCondition fs →
      {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}.Infinite)
    (B : ℕ) :
    ∃ n : ℕ, B < n ∧ IsPrimaryDCarmichael 5 n ∧
      n.primeFactorsList.map (fun p => jacobiSym 5 p) = [1, -1, -1] ∧
      IsPrimaryDCarmichael (-11) n ∧
      n.primeFactorsList.map (fun p => jacobiSym (-11) p) = [-1, 1, -1] ∧
      n.primeFactorsList.length = 3 := by
  obtain ⟨n, hn, hB⟩ := (infinite_primary_five_negEleven_of_schinzelH hH).exists_gt B
  refine ⟨n, hB, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, ?_⟩
  simpa only [List.length_map, List.length_cons, List.length_nil] using
    congrArg List.length hn.2.1

/-- Each witness is an odd composite $5$-Carmichael and $(-11)$-Carmichael number, and the
products of its two Jacobi symbols at $p_1 \le p_2 \le p_3$ are $-1$, $-1$ and $1$. -/
public theorem exists_gt_dCarmichael_pair
    (hH : ∀ fs : Finset (Polynomial ℤ), (∀ f ∈ fs, Polynomial.BunyakovskyCondition f) →
      Polynomial.SchinzelCondition fs →
      {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}.Infinite)
    (B : ℕ) :
    ∃ n : ℕ, B < n ∧ Odd n ∧ ¬ n.Prime ∧ IsDCarmichael 5 n ∧ IsDCarmichael (-11) n ∧
      n.primeFactorsList.map (fun p => jacobiSym 5 p * jacobiSym (-11) p) = [-1, -1, 1] := by
  obtain ⟨n, hB, h5, s5, h11, s11, hlen⟩ := exists_gt hH B
  refine ⟨n, hB, h5.1.2.1, h5.1.2.2.2.1, h5.1, h11.1, ?_⟩
  obtain ⟨a, b, c, hl⟩ := List.length_eq_three.mp hlen
  rw [hl] at s5 s11 ⊢
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at s5 s11 ⊢
  obtain ⟨a5, b5, c5, -⟩ := s5
  obtain ⟨a11, b11, c11, -⟩ := s11
  rw [a5, b5, c5, a11, b11, c11]
  norm_num

end MathlibExtTest.NumberTheory.AbsoluteLucasPseudoprimesInfinitePrimaryFiveNegElevenOfSchinzelH
