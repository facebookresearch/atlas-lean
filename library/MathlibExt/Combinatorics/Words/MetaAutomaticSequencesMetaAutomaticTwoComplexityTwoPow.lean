/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.InfiniteWord.WordFactorComplexity
public import MathlibExt.Combinatorics.Words.MetaAutomaticTwo
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.FinCases

/-!
# Factor complexity of `ℳ₂` at powers of two

The sequence `ℳ₂` is the fixed point of an `8`-uniform morphism: each aligned block of
eight consecutive values is a fixed pattern or its complement, according to the value of
`ℳ₂` at the block index. Desubstituting by this morphism, every length-`8 * m` factor is
assembled from a length-`m + 1` factor and an alignment in `Fin 8`; the alignment-`0`
assembly only sees a length-`m` factor. The eight alignment images are pairwise disjoint
at length `16` by direct computation. Every longer factor has the same alignment as its
length-`16` prefix, so the images remain disjoint. Counting the disjoint union gives, for `m ≥ 2`,
`p (8 * m) = p m + 7 * p (m + 1)` and `p (8 * m + 1) = 8 * p (m + 1)`. The values
`p 2, …, p 5` and `p 8, p 9` are computed explicitly, while `p 16, p 17, p 32, p 33`
follow from the recurrences at `m = 2` and `m = 4`. The two recurrences then propagate
these values along `k ↦ k + 3`, giving the closed forms at `2 ^ k` and the recurrence
`p (2 ^ (k + 3)) = 8 * p (2 ^ k) + 14`.

## References

* John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of Integer
  Sequences 29 (2026), Article 26.4.1, Proposition 36 (`jis-2026-26.4.1-prop-36`).
-/

namespace MetaMathlibExt

-- The length-eight block pattern of `ℳ₂`: `ℳ₂ (8 * n + r) = ℳ₂ n XOR pat r`.
private def m2Pat (r : ℕ) : Bool := decide (r % 4 = 1 ∨ r % 4 = 2)

private theorem m2Pat_zero : m2Pat 0 = false := rfl
private theorem m2Pat_one : m2Pat 1 = true := rfl
private theorem m2Pat_two : m2Pat 2 = true := rfl
private theorem m2Pat_three : m2Pat 3 = false := rfl

private theorem m2Pat_mod (r : ℕ) : m2Pat (r % 4) = m2Pat r := by
  simp only [m2Pat, Nat.mod_mod]

/-- Every value of `ℳ₂` at an odd index is the complement of the value before it. -/
private theorem m2_odd (t : ℕ) : metaAutomaticTwo (2 * t + 1) = !metaAutomaticTwo (2 * t) :=
  (metaAutomaticTwo_recover t).2.trans (congrArg Bool.not (metaAutomaticTwo_recover t).1.symm)

private theorem m2_four (n r : ℕ) (hr : r < 4) :
    metaAutomaticTwo (4 * n + r) =
      xor (xor (metaAutomaticTwo n) (metaAutomaticTwo (2 * n))) (m2Pat r) := by
  have h₀ : metaAutomaticTwo (4 * n)
      = xor (metaAutomaticTwo n) (metaAutomaticTwo (2 * n)) := by
    by_cases hn : n = 0
    · simp [hn, metaAutomaticTwo]
    · rw [(metaAutomaticTwo_rec n).1 (by omega), (metaAutomaticTwo_recover n).1,
        ← Bool.xor_assoc]
      simp
  have h₁ : metaAutomaticTwo (4 * n + 1) = !metaAutomaticTwo (4 * n) := by
    simpa only [show 2 * (2 * n) = 4 * n by omega] using m2_odd (2 * n)
  have h₂ : metaAutomaticTwo (4 * n + 2) = !metaAutomaticTwo (4 * n) := by
    rw [(metaAutomaticTwo_rec n).2.2.1, h₀]
    cases metaAutomaticTwo n <;> simp [m2_odd]
  have h₃ := (metaAutomaticTwo_rec n).2.2.2
  obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  · rw [Nat.add_zero, m2Pat_zero, Bool.xor_false]
    exact h₀
  · rw [h₁, h₀, m2Pat_one, Bool.xor_true]
  · rw [h₂, h₀, m2Pat_two, Bool.xor_true]
  · rw [h₃, h₂, h₀, m2Pat_three, Bool.xor_false, Bool.not_not]

-- Every aligned block of eight values is the pattern or its complement.
private theorem m2_eight (n r : ℕ) (hr : r < 8) :
    metaAutomaticTwo (8 * n + r) = xor (metaAutomaticTwo n) (m2Pat r) := by
  have h₀ : metaAutomaticTwo (4 * n)
      = xor (metaAutomaticTwo n) (metaAutomaticTwo (2 * n)) := by
    simpa only [Nat.add_zero, m2Pat_zero, Bool.xor_false] using m2_four n 0 (by decide)
  have h₂ : metaAutomaticTwo (4 * n + 2)
      = !xor (metaAutomaticTwo n) (metaAutomaticTwo (2 * n)) := by
    simpa only [m2Pat_two, Bool.xor_true] using m2_four n 2 (by decide)
  rw [show 8 * n + r = 4 * (2 * n + r / 4) + r % 4 by omega,
    m2_four _ _ (Nat.mod_lt _ (by decide)), m2Pat_mod]
  obtain h | h : r / 4 = 0 ∨ r / 4 = 1 := by omega
  · rw [h, Nat.add_zero, show 2 * (2 * n) = 4 * n by omega, h₀]
    cases metaAutomaticTwo n <;> cases metaAutomaticTwo (2 * n) <;> rfl
  · rw [h, m2_odd _, show 2 * (2 * n + 1) = 4 * n + 2 by omega, h₂]
    cases metaAutomaticTwo n <;> cases metaAutomaticTwo (2 * n) <;> rfl

-- Every length-two word occurs: `00` at `3`, `01` at `0`, `10` at `2`, `11` at `1`.
private theorem fac2_eq_univ :
    InfiniteWord.factorSet metaAutomaticTwo 2 = Set.univ := by
  refine Set.eq_univ_of_forall fun u =>
    ⟨if u 0 then if u 1 then 1 else 2 else if u 1 then 0 else 3, funext fun j => ?_⟩
  cases h0 : u 0 <;> cases h1 : u 1 <;> fin_cases j <;> simp [h0, h1, metaAutomaticTwo]

-- Assembling a length-`L` factor from an alignment and a length-`m + 1` factor.
private def desub (m L : ℕ) (r : ℕ) (u : Fin (m + 1) → Bool) : Fin L → Bool :=
  fun j => xor (u ⟨(r + j) / 8 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)
    (m2Pat ((r + j) % 8))

/-- If `r + L ≤ 8 * (m + 1)`, then the length-`L` factor at position `8 * t + r` is assembled from
the length-`m + 1` factor at position `t`. -/
private theorem factor_desub (m L t r : ℕ) (hL : r + L ≤ 8 * (m + 1)) :
    InfiniteWord.factor metaAutomaticTwo L (8 * t + r) =
      desub m L r (InfiniteWord.factor metaAutomaticTwo (m + 1) t) := by
  funext j
  have hj := j.isLt
  simp only [desub, InfiniteWord.factor_apply]
  rw [Nat.mod_eq_of_lt (by omega : (r + (j : ℕ)) / 8 < m + 1),
    ← m2_eight _ _ (Nat.mod_lt _ (by decide))]
  congr 1
  omega

/-- The length-`L` factors of `ℳ₂` with alignment `r`, that is, at the positions `8 * t + r`. -/
private def img (L : ℕ) (r : Fin 8) : Set (Fin L → Bool) :=
  Set.range fun t => InfiniteWord.factor metaAutomaticTwo L (8 * t + r)

/-- If `r + L ≤ 8 * (m + 1)`, then the length-`L` factors with alignment `r` are exactly the words
assembled at alignment `r` from the length-`m + 1` factors. -/
private theorem img_eq_image (m L : ℕ) (r : Fin 8) (hL : r + L ≤ 8 * (m + 1)) :
    img L r = desub m L r '' InfiniteWord.factorSet metaAutomaticTwo (m + 1) := by
  simp only [img, factor_desub m L _ r hL, InfiniteWord.factorSet, ← Set.range_comp,
    Function.comp_def]

/-- The length-`L` factors of `ℳ₂` are the union of those with each of the eight alignments. -/
private theorem coverage (L : ℕ) :
    InfiniteWord.factorSet metaAutomaticTwo L = ⋃ r : Fin 8, img L r := by
  ext w
  simp only [InfiniteWord.mem_factorSet, img, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨⟨s % 8, Nat.mod_lt _ (by decide)⟩, s / 8, by rw [Nat.div_add_mod]⟩
  · rintro ⟨r, t, rfl⟩
    exact ⟨_, rfl⟩

/-- For `L ≤ 9`, the length-`L` factors of `ℳ₂` are exactly the words assembled from an alignment
and a length-two word. -/
private theorem fac_eq_image_small (L : ℕ) (hL : L ≤ 9) :
    InfiniteWord.factorSet metaAutomaticTwo L =
      ↑(Finset.univ.image fun p : Fin 8 × (Fin 2 → Bool) => desub 1 L p.1 p.2) := by
  have h (r : Fin 8) := img_eq_image 1 L r (by omega)
  ext w
  rw [coverage]
  simp [h, fac2_eq_univ]

/-- For `L ≤ 9`, the factor complexity of `ℳ₂` at `L` is the number of distinct words assembled
from an alignment and a length-two word. -/
private theorem complexity_small (L : ℕ) (hL : L ≤ 9) :
    wordFactorComplexity metaAutomaticTwo L =
      (Finset.univ.image fun p : Fin 8 × (Fin 2 → Bool) => desub 1 L p.1 p.2).card := by
  rw [wordFactorComplexity, fac_eq_image_small L hL, Set.ncard_coe_finset]

/-- If `0 < L`, `8 * m < r + L` and `r + L ≤ 8 * (m + 1)`, then `ℳ₂` has as many length-`L`
factors with alignment `r` as length-`m + 1` factors: the assembly map reads every letter of its
argument, so it is injective. -/
private theorem ncard_img (m L : ℕ) (r : Fin 8) (h0 : 0 < L) (hmin : 8 * m < r + L)
    (hmax : r + L ≤ 8 * (m + 1)) :
    (img L r).ncard = wordFactorComplexity metaAutomaticTwo (m + 1) := by
  rw [img_eq_image m L r hmax, wordFactorComplexity]
  refine Set.ncard_image_of_injective _ fun u u' h => funext fun i => ?_
  have hi : (r + (8 * i - r) : ℕ) / 8 = i := by omega
  simpa [desub, hi, Nat.mod_eq_of_lt i.isLt] using congrFun h ⟨8 * i - r, by omega⟩

-- Length-three factors are exactly the non-constant words.
private theorem fac3_eq :
    InfiniteWord.factorSet metaAutomaticTwo 3
      = ↑(Finset.univ.filter
        (fun u : Fin 3 → Bool => u 0 ≠ u 1 ∨ u 1 ≠ u 2)) :=
  (fac_eq_image_small 3 (by decide)).trans (congrArg _ (by decide))

-- At `m = 2` the alignment images are disjoint by direct computation.
private theorem disjA_two :
    ∀ r r' : Fin 8, r ≠ r' →
      Disjoint (Finset.image (desub 2 (8 * 2) ↑r) (Finset.univ.filter
        (fun u : Fin 3 → Bool => u 0 ≠ u 1 ∨ u 1 ≠ u 2)))
        (Finset.image (desub 2 (8 * 2) ↑r') (Finset.univ.filter
          (fun u : Fin 3 → Bool => u 0 ≠ u 1 ∨ u 1 ≠ u 2))) := by
  decide

/-- For `16 ≤ L`, the sets of length-`L` factors with different alignments are disjoint: the first
sixteen letters determine the alignment. -/
private theorem disjoint_img {L : ℕ} (hL : 16 ≤ L) :
    Pairwise (Function.onFun Disjoint (img L)) := by
  intro r₁ r₂ hne
  have h16 : Disjoint (img 16 r₁) (img 16 r₂) := by
    rw [img_eq_image 2 16 r₁ (by omega), img_eq_image 2 16 r₂ (by omega), fac3_eq,
      ← Finset.coe_image, ← Finset.coe_image, Finset.disjoint_coe]
    exact disjA_two r₁ r₂ hne
  have hsub (r : Fin 8) : img L r ⊆ (· ∘ Fin.castLE hL) ⁻¹' img 16 r := by
    rintro _ ⟨t, rfl⟩
    exact ⟨t, rfl⟩
  exact (h16.preimage _).mono (hsub r₁) (hsub r₂)

/-- For `16 ≤ L`, the factor complexity of `ℳ₂` at `L` is the sum over the eight alignments of the
number of length-`L` factors with that alignment. -/
private theorem complexity_eq_sum {L : ℕ} (hL : 16 ≤ L) :
    wordFactorComplexity metaAutomaticTwo L = ∑ r : Fin 8, (img L r).ncard := by
  rw [wordFactorComplexity, coverage,
    Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) (disjoint_img hL),
    finsum_eq_sum_of_fintype]

/-- For `2 ≤ m`, the factor complexity `p` of `ℳ₂` satisfies `p (8 * m) = p m + 7 * p (m + 1)`:
alignment `0` contributes `p m` and each other alignment `p (m + 1)`. -/
private theorem complexity_eight_mul (m : ℕ) (hm : 2 ≤ m) :
    wordFactorComplexity metaAutomaticTwo (8 * m)
      = wordFactorComplexity metaAutomaticTwo m
        + 7 * wordFactorComplexity metaAutomaticTwo (m + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h (r : Fin 7) : (img (8 * (n + 1)) r.succ).ncard =
      wordFactorComplexity metaAutomaticTwo (n + 1 + 1) := by
    refine ncard_img (n + 1) _ _ (by omega) ?_ ?_ <;> rw [Fin.val_succ] <;> omega
  rw [complexity_eq_sum (by omega), Fin.sum_univ_succ, ncard_img n _ 0 (by omega) (by simp)
    (by simp)]
  simp [h]

/-- For `2 ≤ m`, the factor complexity `p` of `ℳ₂` satisfies `p (8 * m + 1) = 8 * p (m + 1)`:
each alignment contributes `p (m + 1)`. -/
private theorem complexity_eight_mul_add_one (m : ℕ) (hm : 2 ≤ m) :
    wordFactorComplexity metaAutomaticTwo (8 * m + 1)
      = 8 * wordFactorComplexity metaAutomaticTwo (m + 1) := by
  have h (r : Fin 8) := ncard_img m (8 * m + 1) r (by omega) (by omega) (by omega)
  simp [complexity_eq_sum (show 16 ≤ 8 * m + 1 by omega), h]

/-- Raising the exponent by three multiplies a power of two by eight. -/
private theorem two_pow_add_three (n : ℕ) : 2 ^ (n + 3) = 8 * 2 ^ n :=
  (pow_add 2 n 3).trans (mul_comm _ _)

/-- For `k = n + 1`, the factor complexity `p` of `ℳ₂` satisfies `p (2 ^ k + 1) = p (2 ^ k) + 2`,
and `p (2 ^ k) + 2` is `5 * 2 ^ (k - 1)` if `3 ∣ k` and `3 * 2 ^ k` otherwise. -/
private theorem complexity_two_pow_succ : ∀ n : ℕ,
    wordFactorComplexity metaAutomaticTwo (2 ^ (n + 1) + 1)
        = wordFactorComplexity metaAutomaticTwo (2 ^ (n + 1)) + 2 ∧
      wordFactorComplexity metaAutomaticTwo (2 ^ (n + 1)) + 2
        = if 3 ∣ n + 1 then 5 * 2 ^ n else 3 * 2 ^ (n + 1)
  | 0 | 1 | 2 => by
    rw [complexity_small _ (by decide), complexity_small _ (by decide)]
    decide
  | n + 3 => by
    obtain ⟨h1, h2⟩ := complexity_two_pow_succ n
    have hm : 2 ≤ 2 ^ (n + 1) := Nat.le_self_pow (by omega) 2
    have hA := complexity_eight_mul _ hm
    have hB := complexity_eight_mul_add_one _ hm
    rw [show 2 ^ (n + 3 + 1) = 8 * 2 ^ (n + 1) from two_pow_add_three (n + 1),
      two_pow_add_three]
    simp only [show 3 ∣ n + 3 + 1 ↔ 3 ∣ n + 1 by omega]
    split_ifs at h2 ⊢ <;> omega

/-- **Factor complexity of $\mathcal{M}_2$ at powers of two.** Let $p(n)$ be the factor
complexity of the meta-automatic sequence $\mathcal{M}_2$, and let $k \ge 3$. If $3 \mid k$, then
$p(2^k) = 5 \cdot 2^{k-1} - 2$; if $3 \nmid k$, then $p(2^k) = 3 \cdot 2^k - 2$. Moreover,
$p(2^{k+3}) = 8\, p(2^k) + 14$.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Proposition 36 (`jis-2026-26.4.1-prop-36`). -/
public theorem metaAutomaticTwo_complexity_two_pow (k : ℕ) (hk : 3 ≤ k) :
    (3 ∣ k → wordFactorComplexity metaAutomaticTwo (2 ^ k) = 5 * 2 ^ (k - 1) - 2) ∧
      (¬ 3 ∣ k → wordFactorComplexity metaAutomaticTwo (2 ^ k) = 3 * 2 ^ k - 2) ∧
      wordFactorComplexity metaAutomaticTwo (2 ^ (k + 3)) =
        8 * wordFactorComplexity metaAutomaticTwo (2 ^ k) + 14
    := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  obtain ⟨h1, h2⟩ := complexity_two_pow_succ n
  have hrec := complexity_eight_mul (2 ^ (n + 1)) (Nat.le_self_pow (by omega) 2)
  refine ⟨fun hd => ?_, fun hd => ?_, ?_⟩
  · rw [ite_eq_left hd] at h2
    exact Nat.eq_sub_of_add_eq h2
  · rw [ite_eq_right hd] at h2
    exact Nat.eq_sub_of_add_eq h2
  · rw [two_pow_add_three, hrec, h1]
    omega

end MetaMathlibExt
