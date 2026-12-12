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
import Mathlib.Tactic.FinCases

/-!
# Factor complexity of `ℳ₂` at powers of two

The sequence `ℳ₂` is the fixed point of an `8`-uniform morphism: each aligned block of
eight consecutive values is a fixed pattern or its complement, according to the value of
`ℳ₂` at the block index. Desubstituting by this morphism, every length-`8 * m` factor is
assembled from a length-`m + 1` factor and an alignment in `Fin 8`; the alignment-`0`
assembly only sees a length-`m` factor. Two assemblies with distinct alignments can only
agree when the offset between them forces a run of three equal consecutive values, which
never occurs, so for `m ≥ 3` the eight alignment images are pairwise disjoint; the case
`m = 2` is checked by direct computation. Counting the disjoint union gives, for `m ≥ 2`,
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

private theorem m2_four (n r : ℕ) (hr : r < 4) :
    metaAutomaticTwo (4 * n + r) =
      xor (xor (metaAutomaticTwo n) (metaAutomaticTwo (2 * n))) (m2Pat r) := by
  have hodd : ∀ t : ℕ, metaAutomaticTwo (2 * t + 1) = !metaAutomaticTwo (2 * t) :=
    fun t => (metaAutomaticTwo_recover t).2.trans
      (congrArg Bool.not (metaAutomaticTwo_recover t).1.symm)
  have h₀ : metaAutomaticTwo (4 * n)
      = xor (metaAutomaticTwo n) (metaAutomaticTwo (2 * n)) := by
    by_cases hn : n = 0
    · simp [hn, metaAutomaticTwo]
    · rw [(metaAutomaticTwo_rec n).1 (by omega), (metaAutomaticTwo_recover n).1,
        ← Bool.xor_assoc]
      simp
  have h₁ : metaAutomaticTwo (4 * n + 1) = !metaAutomaticTwo (4 * n) := by
    simpa only [show 2 * (2 * n) = 4 * n by omega] using hodd (2 * n)
  have h₂ : metaAutomaticTwo (4 * n + 2) = !metaAutomaticTwo (4 * n) := by
    rw [(metaAutomaticTwo_rec n).2.2.1, h₀]
    cases metaAutomaticTwo n <;> simp [hodd]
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
  have hodd : ∀ t : ℕ, metaAutomaticTwo (2 * t + 1) = !metaAutomaticTwo (2 * t) :=
    fun t => (metaAutomaticTwo_recover t).2.trans
      (congrArg Bool.not (metaAutomaticTwo_recover t).1.symm)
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
  · rw [h, hodd _, show 2 * (2 * n + 1) = 4 * n + 2 by omega, h₂]
    cases metaAutomaticTwo n <;> cases metaAutomaticTwo (2 * n) <;> rfl

-- Adjacent even-odd values differ, from balancedness.
private theorem m2_adjacent_ne (n : ℕ) :
    metaAutomaticTwo (2 * n) ≠ metaAutomaticTwo (2 * n + 1) := by
  have h := metaAutomaticTwo_balanced n
  cases he : metaAutomaticTwo (2 * n) <;> cases ho : metaAutomaticTwo (2 * n + 1) <;>
    simp_all

-- No three consecutive values are equal.
private theorem m2_norun3 (i : ℕ) : metaAutomaticTwo i ≠ metaAutomaticTwo (i + 1) ∨
    metaAutomaticTwo (i + 1) ≠ metaAutomaticTwo (i + 2) := by
  rcases Nat.even_or_odd i with ⟨n, hn⟩ | ⟨n, hn⟩
  · left
    have e0 : i = 2 * n := by omega
    rw [e0]
    exact m2_adjacent_ne n
  · right
    have e1 : i + 1 = 2 * (n + 1) := by omega
    have e2 : i + 2 = 2 * (n + 1) + 1 := by omega
    rw [e1, e2]
    exact m2_adjacent_ne (n + 1)

private theorem m2_norun3_false (i : ℕ) {a b c : Bool} (ha : metaAutomaticTwo i = a)
    (hb : metaAutomaticTwo (i + 1) = b) (hc : metaAutomaticTwo (i + 2) = c)
    (hab : a = b) (hbc : b = c) : False := by
  have e1 : metaAutomaticTwo i = metaAutomaticTwo (i + 1) := by rw [ha, hb, hab]
  have e2 : metaAutomaticTwo (i + 1) = metaAutomaticTwo (i + 2) := by rw [hb, hc, hbc]
  exact (m2_norun3 i).elim (fun h => h e1) (fun h => h e2)

-- Values of `ℳ₂` at `0, …, 9`, read off from `metaAutomaticTwo_small`.
private theorem m2_0 : metaAutomaticTwo 0 = false := by
  have h := congrArg (·[0]?) metaAutomaticTwo_small
  simpa using h
private theorem m2_1 : metaAutomaticTwo 1 = true := by
  have h := congrArg (·[1]?) metaAutomaticTwo_small
  simpa using h
private theorem m2_2 : metaAutomaticTwo 2 = true := by
  have h := congrArg (·[2]?) metaAutomaticTwo_small
  simpa using h
private theorem m2_3 : metaAutomaticTwo 3 = false := by
  have h := congrArg (·[3]?) metaAutomaticTwo_small
  simpa using h
private theorem m2_4 : metaAutomaticTwo 4 = false := by
  have h := congrArg (·[4]?) metaAutomaticTwo_small
  simpa using h
private theorem m2_5 : metaAutomaticTwo 5 = true := by
  have h := congrArg (·[5]?) metaAutomaticTwo_small
  simpa using h
private theorem m2_6 : metaAutomaticTwo 6 = true := by
  have h := congrArg (·[6]?) metaAutomaticTwo_small
  simpa using h
private theorem m2_7 : metaAutomaticTwo 7 = false := by
  have h := congrArg (·[7]?) metaAutomaticTwo_small
  simpa using h
private theorem m2_8 : metaAutomaticTwo 8 = true := by
  have h := congrArg (·[8]?) metaAutomaticTwo_small
  simpa using h
private theorem m2_9 : metaAutomaticTwo 9 = false := by
  have h := congrArg (·[9]?) metaAutomaticTwo_small
  simpa using h

-- Every length-two word occurs: `00` at `3`, `01` at `0`, `10` at `2`, `11` at `1`.
private theorem fac2_eq_univ :
    InfiniteWord.factorSet metaAutomaticTwo 2 = Set.univ := by
  ext u
  simp only [Set.mem_univ]
  apply iff_true_intro
  rw [InfiniteWord.mem_factorSet]
  cases h0 : u 0 <;> cases h1 : u 1
  · exact ⟨3, by funext j; fin_cases j <;>
      simp [InfiniteWord.factor_apply, h0, h1, m2_3, m2_4]⟩
  · exact ⟨0, by funext j; fin_cases j <;>
      simp [InfiniteWord.factor_apply, h0, h1, m2_0, m2_1]⟩
  · exact ⟨2, by funext j; fin_cases j <;>
      simp [InfiniteWord.factor_apply, h0, h1, m2_2, m2_3]⟩
  · exact ⟨1, by funext j; fin_cases j <;>
      simp [InfiniteWord.factor_apply, h0, h1, m2_1, m2_2]⟩

-- Assembling a length-`L` factor from an alignment and a length-`m + 1` factor.
private def desub (m L : ℕ) (r : ℕ) (u : Fin (m + 1) → Bool) : Fin L → Bool :=
  fun j => xor (u ⟨(r + j) / 8 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)
    (m2Pat ((r + j) % 8))

private theorem desub_apply (m L r : ℕ) (u : Fin (m + 1) → Bool) (j : Fin L) :
    desub m L r u j
      = xor (u ⟨(r + (j : ℕ)) / 8 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)
        (m2Pat ((r + (j : ℕ)) % 8)) := rfl

private theorem factor_desub (m L t r : ℕ) (hr : r < 8) (hL : L ≤ 8 * m + 1) :
    InfiniteWord.factor metaAutomaticTwo L (8 * t + r) =
      desub m L r (InfiniteWord.factor metaAutomaticTwo (m + 1) t) := by
  funext j
  simp only [desub, InfiniteWord.factor_apply]
  have hj := j.isLt
  have h1 : 8 * t + r + (j : ℕ)
      = 8 * (t + (r + (j : ℕ)) / 8) + (r + (j : ℕ)) % 8 := by omega
  rw [h1, m2_eight _ _ (Nat.mod_lt _ (by decide))]
  have hmod : (r + (j : ℕ)) / 8 % (m + 1) = (r + (j : ℕ)) / 8 := by
    apply Nat.mod_eq_of_lt
    omega
  congr 1
  congr 1
  congr 1
  exact hmod.symm

-- The `m = 1` case: short factors (`L ≤ 9`) assemble from length-two factors.
private theorem factor_desub_one (L s : ℕ) (hL : L ≤ 9) :
    InfiniteWord.factor metaAutomaticTwo L s =
      desub 1 L (s % 8) (InfiniteWord.factor metaAutomaticTwo 2 (s / 8)) := by
  have h := factor_desub 1 L (s / 8) (s % 8) (Nat.mod_lt _ (by decide)) (by omega)
  rw [Nat.div_add_mod] at h
  exact h

private theorem fac_eq_image_small (L : ℕ) (hL : L ≤ 9) :
    InfiniteWord.factorSet metaAutomaticTwo L =
      ↑(Finset.image (fun p : ℕ × (Fin 2 → Bool) => desub 1 L p.1 p.2)
        ((Finset.range 8) ×ˢ Finset.univ)) := by
  ext w
  constructor
  · intro hw
    rw [InfiniteWord.mem_factorSet] at hw
    obtain ⟨s, rfl⟩ := hw
    rw [factor_desub_one L s hL]
    apply Finset.mem_coe.mpr
    apply Finset.mem_image.mpr
    refine ⟨(s % 8, InfiniteWord.factor metaAutomaticTwo 2 (s / 8)), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ]
    exact ⟨Nat.mod_lt _ (by decide), trivial⟩
  · intro hw
    rw [Finset.mem_coe, Finset.mem_image] at hw
    obtain ⟨⟨r, u⟩, hmem, rfl⟩ := hw
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ] at hmem
    obtain ⟨hr, -⟩ := hmem
    have hu : u ∈ InfiniteWord.factorSet metaAutomaticTwo 2 := by
      rw [fac2_eq_univ]
      exact Set.mem_univ u
    rw [InfiniteWord.mem_factorSet] at hu
    obtain ⟨t, ht⟩ := hu
    have hfactor : InfiniteWord.factor metaAutomaticTwo L (8 * t + r)
        = (fun p : ℕ × (Fin 2 → Bool) => desub 1 L p.1 p.2) (r, u) := by
      have h := factor_desub_one L (8 * t + r) hL
      rw [show (8 * t + r) % 8 = r by omega, show (8 * t + r) / 8 = t by omega] at h
      rw [ht] at h
      exact h
    rw [InfiniteWord.mem_factorSet]
    exact ⟨8 * t + r, hfactor⟩

private theorem card_image_small_2 :
    Finset.card (Finset.image (fun p : ℕ × (Fin 2 → Bool) => desub 1 2 p.1 p.2)
      ((Finset.range 8) ×ˢ Finset.univ)) = 4 := by
  decide
private theorem card_image_small_3 :
    Finset.card (Finset.image (fun p : ℕ × (Fin 2 → Bool) => desub 1 3 p.1 p.2)
      ((Finset.range 8) ×ˢ Finset.univ)) = 6 := by
  decide
private theorem card_image_small_4 :
    Finset.card (Finset.image (fun p : ℕ × (Fin 2 → Bool) => desub 1 4 p.1 p.2)
      ((Finset.range 8) ×ˢ Finset.univ)) = 10 := by
  decide
private theorem card_image_small_5 :
    Finset.card (Finset.image (fun p : ℕ × (Fin 2 → Bool) => desub 1 5 p.1 p.2)
      ((Finset.range 8) ×ˢ Finset.univ)) = 12 := by
  decide
private theorem card_image_small_8 :
    Finset.card (Finset.image (fun p : ℕ × (Fin 2 → Bool) => desub 1 8 p.1 p.2)
      ((Finset.range 8) ×ˢ Finset.univ)) = 18 := by
  decide
private theorem card_image_small_9 :
    Finset.card (Finset.image (fun p : ℕ × (Fin 2 → Bool) => desub 1 9 p.1 p.2)
      ((Finset.range 8) ×ˢ Finset.univ)) = 20 := by
  decide

private theorem m2_p2 : wordFactorComplexity metaAutomaticTwo 2 = 4 := by
  unfold wordFactorComplexity
  rw [fac_eq_image_small 2 (by decide), Set.ncard_coe_finset, card_image_small_2]
private theorem m2_p3 : wordFactorComplexity metaAutomaticTwo 3 = 6 := by
  unfold wordFactorComplexity
  rw [fac_eq_image_small 3 (by decide), Set.ncard_coe_finset, card_image_small_3]
private theorem m2_p4 : wordFactorComplexity metaAutomaticTwo 4 = 10 := by
  unfold wordFactorComplexity
  rw [fac_eq_image_small 4 (by decide), Set.ncard_coe_finset, card_image_small_4]
private theorem m2_p5 : wordFactorComplexity metaAutomaticTwo 5 = 12 := by
  unfold wordFactorComplexity
  rw [fac_eq_image_small 5 (by decide), Set.ncard_coe_finset, card_image_small_5]
private theorem m2_p8 : wordFactorComplexity metaAutomaticTwo 8 = 18 := by
  unfold wordFactorComplexity
  rw [fac_eq_image_small 8 (by decide), Set.ncard_coe_finset, card_image_small_8]
private theorem m2_p9 : wordFactorComplexity metaAutomaticTwo 9 = 20 := by
  unfold wordFactorComplexity
  rw [fac_eq_image_small 9 (by decide), Set.ncard_coe_finset, card_image_small_9]

-- The assembly map is injective once the output covers every block it reads.
private theorem injective_desub (m L : ℕ) (r : Fin 8)
    (h0 : 0 < L) (hmax : 8 * m - ↑r < L) :
    Function.Injective (desub m L ↑r) := by
  have hr8 := r.isLt
  intro u u' h
  funext i
  by_cases hi0 : (i : ℕ) = 0
  · have hjLt : 0 < L := h0
    have h0' := congrFun h (⟨0, hjLt⟩ : Fin L)
    rw [desub_apply, desub_apply] at h0'
    have hjv : ((⟨0, hjLt⟩ : Fin L) : ℕ) = 0 := rfl
    rw [hjv] at h0'
    have hX := Bool.xor_left_inj.mp h0'
    have hA : (⟨(↑r + 0) / 8 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ :
        Fin (m + 1)) = i := by
      apply Fin.ext
      have hlt : (↑r + 0) / 8 < m + 1 := by omega
      have hval : (↑r + 0) / 8 % (m + 1) = (i : ℕ) := by
        rw [Nat.mod_eq_of_lt hlt]
        omega
      exact hval
    exact (congrArg u hA).symm.trans (hX.trans (congrArg u' hA))
  · have hjLt : 8 * (i : ℕ) - ↑r < L := by
      have hi := i.isLt
      omega
    have h0' := congrFun h (⟨8 * (i : ℕ) - ↑r, hjLt⟩ : Fin L)
    rw [desub_apply, desub_apply] at h0'
    have hjv : ((⟨8 * (i : ℕ) - ↑r, hjLt⟩ : Fin L) : ℕ)
        = 8 * (i : ℕ) - ↑r := rfl
    rw [hjv] at h0'
    have hX := Bool.xor_left_inj.mp h0'
    have hA : (⟨(↑r + (8 * (i : ℕ) - ↑r)) / 8 % (m + 1),
        Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = i := by
      apply Fin.ext
      have hlt : (↑r + (8 * (i : ℕ) - ↑r)) / 8 < m + 1 := by
        have hi := i.isLt
        omega
      have hval : (↑r + (8 * (i : ℕ) - ↑r)) / 8 % (m + 1) = (i : ℕ) := by
        rw [Nat.mod_eq_of_lt hlt]
        have hi := i.isLt
        omega
      exact hval
    exact (congrArg u hA).symm.trans (hX.trans (congrArg u' hA))

private theorem injective_desubA (m : ℕ) (hm : 1 ≤ m) (r : Fin 8) (hr : r ≠ 0) :
    Function.Injective (desub m (8 * m) ↑r) := by
  have hr0 : (r : ℕ) ≠ 0 := by
    intro h
    apply hr
    apply Fin.ext
    simpa using h
  exact injective_desub m (8 * m) r (by omega) (by omega)

private theorem injective_desubB (m : ℕ) (r : Fin 8) :
    Function.Injective (desub m (8 * m + 1) ↑r) :=
  injective_desub m (8 * m + 1) r (by omega) (by omega)

-- Restricting a length-`m + 1` word to its first `m` letters.
private def restrA (m : ℕ) (u : Fin (m + 1) → Bool) : Fin m → Bool :=
  fun i => u ⟨↑i, by have := i.isLt; omega⟩

-- The alignment-`0` assembly sees only a length-`m` factor.
private def desubA0 (m : ℕ) (hm : 0 < m) (v : Fin m → Bool) : Fin (8 * m) → Bool :=
  fun j => xor (v ⟨(j : ℕ) / 8 % m, Nat.mod_lt _ hm⟩) (m2Pat ((j : ℕ) % 8))

private theorem desubA0_apply (m : ℕ) (hm : 0 < m) (v : Fin m → Bool)
    (j : Fin (8 * m)) :
    desubA0 m hm v j
      = xor (v ⟨(j : ℕ) / 8 % m, Nat.mod_lt _ hm⟩) (m2Pat ((j : ℕ) % 8)) := rfl

private theorem desubA_eq_desubA0 (m : ℕ) (hm : 0 < m)
    (u : Fin (m + 1) → Bool) :
    desub m (8 * m) 0 u = desubA0 m hm (restrA m u) := by
  funext j
  rw [desub_apply]
  simp only [desubA0, restrA]
  have hj := j.isLt
  have e1 : (0 + (j : ℕ)) / 8 % (m + 1) = (j : ℕ) / 8 := by
    have h1 : (0 + (j : ℕ)) / 8 = (j : ℕ) / 8 := by omega
    rw [h1]
    apply Nat.mod_eq_of_lt
    omega
  have e2 : (0 + (j : ℕ)) % 8 = (j : ℕ) % 8 := by omega
  have e3 : (j : ℕ) / 8 % m = (j : ℕ) / 8 := by
    apply Nat.mod_eq_of_lt
    omega
  have hA : (⟨(0 + (j : ℕ)) / 8 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ :
      Fin (m + 1))
      = ⟨↑(⟨(j : ℕ) / 8 % m, Nat.mod_lt _ hm⟩ : Fin m), by
        have := Nat.mod_lt ((j : ℕ) / 8) hm
        omega⟩ := by
    apply Fin.ext
    change (0 + (j : ℕ)) / 8 % (m + 1) = (j : ℕ) / 8 % m
    rw [e1, e3]
  have hP : m2Pat ((0 + (j : ℕ)) % 8) = m2Pat ((j : ℕ) % 8) := by rw [e2]
  rw [hA, hP]

private theorem restrA_mem (m t : ℕ) (u : Fin (m + 1) → Bool)
    (hu : InfiniteWord.factor metaAutomaticTwo (m + 1) t = u) :
    restrA m u = InfiniteWord.factor metaAutomaticTwo m t := by
  funext i
  simp only [restrA, InfiniteWord.factor_apply]
  rw [← hu, InfiniteWord.factor_apply]

private theorem injective_desubA0 (m : ℕ) (hm : 0 < m) :
    Function.Injective (desubA0 m hm) := by
  intro v v' h
  funext k
  have hjLt : 8 * (k : ℕ) < 8 * m := by
    have hk := k.isLt
    omega
  have h0 := congrFun h (⟨8 * (k : ℕ), hjLt⟩ : Fin (8 * m))
  rw [desubA0_apply, desubA0_apply] at h0
  have hjv : ((⟨8 * (k : ℕ), hjLt⟩ : Fin (8 * m)) : ℕ) = 8 * (k : ℕ) := rfl
  rw [hjv] at h0
  have hX := Bool.xor_left_inj.mp h0
  have hA : (⟨(8 * (k : ℕ)) / 8 % m, Nat.mod_lt _ hm⟩ : Fin m) = k := by
    apply Fin.ext
    have hlt : (8 * (k : ℕ)) / 8 < m := by
      have hk := k.isLt
      omega
    have hval : (8 * (k : ℕ)) / 8 % m = (k : ℕ) := by
      rw [Nat.mod_eq_of_lt hlt]
      have hk := k.isLt
      omega
    exact hval
  exact (congrArg v hA).symm.trans (hX.trans (congrArg v' hA))

-- The image of one alignment for length-`L`.
private def img (m L : ℕ) (r : Fin 8) : Set (Fin L → Bool) :=
  desub m L ↑r '' InfiniteWord.factorSet metaAutomaticTwo (m + 1)

private theorem coverage (m L : ℕ) (hL : L ≤ 8 * m + 1) :
    InfiniteWord.factorSet metaAutomaticTwo L = ⋃ r : Fin 8, img m L r := by
  ext w
  constructor
  · intro hw
    rw [InfiniteWord.mem_factorSet] at hw
    obtain ⟨s, rfl⟩ := hw
    rw [Set.mem_iUnion]
    refine ⟨⟨s % 8, Nat.mod_lt _ (by decide)⟩, ?_⟩
    simp only [img, Set.mem_image]
    refine ⟨InfiniteWord.factor metaAutomaticTwo (m + 1) (s / 8), ⟨s / 8, rfl⟩, ?_⟩
    have h := factor_desub m L (s / 8) (s % 8) (Nat.mod_lt _ (by decide)) hL
    rw [Nat.div_add_mod] at h
    exact h.symm
  · intro hw
    rw [Set.mem_iUnion] at hw
    obtain ⟨r, hr⟩ := hw
    simp only [img, Set.mem_image] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    rw [InfiniteWord.mem_factorSet] at hu
    obtain ⟨t, ht⟩ := hu
    rw [InfiniteWord.mem_factorSet]
    refine ⟨8 * t + ↑r, ?_⟩
    rw [factor_desub m L t ↑r r.isLt hL, ht]

private theorem imgA_zero (m : ℕ) (hm : 0 < m) :
    img m (8 * m) 0
      = desubA0 m hm '' InfiniteWord.factorSet metaAutomaticTwo m := by
  ext w
  constructor
  · intro hw
    simp only [img, Set.mem_image] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    rw [InfiniteWord.mem_factorSet] at hu
    obtain ⟨t, ht⟩ := hu
    simp only [Set.mem_image]
    exact ⟨restrA m u, ⟨t, (restrA_mem m t u ht).symm⟩,
      (desubA_eq_desubA0 m hm u).symm⟩
  · intro hw
    simp only [Set.mem_image] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    rw [InfiniteWord.mem_factorSet] at hv
    obtain ⟨t, ht⟩ := hv
    simp only [img, Set.mem_image]
    refine ⟨InfiniteWord.factor metaAutomaticTwo (m + 1) t, ⟨t, rfl⟩, ?_⟩
    have h :=
      desubA_eq_desubA0 m hm (InfiniteWord.factor metaAutomaticTwo (m + 1) t)
    rw [restrA_mem m t _ rfl] at h
    rw [← ht]
    exact h

private theorem ncard_imgA_zero (m : ℕ) (hm : 0 < m) :
    (img m (8 * m) 0).ncard = wordFactorComplexity metaAutomaticTwo m := by
  unfold wordFactorComplexity
  rw [imgA_zero m hm,
    Set.ncard_image_of_injective _ (injective_desubA0 m hm)]

private theorem ncard_imgA_ne (m : ℕ) (hm : 1 ≤ m) (r : Fin 8) (hr : r ≠ 0) :
    (img m (8 * m) r).ncard
      = wordFactorComplexity metaAutomaticTwo (m + 1) := by
  unfold wordFactorComplexity
  simp only [img]
  rw [Set.ncard_image_of_injective _ (injective_desubA m hm r hr)]

private theorem ncard_imgB (m : ℕ) (r : Fin 8) :
    (img m (8 * m + 1) r).ncard
      = wordFactorComplexity metaAutomaticTwo (m + 1) := by
  unfold wordFactorComplexity
  simp only [img]
  rw [Set.ncard_image_of_injective _ (injective_desubB m r)]

-- Counting a disjoint union over a sub-finset of alignments.
private theorem ncard_biUnion_fin8_aux {α : Type*} [Finite α] (f : Fin 8 → Set α)
    (hdisj : ∀ r r' : Fin 8, r ≠ r' → Disjoint (f r) (f r'))
    (S : Finset (Fin 8)) :
    (⋃ r ∈ S, f r).ncard = ∑ r ∈ S, (f r).ncard := by
  refine Finset.induction_on S ?_ ?_
  · simp
  · intro a T hat ih
    have hunion : (⋃ r ∈ insert a T, f r) = f a ∪ ⋃ r ∈ T, f r := by
      ext w
      simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union,
        exists_prop, or_and_right, exists_or, exists_eq_left]
    have hdisjU : Disjoint (f a) (⋃ r ∈ T, f r) := by
      rw [Set.disjoint_left]
      rintro w haw hw
      rw [Set.mem_iUnion] at hw
      obtain ⟨r, hr⟩ := hw
      rw [Set.mem_iUnion] at hr
      obtain ⟨hrT, hwr⟩ := hr
      have hne : a ≠ r := by
        intro heq
        apply hat
        rw [heq]
        exact hrT
      exact (Set.disjoint_left.mp (hdisj a r hne) haw hwr).elim
    rw [Finset.sum_insert hat, hunion,
      Set.ncard_union_eq hdisjU (Set.toFinite _) (Set.toFinite _), ih]

private theorem ncard_iUnion_img (m L : ℕ) (c0 c1 : ℕ)
    (hdisj : ∀ r r' : Fin 8, r ≠ r' → Disjoint (img m L r) (img m L r'))
    (h0 : (img m L 0).ncard = c0)
    (h1 : ∀ r : Fin 8, r ≠ 0 → (img m L r).ncard = c1) :
    (⋃ r : Fin 8, img m L r).ncard = c0 + 7 * c1 := by
  have huniv : (⋃ r : Fin 8, img m L r) = ⋃ r ∈ Finset.univ, img m L r := by
    ext w
    simp [Set.mem_iUnion, Finset.mem_univ]
  rw [huniv, ncard_biUnion_fin8_aux _ hdisj Finset.univ, Fin.sum_univ_eight,
    h0, h1 1 (by decide), h1 2 (by decide), h1 3 (by decide), h1 4 (by decide),
    h1 5 (by decide), h1 6 (by decide), h1 7 (by decide)]
  omega

private theorem desubA_count (m : ℕ) (hm : 1 ≤ m)
    (hdisj : ∀ r r' : Fin 8, r ≠ r' →
      Disjoint (img m (8 * m) r) (img m (8 * m) r')) :
    wordFactorComplexity metaAutomaticTwo (8 * m)
      = wordFactorComplexity metaAutomaticTwo m
        + 7 * wordFactorComplexity metaAutomaticTwo (m + 1) := by
  unfold wordFactorComplexity
  rw [coverage m (8 * m) (by omega)]
  exact ncard_iUnion_img m (8 * m) _ _ hdisj (ncard_imgA_zero m (by omega))
    (fun r hr => ncard_imgA_ne m hm r hr)

private theorem desubB_count (m : ℕ)
    (hdisj : ∀ r r' : Fin 8, r ≠ r' →
      Disjoint (img m (8 * m + 1) r) (img m (8 * m + 1) r')) :
    wordFactorComplexity metaAutomaticTwo (8 * m + 1)
      = 8 * wordFactorComplexity metaAutomaticTwo (m + 1) := by
  unfold wordFactorComplexity
  rw [coverage m (8 * m + 1) (by omega)]
  have h := ncard_iUnion_img m (8 * m + 1) _ _ hdisj (ncard_imgB m 0)
    (fun r _ => ncard_imgB m r)
  unfold wordFactorComplexity at h
  omega

-- Length-three factors are exactly the non-constant words.
private theorem fac3_eq :
    InfiniteWord.factorSet metaAutomaticTwo 3
      = ↑(Finset.univ.filter
        (fun u : Fin 3 → Bool => u 0 ≠ u 1 ∨ u 1 ≠ u 2)) := by
  ext u
  constructor
  · intro hw
    rw [InfiniteWord.mem_factorSet] at hw
    obtain ⟨t, ht⟩ := hw
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ]
    refine ⟨trivial, ?_⟩
    have e0 : u 0 = metaAutomaticTwo t := by
      have h := congrFun ht (0 : Fin 3)
      simpa [InfiniteWord.factor_apply] using h.symm
    have e1 : u 1 = metaAutomaticTwo (t + 1) := by
      have h := congrFun ht (1 : Fin 3)
      simpa [InfiniteWord.factor_apply] using h.symm
    have e2 : u 2 = metaAutomaticTwo (t + 2) := by
      have h := congrFun ht (2 : Fin 3)
      simpa [InfiniteWord.factor_apply] using h.symm
    rw [e0, e1, e2]
    exact m2_norun3 t
  · intro hw
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ] at hw
    obtain ⟨-, hne⟩ := hw
    rw [InfiniteWord.mem_factorSet]
    cases h0 : u 0 <;> cases h1 : u 1 <;> cases h2 : u 2
    · simp_all
    · exact ⟨3, by funext j; fin_cases j <;>
        simp [InfiniteWord.factor_apply, h0, h1, h2, m2_3, m2_4, m2_5]⟩
    · exact ⟨7, by funext j; fin_cases j <;>
        simp [InfiniteWord.factor_apply, h0, h1, h2, m2_7, m2_8, m2_9]⟩
    · exact ⟨0, by funext j; fin_cases j <;>
        simp [InfiniteWord.factor_apply, h0, h1, h2, m2_0, m2_1, m2_2]⟩
    · exact ⟨2, by funext j; fin_cases j <;>
        simp [InfiniteWord.factor_apply, h0, h1, h2, m2_2, m2_3, m2_4]⟩
    · exact ⟨6, by funext j; fin_cases j <;>
        simp [InfiniteWord.factor_apply, h0, h1, h2, m2_6, m2_7, m2_8]⟩
    · exact ⟨1, by funext j; fin_cases j <;>
        simp [InfiniteWord.factor_apply, h0, h1, h2, m2_1, m2_2, m2_3]⟩
    · simp_all

-- At `m = 2` the alignment images are disjoint by direct computation.
private theorem disjA_two :
    ∀ r r' : Fin 8, r ≠ r' →
      Disjoint (Finset.image (desub 2 (8 * 2) ↑r) (Finset.univ.filter
        (fun u : Fin 3 → Bool => u 0 ≠ u 1 ∨ u 1 ≠ u 2)))
        (Finset.image (desub 2 (8 * 2) ↑r') (Finset.univ.filter
          (fun u : Fin 3 → Bool => u 0 ≠ u 1 ∨ u 1 ≠ u 2))) := by
  decide

private theorem disjA_two_img (r r' : Fin 8) (hne : r ≠ r') :
    Disjoint (img 2 (8 * 2) r) (img 2 (8 * 2) r') := by
  have e : ∀ s : Fin 8, img 2 (8 * 2) s
      = ↑(Finset.image (desub 2 (8 * 2) ↑s) (Finset.univ.filter
        (fun u : Fin 3 → Bool => u 0 ≠ u 1 ∨ u 1 ≠ u 2))) := by
    intro s
    have fac3' : InfiniteWord.factorSet metaAutomaticTwo (2 + 1)
        = ↑(Finset.univ.filter
          (fun u : Fin 3 → Bool => u 0 ≠ u 1 ∨ u 1 ≠ u 2)) := fac3_eq
    simp only [img]
    rw [fac3', Finset.coe_image]
  rw [e r, e r', Set.disjoint_left]
  rintro w hw1 hw2
  rw [Finset.mem_coe] at hw1 hw2
  exact (Finset.disjoint_left.mp (disjA_two r r' hne) hw1 hw2).elim

-- Truncating a length-`8 * m + 1` assembly to length `8 * m`.
private theorem prefixB_mem_imgA (m : ℕ) (r : Fin 8) (u : Fin (m + 1) → Bool)
    (w : Fin (8 * m + 1) → Bool) (hw : desub m (8 * m + 1) ↑r u = w) :
    (fun j : Fin (8 * m) => w ⟨↑j, by have := j.isLt; omega⟩)
      = desub m (8 * m) ↑r u := by
  funext j
  rw [← hw, desub_apply, desub_apply]

-- Disjointness for length `8 * m + 1` follows from length `8 * m`.
private theorem disjB_of_disjA (m : ℕ)
    (hA : ∀ r r' : Fin 8, r ≠ r' →
      Disjoint (img m (8 * m) r) (img m (8 * m) r'))
    (r r' : Fin 8) (hne : r ≠ r') :
    Disjoint (img m (8 * m + 1) r) (img m (8 * m + 1) r') := by
  rw [Set.disjoint_left]
  rintro w hwr hwr'
  simp only [img, Set.mem_image] at hwr hwr'
  obtain ⟨u, hu, rfl⟩ := hwr
  obtain ⟨u', hu', hw'⟩ := hwr'
  set P : Fin (8 * m) → Bool :=
    fun j : Fin (8 * m) => desub m (8 * m + 1) ↑r u ⟨↑j, by have := j.isLt; omega⟩
    with hP
  have hmem : P ∈ img m (8 * m) r := by
    simp only [img, Set.mem_image]
    exact ⟨u, hu, (prefixB_mem_imgA m r u _ rfl).symm⟩
  have hmem' : P ∈ img m (8 * m) r' := by
    simp only [img, Set.mem_image]
    exact ⟨u', hu', (prefixB_mem_imgA m r' u' _ hw').symm⟩
  exact (Set.disjoint_left.mp (hA r r' hne) hmem hmem').elim

private theorem m2_p16 : wordFactorComplexity metaAutomaticTwo 16 = 46 := by
  have h := desubA_count 2 (by decide) disjA_two_img
  rw [m2_p2, m2_p3, show 8 * 2 = 16 from rfl] at h
  omega

private theorem m2_p17 : wordFactorComplexity metaAutomaticTwo 17 = 48 := by
  have h := desubB_count 2 (disjB_of_disjA 2 disjA_two_img)
  rw [m2_p3, show 8 * 2 + 1 = 17 from rfl] at h
  omega

-- A length-eight window that is both a full block and a junction across it.
private abbrev winCon (d : ℕ) (x a b : Bool) : Prop :=
  ∀ s : Fin 8, (↑s < 8 - d → xor x (m2Pat ↑s) = xor a (m2Pat (d + ↑s))) ∧
    (8 - d ≤ ↑s → xor x (m2Pat ↑s) = xor b (m2Pat (d + ↑s - 8)))

private theorem winCon_one : ∀ x a b : Bool, winCon 1 x a b → False := by decide
private theorem winCon_two : ∀ x a b : Bool, winCon 2 x a b → a = b := by decide
private theorem winCon_three : ∀ x a b : Bool, winCon 3 x a b → False := by decide
private theorem winCon_four : ∀ x a b : Bool, winCon 4 x a b → a = b := by decide
private theorem winCon_five : ∀ x a b : Bool, winCon 5 x a b → False := by decide
private theorem winCon_six : ∀ x a b : Bool, winCon 6 x a b → a = b := by decide
private theorem winCon_seven : ∀ x a b : Bool, winCon 7 x a b → False := by decide

-- Two windows force equalities (odd offsets are impossible).
private theorem winCon_chain (d : ℕ) (hd1 : 1 ≤ d) (hd7 : d ≤ 7)
    (x0 a0 b0 x1 a1 b1 : Bool)
    (h0 : winCon d x0 a0 b0) (h1 : winCon d x1 a1 b1) :
    (a0 = b0 ∧ a1 = b1) := by
  have hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (winCon_one x0 a0 b0 h0).elim
  · exact ⟨winCon_two x0 a0 b0 h0, winCon_two x1 a1 b1 h1⟩
  · exact (winCon_three x0 a0 b0 h0).elim
  · exact ⟨winCon_four x0 a0 b0 h0, winCon_four x1 a1 b1 h1⟩
  · exact (winCon_five x0 a0 b0 h0).elim
  · exact ⟨winCon_six x0 a0 b0 h0, winCon_six x1 a1 b1 h1⟩
  · exact (winCon_seven x0 a0 b0 h0).elim

-- A full block of one parse that straddles a cut of the other parse.
private theorem windowA_general (m : ℕ) (u u' : Fin (m + 1) → Bool)
    (w : Fin (8 * m) → Bool) (r₁ r₂ base ix ia ib d : ℕ)
    (hw : desub m (8 * m) r₁ u = w) (hw' : desub m (8 * m) r₂ u' = w)
    (hbase : base + 8 ≤ 8 * m)
    (hix : ix < m + 1) (hia : ia < m + 1) (hib : ib < m + 1)
    (hx_div : ∀ s : ℕ, s < 8 → (r₁ + (base + s)) / 8 = ix)
    (hx_mod : ∀ s : ℕ, s < 8 → (r₁ + (base + s)) % 8 = s)
    (ha_div : ∀ s : ℕ, s < 8 - d → (r₂ + (base + s)) / 8 = ia)
    (ha_mod : ∀ s : ℕ, s < 8 - d → (r₂ + (base + s)) % 8 = d + s)
    (hb_div : ∀ s : ℕ, s < 8 → 8 - d ≤ s → (r₂ + (base + s)) / 8 = ib)
    (hb_mod : ∀ s : ℕ, s < 8 → 8 - d ≤ s → (r₂ + (base + s)) % 8 = d + s - 8) :
    winCon d (u ⟨ix, hix⟩) (u' ⟨ia, hia⟩) (u' ⟨ib, hib⟩) := by
  intro s
  have hs := s.isLt
  have hlt : base + ↑s < 8 * m := by omega
  have hpar : desub m (8 * m) r₁ u ⟨base + ↑s, hlt⟩
      = desub m (8 * m) r₂ u' ⟨base + ↑s, hlt⟩ := by
    rw [hw, hw']
  rw [desub_apply, desub_apply] at hpar
  have hjv : (↑(⟨base + ↑s, hlt⟩ : Fin (8 * m)) : ℕ) = base + ↑s := rfl
  rw [hjv] at hpar
  constructor
  · intro hs1
    have eix : (r₁ + (base + ↑s)) / 8 % (m + 1) = ix := by
      rw [hx_div ↑s hs]
      exact Nat.mod_eq_of_lt hix
    have eia : (r₂ + (base + ↑s)) / 8 % (m + 1) = ia := by
      rw [ha_div ↑s hs1]
      exact Nat.mod_eq_of_lt hia
    have epx : (r₁ + (base + ↑s)) % 8 = ↑s := hx_mod ↑s hs
    have epa : (r₂ + (base + ↑s)) % 8 = d + ↑s := ha_mod ↑s hs1
    have fIx : (⟨(r₁ + (base + ↑s)) / 8 % (m + 1),
        Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = ⟨ix, hix⟩ :=
      Fin.ext eix
    have fIa : (⟨(r₂ + (base + ↑s)) / 8 % (m + 1),
        Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = ⟨ia, hia⟩ :=
      Fin.ext eia
    have eA1 : u ⟨(r₁ + (base + ↑s)) / 8 % (m + 1),
        Nat.mod_lt _ (Nat.succ_pos m)⟩ = u ⟨ix, hix⟩ := congrArg u fIx
    have eA2 : u' ⟨(r₂ + (base + ↑s)) / 8 % (m + 1),
        Nat.mod_lt _ (Nat.succ_pos m)⟩ = u' ⟨ia, hia⟩ := congrArg u' fIa
    have eP1 : m2Pat ((r₁ + (base + ↑s)) % 8) = m2Pat ↑s := congrArg m2Pat epx
    have eP2 : m2Pat ((r₂ + (base + ↑s)) % 8) = m2Pat (d + ↑s) :=
      congrArg m2Pat epa
    rw [← eA1, ← eP1, ← eA2, ← eP2]
    exact hpar
  · intro hs2
    have eix : (r₁ + (base + ↑s)) / 8 % (m + 1) = ix := by
      rw [hx_div ↑s hs]
      exact Nat.mod_eq_of_lt hix
    have eib : (r₂ + (base + ↑s)) / 8 % (m + 1) = ib := by
      rw [hb_div ↑s hs hs2]
      exact Nat.mod_eq_of_lt hib
    have epx : (r₁ + (base + ↑s)) % 8 = ↑s := hx_mod ↑s hs
    have epb : (r₂ + (base + ↑s)) % 8 = d + ↑s - 8 := hb_mod ↑s hs hs2
    have fIx : (⟨(r₁ + (base + ↑s)) / 8 % (m + 1),
        Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = ⟨ix, hix⟩ :=
      Fin.ext eix
    have fIb : (⟨(r₂ + (base + ↑s)) / 8 % (m + 1),
        Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = ⟨ib, hib⟩ :=
      Fin.ext eib
    have eA1 : u ⟨(r₁ + (base + ↑s)) / 8 % (m + 1),
        Nat.mod_lt _ (Nat.succ_pos m)⟩ = u ⟨ix, hix⟩ := congrArg u fIx
    have eA2 : u' ⟨(r₂ + (base + ↑s)) / 8 % (m + 1),
        Nat.mod_lt _ (Nat.succ_pos m)⟩ = u' ⟨ib, hib⟩ := congrArg u' fIb
    have eP1 : m2Pat ((r₁ + (base + ↑s)) % 8) = m2Pat ↑s := congrArg m2Pat epx
    have eP2 : m2Pat ((r₂ + (base + ↑s)) % 8) = m2Pat (d + ↑s - 8) :=
      congrArg m2Pat epb
    rw [← eA1, ← eP1, ← eA2, ← eP2]
    exact hpar

-- Two parses with distinct alignments force a run of three equal values.
private theorem dblless (m tA tB rA rB : ℕ) (uA uB : Fin (m + 1) → Bool)
    (w : Fin (8 * m) → Bool)
    (_huA : InfiniteWord.factor metaAutomaticTwo (m + 1) tA = uA)
    (huB : InfiniteWord.factor metaAutomaticTwo (m + 1) tB = uB)
    (hwA : desub m (8 * m) rA uA = w) (hwB : desub m (8 * m) rB uB = w)
    (hrA : rA < 8) (hrB : rB < 8) (hlt : rA < rB) (hm : 3 ≤ m) : False := by
  have eB : ∀ k (hk : k < m + 1), uB ⟨k, hk⟩ = metaAutomaticTwo (tB + k) := by
    intro k hk
    rw [← huB, InfiniteWord.factor_apply]
  by_cases hrA0 : rA = 0
  · subst hrA0
    have hd1 : 1 ≤ rB := by omega
    have hd7 : rB ≤ 7 := by omega
    have w0 := windowA_general m uA uB w 0 rB (8 * 0) 0 0 1 rB
      hwA hwB (by omega) (by omega) (by omega) (by omega)
      (fun s hs => by omega) (fun s hs => by omega)
      (fun s hs => by omega) (fun s hs => by omega)
      (fun s hs _ => by omega) (fun s hs _ => by omega)
    have w1 := windowA_general m uA uB w 0 rB (8 * 1) 1 1 2 rB
      hwA hwB (by omega) (by omega) (by omega) (by omega)
      (fun s hs => by omega) (fun s hs => by omega)
      (fun s hs => by omega) (fun s hs => by omega)
      (fun s hs _ => by omega) (fun s hs _ => by omega)
    obtain ⟨hab, hbc⟩ := winCon_chain rB hd1 hd7 _ _ _ _ _ _ w0 w1
    have ha : metaAutomaticTwo tB = uB ⟨0, by omega⟩ := by
      have h := (eB 0 (by omega)).symm
      rw [Nat.add_zero] at h
      exact h
    have hb : metaAutomaticTwo (tB + 1) = uB ⟨1, by omega⟩ :=
      (eB 1 (by omega)).symm
    have hc : metaAutomaticTwo (tB + 2) = uB ⟨2, by omega⟩ :=
      (eB 2 (by omega)).symm
    exact m2_norun3_false tB ha hb hc hab hbc
  · have hd1 : 1 ≤ rB - rA := by omega
    have hd7 : rB - rA ≤ 7 := by omega
    have w0 := windowA_general m uA uB w rA rB (8 - rA + 8 * 0) 1 1 2 (rB - rA)
      hwA hwB (by omega) (by omega) (by omega) (by omega)
      (fun s hs => by omega) (fun s hs => by omega)
      (fun s hs => by omega) (fun s hs => by omega)
      (fun s hs _ => by omega) (fun s hs _ => by omega)
    have w1 := windowA_general m uA uB w rA rB (8 - rA + 8 * 1) 2 2 3 (rB - rA)
      hwA hwB (by omega) (by omega) (by omega) (by omega)
      (fun s hs => by omega) (fun s hs => by omega)
      (fun s hs => by omega) (fun s hs => by omega)
      (fun s hs _ => by omega) (fun s hs _ => by omega)
    obtain ⟨hab, hbc⟩ := winCon_chain (rB - rA) hd1 hd7 _ _ _ _ _ _ w0 w1
    have ha : metaAutomaticTwo (tB + 1) = uB ⟨1, by omega⟩ :=
      (eB 1 (by omega)).symm
    have hb : metaAutomaticTwo (tB + 1 + 1) = uB ⟨2, by omega⟩ := by
      rw [show tB + 1 + 1 = tB + 2 by omega]
      exact (eB 2 (by omega)).symm
    have hc : metaAutomaticTwo (tB + 1 + 2) = uB ⟨3, by omega⟩ := by
      rw [show tB + 1 + 2 = tB + 3 by omega]
      exact (eB 3 (by omega)).symm
    exact m2_norun3_false (tB + 1) ha hb hc hab hbc

private theorem disjA_general (m : ℕ) (hm : 3 ≤ m) (r₁ r₂ : Fin 8)
    (hne : r₁ ≠ r₂) : Disjoint (img m (8 * m) r₁) (img m (8 * m) r₂) := by
  rw [Set.disjoint_left]
  rintro w hw₁ hw₂
  simp only [img, Set.mem_image] at hw₁ hw₂
  obtain ⟨u, hu, rfl⟩ := hw₁
  obtain ⟨u', hu', hw'⟩ := hw₂
  rw [InfiniteWord.mem_factorSet] at hu hu'
  obtain ⟨t, ht⟩ := hu
  obtain ⟨t', ht'⟩ := hu'
  have hne' : (r₁ : ℕ) ≠ (r₂ : ℕ) := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · exact dblless m t t' ↑r₁ ↑r₂ u u' _ ht ht' rfl hw'
      r₁.isLt r₂.isLt hlt hm
  · exact dblless m t' t ↑r₂ ↑r₁ u' u _ ht' ht hw' rfl
      r₂.isLt r₁.isLt hlt hm

private theorem m2_p32 : wordFactorComplexity metaAutomaticTwo 32 = 94 := by
  have h := desubA_count 4 (by decide) (disjA_general 4 (by decide))
  rw [m2_p4, m2_p5, show 8 * 4 = 32 from rfl] at h
  omega

private theorem m2_p33 : wordFactorComplexity metaAutomaticTwo 33 = 96 := by
  have h := desubB_count 4 (disjB_of_disjA 4 (disjA_general 4 (by decide)))
  rw [m2_p5, show 8 * 4 + 1 = 33 from rfl] at h
  omega

-- Both recurrences propagate one step of `k ↦ k + 3`.
private theorem stepQ (K : ℕ) (hK : 3 ≤ K) (A : ℕ)
    (hA : wordFactorComplexity metaAutomaticTwo (2 ^ K) = A)
    (hA1 : wordFactorComplexity metaAutomaticTwo (2 ^ K + 1) = A + 2) :
    wordFactorComplexity metaAutomaticTwo (2 ^ (K + 3)) = 8 * A + 14 ∧
      wordFactorComplexity metaAutomaticTwo (2 ^ (K + 3) + 1) = 8 * A + 16 := by
  have h3K : 3 ≤ 2 ^ K :=
    le_trans (by decide) (Nat.pow_le_pow_right (by decide) (show 3 ≤ K by omega))
  have hm1 : 1 ≤ 2 ^ K := by omega
  have hAcount := desubA_count (2 ^ K) hm1 (disjA_general (2 ^ K) h3K)
  have hBcount :=
    desubB_count (2 ^ K) (disjB_of_disjA (2 ^ K) (disjA_general (2 ^ K) h3K))
  have e8 : 8 * 2 ^ K = 2 ^ (K + 3) := by
    rw [show (8:ℕ) = 2 ^ 3 from rfl, ← pow_add, Nat.add_comm 3 K]
  rw [e8] at hAcount
  rw [hA, hA1] at hAcount
  rw [show 8 * 2 ^ K + 1 = 2 ^ (K + 3) + 1 by rw [e8]] at hBcount
  rw [hA1] at hBcount
  constructor <;> omega

private theorem step_arithA (K e e' A A' : ℕ) (hK : 3 ≤ K)
    (he : e = 2 ^ (K - 1)) (he' : e' = 2 ^ (K + 3 - 1))
    (hA : A = 5 * e - 2) (hA' : A' = 5 * e' - 2) :
    A + 7 * (A + 2) = A' ∧ 8 * (A + 2) = A' + 2 := by
  have hpow : e' = 8 * e := by
    rw [he', he, show K + 3 - 1 = 3 + (K - 1) by omega, pow_add,
      show (2:ℕ)^3 = 8 from rfl]
  have hpos : 0 < e := by
    rw [he]
    exact Nat.two_pow_pos _
  constructor <;> omega

private theorem step_arithB (K E E' B B' : ℕ)
    (hE : E = 2 ^ K) (hE' : E' = 2 ^ (K + 3))
    (hB : B = 3 * E - 2) (hB' : B' = 3 * E' - 2) :
    B + 7 * (B + 2) = B' ∧ 8 * (B + 2) = B' + 2 := by
  have hpow : E' = 8 * E := by
    rw [hE', hE, show K + 3 = 3 + K by omega, pow_add,
      show (2:ℕ)^3 = 8 from rfl]
  have hpos : 0 < E := by
    rw [hE]
    exact Nat.two_pow_pos _
  constructor <;> omega

private theorem stepQA (K : ℕ) (hK : 3 ≤ K)
    (h : wordFactorComplexity metaAutomaticTwo (2 ^ K) = 5 * 2 ^ (K - 1) - 2)
    (h1 : wordFactorComplexity metaAutomaticTwo (2 ^ K + 1)
      = 5 * 2 ^ (K - 1) - 2 + 2) :
    wordFactorComplexity metaAutomaticTwo (2 ^ (K + 3))
        = 5 * 2 ^ (K + 3 - 1) - 2 ∧
      wordFactorComplexity metaAutomaticTwo (2 ^ (K + 3) + 1)
        = 5 * 2 ^ (K + 3 - 1) - 2 + 2 := by
  have hstep := stepQ K hK (5 * 2 ^ (K - 1) - 2) h h1
  have harith := step_arithA K (2 ^ (K - 1)) (2 ^ (K + 3 - 1))
    (5 * 2 ^ (K - 1) - 2) (5 * 2 ^ (K + 3 - 1) - 2) hK rfl rfl rfl rfl
  obtain ⟨s1, s2⟩ := hstep
  obtain ⟨a1, a2⟩ := harith
  constructor <;> omega

private theorem stepQB (K : ℕ) (hK : 3 ≤ K)
    (h : wordFactorComplexity metaAutomaticTwo (2 ^ K) = 3 * 2 ^ K - 2)
    (h1 : wordFactorComplexity metaAutomaticTwo (2 ^ K + 1) = 3 * 2 ^ K - 2 + 2) :
    wordFactorComplexity metaAutomaticTwo (2 ^ (K + 3)) = 3 * 2 ^ (K + 3) - 2 ∧
      wordFactorComplexity metaAutomaticTwo (2 ^ (K + 3) + 1)
        = 3 * 2 ^ (K + 3) - 2 + 2 := by
  have hstep := stepQ K hK (3 * 2 ^ K - 2) h h1
  have harith := step_arithB K (2 ^ K) (2 ^ (K + 3))
    (3 * 2 ^ K - 2) (3 * 2 ^ (K + 3) - 2) rfl rfl rfl rfl
  obtain ⟨s1, s2⟩ := hstep
  obtain ⟨a1, a2⟩ := harith
  constructor <;> omega

private theorem main_induct (j : ℕ) :
    (wordFactorComplexity metaAutomaticTwo (2 ^ (3 + 3 * j))
        = 5 * 2 ^ (3 + 3 * j - 1) - 2 ∧
      wordFactorComplexity metaAutomaticTwo (2 ^ (3 + 3 * j) + 1)
        = 5 * 2 ^ (3 + 3 * j - 1) - 2 + 2) ∧
    (wordFactorComplexity metaAutomaticTwo (2 ^ (4 + 3 * j))
        = 3 * 2 ^ (4 + 3 * j) - 2 ∧
      wordFactorComplexity metaAutomaticTwo (2 ^ (4 + 3 * j) + 1)
        = 3 * 2 ^ (4 + 3 * j) - 2 + 2) ∧
    (wordFactorComplexity metaAutomaticTwo (2 ^ (5 + 3 * j))
        = 3 * 2 ^ (5 + 3 * j) - 2 ∧
      wordFactorComplexity metaAutomaticTwo (2 ^ (5 + 3 * j) + 1)
        = 3 * 2 ^ (5 + 3 * j) - 2 + 2) := by
  induction j with
  | zero =>
    have b3 : wordFactorComplexity metaAutomaticTwo (2 ^ 3) = 18 ∧
        wordFactorComplexity metaAutomaticTwo (2 ^ 3 + 1) = 20 := by
      rw [show (2:ℕ)^3 = 8 from rfl, show (8:ℕ)+1 = 9 from rfl]
      exact ⟨m2_p8, m2_p9⟩
    have b4 : wordFactorComplexity metaAutomaticTwo (2 ^ 4) = 46 ∧
        wordFactorComplexity metaAutomaticTwo (2 ^ 4 + 1) = 48 := by
      rw [show (2:ℕ)^4 = 16 from rfl, show (16:ℕ)+1 = 17 from rfl]
      exact ⟨m2_p16, m2_p17⟩
    have b5 : wordFactorComplexity metaAutomaticTwo (2 ^ 5) = 94 ∧
        wordFactorComplexity metaAutomaticTwo (2 ^ 5 + 1) = 96 := by
      rw [show (2:ℕ)^5 = 32 from rfl, show (32:ℕ)+1 = 33 from rfl]
      exact ⟨m2_p32, m2_p33⟩
    simp only [mul_zero, add_zero]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [b3.1]
      decide
    · rw [b3.2]
      decide
    · rw [b4.1]
      decide
    · rw [b4.2]
      decide
    · rw [b5.1]
      decide
    · rw [b5.2]
      decide
  | succ j ih =>
    obtain ⟨⟨h3, h3p1⟩, ⟨h4, h4p1⟩, ⟨h5, h5p1⟩⟩ := ih
    have e3 : 3 + 3 * (j + 1) = (3 + 3 * j) + 3 := by omega
    have e4 : 4 + 3 * (j + 1) = (4 + 3 * j) + 3 := by omega
    have e5 : 5 + 3 * (j + 1) = (5 + 3 * j) + 3 := by omega
    rw [e3, e4, e5]
    exact ⟨stepQA _ (by omega) h3 h3p1, stepQB _ (by omega) h4 h4p1,
      stepQB _ (by omega) h5 h5p1⟩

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
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with hmod | hmod | hmod
  · have hk3 : k = 3 + 3 * ((k - 3) / 3) := by omega
    have hdvd : 3 ∣ k := by omega
    have hind := (main_induct ((k - 3) / 3)).1
    rw [← hk3] at hind
    refine ⟨?_, ?_, ?_⟩
    · intro _
      exact hind.1
    · intro hcon
      exact absurd hdvd hcon
    · have hA1 : wordFactorComplexity metaAutomaticTwo (2 ^ k + 1)
          = wordFactorComplexity metaAutomaticTwo (2 ^ k) + 2 := by
        have h1 := hind.1
        have h2 := hind.2
        omega
      exact (stepQ k hk _ rfl hA1).1
  · have hk4 : k = 4 + 3 * ((k - 4) / 3) := by omega
    have hind := (main_induct ((k - 4) / 3)).2.1
    rw [← hk4] at hind
    refine ⟨?_, ?_, ?_⟩
    · intro hdiv
      exact absurd hdiv (by omega)
    · intro _
      exact hind.1
    · have hA1 : wordFactorComplexity metaAutomaticTwo (2 ^ k + 1)
          = wordFactorComplexity metaAutomaticTwo (2 ^ k) + 2 := by
        have h1 := hind.1
        have h2 := hind.2
        omega
      exact (stepQ k hk _ rfl hA1).1
  · have hk5 : k = 5 + 3 * ((k - 5) / 3) := by omega
    have hind := (main_induct ((k - 5) / 3)).2.2
    rw [← hk5] at hind
    refine ⟨?_, ?_, ?_⟩
    · intro hdiv
      exact absurd hdiv (by omega)
    · intro _
      exact hind.1
    · have hA1 : wordFactorComplexity metaAutomaticTwo (2 ^ k + 1)
          = wordFactorComplexity metaAutomaticTwo (2 ^ k) + 2 := by
        have h1 := hind.1
        have h2 := hind.2
        omega
      exact (stepQ k hk _ rfl hA1).1

end MetaMathlibExt
