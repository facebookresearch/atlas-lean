/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.PermutationClassBasis
public import Domains.Biology.ComputationalBiology.BoundedWidthDuplicationRandomLossSteps

/-!
# Tandem duplication–random loss with bounded width

In the tandem duplication–random loss model of genome rearrangement a step of width `w` copies a
window of `w` consecutive genes immediately after itself and then deletes one copy of every
duplicated gene. In the variant of M. Bouvel and D. Rossin, *A variant of the tandem duplication–
random loss model of genome rearrangement*, Theoretical Computer Science 410 (2009)
(arXiv:0801.2524), a step costs `1` if `w ≤ K` and `∞` otherwise. This file states the page's
theorems on the permutations obtainable from the identity in at most `p` steps of width at most
`K` and on the number of steps needed.

## Main statement

* `tandem_duplication_random_loss_with_bounded_width`: the whole-genome case `K = ∞` (whose count
  of steps is due to K. Chaudhuri, K. Chen, R. Mihaescu and S. Rao); the permutations obtainable in
  one step for finite `K ≥ 2`, as those avoiding `3 + 2 ^ (K - 1)` patterns; the finite basis of
  the permutations obtainable in `p` steps, with excluded patterns of size at most
  `(K p + 2) ^ 2 - 2`; and the bounds on the number of steps, `Ω(log n + n ^ 2 / K ^ 2)` for
  `K ≥ 2` and `O((n / K) log K + n ^ 2 / K ^ 2)` for `2 ≤ K ≤ n`. They are proved in
  `BoundedWidthDuplicationRandomLossOneStep` (with `MathlibExt`'s `OneDescentPermutations`),
  `BoundedWidthDuplicationRandomLossBasis` and `BoundedWidthDuplicationRandomLossSteps`.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.BoundedWidthDuplicationRandomLoss

open MetaMathlibExt
open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted (HasPattern)
open Excluded Steps

-- The `3 + 2 ^ (K - 1)` patterns of the one-step theorem. For `K = 2` they are not the basis of the
-- permutations obtainable in one step: `3142` contains `231` and `312`, which are among them.
theorem card_oneStepPatterns {K : ℕ} (hK : 1 ≤ K) :
    (({⟨3, perm321⟩, ⟨4, perm3142⟩, ⟨4, perm2143⟩} : Finset (Σ m, Equiv.Perm (Fin m))) ∪
      (Finset.univ.filter fun δ : Equiv.Perm (Fin (K + 1)) =>
        permDescents δ = 1 ∧ δ 0 ≠ 0 ∧ δ (Fin.last K) ≠ Fin.last K).map
          (Function.Embedding.sigmaMk (K + 1))).card = 3 + 2 ^ (K - 1) := by
  rw [Finset.card_union_of_disjoint, Finset.card_map, card_oneDescent_ends_moved hK]
  · rfl
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨δ, hδ, rfl⟩ := Finset.mem_map.1 hx'
    have h1 : permDescents δ = 1 := (Finset.mem_filter.1 hδ).2.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h
    · have := congrArg (fun x : Σ m, Equiv.Perm (Fin m) => permDescents x.2) h
      change permDescents δ = permDescents perm321 at this
      rw [h1, permDescents_perm321] at this
      exact absurd this (by decide)
    · have := congrArg (fun x : Σ m, Equiv.Perm (Fin m) => permDescents x.2) h
      change permDescents δ = permDescents perm3142 at this
      rw [h1, permDescents_perm3142] at this
      exact absurd this (by decide)
    · have := congrArg (fun x : Σ m, Equiv.Perm (Fin m) => permDescents x.2) h
      change permDescents δ = permDescents perm2143 at this
      rw [h1, permDescents_perm2143] at this
      exact absurd this (by decide)

/-! ### The page's statement -/

/-- **Tandem duplication–random loss with bounded width.**
A genome of `n` genes is a permutation `σ` of `Fin n`, read in one-line notation
`σ 0 σ 1 ⋯ σ (n - 1)` (`List.ofFn σ`), genes and positions being numbered from `0`. For
`K : ℕ∞` (`⊤` for `K = ∞`), a duplication–loss step of width at most `K` (`IsWindowStep K g h`)
writes `g` as `A ++ W ++ B` with a window `W` of at most `K` consecutive genes, copies `W`
immediately after itself and keeps one copy of each of its genes: for a choice `keep` of the
surviving copy (`keep x` for the first one), `h = A ++ W₁ ++ W₂ ++ B`, where `W₁` lists the genes
`x` of `W` with `keep x` and `W₂` the other genes of `W`, both in their order in `W`.
`WidthObtainable K n k h` means that `k` such steps lead from the identity `0 1 ⋯ (n - 1)`
(`List.finRange n`) to `h`, and `σ ∈ 𝒞(K, p)` means `∃ k ≤ p, WidthObtainable K n k (List.ofFn σ)`.
Write `des σ` for the number of descents of `σ` (`permDescents`), say that `σ` contains `π` when
`HasPattern σ π`, and call `β` an excluded pattern of `𝒞(K, p)` when `β ∉ 𝒞(K, p)` and every
pattern of `β` with fewer entries is in `𝒞(K, p)`. Then:

1. (Whole-genome case.) For `K = ∞`, the least number of steps that give `σ` is
   `Nat.clog 2 (des σ + 1) = ⌈log₂ (des σ + 1)⌉`. For every `p`, `𝒞(∞, p)` is closed under
   patterns; `σ ∈ 𝒞(∞, p)` if and only if `σ` contains no permutation that is minimal with `2 ^ p`
   descents (`IsMinimalWithDescents (2 ^ p)`: it has `2 ^ p` descents and no pattern of it with
   fewer entries has `2 ^ p` descents); these are exactly the excluded patterns of `𝒞(∞, p)`; and
   there are finitely many of them.
2. (One step.) For finite `K ≥ 2`, `σ ∈ 𝒞(K, 1)` if and only if `σ` contains neither `321`, `3142`
   nor `2143` (`perm321`, `perm3142` and `perm2143`, with one-line notations `2 1 0`, `2 0 3 1` and
   `1 0 3 2`) nor any permutation `δ` of `Fin (K + 1)` with `des δ = 1`, `δ 0 ≠ 0` and `δ K ≠ K`
   (one descent, not starting with its smallest entry, not ending with its largest). These
   patterns, as a set of permutations of all sizes, number `3 + 2 ^ (K - 1)`.
3. (`p` steps.) For every `K : ℕ∞` and every `p`, `𝒞(K, p)` is closed under patterns; a permutation
   is in it if and only if it contains none of its excluded patterns; there are finitely many
   excluded patterns; and each has at most `(K p + 2) ^ 2 - 2` entries, computed in `ℕ∞`, where
   `⊤ * 0 = 0` (the bound is `2` for `p = 0`, and `⊤` for `K = ∞` and `p ≥ 1`).
4. (Number of steps.) For finite `K ≥ 2`, `widthDistance K σ`, the infimum of the `k` with
   `WidthObtainable K n k (List.ofFn σ)`, is the least such `k`. There are `c > 0` and `N` such that
   for all `n ≥ N` and all `K ≥ 2`, the average of `widthDistance K σ` over the `n!` permutations
   `σ` of `Fin n` is at least `c (log n + n ^ 2 / K ^ 2)`, and so is `widthDistance K σ` for some
   `σ`. There is `C` such that for all `n` and `K` with `2 ≤ K ≤ n`, every permutation of `Fin n`
   is obtained from the identity by some `k ≤ C ((n / K) log K + n ^ 2 / K ^ 2)` steps of width at
   most `K`, and the average of `widthDistance K σ` over the permutations of `Fin n` is at most
   `C ((n / K) log K + n ^ 2 / K ^ 2)`. Here `log` is the natural logarithm; since `c`, `N` and `C`
   do not depend on `K`, the bounds hold when `K` depends on `n`.

Source: M. Bouvel and D. Rossin, *A variant of the tandem duplication - random loss model of
genome rearrangement*, Theoretical Computer Science 410 (2009), 847–858, arXiv:0801.2524:
Theorems 6, 7, 9 and 19, Proposition 8 and Propositions 20 to 23, numbered as in arXiv:0801.2524v1.
The count of steps in item 1 is their Theorem 6, due to K. Chaudhuri, K. Chen, R. Mihaescu and
S. Rao, *On the tandem duplication-random loss model of genome rearrangement*, Proceedings of the
Seventeenth Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2006), 564–570. -/
theorem tandem_duplication_random_loss_with_bounded_width :
    (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      IsLeast {k | WidthObtainable ⊤ n k (List.ofFn σ)} (Nat.clog 2 (permDescents σ + 1))) ∧
    (∀ p : ℕ,
      (∀ (n m : ℕ) (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin m)),
        (∃ k ≤ p, WidthObtainable ⊤ n k (List.ofFn σ)) → HasPattern σ π →
          ∃ k ≤ p, WidthObtainable ⊤ m k (List.ofFn π)) ∧
      (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), (∃ k ≤ p, WidthObtainable ⊤ n k (List.ofFn σ)) ↔
        ∀ (m : ℕ) (β : Equiv.Perm (Fin m)), IsMinimalWithDescents (2 ^ p) β →
          ¬ HasPattern σ β) ∧
      (∀ (m : ℕ) (β : Equiv.Perm (Fin m)), IsMinimalWithDescents (2 ^ p) β ↔
        ¬ (∃ k ≤ p, WidthObtainable ⊤ m k (List.ofFn β)) ∧
          ∀ (j : ℕ) (π : Equiv.Perm (Fin j)), j < m → HasPattern β π →
            ∃ k ≤ p, WidthObtainable ⊤ j k (List.ofFn π)) ∧
      {β : Σ m, Equiv.Perm (Fin m) | IsMinimalWithDescents (2 ^ p) β.2}.Finite) ∧
    (∀ K : ℕ, 2 ≤ K →
      (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), (∃ k ≤ 1, WidthObtainable K n k (List.ofFn σ)) ↔
        ¬ HasPattern σ perm321 ∧ ¬ HasPattern σ perm3142 ∧ ¬ HasPattern σ perm2143 ∧
          ∀ δ : Equiv.Perm (Fin (K + 1)), permDescents δ = 1 → δ 0 ≠ 0 →
            δ (Fin.last K) ≠ Fin.last K → ¬ HasPattern σ δ) ∧
      (({⟨3, perm321⟩, ⟨4, perm3142⟩, ⟨4, perm2143⟩} : Finset (Σ m, Equiv.Perm (Fin m))) ∪
        (Finset.univ.filter fun δ : Equiv.Perm (Fin (K + 1)) =>
          permDescents δ = 1 ∧ δ 0 ≠ 0 ∧ δ (Fin.last K) ≠ Fin.last K).map
            (Function.Embedding.sigmaMk (K + 1))).card = 3 + 2 ^ (K - 1)) ∧
    (∀ (K : ℕ∞) (p : ℕ),
      (∀ (n m : ℕ) (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin m)),
        (∃ k ≤ p, WidthObtainable K n k (List.ofFn σ)) → HasPattern σ π →
          ∃ k ≤ p, WidthObtainable K m k (List.ofFn π)) ∧
      (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), (∃ k ≤ p, WidthObtainable K n k (List.ofFn σ)) ↔
        ∀ (m : ℕ) (β : Equiv.Perm (Fin m)),
          (¬ (∃ k ≤ p, WidthObtainable K m k (List.ofFn β)) ∧
            ∀ (j : ℕ) (π : Equiv.Perm (Fin j)), j < m → HasPattern β π →
              ∃ k ≤ p, WidthObtainable K j k (List.ofFn π)) → ¬ HasPattern σ β) ∧
      {β : Σ m, Equiv.Perm (Fin m) | ¬ (∃ k ≤ p, WidthObtainable K β.1 k (List.ofFn β.2)) ∧
        ∀ (j : ℕ) (π : Equiv.Perm (Fin j)), j < β.1 → HasPattern β.2 π →
          ∃ k ≤ p, WidthObtainable K j k (List.ofFn π)}.Finite ∧
      ∀ (m : ℕ) (β : Equiv.Perm (Fin m)),
        (¬ (∃ k ≤ p, WidthObtainable K m k (List.ofFn β)) ∧
          ∀ (j : ℕ) (π : Equiv.Perm (Fin j)), j < m → HasPattern β π →
            ∃ k ≤ p, WidthObtainable K j k (List.ofFn π)) → (m : ℕ∞) ≤ (K * p + 2) ^ 2 - 2) ∧
    (∀ (K n : ℕ), 2 ≤ K → ∀ σ : Equiv.Perm (Fin n),
      IsLeast {k | WidthObtainable K n k (List.ofFn σ)} (widthDistance K σ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ K : ℕ, 2 ≤ K →
      c * (Real.log n + (n : ℝ) ^ 2 / (K : ℝ) ^ 2) ≤
          (∑ σ : Equiv.Perm (Fin n), (widthDistance K σ : ℝ)) / n.factorial ∧
        ∃ σ : Equiv.Perm (Fin n),
          c * (Real.log n + (n : ℝ) ^ 2 / (K : ℝ) ^ 2) ≤ widthDistance K σ) ∧
    (∃ C : ℝ, ∀ n K : ℕ, 2 ≤ K → K ≤ n →
      (∀ σ : Equiv.Perm (Fin n), ∃ k : ℕ,
        (k : ℝ) ≤ C * ((n : ℝ) / K * Real.log K + (n : ℝ) ^ 2 / (K : ℝ) ^ 2) ∧
          WidthObtainable K n k (List.ofFn σ)) ∧
      (∑ σ : Equiv.Perm (Fin n), (widthDistance K σ : ℝ)) / n.factorial ≤
        C * ((n : ℝ) / K * Real.log K + (n : ℝ) ^ 2 / (K : ℝ) ^ 2)) := by
  refine ⟨fun n σ => isLeast_widthObtainable_top σ, fun p => ⟨fun n m σ π hσ hπ =>
      exists_widthObtainable_of_hasPattern hσ hπ,
      fun n σ => exists_widthObtainable_top_iff_avoids p σ,
      fun m β => isMinimalWithDescents_iff_widthObtainable_top p β,
      finite_isMinimalWithDescents Nat.one_le_two_pow⟩,
    fun K hK => ⟨fun n σ => exists_widthObtainable_one_iff (by omega) σ,
      card_oneStepPatterns (by omega)⟩, fun K p => ?_, fun K n hK σ => isLeast_widthDistance hK σ,
    ⟨1 / 8, by norm_num, 2, fun n hn K hK => ?_⟩, ⟨16, fun n K hK hKn => ?_⟩⟩
  · -- `p` steps
    set C : ∀ n : ℕ, Equiv.Perm (Fin n) → Prop :=
      fun n σ => ∃ k ≤ p, WidthObtainable K n k (List.ofFn σ) with hCdef
    have hC : ∀ (n m : ℕ) (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin m)), C n σ →
        HasPattern σ π → C m π := fun n m σ π hσ hπ => exists_widthObtainable_of_hasPattern hσ hπ
    refine ⟨hC, fun n σ => mem_iff_forall_basis_not_hasPattern C hC σ, ?_⟩
    induction K using ENat.recTopCoe with
    | top =>
      have hiff : ∀ (m : ℕ) (β : Equiv.Perm (Fin m)), (¬ C m β ∧ ∀ (j : ℕ)
          (π : Equiv.Perm (Fin j)), j < m → HasPattern β π → C j π) ↔
            IsMinimalWithDescents (2 ^ p) β :=
        fun m β => (isMinimalWithDescents_iff_widthObtainable_top p β).symm
      refine ⟨?_, fun m β hβ => ?_⟩
      · refine (finite_isMinimalWithDescents (d := 2 ^ p) Nat.one_le_two_pow).subset ?_
        rintro ⟨m, β⟩ hβ
        exact (hiff m β).1 hβ
      · rcases Nat.eq_zero_or_pos p with rfl | hp
        · have := ((hiff m β).1 hβ).bounds (by norm_num)
          simp only [pow_zero, mul_one] at this
          simp only [CharP.cast_eq_zero, mul_zero, zero_add]
          exact_mod_cast (show m ≤ (0 + 2) ^ 2 - 2 by omega)
        · have hp' : ((p : ℕ) : ℕ∞) ≠ 0 := by exact_mod_cast hp.ne'
          rw [ENat.top_mul hp', top_add, ENat.top_pow (by norm_num)]
          have h2 : (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) := rfl
          rw [h2, ENat.top_sub_natCast]
          exact le_top
    | coe K =>
      have hle : ∀ (m : ℕ) (β : Equiv.Perm (Fin m)), (¬ C m β ∧ ∀ (j : ℕ)
          (π : Equiv.Perm (Fin j)), j < m → HasPattern β π → C j π) →
            m ≤ (K * p) ^ 2 + 2 * (K * p) + 2 := fun m β hβ => le_of_minimal hβ.1 hβ.2
      refine ⟨finite_basis_of_le C _ hle, fun m β hβ => ?_⟩
      have h1 := hle m β hβ
      have h2 : m ≤ (K * p + 2) ^ 2 - 2 := by
        have : (K * p) ^ 2 + 2 * (K * p) + 2 + 2 ≤ (K * p + 2) ^ 2 := by nlinarith
        omega
      have : ((K : ℕ∞) * p + 2) ^ 2 - 2 = (((K * p + 2) ^ 2 - 2 : ℕ) : ℕ∞) := by
        push_cast
        rfl
      rw [this]
      exact_mod_cast h2
  · -- the lower bound
    have h := le_average_widthDistance hK (show 2 ≤ n from hn)
    have hX : (1 : ℝ) / 8 * (Real.log n + (n : ℝ) ^ 2 / (K : ℝ) ^ 2) =
        (Real.log n + (n : ℝ) ^ 2 / (K : ℝ) ^ 2) / 8 := by ring
    rw [hX]
    refine ⟨h, ?_⟩
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hsum : ∑ _σ : Equiv.Perm (Fin n), (Real.log n + (n : ℝ) ^ 2 / (K : ℝ) ^ 2) / 8 ≤
        ∑ σ : Equiv.Perm (Fin n), (widthDistance K σ : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      rw [le_div_iff₀ hf] at h
      linarith
    obtain ⟨σ, -, hσ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
    exact ⟨σ, hσ⟩
  · -- the upper bound
    refine ⟨fun σ => exists_widthObtainable_le_real hK hKn σ, ?_⟩
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    rw [div_le_iff₀ hf]
    have hb : ∀ σ : Equiv.Perm (Fin n), (widthDistance K σ : ℝ) ≤
        16 * ((n : ℝ) / K * Real.log K + (n : ℝ) ^ 2 / (K : ℝ) ^ 2) := by
      intro σ
      obtain ⟨k, hk, ho⟩ := exists_widthObtainable_le_real hK hKn σ
      exact (Nat.cast_le.2 ((isLeast_widthDistance hK σ).2 ho)).trans hk
    calc ∑ σ : Equiv.Perm (Fin n), (widthDistance K σ : ℝ)
        ≤ ∑ _σ : Equiv.Perm (Fin n), 16 * ((n : ℝ) / K * Real.log K + (n : ℝ) ^ 2 / (K : ℝ) ^ 2) :=
          Finset.sum_le_sum fun σ _ => hb σ
      _ = 16 * ((n : ℝ) / K * Real.log K + (n : ℝ) ^ 2 / (K : ℝ) ^ 2) * n.factorial := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
          ring

end Domains.Biology.ComputationalBiology.BoundedWidthDuplicationRandomLoss
