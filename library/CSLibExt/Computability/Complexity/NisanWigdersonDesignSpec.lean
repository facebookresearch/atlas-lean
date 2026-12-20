/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigdersonDesign
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Bounds

/-!
# The greedy combinatorial design has the stated size

The greedy search `Cslib.NisanWigdersonDesign.greedyDesign ℓ n a` scans the masks
`0, 1, …, 2 ^ ℓ - 1` and accepts the block of a mask when it has `n` elements and meets every
block accepted so far in at most `a` elements. This file proves:

* `greedyDesign_isDesign`: the result is always an `(ℓ, n, a)`-design, since the filter only
  ever appends blocks that keep the design property;
* `length_greedyDesign_le`: the result has at most `Nat.nthRoot 10 (2 ^ a)` blocks;
* `greedyDesign_spec`: when `0 < a < n` and `10 n² < a ℓ`, the result has exactly
  `Nat.nthRoot 10 (2 ^ a)` blocks.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (§16.2,
  Definition 16.17 and Lemma 16.18)][arora2007complexity]
* [S. Vadhan, *Pseudorandomness* (§7.4.2, Definition 7.21 and
  Lemma 7.22)][vadhan2012pseudorandomness]
-/

public section

namespace Cslib.NisanWigdersonDesign

set_option autoImplicit false

open Finset

/- One step of the greedy search: append the block of mask `k` when it has `n` elements and
meets every accepted block in at most `a` elements. -/
private def step (ℓ n a : ℕ) (accepted : List (Finset (Fin ℓ))) (k : ℕ) :
    List (Finset (Fin ℓ)) :=
  if (blockFromMask ℓ k).card == n &&
      accepted.all (fun T => decide ((blockFromMask ℓ k ∩ T).card ≤ a)) then
    accepted ++ [blockFromMask ℓ k]
  else accepted

/- All blocks accepted by the greedy search, before truncation. -/
private def greedyAll (ℓ n a : ℕ) : List (Finset (Fin ℓ)) :=
  (List.range (2 ^ ℓ)).foldl (step ℓ n a) []

private lemma greedyDesign_eq (ℓ n a : ℕ) :
    greedyDesign ℓ n a = (greedyAll ℓ n a).take (Nat.nthRoot 10 (2 ^ a)) := rfl

/- The invariant of the search: blocks of size `n`, pairwise meeting in at most `a` points. -/
private def Good {ℓ : ℕ} (n a : ℕ) (L : List (Finset (Fin ℓ))) : Prop :=
  (∀ S ∈ L, S.card = n) ∧ L.Pairwise (fun S T => (S ∩ T).card ≤ a)

private lemma step_cond {ℓ n a : ℕ} {acc : List (Finset (Fin ℓ))} {k : ℕ} :
    ((blockFromMask ℓ k).card == n &&
        acc.all (fun T => decide ((blockFromMask ℓ k ∩ T).card ≤ a))) = true ↔
      (blockFromMask ℓ k).card = n ∧ ∀ T ∈ acc, (blockFromMask ℓ k ∩ T).card ≤ a := by
  simp

private lemma good_step {ℓ n a : ℕ} {acc : List (Finset (Fin ℓ))} (h : Good n a acc) (k : ℕ) :
    Good n a (step ℓ n a acc k) := by
  unfold step
  split_ifs with hc
  · rw [step_cond] at hc
    refine ⟨fun S hS => ?_, ?_⟩
    · rcases List.mem_append.1 hS with hS | hS
      · exact h.1 S hS
      · rw [List.mem_singleton.1 hS]
        exact hc.1
    · rw [List.pairwise_append]
      refine ⟨h.2, List.pairwise_singleton _ _, fun T hT S hS => ?_⟩
      rw [List.mem_singleton.1 hS, inter_comm]
      exact hc.2 T hT
  · exact h

private lemma good_foldl {ℓ n a : ℕ} (l : List ℕ) {acc : List (Finset (Fin ℓ))}
    (h : Good n a acc) : Good n a (l.foldl (step ℓ n a) acc) := by
  induction l generalizing acc with
  | nil => exact h
  | cons k l ih => exact ih (good_step h k)

private lemma good_greedyAll (ℓ n a : ℕ) : Good n a (greedyAll ℓ n a) :=
  good_foldl _ ⟨by simp, List.Pairwise.nil⟩

private lemma prefix_step {ℓ n a : ℕ} (acc : List (Finset (Fin ℓ))) (k : ℕ) :
    acc <+: step ℓ n a acc k := by
  unfold step
  split_ifs
  · exact List.prefix_append _ _
  · exact List.prefix_refl _

private lemma prefix_foldl {ℓ n a : ℕ} (l : List ℕ) (acc : List (Finset (Fin ℓ))) :
    acc <+: l.foldl (step ℓ n a) acc := by
  induction l generalizing acc with
  | nil => exact List.prefix_refl _
  | cons k l ih => exact (prefix_step acc k).trans (ih _)

private lemma isDesign_of_good {ℓ n a : ℕ} {L : List (Finset (Fin ℓ))} (h : Good n a L) :
    IsDesign ℓ n a L := by
  refine ⟨fun i => h.1 _ (List.get_mem L i), fun i j hij => ?_⟩
  have hp := List.pairwise_iff_get.1 h.2
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact hp i j hlt
  · rw [inter_comm]
    exact hp j i hlt

/- A block that has `n` elements and meets every block of the final list in at most `a`
elements is in the final list, provided its mask is scanned. -/
private lemma mem_foldl_of_mem {ℓ n a : ℕ} (l : List ℕ) (acc : List (Finset (Fin ℓ))) {m : ℕ}
    (hm : m ∈ l) (hcard : (blockFromMask ℓ m).card = n)
    (hmeet : ∀ T ∈ l.foldl (step ℓ n a) acc, (blockFromMask ℓ m ∩ T).card ≤ a) :
    blockFromMask ℓ m ∈ l.foldl (step ℓ n a) acc := by
  induction l generalizing acc with
  | nil => simp at hm
  | cons x xs ih =>
    rw [List.foldl_cons] at hmeet ⊢
    rcases List.mem_cons.1 hm with hx | hm'
    · subst hx
      apply (prefix_foldl xs _).subset
      have hacc : ∀ T ∈ acc, (blockFromMask ℓ m ∩ T).card ≤ a := fun T hT =>
        hmeet T ((prefix_foldl xs _).subset ((prefix_step acc m).subset hT))
      have hstep : step ℓ n a acc m = acc ++ [blockFromMask ℓ m] := by
        unfold step
        split_ifs with hc
        · rfl
        · exact absurd (step_cond.2 ⟨hcard, hacc⟩) hc
      rw [hstep]
      simp
    · exact ih _ hm' hmeet

/- Every subset of `Fin ℓ` is the block of a mask below `2 ^ ℓ`. -/
private lemma exists_mask {ℓ : ℕ} (B : Finset (Fin ℓ)) :
    ∃ m ∈ List.range (2 ^ ℓ), blockFromMask ℓ m = B := by
  let f : Fin (2 ^ ℓ) → Finset (Fin ℓ) := fun m => blockFromMask ℓ m
  have hinj : Function.Injective f := by
    intro m m' h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < ℓ
    · have := Finset.ext_iff.1 h ⟨i, hi⟩
      simp only [f, blockFromMask, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact Bool.eq_iff_iff.2 this
    · have hle : 2 ^ ℓ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le m.2 hle),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le m'.2 hle)]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by simp⟩
  obtain ⟨m, hm⟩ := hbij.2 B
  exact ⟨m, List.mem_range.2 m.2, hm⟩

/- The `n`-subsets of `Fin ℓ` containing a fixed set `S` number at most
`C(ℓ - |S|, n - |S|)`. -/
private lemma card_supersets_le {ℓ n : ℕ} (S : Finset (Fin ℓ)) :
    ((univ.powersetCard n).filter (fun B => S ⊆ B)).card ≤
      (ℓ - S.card).choose (n - S.card) := by
  have h := Finset.card_le_card_of_injOn (fun B => B \ S)
    (s := (univ.powersetCard n).filter (fun B => S ⊆ B))
    (t := (univ \ S).powersetCard (n - S.card)) ?_ ?_
  · simpa [Finset.card_powersetCard, Finset.card_univ_sdiff] using h
  · intro B hB
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hB ⊢
    refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl, ?_⟩
    rw [Finset.card_sdiff_of_subset hB.2, hB.1.2]
  · intro B hB B' hB' h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hB hB'
    have := congrArg (· ∪ S) h
    simpa [Finset.sdiff_union_of_subset hB.2, Finset.sdiff_union_of_subset hB'.2] using this

/- An `n`-set `T` meets at least `a + 1` elements of at most
`C(n, a + 1) C(ℓ - a - 1, n - a - 1)` of the `n`-subsets of `Fin ℓ`. -/
private lemma card_bad_le {ℓ n a : ℕ} (T : Finset (Fin ℓ)) (hT : T.card = n) :
    ((univ.powersetCard n).filter (fun B => a < (B ∩ T).card)).card ≤
      n.choose (a + 1) * (ℓ - (a + 1)).choose (n - (a + 1)) := by
  calc _ ≤ ((T.powersetCard (a + 1)).biUnion
            (fun S => (univ.powersetCard n).filter (fun B => S ⊆ B))).card := by
        apply Finset.card_le_card
        intro B hB
        rw [Finset.mem_filter] at hB
        obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq (s := B ∩ T) (n := a + 1) hB.2
        rw [Finset.mem_biUnion]
        exact ⟨S, Finset.mem_powersetCard.2 ⟨hS.trans Finset.inter_subset_right, hScard⟩,
          Finset.mem_filter.2 ⟨hB.1, hS.trans Finset.inter_subset_left⟩⟩
    _ ≤ (T.powersetCard (a + 1)).card * (ℓ - (a + 1)).choose (n - (a + 1)) := by
        apply Finset.card_biUnion_le_card_mul
        intro S hS
        have := card_supersets_le (n := n) S
        rwa [(Finset.mem_powersetCard.1 hS).2] at this
    _ = _ := by rw [Finset.card_powersetCard, hT]

/- `s ^ s ≤ 3 ^ s * s!`, from `s ^ s / s! ≤ e ^ s` and `e < 3`. -/
private lemma pow_self_le_three_pow_mul_factorial (s : ℕ) :
    s ^ s ≤ 3 ^ s * Nat.factorial s := by
  have h1 : ((s : ℝ) ^ s) / (Nat.factorial s : ℝ) ≤ Real.exp s :=
    Real.pow_div_factorial_le_exp (s : ℝ) (by positivity) s
  have h2 : Real.exp s ≤ 3 ^ s := by
    rw [← mul_one (s : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le s
  rw [div_le_iff₀ (by positivity)] at h1
  have h3 : ((s : ℝ) ^ s) ≤ 3 ^ s * (Nat.factorial s : ℝ) :=
    h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  exact_mod_cast h3

private lemma ten_mul_lt {ℓ n a : ℕ} (han : a < n) (hbound : 10 * n ^ 2 < a * ℓ) :
    10 * n < ℓ := by
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  calc n * (10 * n) = 10 * n ^ 2 := by ring
    _ < a * ℓ := hbound
    _ ≤ n * ℓ := Nat.mul_le_mul_right _ han.le

/- The counting inequality: `k C(n, a + 1) C(ℓ - a - 1, n - a - 1) ≤ C(ℓ, n)` when
`k ^ 10 ≤ 2 ^ a`, `0 < a < n` and `10 n² < a ℓ`. -/
private lemma key_arith {ℓ n a k : ℕ} (han : a < n) (hbound : 10 * n ^ 2 < a * ℓ)
    (hk : k ^ 10 ≤ 2 ^ a) :
    k * (n.choose (a + 1) * (ℓ - (a + 1)).choose (n - (a + 1))) ≤ ℓ.choose n := by
  have h10 := ten_mul_lt han hbound
  have hsn : a + 1 ≤ n := han
  have hsℓ : a + 1 ≤ ℓ := by omega
  -- `9 n² ≤ a (ℓ - a)`
  have h9 : 9 * n ^ 2 ≤ a * (ℓ - a) := by
    have e : a * (ℓ - a) + a * a = a * ℓ := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have hlt : a * a < n * n := Nat.mul_self_lt_mul_self han
    rw [sq] at hbound ⊢
    generalize a * (ℓ - a) = X at e ⊢
    generalize a * ℓ = Y at e hbound
    generalize a * a = Z at e hlt
    generalize n * n = W at hbound hlt ⊢
    omega
  set s := a + 1 with hs
  set C := n.choose s
  have hk2 : k ≤ 2 ^ s :=
    calc k ≤ k ^ 10 := Nat.le_self_pow (by norm_num) k
      _ ≤ 2 ^ a := hk
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hka : k * a ^ s ≤ 9 ^ s * Nat.factorial s :=
    calc k * a ^ s ≤ 2 ^ s * (3 ^ s * Nat.factorial s) :=
          Nat.mul_le_mul hk2 ((Nat.pow_le_pow_left (by omega) s).trans
            (pow_self_le_three_pow_mul_factorial s))
      _ = (2 * 3) ^ s * Nat.factorial s := by rw [mul_pow, mul_assoc]
      _ ≤ 9 ^ s * Nat.factorial s := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) s)
  have hd1 : Nat.factorial s * C ≤ n ^ s := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n s
  have hd2 : (ℓ - a) ^ s ≤ Nat.factorial s * ℓ.choose s := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    have := Nat.pow_sub_le_descFactorial ℓ s
    rwa [show ℓ + 1 - s = ℓ - a by omega] at this
  -- `k (s! C)² ≤ s! (ℓ - a)^s`
  have g1 : k * (Nat.factorial s * C) ^ 2 ≤ Nat.factorial s * (ℓ - a) ^ s := by
    apply Nat.le_of_mul_le_mul_left (c := 9 ^ s) _ (by positivity)
    calc 9 ^ s * (k * (Nat.factorial s * C) ^ 2) ≤ 9 ^ s * (k * (n ^ s) ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd1 2))
      _ = k * (9 * n ^ 2) ^ s := by ring
      _ ≤ k * (a * (ℓ - a)) ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h9 s)
      _ = (k * a ^ s) * (ℓ - a) ^ s := by ring
      _ ≤ (9 ^ s * Nat.factorial s) * (ℓ - a) ^ s := Nat.mul_le_mul_right _ hka
      _ = 9 ^ s * (Nat.factorial s * (ℓ - a) ^ s) := by ring
  -- `k C² ≤ C(ℓ, s)`
  have g2 : k * C ^ 2 ≤ ℓ.choose s := by
    apply Nat.le_of_mul_le_mul_left (c := Nat.factorial s ^ 2) _ (by positivity)
    calc Nat.factorial s ^ 2 * (k * C ^ 2) = k * (Nat.factorial s * C) ^ 2 := by ring
      _ ≤ Nat.factorial s * (ℓ - a) ^ s := g1
      _ ≤ Nat.factorial s * (Nat.factorial s * ℓ.choose s) := Nat.mul_le_mul_left _ hd2
      _ = Nat.factorial s ^ 2 * ℓ.choose s := by ring
  have hcm : ℓ.choose n * n.choose s = ℓ.choose s * (ℓ - s).choose (n - s) :=
    Nat.choose_mul hsn
  apply Nat.le_of_mul_le_mul_left (c := ℓ.choose s) _ (Nat.choose_pos hsℓ)
  calc ℓ.choose s * (k * (C * (ℓ - s).choose (n - s)))
        = k * C * (ℓ.choose s * (ℓ - s).choose (n - s)) := by ring
    _ = k * C * (ℓ.choose n * C) := by rw [← hcm]
    _ = (k * C ^ 2) * ℓ.choose n := by ring
    _ ≤ ℓ.choose s * ℓ.choose n := Nat.mul_le_mul_right _ g2

/-- **The greedy family is a design.** For all natural numbers $\ell$, $n$ and $a$, every block
of the greedy family `greedyDesign ℓ n a` has exactly $n$ elements, and any two blocks at
distinct positions of the list meet in at most $a$ elements: the greedy family is an
$(\ell, n, a)$-design. -/
theorem greedyDesign_isDesign (ℓ n a : ℕ) : IsDesign ℓ n a (greedyDesign ℓ n a) := by
  rw [greedyDesign_eq]
  have h := good_greedyAll ℓ n a
  exact isDesign_of_good
    ⟨fun S hS => h.1 S (List.mem_of_mem_take hS), h.2.sublist (List.take_sublist _ _)⟩

/-- **Size cap of the greedy family.** For all natural numbers $\ell$, $n$ and $a$, the greedy
family `greedyDesign ℓ n a` has at most $\lfloor (2^a)^{1/10} \rfloor$ blocks. -/
theorem length_greedyDesign_le (ℓ n a : ℕ) :
    (greedyDesign ℓ n a).length ≤ Nat.nthRoot 10 (2 ^ a) := by
  rw [greedyDesign_eq, List.length_take]
  exact min_le_left _ _

/-- **Greedy construction of combinatorial designs.** If $0 < a < n$ and $10 n^2 < a \ell$, then
the greedy family `greedyDesign ℓ n a` is an $(\ell, n, a)$-design with exactly
$\lfloor (2^a)^{1/10} \rfloor$ blocks. The hypotheses $0 < n$ and $0 < a$ are kept although the
proof does not use them: they follow from $a < n$ and $10 n^2 < a \ell$.

Source: [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*
(§16.2, Lemma 16.18)][arora2007complexity]. -/
theorem greedyDesign_spec {ℓ n a : ℕ} (_hn : 0 < n) (_ha : 0 < a) (han : a < n)
    (hbound : 10 * n ^ 2 < a * ℓ) :
    IsDesign ℓ n a (greedyDesign ℓ n a) ∧
      (greedyDesign ℓ n a).length = Nat.nthRoot 10 (2 ^ a) := by
  -- Suppose the search accepted a list `A` of fewer than `k = ⌊2 ^ (a / 10)⌋` blocks. A fixed
  -- `n`-set `T` meets at least `a + 1` elements of at most `C(n, a + 1) C(ℓ - a - 1, n - a - 1)`
  -- of the `n`-subsets of the universe, and `k C(n, a + 1) C(ℓ - a - 1, n - a - 1) ≤ C(ℓ, n)` by
  -- the bounds `s^s ≤ e^s s! < 3^s s!` and `9 n² < a (ℓ - a)`, with `s = a + 1`. So some `n`-set
  -- meets every block of `A` in at most `a` elements; it is the block of some mask, which the
  -- search accepted, and it then meets itself in `n > a` elements, a contradiction.
  refine ⟨greedyDesign_isDesign ℓ n a, ?_⟩
  rw [greedyDesign_eq, List.length_take]
  apply min_eq_left
  by_contra hlt
  push Not at hlt
  have hgood := good_greedyAll ℓ n a
  have hk : Nat.nthRoot 10 (2 ^ a) ^ 10 ≤ 2 ^ a := Nat.pow_nthRoot_le (.inl (by norm_num))
  have hnℓ : n ≤ ℓ := by have := ten_mul_lt han hbound; omega
  set X := n.choose (a + 1) * (ℓ - (a + 1)).choose (n - (a + 1)) with hX
  have hkX := key_arith han hbound hk
  have hpos : 0 < ℓ.choose n := Nat.choose_pos hnℓ
  have hlen : (greedyAll ℓ n a).length * X < ℓ.choose n := by
    rcases Nat.eq_zero_or_pos X with h0 | hX0
    · rw [h0, mul_zero]
      exact hpos
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt hX0) hkX
  -- some `n`-set meets every accepted block in at most `a` points
  obtain ⟨B, hBU, hB⟩ : ∃ B ∈ (univ : Finset (Fin ℓ)).powersetCard n,
      ∀ T ∈ greedyAll ℓ n a, (B ∩ T).card ≤ a := by
    by_contra hno
    push Not at hno
    have hsub : (univ : Finset (Fin ℓ)).powersetCard n ⊆ (greedyAll ℓ n a).toFinset.biUnion
        (fun T => (univ.powersetCard n).filter (fun B => a < (B ∩ T).card)) := by
      intro B hB
      obtain ⟨T, hT, hlt⟩ := hno B hB
      exact Finset.mem_biUnion.2 ⟨T, List.mem_toFinset.2 hT, Finset.mem_filter.2 ⟨hB, hlt⟩⟩
    have hcard := (Finset.card_le_card hsub).trans
      (Finset.card_biUnion_le_card_mul _ _ X fun T hT =>
        card_bad_le T (hgood.1 T (List.mem_toFinset.1 hT)))
    have hU : ((univ : Finset (Fin ℓ)).powersetCard n).card = ℓ.choose n := by
      simp [Finset.card_powersetCard]
    rw [hU] at hcard
    have := hcard.trans (Nat.mul_le_mul_right X (List.toFinset_card_le _))
    omega
  have hBcard : B.card = n := (Finset.mem_powersetCard.1 hBU).2
  obtain ⟨m, hm, hmB⟩ := exists_mask B
  have hmem : blockFromMask ℓ m ∈ greedyAll ℓ n a :=
    mem_foldl_of_mem (List.range (2 ^ ℓ)) [] hm (by rw [hmB]; exact hBcard)
      (by rw [hmB]; exact hB)
  rw [hmB] at hmem
  have := hB B hmem
  rw [Finset.inter_self, hBcard] at this
  omega

/-! ### The greedy search on encoded masks -/

section masks

variable {M : Type}

/-- **Greedy step on encoded masks.** For a code $e(k)$ of each mask $k$, a size function and an
intersection-size function on codes, append $e(k)$ to the accepted codes when its size is $n$ and
its intersection size with every accepted code is at most $a$. -/
@[expose] def greedyMaskStep (n a : ℕ) (enc : ℕ → M) (card : M → ℕ) (inter : M → M → ℕ)
    (acc : List M) (k : ℕ) : List M :=
  if decide (card (enc k) = n) && acc.all (fun m => decide (inter (enc k) m ≤ a)) then
    acc ++ [enc k]
  else acc

/-- **Greedy search on encoded masks.** The codes accepted by `greedyMaskStep` over the masks
$k = 0, 1, \dots, 2^\ell - 1$, starting from no accepted code. -/
@[expose] def greedyMasks (ℓ n a : ℕ) (enc : ℕ → M) (card : M → ℕ) (inter : M → M → ℕ) :
    List M :=
  (List.range (2 ^ ℓ)).foldl (greedyMaskStep n a enc card inter) []

/-- **Accepted codes are codes of masks.** Starting from codes of masks, the greedy search on
encoded masks only accepts codes of masks. -/
theorem mem_foldl_greedyMaskStep (n a : ℕ) (enc : ℕ → M) (card : M → ℕ) (inter : M → M → ℕ) :
    ∀ (ks : List ℕ) (acc : List M), (∀ m ∈ acc, ∃ k, m = enc k) →
      ∀ m ∈ ks.foldl (greedyMaskStep n a enc card inter) acc, ∃ k, m = enc k
  | [], _, h => h
  | k :: ks, acc, h => by
    refine mem_foldl_greedyMaskStep n a enc card inter ks _ fun m hm => ?_
    unfold greedyMaskStep at hm
    split_ifs at hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact h m hm
      · exact ⟨k, by simpa using hm⟩
    · exact h m hm

private lemma foldl_step_map (ℓ n a : ℕ) (enc : ℕ → M) (blk : M → Finset (Fin ℓ))
    (card : M → ℕ) (inter : M → M → ℕ) (hblk : ∀ k, blk (enc k) = blockFromMask ℓ k)
    (hcard : ∀ k, card (enc k) = (blockFromMask ℓ k).card)
    (hinter : ∀ k k', inter (enc k) (enc k') = (blockFromMask ℓ k ∩ blockFromMask ℓ k').card) :
    ∀ (ks : List ℕ) (acc : List M), (∀ m ∈ acc, ∃ k, m = enc k) →
      ks.foldl (step ℓ n a) (acc.map blk) =
        (ks.foldl (greedyMaskStep n a enc card inter) acc).map blk
  | [], _, _ => rfl
  | k :: ks, acc, h => by
    have hall : ((acc.map blk).all fun T => decide ((blockFromMask ℓ k ∩ T).card ≤ a)) =
        acc.all fun m => decide (inter (enc k) m ≤ a) := by
      rw [Bool.eq_iff_iff]
      simp only [List.all_map, List.all_eq_true, decide_eq_true_eq, Function.comp_apply]
      constructor
      · intro hm m hmem
        obtain ⟨k', rfl⟩ := h m hmem
        have := hm _ hmem
        rwa [hblk, ← hinter] at this
      · intro hm m hmem
        obtain ⟨k', rfl⟩ := h m hmem
        have := hm _ hmem
        rwa [hblk, ← hinter]
    have hc : ((blockFromMask ℓ k).card == n && (acc.map blk).all
        (fun T => decide ((blockFromMask ℓ k ∩ T).card ≤ a))) =
        (decide (card (enc k) = n) && acc.all fun m => decide (inter (enc k) m ≤ a)) := by
      rw [hall, hcard]
      by_cases hn : (blockFromMask ℓ k).card = n <;> simp [hn]
    have hstep : step ℓ n a (acc.map blk) k =
        (greedyMaskStep n a enc card inter acc k).map blk := by
      unfold step greedyMaskStep
      rw [hc]
      split_ifs <;> simp [hblk]
    have hacc : ∀ m ∈ greedyMaskStep n a enc card inter acc k, ∃ k, m = enc k :=
      mem_foldl_greedyMaskStep n a enc card inter [k] acc h
    simp only [List.foldl_cons]
    rw [hstep]
    exact foldl_step_map ℓ n a enc blk card inter hblk hcard hinter ks _ hacc

/-- **The greedy design through encoded masks.** Let $e(k)$ code the mask $k$, let `blk` read a
code back as a block, and let `card` and `inter` compute on codes the size of a block and of the
intersection of two blocks: `blk (e k)` is the block of $k$, `card (e k)` its size and
`inter (e k) (e k')` the size of the intersection of the blocks of $k$ and $k'$. Then the greedy
design is the list of the blocks of the first $\lfloor (2^a)^{1/10} \rfloor$ codes accepted by
the greedy search on codes. -/
theorem greedyDesign_eq_greedyMasks (ℓ n a : ℕ) (enc : ℕ → M) (blk : M → Finset (Fin ℓ))
    (card : M → ℕ) (inter : M → M → ℕ) (hblk : ∀ k, blk (enc k) = blockFromMask ℓ k)
    (hcard : ∀ k, card (enc k) = (blockFromMask ℓ k).card)
    (hinter : ∀ k k', inter (enc k) (enc k') = (blockFromMask ℓ k ∩ blockFromMask ℓ k').card) :
    greedyDesign ℓ n a =
      ((greedyMasks ℓ n a enc card inter).map blk).take (Nat.nthRoot 10 (2 ^ a)) := by
  rw [greedyDesign_eq, greedyAll, greedyMasks, ← foldl_step_map ℓ n a enc blk card inter hblk
    hcard hinter _ [] (by simp)]
  rfl

end masks

end Cslib.NisanWigdersonDesign
