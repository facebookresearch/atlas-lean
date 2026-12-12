/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.BasePhiRepresentations
import MathlibExt.NumberTheory.Digits.BasePhiConjugate
import Mathlib.Data.Nat.Fib.Zeckendorf
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Field

/-!
# Natural expansion counts and Fibonacci representation counts

For a natural number `N > 3`, a Bergman expansion `S` of value `N`, and its least occupied
position `R`, shifting the occupied positions by `2 - R` identifies natural base phi expansions
with representations of `Nat.fib (2 - R).toNat * N` by distinct Fibonacci indices at least two.
Binet's formula preserves the sum, and normalization of adjacent Fibonacci digits preserves
the golden ratio sum and enforces the minimum position and Knott's truncation condition.

Source: Michel Dekking and Ad van Loon, *Counting Base Phi Representations*,
Fibonacci Quarterly 62 (2024), Article 62-2/dekking11102023, Theorem 4.4.
-/

open scoped goldenRatio

namespace MetaMathlibExt

private theorem zeckendorf_finset (T : Finset ℕ) (hL : ∀ i ∈ T, 2 ≤ i)
    (hB : ∀ i ∈ T, i + 1 ∉ T) : (T.sort (· ≥ ·)).IsZeckendorfRep := by
  let : IsTrans ℕ (fun a b => b + 2 ≤ a) := ⟨fun _ _ _ h₁ h₂ => by omega⟩
  rw [List.IsZeckendorfRep, List.isChain_iff_pairwise, List.pairwise_append]
  refine ⟨?_, by simp, ?_⟩
  · have hle := Finset.pairwise_sort (s := T) (r := (· ≥ ·))
    have hne := Finset.sort_nodup (s := T) (r := (· ≥ ·))
    apply List.Pairwise.imp_of_mem (p := hle.and hne)
    intro a b ha hb h
    have haT : a ∈ T := (Finset.mem_sort _).mp ha
    have hbT : b ∈ T := (Finset.mem_sort _).mp hb
    have hn : a ≠ b + 1 := fun e => hB b hbT (e ▸ haT)
    omega
  · intro a ha b hb
    have haT : a ∈ T := (Finset.mem_sort _).mp ha
    simp only [List.mem_singleton] at hb
    subst b
    exact hL a haT

private theorem fibonacci_sum_shift (T : Finset ℤ) (N : ℕ) (k : ℕ)
    (hL : ∀ i ∈ T, 0 ≤ i + k) (hv : basePhiValue T = N) :
    ∑ i ∈ T, Nat.fib (i + k).toNat = Nat.fib k * N := by
  have hc := BasePhiConjugate.conj_sum_eq hv
  have hp (x : ℝ) (hx : x ≠ 0) :
      ∑ i ∈ T, x ^ (i + (k : ℤ)).toNat = (∑ i ∈ T, x ^ i) * x ^ k := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← zpow_natCast, Int.toNat_of_nonneg (hL i hi),
      zpow_add₀ hx, zpow_natCast]
  have h : (∑ i ∈ T, Nat.fib (i + k).toNat : ℝ) = (Nat.fib k : ℝ) * N := by
    simp_rw [Real.coe_fib_eq]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hp φ Real.goldenRatio_ne_zero,
      hp ψ Real.goldenConj_ne_zero, ← basePhiValue_eq_sum, hv, hc]
    ring
  exact_mod_cast h

private theorem bergman_fibonacci_unique (S T : Finset ℕ)
    (hSL : ∀ i ∈ S, 2 ≤ i) (hSB : ∀ i ∈ S, i + 1 ∉ S)
    (hTL : ∀ i ∈ T, 2 ≤ i) (hTB : ∀ i ∈ T, i + 1 ∉ T)
    (hv : ∑ i ∈ S, Nat.fib i = ∑ i ∈ T, Nat.fib i) : S = T := by
  have hs := Nat.zeckendorf_sum_fib (zeckendorf_finset S hSL hSB)
  have ht := Nat.zeckendorf_sum_fib (zeckendorf_finset T hTL hTB)
  have hsum (U : Finset ℕ) : ((U.sort (· ≥ ·)).map Nat.fib).sum = ∑ i ∈ U, Nat.fib i := by
    simpa using (List.sum_toFinset Nat.fib (Finset.sort_nodup U (· ≥ ·))).symm
  rw [hsum] at hs ht
  rw [hv, ht] at hs
  simpa using congrArg List.toFinset hs.symm

private theorem fibonacci_carry (T : Finset ℕ) (i : ℕ) (hi : i ∈ T)
    (hi₁ : i + 1 ∈ T) (hi₂ : i + 2 ∉ T) :
    (insert (i + 2) ((T.erase i).erase (i + 1))).card < T.card ∧
      (∑ j ∈ insert (i + 2) ((T.erase i).erase (i + 1)), Nat.fib j) = ∑ j ∈ T, Nat.fib j ∧
      (∑ j ∈ insert (i + 2) ((T.erase i).erase (i + 1)), φ ^ j) = ∑ j ∈ T, φ ^ j := by
  have h₁ : i + 1 ∈ T.erase i := by simp [hi₁]
  have h₂ : i + 2 ∉ (T.erase i).erase (i + 1) := by simp [hi₂]
  have hcard := Finset.card_pos.mpr ⟨i + 1, h₁⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem h₂, Finset.card_erase_of_mem h₁,
      Finset.card_erase_of_mem hi]
    rw [Finset.card_erase_of_mem hi] at hcard
    omega
  · have he := Finset.sum_erase_add (T.erase i) Nat.fib h₁
    have he' := Finset.sum_erase_add T Nat.fib hi
    rw [Finset.sum_insert h₂, Nat.fib_add_two]
    omega
  · have he := Finset.sum_erase_add (T.erase i) (fun j => φ ^ j) h₁
    have he' := Finset.sum_erase_add T (fun j => φ ^ j) hi
    have hf : φ ^ (i + 2) = φ ^ i + φ ^ (i + 1) := by
      rw [pow_add, pow_add, Real.goldenRatio_sq]
      ring
    rw [Finset.sum_insert h₂, hf]
    linarith

private theorem fibonacci_normalize (T : Finset ℕ) (L : ℕ)
    (hL : ∀ i ∈ T, L ≤ i) :
    ∃ U : Finset ℕ, (∀ i ∈ U, L ≤ i) ∧ (∀ i ∈ U, i + 1 ∉ U) ∧
      (∑ i ∈ U, Nat.fib i) = ∑ i ∈ T, Nat.fib i ∧
      (∑ i ∈ U, φ ^ i) = ∑ i ∈ T, φ ^ i := by
  generalize hn : T.card = n
  induction n using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    by_cases hB : ∀ i ∈ T, i + 1 ∉ T
    · exact ⟨T, hL, hB, rfl, rfl⟩
    · let A := T.filter fun i => i + 1 ∈ T
      have hA : A.Nonempty := by
        push Not at hB
        obtain ⟨i, hi, hi₁⟩ := hB
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, hi₁⟩⟩
      let i := A.max' hA
      have hiA : i ∈ A := Finset.max'_mem _ _
      obtain ⟨hi, hi₁⟩ := Finset.mem_filter.mp hiA
      have hi₂ : i + 2 ∉ T := by
        intro h
        have hnext : i + 1 ∈ A := Finset.mem_filter.mpr ⟨hi₁, h⟩
        have := Finset.le_max' A (i + 1) hnext
        omega
      let V := insert (i + 2) ((T.erase i).erase (i + 1))
      obtain ⟨hcard, hval, hphi⟩ := fibonacci_carry T i hi hi₁ hi₂
      change V.card < T.card at hcard
      have hVL : ∀ j ∈ V, L ≤ j := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · have := hL i hi
          omega
        · exact hL j (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))
      obtain ⟨U, huL, huB, huval, huphi⟩ := ih V.card (by omega) V hVL rfl
      exact ⟨U, huL, huB, huval.trans hval, huphi.trans hphi⟩

private theorem lower_nonpos (T : Finset ℤ) (N : ℕ) (hN : 0 < N)
    (hv : basePhiValue T = N) (R : ℤ) (hR : ∀ i ∈ T, R ≤ i) : R ≤ 0 := by
  by_contra hn
  have hT : T.Nonempty := by
    by_contra he
    have he' : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    rw [he', basePhiValue_empty] at hv
    have hpos : (0 : ℝ) < N := by exact_mod_cast hN
    linarith
  obtain ⟨i, hi⟩ := hT
  have hL : ∀ i ∈ T, 0 ≤ i + ((0 : ℕ) : ℤ) := by
    intro i hi
    have := hR i hi
    omega
  have hs := fibonacci_sum_shift T N 0 hL hv
  simp only [Nat.cast_zero, add_zero, Nat.fib_zero, zero_mul] at hs
  have hle := Finset.single_le_sum (s := T) (f := fun i => Nat.fib i.toNat)
    (fun i _ => Nat.zero_le _) hi
  have hRi := hR i hi
  have hf : 0 < Nat.fib i.toNat := Nat.fib_pos.mpr (by omega)
  omega

private theorem fibonacci_support_properties (S T : Finset ℕ)
    (hSL : ∀ i ∈ S, 2 ≤ i) (hSB : ∀ i ∈ S, i + 1 ∉ S) (hS2 : 2 ∈ S)
    (hTL : ∀ i ∈ T, 2 ≤ i) (hv : ∑ i ∈ T, Nat.fib i = ∑ i ∈ S, Nat.fib i) :
    (∑ i ∈ T, φ ^ i) = ∑ i ∈ S, φ ^ i ∧ 2 ∈ T ∧ (3 ∈ T → 4 ∈ T) := by
  have unique (U : Finset ℕ) (hUL : ∀ i ∈ U, 2 ≤ i)
      (hUB : ∀ i ∈ U, i + 1 ∉ U) (huv : ∑ i ∈ U, Nat.fib i = ∑ i ∈ S, Nat.fib i) :
      U = S := bergman_fibonacci_unique U S hUL hUB hSL hSB huv
  obtain ⟨U, hUL, hUB, hUv, hUphi⟩ := fibonacci_normalize T 2 hTL
  have hUS := unique U hUL hUB (hUv.trans hv)
  have hphi : (∑ i ∈ T, φ ^ i) = ∑ i ∈ S, φ ^ i := by
    rw [← hUphi, hUS]
  have h2 : 2 ∈ T := by
    by_contra hn
    have h3 : ∀ i ∈ T, 3 ≤ i := by
      intro i hi
      have := hTL i hi
      have : i ≠ 2 := fun h => hn (h ▸ hi)
      omega
    obtain ⟨V, hVL, hVB, hVv, _⟩ := fibonacci_normalize T 3 h3
    have hVS := unique V (fun i hi => by have := hVL i hi; omega) hVB (hVv.trans hv)
    have := hVL 2 (hVS.symm ▸ hS2)
    omega
  refine ⟨hphi, h2, ?_⟩
  intro h3
  by_contra h4
  let V := insert 4 ((T.erase 2).erase 3)
  obtain ⟨_, hVv, _⟩ := fibonacci_carry T 2 h2 h3 h4
  have hVL : ∀ i ∈ V, 3 ≤ i := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · omega
    · obtain ⟨hneq, hi⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)
      have := hTL i hi
      omega
  obtain ⟨W, hWL, hWB, hWv, _⟩ := fibonacci_normalize V 3 hVL
  have hWS := unique W (fun i hi => by have := hWL i hi; omega) hWB
    (hWv.trans (hVv.trans hv))
  have := hWL 2 (hWS.symm ▸ hS2)
  omega

private def shifted (k : ℕ) (T : Finset ℤ) : Finset ℕ :=
  T.image fun i : ℤ => (i + k).toNat

private def unshifted (k : ℕ) (T : Finset ℕ) : Finset ℤ :=
  T.image fun i : ℕ => (i : ℤ) - k

private theorem unshift_shift (k : ℕ) (T : Finset ℤ) (hL : ∀ i ∈ T, 0 ≤ i + k) :
    unshifted k (shifted k T) = T := by
  simp only [unshifted, shifted, Finset.image_image]
  calc
    _ = T.image id := by
      apply Finset.image_congr
      intro i hi
      dsimp
      rw [Int.toNat_of_nonneg (hL i hi)]
      omega
    _ = T := Finset.image_id'

private theorem shift_unshift (k : ℕ) (T : Finset ℕ) :
    shifted k (unshifted k T) = T := by
  simp [shifted, unshifted, Finset.image_image, Function.comp_def]

private theorem shifted_phi_sum (k : ℕ) (T : Finset ℤ) (hL : ∀ i ∈ T, 0 ≤ i + k) :
    (∑ i ∈ shifted k T, φ ^ i) = basePhiValue T * φ ^ k := by
  have hinj : Set.InjOn (fun i : ℤ => (i + k).toNat) T := by
    intro i hi j hj he
    change (i + k).toNat = (j + k).toNat at he
    have h₁ := Int.toNat_of_nonneg (hL i hi)
    have h₂ := Int.toNat_of_nonneg (hL j hj)
    omega
  rw [shifted, Finset.sum_image hinj, basePhiValue, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← zpow_natCast, Int.toNat_of_nonneg (hL i hi),
    zpow_add₀ Real.goldenRatio_ne_zero, zpow_natCast]

private theorem shifted_fibonacci_sum (k : ℕ) (T : Finset ℤ) (N : ℕ)
    (hL : ∀ i ∈ T, 0 ≤ i + k) (hv : basePhiValue T = N) :
    (∑ i ∈ shifted k T, Nat.fib i) = Nat.fib k * N := by
  have hinj : Set.InjOn (fun i : ℤ => (i + k).toNat) T := by
    intro i hi j hj he
    change (i + k).toNat = (j + k).toNat at he
    have h₁ := Int.toNat_of_nonneg (hL i hi)
    have h₂ := Int.toNat_of_nonneg (hL j hj)
    omega
  rw [shifted, Finset.sum_image hinj]
  exact fibonacci_sum_shift T N k hL hv

/-- **Natural expansions are counted by Fibonacci representations.** Write $F_k$ for the $k$-th
Fibonacci number. Let $N > 3$ be a natural number, let $S$ be a Bergman expansion of $N$ and let
$R$ be the lowest position of a digit $1$ in $S$. Then the number $\mathrm{Tot}_\nu(N)$ of natural
base phi expansions of $N$ equals the number $\mathrm{Tot}_{\mathrm{FIB}}(F_{2-R} N)$ of
representations of $F_{2-R} N$ as a sum of Fibonacci numbers with distinct indices at least $2$.

Source: Michel Dekking and Ad van Loon, *Counting Base Phi Representations*,
Fibonacci Quarterly 62 (2024), Article 62-2/dekking11102023, Theorem 4.4
(`fq-2024-dekking11102023-thm-4.4`). -/
public theorem naturalExpansionCount_eq_fibonacciRepresentationCount (N : ℕ)
    (hN : 3 < N) {S : Finset ℤ} (hS : IsBergmanExpansion S) (hSN : basePhiValue S = N)
    {R : ℤ} (hR : IsLeast (S : Set ℤ) R) :
    naturalExpansionCount N = fibonacciRepresentationCount (Nat.fib (2 - R).toNat * N) := by
  classical
  let k := (2 - R).toNat
  have hk : (k : ℤ) = 2 - R := Int.toNat_of_nonneg (by
    have := lower_nonpos S N (by omega) hSN R (fun i hi => hR.2 hi)
    omega)
  let B := shifted k S
  have hSL : ∀ i ∈ S, 0 ≤ i + k := by
    intro i hi
    have := hR.2 hi
    omega
  have hBL : ∀ j ∈ B, 2 ≤ j := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have := hR.2 hi
    omega
  have hB2 : 2 ∈ B := by
    apply Finset.mem_image.mpr
    exact ⟨R, hR.1, by omega⟩
  have hBB : ∀ j ∈ B, j + 1 ∉ B := by
    intro j hj hj₁
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hj
    obtain ⟨i₁, hi₁, he₁⟩ := Finset.mem_image.mp hj₁
    have hc := Int.toNat_of_nonneg (hSL i hi)
    have hc₁ := Int.toNat_of_nonneg (hSL i₁ hi₁)
    have hi_eq : i₁ = i + 1 := by omega
    exact hS i hi (hi_eq ▸ hi₁)
  have hBSum : ∑ i ∈ B, Nat.fib i = Nat.fib k * N :=
    shifted_fibonacci_sum k S N hSL hSN
  have hSmin : S.min = (R : WithTop ℤ) :=
    le_antisymm (Finset.min_le hR.1) (Finset.le_min_iff.mpr (fun i hi => by
      exact_mod_cast hR.2 hi))
  let F := (Finset.Icc 2 (Nat.fib k * N + 1)).powerset.filter
    fun T => ∑ i ∈ T, Nat.fib i = Nat.fib k * N
  have member (T : Finset ℤ) (hT : T ∈ naturalExpansions N) :
      basePhiValue T = N ∧ T.min = (R : WithTop ℤ) ∧ (∀ i ∈ T, 0 ≤ i + k) := by
    obtain ⟨hK, hmin⟩ := (mem_naturalExpansions_iff_of_bergman hS hSN).mp hT
    have hm : T.min = (R : WithTop ℤ) := hmin.trans hSmin
    refine ⟨hK.1, hm, ?_⟩
    intro i hi
    have hRi : R ≤ i := by
      have h := Finset.min_le hi
      rw [hm] at h
      exact_mod_cast h
    omega
  have forward (T : Finset ℤ) (hT : T ∈ naturalExpansions N) : shifted k T ∈ F := by
    obtain ⟨hv, hm, hL⟩ := member T hT
    have hsum := shifted_fibonacci_sum k T N hL hv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, hsum⟩
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have hRi : R ≤ i := by
      have h := Finset.min_le hi
      rw [hm] at h
      exact_mod_cast h
    have hle := Finset.single_le_sum (s := shifted k T) (f := Nat.fib)
      (fun i _ => Nat.zero_le _) (Finset.mem_image_of_mem (fun i : ℤ => (i + k).toNat) hi)
    rw [hsum] at hle
    have hi_bound := Nat.le_fib_add_one (i + (k : ℤ)).toNat
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have backward (T : Finset ℕ) (hT : T ∈ F) : unshifted k T ∈ naturalExpansions N := by
    obtain ⟨hsub, hval⟩ := Finset.mem_filter.mp hT
    have hTL : ∀ i ∈ T, 2 ≤ i := by
      intro i hi
      exact (Finset.mem_Icc.mp (Finset.mem_powerset.mp hsub hi)).1
    obtain ⟨hphi, h2, h34⟩ := fibonacci_support_properties B T hBL hBB hB2 hTL
      (hval.trans hBSum.symm)
    let U := unshifted k T
    have hUlow : ∀ i ∈ U, R ≤ i := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      have := hTL j hj
      omega
    have hUR : R ∈ U := Finset.mem_image.mpr ⟨2, h2, by omega⟩
    have hUmin : U.min = (R : WithTop ℤ) :=
      le_antisymm (Finset.min_le hUR) (Finset.le_min_iff.mpr (fun i hi => by
        exact_mod_cast hUlow i hi))
    have hUL : ∀ i ∈ U, 0 ≤ i + k := by
      intro i hi
      have := hUlow i hi
      omega
    have hUval : basePhiValue U = N := by
      have h₁ := shifted_phi_sum k U hUL
      have h₂ := shifted_phi_sum k S hSL
      rw [shift_unshift] at h₁
      rw [hSN] at h₂
      have he : basePhiValue U * φ ^ k = (N : ℝ) * φ ^ k := h₁.symm.trans (hphi.trans h₂)
      exact mul_right_cancel₀ (pow_ne_zero _ Real.goldenRatio_ne_zero) he
    have hUK : SatisfiesKnottCondition U := by
      intro m hm hmin hbad
      have hme : m = R := le_antisymm (hmin R hUR) (hUlow m hm)
      subst m
      have h3 : 3 ∈ T := by
        obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hbad.1
        have hj3 : j = 3 := by omega
        exact hj3 ▸ hj
      have h4 : R + 2 ∈ U := Finset.mem_image.mpr ⟨4, h34 h3, by omega⟩
      exact hbad.2 h4
    apply (mem_naturalExpansions_iff_of_bergman hS hSN).mpr
    exact ⟨⟨hUval, hUK⟩, hUmin.trans hSmin.symm⟩
  have hcard := Set.ncard_congr (s := naturalExpansions N) (t := (F : Set (Finset ℕ)))
    (fun T _ => shifted k T) forward
    (fun T U hT hU he => by
      have hT' := unshift_shift k T (member T hT).2.2
      have hU' := unshift_shift k U (member U hU).2.2
      rw [← hT', ← hU', he])
    (fun T hT => ⟨unshifted k T, backward T hT, shift_unshift k T⟩)
  simpa only [naturalExpansionCount, Set.ncard_coe_finset, k, F,
    fibonacciRepresentationCount] using hcard

end MetaMathlibExt
