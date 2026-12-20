/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetAPEquality
public import MathlibExt.Combinatorics.RestrictedSignedSumsetCardRestrictedSignedSumsetFourFiveGe
import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetAPZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restricted signed four-fold sumsets of positive integers

The five-element case starts the induction. At equality each new maximum adds exactly
four positive and four negative sums. Once a prefix is a dilated odd progression, a
fifth positive witness detects any gap other than the required common difference.
-/

open Finset

namespace MetaMathlibExt

private def oddTerm (m : ℤ) (i : ℕ) : ℤ := m * (2 * (i : ℤ) + 1)

private lemma oddTerm_strictMono {m : ℤ} (hm : 0 < m) : StrictMono (oddTerm m) := by
  intro i j hij
  unfold oddTerm
  apply mul_lt_mul_of_pos_left _ hm
  exact_mod_cast (by omega : 2 * i + 1 < 2 * j + 1)

private lemma scale_odd_eq_image (m : ℤ) (n : ℕ) :
    scaleFinset m (oddProgression n) = (range n).image (oddTerm m) := by
  rw [scaleFinset, oddProgression, image_image]
  rfl

private lemma oddTerm_mem {m : ℤ} {i n : ℕ} (hi : i < n) :
    oddTerm m i ∈ scaleFinset m (oddProgression n) := by
  rw [scale_odd_eq_image]
  exact mem_image_of_mem _ (mem_range.mpr hi)

private lemma ordered_odd_eq_scale (m : ℤ) (n : ℕ) :
    orderedFinset (fun i : Fin n => oddTerm m i.val) = scaleFinset m (oddProgression n) := by
  rw [scale_odd_eq_image]
  ext x
  simp only [orderedFinset, mem_image, mem_range, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨i.val, i.isLt, hi⟩, fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he⟩⟩

private lemma oddTerms_ap {m : ℤ} (hm : 0 < m) (n : ℕ) :
    IsIndexedAP (fun i : Fin n => oddTerm m i.val) (2 * m) := by
  refine ⟨by omega, ?_⟩
  intro i j hij
  change m * (2 * (j.val : ℤ) + 1) = m * (2 * (i.val : ℤ) + 1) + 2 * m
  rw [← hij, Nat.cast_add, Nat.cast_one]
  ring

private lemma sum_four_mem {A : Finset ℤ} {a b c d : ℤ} (ha : a ∈ A) (hb : b ∈ A)
    (hc : c ∈ A) (hd : d ∈ A) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    a + b + c + d ∈ restrictedSignedSumset 4 A := by
  let B : Finset ℤ := {a, b, c, d}
  have hn1 : a ∉ ({b, c, d} : Finset ℤ) := by simp; omega
  have hn2 : b ∉ ({c, d} : Finset ℤ) := by simp; omega
  have hn3 : c ∉ ({d} : Finset ℤ) := by simpa using hcd.ne
  refine mem_image.mpr ⟨⟨B, ∅⟩, mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩,
    mem_powerset.mpr (empty_subset _)⟩, ?_⟩
  · intro x hx
    simp only [B, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · simp [B, card_insert_of_notMem hn1, card_insert_of_notMem hn2,
      card_insert_of_notMem hn3]
  · simp [B, sum_insert hn1, sum_insert hn2, sum_insert hn3]
    ring

private lemma odd_sum_witness {n : ℕ} {m x : ℤ} (hn : 0 < n) (hm : 0 < m)
    (hx : x ∈ restrictedSignedSumset 4 (scaleFinset m (oddProgression n))) :
    ∃ t : ℤ, x = m * (2 * t) ∧ -(8 * (n : ℤ) - 16) ≤ 2 * t ∧
      2 * t ≤ 8 * (n : ℤ) - 16 := by
  let a : Fin n → ℤ := fun i => oddTerm m i.val
  have h0 : a ⟨0, hn⟩ = m := by simp [a, oddTerm]
  have hap := oddTerms_ap hm n
  have hs := restrictedSignedSumset_odd_subset_image (h := 4) a hn (by rwa [h0]) (h0 ▸ hap)
  rw [← ordered_odd_eq_scale] at hx
  obtain ⟨t, ht, he⟩ := mem_image.mp (hs hx)
  have ht' := mem_Icc.mp ht
  rw [h0] at he
  refine ⟨t + 2, ?_, ?_, ?_⟩
  · rw [← he]; push_cast; ring
  · push_cast at ht'; omega
  · push_cast at ht'; omega

private lemma odd_extension_eq {n : ℕ} {m b : ℤ} (hn : 5 ≤ n) (hm : 0 < m)
    (hb : ∀ x ∈ scaleFinset m (oddProgression n), x < b)
    (hcount : (restrictedSignedSumset 4 (insert b (scaleFinset m (oddProgression n)))).card =
      (restrictedSignedSumset 4 (scaleFinset m (oddProgression n))).card + 8) :
    b = oddTerm m n := by
  let A := scaleFinset m (oddProgression n)
  let S := restrictedSignedSumset 4 A
  let T := restrictedSignedSumset 4 (insert b A)
  let a₀ := oddTerm m (n - 5)
  let a₁ := oddTerm m (n - 4)
  let a₂ := oddTerm m (n - 3)
  let a₃ := oddTerm m (n - 2)
  let a₄ := oddTerm m (n - 1)
  let M := a₁ + a₂ + a₃ + a₄
  have h₀ : a₀ ∈ A := oddTerm_mem (by omega)
  have h₁ : a₁ ∈ A := oddTerm_mem (by omega)
  have h₂ : a₂ ∈ A := oddTerm_mem (by omega)
  have h₃ : a₃ ∈ A := oddTerm_mem (by omega)
  have h₄ : a₄ ∈ A := oddTerm_mem (by omega)
  have h01 : a₀ < a₁ := oddTerm_strictMono hm (by omega)
  have h12 : a₁ < a₂ := oddTerm_strictMono hm (by omega)
  have h23 : a₂ < a₃ := oddTerm_strictMono hm (by omega)
  have h34 : a₃ < a₄ := oddTerm_strictMono hm (by omega)
  have h4b : a₄ < b := hb _ h₄
  have hM : M = m * (8 * (n : ℤ) - 16) := by
    dsimp [M, a₁, a₂, a₃, a₄, oddTerm]
    push_cast [Nat.cast_sub (show 4 ≤ n by omega), Nat.cast_sub (show 3 ≤ n by omega),
      Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_sub (show 1 ≤ n by omega)]
    ring
  have hMlarge : 2 * m < M := by
    rw [hM, mul_comm 2 m]
    apply mul_lt_mul_of_pos_left _ hm
    omega
  have hgap : a₁ - a₀ = 2 * m := by
    dsimp [a₁, a₀, oddTerm]
    push_cast [Nat.cast_sub (show 4 ≤ n by omega), Nat.cast_sub hn]
    ring
  have hnext : oddTerm m n = a₄ + 2 * m := by
    dsimp [a₄, oddTerm]
    rw [Nat.cast_sub (show 1 ≤ n by omega)]
    push_cast
    ring
  let x₀ := a₁ + a₂ + a₃ + b
  let x₁ := a₁ + a₂ + a₄ + b
  let x₂ := a₁ + a₃ + a₄ + b
  let x₃ := a₂ + a₃ + a₄ + b
  let y := a₀ + a₂ + a₃ + b
  have hx₀ : x₀ ∈ T := sum_four_mem (mem_insert_of_mem h₁) (mem_insert_of_mem h₂)
    (mem_insert_of_mem h₃) (mem_insert_self _ _) h12 h23 (h34.trans h4b)
  have hx₁ : x₁ ∈ T := sum_four_mem (mem_insert_of_mem h₁) (mem_insert_of_mem h₂)
    (mem_insert_of_mem h₄) (mem_insert_self _ _) h12 (h23.trans h34) h4b
  have hx₂ : x₂ ∈ T := sum_four_mem (mem_insert_of_mem h₁) (mem_insert_of_mem h₃)
    (mem_insert_of_mem h₄) (mem_insert_self _ _) (h12.trans h23) h34 h4b
  have hx₃ : x₃ ∈ T := sum_four_mem (mem_insert_of_mem h₂) (mem_insert_of_mem h₃)
    (mem_insert_of_mem h₄) (mem_insert_self _ _) h23 h34 h4b
  have hy : y ∈ T := sum_four_mem (mem_insert_of_mem h₀) (mem_insert_of_mem h₂)
    (mem_insert_of_mem h₃) (mem_insert_self _ _) (h01.trans h12) h23 (h34.trans h4b)
  have hx : M < x₀ ∧ x₀ < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ := by
    dsimp [M, x₀, x₁, x₂, x₃]
    omega
  have hyEq : y = M + b - a₄ - 2 * m := by
    dsimp [y, M]
    omega
  have hbound {z : ℤ} (hz : z ∈ S) : -M ≤ z ∧ z ≤ M := by
    obtain ⟨t, rfl, hl, hu⟩ := odd_sum_witness (by omega) hm hz
    rw [hM, ← mul_neg]
    exact ⟨mul_le_mul_of_nonneg_left hl hm.le, mul_le_mul_of_nonneg_left hu hm.le⟩
  by_contra hne
  rw [hnext] at hne
  have hyPos : 0 < y := by omega
  have hyLt : y < x₀ := by dsimp [y, x₀]; omega
  have hyNot : y ∉ S := by
    intro hyS
    obtain ⟨t, ht, hl, hu⟩ := odd_sum_witness (by omega) hm hyS
    have hyM : y ≤ M := (hbound hyS).2
    have hyStrict : y < M := by omega
    have hyLower : M - 2 * m < y := by omega
    rw [hM, ht] at hyStrict hyLower
    rw [mul_comm 2 m, ← mul_sub] at hyLower
    have hu' := (mul_lt_mul_iff_right₀ hm).mp (by simpa only [mul_comm] using hyStrict)
    have hl' := (mul_lt_mul_iff_right₀ hm).mp (by simpa only [mul_comm] using hyLower)
    omega
  let L : List ℤ := [-x₃, -x₂, -x₁, -x₀, y, x₀, x₁, x₂, x₃]
  have hd : L.Nodup := by simp [L, List.nodup_cons]; omega
  have hnew {z : ℤ} (hz : z ∈ T) (hz' : M < z ∨ z < -M) : z ∈ T \ S :=
    mem_sdiff.mpr ⟨hz, fun hs => by have := hbound hs; omega⟩
  have hL : L.toFinset ⊆ T \ S := by
    intro z hz
    simp only [List.mem_toFinset, L, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnew (signed_neg hx₃) (Or.inr (by omega))
    · exact hnew (signed_neg hx₂) (Or.inr (by omega))
    · exact hnew (signed_neg hx₁) (Or.inr (by omega))
    · exact hnew (signed_neg hx₀) (Or.inr (by omega))
    · exact mem_sdiff.mpr ⟨hy, hyNot⟩
    · exact hnew hx₀ (Or.inl (by omega))
    · exact hnew hx₁ (Or.inl (by omega))
    · exact hnew hx₂ (Or.inl (by omega))
    · exact hnew hx₃ (Or.inl (by omega))
  have hST : S ⊆ T := by
    intro z hz
    simp only [S, T, restrictedSignedSumset, mem_image, mem_sigma, mem_powersetCard,
      mem_powerset, Sigma.exists] at hz ⊢
    obtain ⟨B, N, ⟨⟨hBA, hB⟩, hN⟩, rfl⟩ := hz
    exact ⟨B, N, ⟨⟨hBA.trans (subset_insert _ _), hB⟩, hN⟩, rfl⟩
  have h9 : 9 ≤ (T \ S).card := by
    simpa only [List.toFinset_card_of_nodup hd, L, List.length_cons, List.length_nil]
      using card_le_card hL
  have h8 := card_sdiff_add_card_eq_card hST
  change T.card = S.card + 8 at hcount
  omega

private lemma lower_bound_and_eq_imp (k : ℕ) (A : Finset ℤ) (hk : 5 ≤ k) (hcard : A.card = k)
    (hpos : ∀ a ∈ A, 0 < a) :
    ((restrictedSignedSumset 4 A).card : ℤ) ≥ 8 * (k : ℤ) - 15 ∧
    (((restrictedSignedSumset 4 A).card : ℤ) = 8 * (k : ℤ) - 15 →
      ∃ m ∈ A, (∀ a ∈ A, m ≤ a) ∧ A = scaleFinset m (oddProgression k)) := by
  induction k using Nat.strong_induction_on generalizing A with
  | ind k ih =>
    by_cases hk5 : k = 5
    · have hc : A.card = 5 := hcard.trans hk5
      simpa [hk5] using (card_restrictedSignedSumset_four_five_ge A hc hpos).imp id Iff.mp
    have hn : A.Nonempty := card_pos.mp (by omega)
    let b := A.max' hn
    have hb : b ∈ A := max'_mem A hn
    let B := A.erase b
    let n := k - 1
    have hlen : B.card = n := by
      have h := card_erase_add_one hb
      simp only [B, n]
      omega
    have hBA : B ⊆ A := erase_subset _ _
    have hlt (x : ℤ) (hx : x ∈ B) : x < b :=
      (le_max' A x (hBA hx)).lt_of_ne (ne_of_mem_erase hx)
    have fold := ih n (by dsimp [n]; omega) B (by dsimp [n]; omega) hlen
      (fun x hx => hpos x (hBA hx))
    have hne : (restrictedSignedSumset 4 B).Nonempty := card_pos.mp (by
      have := fold.1
      dsimp [n] at this
      omega)
    have hgrow := card_restrictedSignedSumset_insert (h := 4) (b := b)
      (fun x hx => (hpos x (hBA hx)).le) hlt hne
    have hiB : insert b B = A := insert_erase hb
    rw [hiB] at hgrow
    have hnk : n + 1 = k := by dsimp [n]; omega
    have hz : (n : ℤ) + 1 = k := by exact_mod_cast hnk
    refine ⟨by have := fold.1; omega, fun he => ?_⟩
    have hBeq : ((restrictedSignedSumset 4 B).card : ℤ) = 8 * (n : ℤ) - 15 := by
      have := fold.1
      omega
    obtain ⟨m, hm, hmin, hB⟩ := fold.2 hBeq
    have hposm := hpos m (hBA hm)
    have hcnt : (restrictedSignedSumset 4 (insert b (scaleFinset m (oddProgression n)))).card =
        (restrictedSignedSumset 4 (scaleFinset m (oddProgression n))).card + 8 := by
      rw [← hB, hiB]
      omega
    have hb' := odd_extension_eq (by dsimp [n]; omega) hposm (hB ▸ hlt) hcnt
    refine ⟨m, hBA hm, ?_, ?_⟩
    · intro x hx
      rw [← hiB] at hx
      rcases mem_insert.mp hx with rfl | hx
      · exact (hlt m hm).le
      · exact hmin x hx
    · calc
        A = insert b B := hiB.symm
        _ = scaleFinset m (oddProgression k) := by
          rw [hB, hb', ← hnk]
          simp only [scale_odd_eq_image, range_add_one, image_insert]

/-- **Lower bound for restricted signed 4-fold sumsets of positive integers.** Let $k \ge 5$,
let $A$ be a set of $k$ positive integers, and write $4^{\wedge}_{\pm} A$ for the restricted
signed 4-fold sumset of $A$. Then $|4^{\wedge}_{\pm} A| \ge 8k - 15$. Moreover,
$|4^{\wedge}_{\pm} A| = 8k - 15$ if and only if $A = m \cdot \{1, 3, \dots, 2k - 1\}$, where
$m = \min A$ and $m \cdot B = \{mb : b \in B\}$.

The source states only that equality forces this form; the converse is included here.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, Theorem 9. -/
public theorem card_restrictedSignedSumset_four_ge
    (k : ℕ) (A : Finset ℤ) (hk : 5 ≤ k) (hcard : A.card = k)
    (hpos : ∀ a ∈ A, 0 < a) :
    ((restrictedSignedSumset 4 A).card : ℤ) ≥ 8 * (k : ℤ) - 15 ∧
    (((restrictedSignedSumset 4 A).card : ℤ) = 8 * (k : ℤ) - 15 ↔
      ∃ m ∈ A, (∀ a ∈ A, m ≤ a) ∧ A = scaleFinset m (oddProgression k)) := by
  obtain ⟨hl, hf⟩ := lower_bound_and_eq_imp k A hk hcard hpos
  refine ⟨hl, hf, ?_⟩
  rintro ⟨m, hm, -, rfl⟩
  have hmp := hpos m hm
  let a : Fin k → ℤ := fun i => oddTerm m i.val
  have h₀ : a ⟨0, by omega⟩ = m := by simp [a, oddTerm]
  have ha : StrictMono a := (oddTerm_strictMono hmp).comp Fin.val_strictMono
  have hap := oddTerms_ap hmp k
  have h := (card_restrictedSignedSumset_ap_ge 4 k (by decide) hk a (2 * m) ha
    (by rwa [h₀]) hap).2.mpr (by rw [h₀])
  rw [ordered_odd_eq_scale] at h
  omega

end MetaMathlibExt
