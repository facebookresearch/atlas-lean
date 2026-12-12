/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Products of binomials X ^ n - 1 determine their exponents

For multisets `A`, `D`, `A'`, `D'` of positive integers with `A ∩ D = ∅` and `A' ∩ D' = ∅`,
an identity
`∏_{d ∈ D} (X ^ d - 1) * ∏_{a ∈ A'} (X ^ a - 1) = ∏_{d ∈ D'} (X ^ d - 1) * ∏_{a ∈ A} (X ^ a - 1)`
in `ℤ[X]` forces `A = A'` and `D = D'`. The multiplicity of the cyclotomic factor `Φ m` counts the
exponents divisible by `m`, and these counts determine the multisets.

## Main results

* `Polynomial.eq_and_eq_of_prod_X_pow_sub_one_mul_eq`
-/

@[expose] public section

open Polynomial Multiset UniqueFactorizationMonoid Nat

private lemma X_pow_sub_one_ne_zero {n : ℕ} (hn : 0 < n) : (X : ℤ[X]) ^ n - 1 ≠ 0 := by
  intro h
  have h1 : Polynomial.eval (0 : ℤ) ((X : ℤ[X]) ^ n - 1) = 0 := by rw [h]; simp
  simp [zero_pow (by omega : n ≠ 0)] at h1

private lemma prod_map_ne_zero {S : Multiset ℕ} (hS : ∀ s ∈ S, 0 < s) :
    (S.map (fun n => (X : ℤ[X]) ^ n - 1)).prod ≠ 0 := by
  induction S using Multiset.induction with
  | empty => simp
  | cons a S ih =>
    simp only [map_cons, prod_cons]
    exact mul_ne_zero (X_pow_sub_one_ne_zero (hS a (mem_cons_self a S)))
      (ih (fun s hs => hS s (mem_cons_of_mem hs)))

private lemma nf_X_pow_sub_one {n : ℕ} (hn : 0 < n) :
    normalizedFactors ((X : ℤ[X]) ^ n - 1) =
    (Nat.divisors n).val.map (fun d => cyclotomic d ℤ) := by
  have heq : (X : ℤ[X]) ^ n - 1 =
      ((Nat.divisors n).val.map (fun d => cyclotomic d ℤ)).prod := by
    have := prod_cyclotomic_eq_X_pow_sub_one hn ℤ; rw [Finset.prod] at this; exact this.symm
  rw [heq, normalizedFactors_prod_eq]
  · simp [Monic.normalize_eq_self (cyclotomic.monic _ ℤ)]
  · intro a ha; obtain ⟨d, hd, rfl⟩ := mem_map.mp ha
    exact cyclotomic.irreducible (Nat.pos_of_mem_divisors hd)

private lemma count_cyc_in_prod_nf (S : Multiset ℕ) (hS : ∀ s ∈ S, 0 < s) (m : ℕ) :
    Multiset.count (cyclotomic m ℤ)
      (normalizedFactors ((S.map (fun n => (X : ℤ[X]) ^ n - 1)).prod)) =
    Multiset.countP (m ∣ ·) S := by
  induction S using Multiset.induction with
  | empty => simp
  | cons a S ih =>
    have ha := hS a (mem_cons_self a S)
    have hS' : ∀ s ∈ S, 0 < s := fun s hs => hS s (mem_cons_of_mem hs)
    simp only [map_cons, prod_cons]
    rw [normalizedFactors_mul (X_pow_sub_one_ne_zero ha) (prod_map_ne_zero hS'),
        Multiset.count_add, ih hS', nf_X_pow_sub_one ha,
        Multiset.count_map_eq_count' _ _ (cyclotomic_injective (R := ℤ)),
        Multiset.count_eq_of_nodup (Nat.divisors a).nodup, countP_cons]
    simp [Nat.mem_divisors, show a ≠ 0 from by omega, Nat.add_comm]

private lemma countP_dvd_eq_count_add {S : Multiset ℕ} (hS : ∀ s ∈ S, 0 < s)
    {m : ℕ} (hm : 0 < m) :
    Multiset.countP (m ∣ ·) S =
    Multiset.count m S + Multiset.countP (fun x => m ∣ x ∧ m < x) S := by
  induction S using Multiset.induction with
  | empty => simp
  | cons a S ih =>
    have ha := hS a (mem_cons_self a S)
    have hS' : ∀ s ∈ S, 0 < s := fun s hs => hS s (mem_cons_of_mem hs)
    have ih' := ih hS'
    simp only [countP_cons, Multiset.count_cons]
    suffices (if m ∣ a then 1 else 0) =
        (if m = a then 1 else (0 : ℕ)) + (if m ∣ a ∧ m < a then 1 else 0) by omega
    by_cases hdvd : m ∣ a
    · by_cases heq : m = a
      · subst heq; simp
      · have hlt : m < a := by
          obtain ⟨j, rfl⟩ := hdvd
          have hj0 : 0 < j := by nlinarith
          have hj1 : j ≠ 1 := fun h => heq (by rw [h, Nat.mul_one])
          have hj2 : j ≥ 2 := by omega
          nlinarith
        simp [hdvd, heq, hlt]
    · simp [hdvd, show m ≠ a from fun h => hdvd (h ▸ dvd_refl a)]

private lemma countP_dvd_determines {S T : Multiset ℕ}
    (hS : ∀ s ∈ S, 0 < s) (hT : ∀ t ∈ T, 0 < t)
    (h : ∀ m, Multiset.countP (m ∣ ·) S = Multiset.countP (m ∣ ·) T) : S = T := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Multiset.count_eq_zero.mpr (fun hc => (hS 0 hc).ne rfl),
         Multiset.count_eq_zero.mpr (fun hc => (hT 0 hc).ne rfl)]
  by_contra hne
  set bad := (S.toFinset ∪ T.toFinset).filter
    (fun m => Multiset.count m S ≠ Multiset.count m T)
  have hn_bad : n ∈ bad := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr ?_, hne⟩
    rcases Decidable.em (n ∈ S) with h1 | h1
    · exact Or.inl (Multiset.mem_toFinset.mpr h1)
    · rcases Decidable.em (n ∈ T) with h2 | h2
      · exact Or.inr (Multiset.mem_toFinset.mpr h2)
      · exact absurd (by rw [Multiset.count_eq_zero.mpr h1,
                              Multiset.count_eq_zero.mpr h2]) hne
  set m₀ := bad.max' ⟨n, hn_bad⟩
  have hm₀_bad : m₀ ∈ bad := Finset.max'_mem bad ⟨n, hn_bad⟩
  have hm₀_ne : Multiset.count m₀ S ≠ Multiset.count m₀ T :=
    (Finset.mem_filter.mp hm₀_bad).2
  have hm₀_pos : 0 < m₀ := by
    have h1 := Finset.mem_union.mp (Finset.mem_filter.mp hm₀_bad).1
    rcases h1 with h1 | h1
    · exact hS m₀ (Multiset.mem_toFinset.mp h1)
    · exact hT m₀ (Multiset.mem_toFinset.mp h1)
  have hgt : ∀ k, m₀ < k → Multiset.count k S = Multiset.count k T := by
    intro k hk
    by_contra hk_ne
    have hk_bad : k ∈ bad := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr ?_, hk_ne⟩
      rcases Decidable.em (k ∈ S) with h1 | h1
      · exact Or.inl (Multiset.mem_toFinset.mpr h1)
      · rcases Decidable.em (k ∈ T) with h2 | h2
        · exact Or.inr (Multiset.mem_toFinset.mpr h2)
        · exact absurd (by rw [Multiset.count_eq_zero.mpr h1,
                                Multiset.count_eq_zero.mpr h2]) hk_ne
    exact absurd (Finset.le_max' bad k hk_bad) (by omega)
  apply hm₀_ne
  have hS_split := @countP_dvd_eq_count_add S hS m₀ hm₀_pos
  have hT_split := @countP_dvd_eq_count_add T hT m₀ hm₀_pos
  have htail : Multiset.countP (fun x => m₀ ∣ x ∧ m₀ < x) S =
               Multiset.countP (fun x => m₀ ∣ x ∧ m₀ < x) T := by
    have hfilt : S.filter (m₀ < ·) = T.filter (m₀ < ·) := by
      ext k; simp only [Multiset.count_filter]
      split_ifs with hk
      · exact hgt k hk
      · rfl
    have conv_eq : ∀ (U : Multiset ℕ),
        Multiset.countP (fun x => m₀ ∣ x ∧ m₀ < x) U =
        Multiset.countP (m₀ ∣ ·) (U.filter (m₀ < ·)) := fun U => by
      simp [Multiset.countP_filter]
    rw [conv_eq S, conv_eq T, hfilt]
  linarith [h m₀, hS_split, hT_split, htail]

private lemma disjoint_sum_eq_implies_eq {A D A' D' : Multiset ℕ}
    (hAD : ∀ a ∈ A, ∀ d ∈ D, a ≠ d)
    (hA'D' : ∀ a ∈ A', ∀ d ∈ D', a ≠ d)
    (hsum : D + A' = D' + A) : A = A' ∧ D = D' := by
  have hcount : ∀ m, Multiset.count m D + Multiset.count m A' =
      Multiset.count m D' + Multiset.count m A := by
    intro m; have := congr_arg (Multiset.count m) hsum
    simp only [Multiset.count_add] at this; linarith
  have hA_eq : A = A' := by
    ext m; have hm := hcount m
    by_cases hA : Multiset.count m A > 0
    · have hmD : Multiset.count m D = 0 :=
        Multiset.count_eq_zero.mpr (fun hd => hAD m (Multiset.count_pos.mp hA) m hd rfl)
      have hA'_pos : 0 < Multiset.count m A' := by omega
      have hmD' : Multiset.count m D' = 0 :=
        Multiset.count_eq_zero.mpr (fun hd' => hA'D' m (Multiset.count_pos.mp hA'_pos) m hd' rfl)
      omega
    · by_cases hD : Multiset.count m D > 0
      · have hmA : Multiset.count m A = 0 :=
          Multiset.count_eq_zero.mpr (fun ha => hAD m ha m (Multiset.count_pos.mp hD) rfl)
        have hD'_pos : 0 < Multiset.count m D' := by omega
        have hmA' : Multiset.count m A' = 0 :=
          Multiset.count_eq_zero.mpr (fun ha' => hA'D' m ha' m (Multiset.count_pos.mp hD'_pos) rfl)
        omega
      · have hmA : Multiset.count m A = 0 := by omega
        have hmD : Multiset.count m D = 0 := by omega
        by_contra hne
        have hpos : Multiset.count m A' > 0 ∨ Multiset.count m D' > 0 := by omega
        rcases hpos with hA' | hD'
        · have := Multiset.count_eq_zero.mpr
            (fun hd' => hA'D' m (Multiset.count_pos.mp hA') m hd' rfl)
          omega
        · have := Multiset.count_eq_zero.mpr
            (fun ha' => hA'D' m ha' m (Multiset.count_pos.mp hD') rfl)
          omega
  have hD_eq : D = D' := by
    ext m; have hm := hcount m
    have := congr_arg (Multiset.count m) hA_eq; omega
  exact ⟨hA_eq, hD_eq⟩

namespace Polynomial

/-- For multisets of positive integers with `A`, `D` and `A'`, `D'` disjoint, equality of the
products of `X ^ n - 1` over `D + A'` and `D' + A` implies `A = A'` and `D = D'`. -/
theorem eq_and_eq_of_prod_X_pow_sub_one_mul_eq (A D A' D' : Multiset ℕ)
    (hA : ∀ a ∈ A, 0 < a) (hD : ∀ d ∈ D, 0 < d)
    (hA' : ∀ a ∈ A', 0 < a) (hD' : ∀ d ∈ D', 0 < d)
    (hAD : ∀ a ∈ A, ∀ d ∈ D, a ≠ d)
    (hA'D' : ∀ a ∈ A', ∀ d ∈ D', a ≠ d)
    (heq : (D.map (fun n => (X : ℤ[X]) ^ n - 1)).prod *
           (A'.map (fun n => (X : ℤ[X]) ^ n - 1)).prod =
           (D'.map (fun n => (X : ℤ[X]) ^ n - 1)).prod *
           (A.map (fun n => (X : ℤ[X]) ^ n - 1)).prod) :
    A = A' ∧ D = D' := by
  have hne_l : (D.map (fun n => (X : ℤ[X]) ^ n - 1)).prod ≠ 0 := prod_map_ne_zero hD
  have hne_r : (A'.map (fun n => (X : ℤ[X]) ^ n - 1)).prod ≠ 0 := prod_map_ne_zero hA'
  have hne_l' : (D'.map (fun n => (X : ℤ[X]) ^ n - 1)).prod ≠ 0 := prod_map_ne_zero hD'
  have hne_r' : (A.map (fun n => (X : ℤ[X]) ^ n - 1)).prod ≠ 0 := prod_map_ne_zero hA
  have hnf := congr_arg normalizedFactors heq
  rw [normalizedFactors_mul hne_l hne_r, normalizedFactors_mul hne_l' hne_r'] at hnf
  have hcountP : ∀ m, Multiset.countP (m ∣ ·) D + Multiset.countP (m ∣ ·) A' =
      Multiset.countP (m ∣ ·) D' + Multiset.countP (m ∣ ·) A := by
    intro m
    have := congr_arg (Multiset.count (cyclotomic m ℤ)) hnf
    simp only [Multiset.count_add] at this
    rw [count_cyc_in_prod_nf D hD m, count_cyc_in_prod_nf A' hA' m,
        count_cyc_in_prod_nf D' hD' m, count_cyc_in_prod_nf A hA m] at this
    linarith
  have hDA : ∀ s ∈ D + A', 0 < s := by
    intro s hs; rw [Multiset.mem_add] at hs; exact hs.elim (hD s) (hA' s)
  have hD'A : ∀ s ∈ D' + A, 0 < s := by
    intro s hs; rw [Multiset.mem_add] at hs; exact hs.elim (hD' s) (hA s)
  have hcountP' : ∀ m, Multiset.countP (m ∣ ·) (D + A') =
      Multiset.countP (m ∣ ·) (D' + A) := by
    intro m
    simp only [Multiset.countP_add]
    linarith [hcountP m]
  have hsum : D + A' = D' + A := countP_dvd_determines hDA hD'A hcountP'
  exact disjoint_sum_eq_implies_eq hAD hA'D' hsum

end Polynomial
