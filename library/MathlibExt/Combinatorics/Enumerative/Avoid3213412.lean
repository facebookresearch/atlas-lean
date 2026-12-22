/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Avoid2313124
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

/-!
# Permutations avoiding 321 and 3412

For `n ≥ 1`, the permutations of `Fin n` with neither a `321` nor a `3412` subsequence are
counted by the Fibonacci number `F_{2n-1}`; for `n ≥ 2`, those with `0` in the first position
and those with `0` in the second position are each counted by `F_{2n-3}`.

## Implementation notes

The count is split by the position of the entry `0`, as in the source. Putting the value `0`,
or the value `1`, in front of an avoider of length `n - 1` whose values are relabelled
increasingly around it (`Equiv.Perm.decomposeFin'Symm`) gives exactly the avoiders of length `n`
that start with that value, since an occurrence of `321` or `3412` needs two smaller entries
after its first entry. Inverting a permutation keeps both patterns, and turns the avoiders that
start with `1` into those with `0` in the second position. An avoider with `0` in neither of the
first two positions starts with `1`: otherwise the first one or two entries, with the entry `0`
and possibly the entry `1`, form a `321` or a `3412`. These avoiders correspond to the avoiders
of length `n - 1` that do not start with `0`, so the counts `g_n` satisfy
`g_n = 3 g_{n-1} - g_{n-2}` for `n ≥ 3`. The base cases and the induction on this recurrence
follow the proof of `card_avoid_321_4123` in `MathlibExt.Combinatorics.Enumerative.Avoid3214123`.

## References

* [J. B. Gil, F. H. Xu and W. Y. Zhu, *Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
  Permutations* (Proposition 7 and the first clause of Proposition 8,
  pp. 10–11)][gil2025oddfibonacci].
-/

set_option autoImplicit false

namespace MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

open Equiv.Perm

-- Occurrences of `3412`: four increasing positions whose last two values are increasing and
-- below the first two, which are increasing too. This repeats the private `has3412_iff` of
-- `MathlibExt.Combinatorics.Enumerative.OddFibonacciIndecomposableNcnnEquivAvoid3213412`.
private theorem hasPattern_pat3412_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    HasPattern σ pat3412 ↔
      ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ σ c < σ d ∧ σ d < σ a ∧ σ a < σ b := by
  constructor
  · rintro ⟨e, he, h⟩
    exact ⟨e 0, e 1, e 2, e 3, he 0 1 (by decide), he 1 2 (by decide), he 2 3 (by decide),
      (h 2 3).2 (by decide), (h 3 0).2 (by decide), (h 0 1).2 (by decide)⟩
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hcd', hda, hab'⟩
    refine ⟨![a, b, c, d], Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i <;> assumption),
      fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [pat3412] <;> omega

private abbrev IsAvoider {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat3412

private abbrev Avoiders (n : ℕ) := {σ : Equiv.Perm (Fin n) // IsAvoider σ}

-- Both patterns are their own inverses: an occurrence read through the inverse is one again.
private theorem isAvoider_symm_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsAvoider σ.symm ↔ IsAvoider σ := by
  have h321 (τ : Equiv.Perm (Fin n)) : HasPattern τ.symm pat321 → HasPattern τ pat321 := by
    simp only [hasPattern_pat321_iff]
    rintro ⟨a, b, c, hab, hbc, hcb, hba⟩
    exact ⟨τ.symm c, τ.symm b, τ.symm a, hcb, hba, by simpa using hab, by simpa using hbc⟩
  have h3412 (τ : Equiv.Perm (Fin n)) : HasPattern τ.symm pat3412 → HasPattern τ pat3412 := by
    simp only [hasPattern_pat3412_iff]
    rintro ⟨a, b, c, d, hab, hbc, hcd, hcd', hda, hab'⟩
    exact ⟨τ.symm c, τ.symm d, τ.symm a, τ.symm b, hcd', hda, hab', by simpa using hab,
      by simpa using hbc, by simpa using hcd⟩
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun h => h₁ (h321 σ.symm (by simpa using h)),
      fun h => h₂ (h3412 σ.symm (by simpa using h))⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun h => h₁ (h321 σ h), fun h => h₂ (h3412 σ h)⟩

-- Putting the value `v ≤ 1` in front keeps the avoiders, and only them: the later entries are
-- those of `τ` relabelled increasingly, and an occurrence of `321` or `3412` starting at the
-- front would need two entries below `v`.
private theorem isAvoider_decomposeFin'Symm_iff {n : ℕ} (v : Fin (n + 2)) (hv : v.val ≤ 1)
    (τ : Equiv.Perm (Fin (n + 1))) : IsAvoider (decomposeFin'Symm v τ) ↔ IsAvoider τ := by
  set σ := decomposeFin'Symm v τ
  have h0 : σ 0 = v := decomposeFin'Symm_zero v τ
  have hlt (i j : Fin (n + 1)) : σ i.succ < σ j.succ ↔ τ i < τ j := by
    simp only [σ, decomposeFin'Symm_succ, Fin.succAbove_lt_succAbove_iff]
  have hlift {k : ℕ} (π : Fin k → Fin k) : HasPattern τ π → HasPattern σ π := by
    rintro ⟨e, he, h⟩
    exact ⟨fun i => (e i).succ, fun i j hij => Fin.succ_lt_succ_iff.mpr (he i j hij),
      fun i j => (hlt _ _).trans (h i j)⟩
  have hsucc {a b : Fin (n + 2)} (hab : a < b) : ∃ b' : Fin (n + 1), b'.succ = b :=
    Fin.exists_succ_eq.mpr (Fin.pos_iff_ne_zero.mp (lt_of_le_of_lt (Fin.zero_le a) hab))
  have hfirst {a b c : Fin (n + 2)} (hba : σ b < σ a) (hcb : σ c < σ b) :
      ∃ a' : Fin (n + 1), a'.succ = a := by
    refine Fin.exists_succ_eq.mpr fun ha => ?_
    rw [ha, h0] at hba
    have := Fin.lt_def.mp hba
    have := Fin.lt_def.mp hcb
    omega
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun h => h₁ (hlift _ h), fun h => h₂ (hlift _ h)⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun h => h₁ ?_, fun h => h₂ ?_⟩
    · obtain ⟨a, b, c, hab, hbc, hcb, hba⟩ := (hasPattern_pat321_iff σ).mp h
      obtain ⟨a, rfl⟩ := hfirst hba hcb
      obtain ⟨b, rfl⟩ := hsucc hab
      obtain ⟨c, rfl⟩ := hsucc hbc
      exact (hasPattern_pat321_iff τ).mpr ⟨a, b, c, Fin.succ_lt_succ_iff.mp hab,
        Fin.succ_lt_succ_iff.mp hbc, (hlt _ _).mp hcb, (hlt _ _).mp hba⟩
    · obtain ⟨a, b, c, d, hab, hbc, hcd, hcd', hda, hab'⟩ := (hasPattern_pat3412_iff σ).mp h
      obtain ⟨a, rfl⟩ := hfirst hda hcd'
      obtain ⟨b, rfl⟩ := hsucc hab
      obtain ⟨c, rfl⟩ := hsucc hbc
      obtain ⟨d, rfl⟩ := hsucc hcd
      exact (hasPattern_pat3412_iff τ).mpr ⟨a, b, c, d, Fin.succ_lt_succ_iff.mp hab,
        Fin.succ_lt_succ_iff.mp hbc, Fin.succ_lt_succ_iff.mp hcd, (hlt _ _).mp hcd',
        (hlt _ _).mp hda, (hlt _ _).mp hab'⟩

-- The avoiders of length `n + 2` starting with `v ≤ 1`, from the avoiders one entry shorter.
private noncomputable def prependEquiv {n : ℕ} (v : Fin (n + 2)) (hv : v.val ≤ 1) :
    Avoiders (n + 1) ≃ {σ : Equiv.Perm (Fin (n + 2)) // IsAvoider σ ∧ σ 0 = v} :=
  Equiv.ofBijective
    (fun τ => ⟨decomposeFin'Symm v τ.1, (isAvoider_decomposeFin'Symm_iff v hv τ.1).mpr τ.2,
      decomposeFin'Symm_zero v τ.1⟩)
    ⟨fun τ₁ τ₂ h => Subtype.ext <| Equiv.ext fun j => by
      simpa using congrArg (fun σ : Equiv.Perm (Fin (n + 2)) => σ j.succ) (congrArg Subtype.val h),
    fun σ => by
      obtain ⟨⟨i, τ⟩, hiτ⟩ := (decomposeFin'Symm_uncurry_bijective n).2 σ.1
      change decomposeFin'Symm i τ = σ.1 at hiτ
      have hi : i = v := by rw [← σ.2.2, ← hiτ, decomposeFin'Symm_zero]
      subst hi
      exact ⟨⟨τ, (isAvoider_decomposeFin'Symm_iff i hv τ).mp (hiτ ▸ σ.2.1)⟩,
        Subtype.ext hiτ⟩⟩

private theorem prependEquiv_val {n : ℕ} (v : Fin (n + 2)) (hv : v.val ≤ 1)
    (τ : Avoiders (n + 1)) : (prependEquiv v hv τ).1 = decomposeFin'Symm v τ.1 := rfl

-- In an avoider with `0` in neither of the first two positions, the first entry is `1`:
-- otherwise the first one or two entries, with the entry `0` and possibly the entry `1`, form a
-- `321` or a `3412`.
private theorem first_eq_one {n : ℕ} {σ : Equiv.Perm (Fin (n + 2))} (hσ : IsAvoider σ)
    (h0 : σ 0 ≠ 0) (h1 : σ 1 ≠ 0) : σ 0 = 1 := by
  by_contra hne
  obtain ⟨q, hq⟩ := σ.surjective 0
  obtain ⟨r, hr⟩ := σ.surjective 1
  have hq0 : q ≠ 0 := by rintro rfl; exact h0 hq
  have hq1 : q ≠ 1 := by rintro rfl; exact h1 hq
  have hr0 : r ≠ 0 := by rintro rfl; exact hne hr
  have hqr : q ≠ r := by rintro rfl; exact zero_ne_one (hq.symm.trans hr)
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne zero_ne_one
  have hqv : (σ q).val = 0 := by rw [hq, Fin.val_zero]
  have hrv : (σ r).val = 1 := by rw [hr]; exact Fin.val_one n
  simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_one] at hq0 hq1 hr0 hqr h01 h0 h1 hne
  obtain ⟨h321, h3412⟩ := hσ
  rw [hasPattern_pat321_iff] at h321
  rw [hasPattern_pat3412_iff] at h3412
  have h1q : (1 : Fin (n + 2)) < q := Fin.lt_def.mpr (by rw [Fin.val_one]; omega)
  rcases Nat.lt_or_gt_of_ne h01 with h01 | h01
  · rcases Nat.lt_or_gt_of_ne hqr with hqr | hqr
    · exact h3412 ⟨0, 1, q, r, Fin.lt_def.mpr (by simp), h1q, Fin.lt_def.mpr hqr,
        Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr h01⟩
    · exact h321 ⟨0, r, q, Fin.lt_def.mpr (by rw [Fin.val_zero]; omega), Fin.lt_def.mpr hqr,
        Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
  · exact h321 ⟨0, 1, q, Fin.lt_def.mpr (by simp), h1q, Fin.lt_def.mpr (by omega),
      Fin.lt_def.mpr h01⟩

private theorem card_first {n : ℕ} (v : Fin (n + 2)) (hv : v.val ≤ 1) :
    Nat.card {σ : Equiv.Perm (Fin (n + 2)) // IsAvoider σ ∧ σ 0 = v} =
      Nat.card (Avoiders (n + 1)) :=
  (Nat.card_congr (prependEquiv v hv)).symm

private theorem card_second_zero (n : ℕ) :
    Nat.card {σ : Equiv.Perm (Fin (n + 2)) // IsAvoider σ ∧ σ 1 = 0} =
      Nat.card (Avoiders (n + 1)) := by
  rw [← card_first (n := n) 1 (by simp)]
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.symmEquiv _ _) fun σ => ?_)
  change IsAvoider σ ∧ σ 1 = 0 ↔ IsAvoider σ.symm ∧ σ.symm 0 = 1
  rw [isAvoider_symm_iff, Equiv.symm_apply_eq, eq_comm]

private theorem card_first_one_second_zero (n : ℕ) :
    Nat.card {σ : Equiv.Perm (Fin (n + 3)) // IsAvoider σ ∧ σ 0 = 1 ∧ σ 1 = 0} =
      Nat.card (Avoiders (n + 1)) := by
  rw [← card_first (n := n) 0 (by simp)]
  symm
  calc Nat.card {τ : Equiv.Perm (Fin (n + 2)) // IsAvoider τ ∧ τ 0 = 0}
      = Nat.card {τ : Avoiders (n + 2) // τ.1 0 = 0} :=
        Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm
    _ = Nat.card {σ : {σ : Equiv.Perm (Fin (n + 3)) // IsAvoider σ ∧ σ 0 = 1} // σ.1 1 = 0} := by
        refine Nat.card_congr (Equiv.subtypeEquiv (prependEquiv 1 (by simp)) fun τ => ?_)
        rw [prependEquiv_val, ← Fin.succ_zero_eq_one, decomposeFin'Symm_succ,
          Fin.succAbove_eq_zero_iff (Fin.succ_ne_zero 0)]
    _ = Nat.card {σ : Equiv.Perm (Fin (n + 3)) // IsAvoider σ ∧ σ 0 = 1 ∧ σ 1 = 0} :=
        Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter
          (fun σ : Equiv.Perm (Fin (n + 3)) => IsAvoider σ ∧ σ 0 = 1) fun σ => σ 1 = 0).trans
          (Equiv.subtypeEquivRight fun σ => and_assoc))

private theorem card_avoiders_recurrence (n : ℕ) :
    Nat.card (Avoiders (n + 3)) + Nat.card (Avoiders (n + 1)) =
      3 * Nat.card (Avoiders (n + 2)) := by
  have hzero : Nat.card (Avoiders (n + 3)) =
      Nat.card {σ : Equiv.Perm (Fin (n + 3)) // IsAvoider σ ∧ σ 0 = 0} +
        Nat.card {σ : Equiv.Perm (Fin (n + 3)) // IsAvoider σ ∧ ¬ σ 0 = 0} :=
    (Set.ncard_inter_add_ncard_sdiff_eq_ncard {σ | IsAvoider σ} {σ | σ 0 = 0}).symm
  have hrest : Nat.card {σ : Equiv.Perm (Fin (n + 3)) // IsAvoider σ ∧ ¬ σ 0 = 0} =
      Nat.card {σ : Equiv.Perm (Fin (n + 3)) // (IsAvoider σ ∧ ¬ σ 0 = 0) ∧ σ 1 = 0} +
        Nat.card {σ : Equiv.Perm (Fin (n + 3)) // (IsAvoider σ ∧ ¬ σ 0 = 0) ∧ ¬ σ 1 = 0} :=
    (Set.ncard_inter_add_ncard_sdiff_eq_ncard {σ | IsAvoider σ ∧ ¬ σ 0 = 0} {σ | σ 1 = 0}).symm
  have hone : Nat.card {σ : Equiv.Perm (Fin (n + 3)) // IsAvoider σ ∧ σ 0 = 1} =
      Nat.card {σ : Equiv.Perm (Fin (n + 3)) // (IsAvoider σ ∧ σ 0 = 1) ∧ σ 1 = 0} +
        Nat.card {σ : Equiv.Perm (Fin (n + 3)) // (IsAvoider σ ∧ σ 0 = 1) ∧ ¬ σ 1 = 0} :=
    (Set.ncard_inter_add_ncard_sdiff_eq_ncard {σ | IsAvoider σ ∧ σ 0 = 1} {σ | σ 1 = 0}).symm
  have hsecond : Nat.card {σ : Equiv.Perm (Fin (n + 3)) // (IsAvoider σ ∧ ¬ σ 0 = 0) ∧ σ 1 = 0} =
      Nat.card {σ : Equiv.Perm (Fin (n + 3)) // IsAvoider σ ∧ σ 1 = 0} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, fun h0 => ?_⟩, h.2⟩⟩)
    exact zero_ne_one (σ.injective (h0.trans h.2.symm))
  have hthird :
      Nat.card {σ : Equiv.Perm (Fin (n + 3)) // (IsAvoider σ ∧ ¬ σ 0 = 0) ∧ ¬ σ 1 = 0} =
        Nat.card {σ : Equiv.Perm (Fin (n + 3)) // (IsAvoider σ ∧ σ 0 = 1) ∧ ¬ σ 1 = 0} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ⟨fun h => ?_, fun h => ?_⟩)
    · exact ⟨⟨h.1.1, first_eq_one h.1.1 h.1.2 h.2⟩, h.2⟩
    · exact ⟨⟨h.1.1, by rw [h.1.2]; exact one_ne_zero⟩, h.2⟩
  have hB0 : Nat.card {σ : Equiv.Perm (Fin (n + 3)) // (IsAvoider σ ∧ σ 0 = 1) ∧ σ 1 = 0} =
      Nat.card (Avoiders (n + 1)) := by
    rw [← card_first_one_second_zero n]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun σ => and_assoc)
  have h0 : Nat.card {σ : Equiv.Perm (Fin (n + 3)) // IsAvoider σ ∧ σ 0 = 0} =
      Nat.card (Avoiders (n + 2)) := card_first (n := n + 1) 0 (by simp)
  have h1 : Nat.card {σ : Equiv.Perm (Fin (n + 3)) // IsAvoider σ ∧ σ 0 = 1} =
      Nat.card (Avoiders (n + 2)) := card_first (n := n + 1) 1 (by simp)
  have h2 : Nat.card {σ : Equiv.Perm (Fin (n + 3)) // IsAvoider σ ∧ σ 1 = 0} =
      Nat.card (Avoiders (n + 2)) := card_second_zero (n + 1)
  omega

-- All permutations of fewer than three entries avoid both patterns.
private theorem card_avoiders_small (n : ℕ) (hn : n < 3) :
    Nat.card (Avoiders n) = n.factorial := by
  have avoids {k : ℕ} (hk : n < k) (σ : Equiv.Perm (Fin n)) (π : Fin k → Fin k) :
      ¬ HasPattern σ π := by
    rw [hasPattern_iff_exists_orderEmbedding]
    rintro ⟨e, -⟩
    have h := Nat.card_le_card_of_injective e e.injective
    simp only [Nat.card_fin] at h
    omega
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun σ => ⟨avoids hn σ _, avoids (by omega) σ _⟩),
    Nat.card_perm, Nat.card_fin]

private theorem card_avoiders_fib (n : ℕ) :
    Nat.card (Avoiders (n + 1)) = Nat.fib (2 * n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [card_avoiders_small 1 (by decide)]; decide
  | one => rw [card_avoiders_small 2 (by decide)]; decide
  | more n h₁ h₂ =>
    have e₂ : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
    have e₃ : 2 * (n + 2) + 1 = 2 * n + 5 := by omega
    rw [e₂] at h₂
    change Nat.card (Avoiders (n + 2)) = Nat.fib (2 * n + 3) at h₂
    change Nat.card (Avoiders (n + 3)) = Nat.fib (2 * (n + 2) + 1)
    rw [e₃]
    have hr := card_avoiders_recurrence n
    rw [h₁, h₂] at hr
    have hf₂ : Nat.fib (2 * n + 3) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) :=
      Nat.fib_add_two
    have hf₃ : Nat.fib (2 * n + 4) = Nat.fib (2 * n + 2) + Nat.fib (2 * n + 3) :=
      Nat.fib_add_two
    have hf₄ : Nat.fib (2 * n + 5) = Nat.fib (2 * n + 3) + Nat.fib (2 * n + 4) :=
      Nat.fib_add_two
    omega

/-- **$(321, 3412)$-avoiding permutations are counted by odd-indexed Fibonacci numbers.** For
every $n \ge 1$, the number of permutations of $\{0, 1, \dots, n-1\}$ that avoid both patterns
$321$ and $3412$, that is, contain neither of them, is the Fibonacci number $F_{2n-1}$, where
$F_0 = 0$ and $F_1 = 1$.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", Proposition 7. -/
public theorem card_avoid_321_3412 (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {σ : Equiv.Perm (Fin n) //
      ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat3412} =
      Nat.fib (2 * n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa only [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using card_avoiders_fib m

/-- **Smallest entry in the first two positions of $(321, 3412)$-avoiding permutations.** Let
$n \ge 2$. Among the permutations $\sigma$ of $\{0, 1, \dots, n-1\}$ that avoid both patterns
$321$ and $3412$, that is, contain neither of them, the number with $\sigma(0) = 0$ and the
number with $\sigma(1) = 0$ are both equal to the Fibonacci number $F_{2n-3}$, where $F_0 = 0$
and $F_1 = 1$.

In the source's indexing from $1$, these are the permutations with $\sigma(1) = 1$ and with
$\sigma(2) = 1$.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", Proposition 8. -/
public theorem card_avoid_321_3412_pos_zero_le (n : ℕ)
    (hn : 2 ≤ n) :
    Nat.card {σ : Equiv.Perm (Fin n) //
      ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat3412 ∧
        σ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩} =
      Nat.fib (2 * n - 3) ∧
    Nat.card {σ : Equiv.Perm (Fin n) //
      ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat3412 ∧
        σ ⟨1, hn⟩ = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩} =
      Nat.fib (2 * n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hfib : Nat.card (Avoiders (m + 1)) = Nat.fib (2 * (m + 2) - 3) := by
    rw [card_avoiders_fib m, show 2 * (m + 2) - 3 = 2 * m + 1 by omega]
  have hzero : (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ : Fin (m + 2)) = 0 := Fin.ext (by simp)
  have hone : (⟨1, hn⟩ : Fin (m + 2)) = 1 := Fin.ext (by simp)
  constructor
  · rw [← hfib, ← card_first (n := m) 0 (by simp)]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun σ => by rw [hzero, and_assoc])
  · rw [← hfib, ← card_second_zero m]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun σ => by rw [hzero, hone, and_assoc])

end MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted
