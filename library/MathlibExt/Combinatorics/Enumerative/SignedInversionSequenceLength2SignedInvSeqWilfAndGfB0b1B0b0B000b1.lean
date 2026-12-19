/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2TwoFactorial


/-!
# Signed inversion sequences in class C4

The four forbidden-pattern sets in class C4 have equal counts, with twice the factorial
for positive lengths. The first count follows from the six-pattern count of Theorem 17;
the other counts use inversion digits and a Boolean choice.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C4).
-/

namespace MetaMathlibExt

open Nat PowerSeries

private abbrev c4First : Finset SignedPattern2 :=
  {⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, false, true⟩}

private abbrev c4Rest (k : Fin 3) : Finset SignedPattern2 :=
  if k = 0 then
    {⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩, ⟨.eq, false, true⟩}
  else if k = 1 then
    {⟨.lt, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, false, true⟩, ⟨.eq, false, true⟩}
  else
    {⟨.eq, true, false⟩, ⟨.lt, true, false⟩, ⟨.lt, false, true⟩, ⟨.eq, false, true⟩}

/-- If `(e 0).1 = 0`, `0 < i` and `(e i).1 ≠ 0`, then positions `0 < i` give an occurrence of
`⟨.lt, (e 0).2, (e i).2⟩`, so `e` cannot avoid every pattern of a set `S` containing it. -/
private theorem false_of_avoids_lt_pattern_from_zero {n : ℕ} {e : Fin (n + 1) → ℕ × Bool}
    {S : Finset SignedPattern2} (h0 : (e 0).1 = 0) (ha : ∀ p ∈ S, ¬ SignedInvSeqContains e p)
    {i : Fin (n + 1)} (hi : 0 < i) (hz : (e i).1 ≠ 0)
    (hS : (⟨.lt, (e 0).2, (e i).2⟩ : SignedPattern2) ∈ S) : False :=
  ha _ hS ⟨0, i, hi, by rw [compare_lt_iff_lt, h0]; omega, rfl, rfl⟩

private theorem barred_zero {n : ℕ} (e : Fin (n + 1) → ℕ × Bool)
    (hb : ∀ i, (e i).1 ≤ i)
    (ha : ∀ p ∈ c4First, ¬ SignedInvSeqContains e p)
    (i : Fin (n + 1)) (hi : (e i).2 = true) : (e i).1 = 0 := by
  have h0 : (e 0).1 = 0 := Nat.le_zero.mp (hb 0)
  by_cases h : i = 0
  · simpa [h] using h0
  have hlt : (0 : Fin (n + 1)) < i := by exact Fin.pos_iff_ne_zero.mpr h
  by_contra hz
  cases hs : (e 0).2 <;>
    exact false_of_avoids_lt_pattern_from_zero h0 ha hlt hz (by simp [c4First, hs, hi])

private theorem first_count (n : ℕ) : signedInvAvoidCount c4First (n + 1) = 2 * (n + 1)! := by
  let S : Finset SignedPattern2 :=
    {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.lt, true, true⟩,
      ⟨.eq, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, false, true⟩}
  have he : signedInvAvoidCount c4First (n + 1) = signedInvAvoidCount S (n + 1) := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro e
    apply and_congr_right
    intro hb
    constructor
    · intro ha p hp
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · rintro ⟨i, j, _, hc, hi, _⟩
        have hz := barred_zero e hb ha i hi
        rw [compare_gt_iff_gt, hz] at hc
        omega
      · rintro ⟨i, j, _, hc, hi, _⟩
        have hz := barred_zero e hb ha i hi
        rw [compare_gt_iff_gt, hz] at hc
        omega
      all_goals exact ha _ (by simp [c4First])
    · intro ha p hp
      exact ha p (by simp only [c4First, Finset.mem_insert, Finset.mem_singleton] at hp
                     simp only [S, Finset.mem_insert, Finset.mem_singleton]
                     tauto)
  exact he.trans (signedInvAvoidCount_eq_two_mul_factorial (n + 1) (by omega)).1

private def c4Tag {n : ℕ} (k : Fin 3) (b : Bool) (i : Fin (n + 1)) (x : ℕ) : Bool :=
  b && if k = 0 then decide (i = 0) else if k = 1 then decide (x = 0) else true

/-- If `(e 0).1 = 0` and `0 < i`, then positions `0 < i` give an occurrence of
`⟨.lt, (e 0).2, (e i).2⟩` or of `⟨.eq, (e 0).2, (e i).2⟩`, so `e` cannot avoid every pattern of a
set `S` containing both. -/
private theorem false_of_avoids_lt_eq_patterns_from_zero {n : ℕ} {e : Fin (n + 1) → ℕ × Bool}
    {S : Finset SignedPattern2} (h0 : (e 0).1 = 0) (ha : ∀ p ∈ S, ¬ SignedInvSeqContains e p)
    {i : Fin (n + 1)} (hi : 0 < i) (hlt : (⟨.lt, (e 0).2, (e i).2⟩ : SignedPattern2) ∈ S)
    (heq : (⟨.eq, (e 0).2, (e i).2⟩ : SignedPattern2) ∈ S) : False := by
  by_cases hz : (e i).1 = 0
  · exact ha _ heq ⟨0, i, hi, by simp [h0, hz], rfl, rfl⟩
  · exact false_of_avoids_lt_pattern_from_zero h0 ha hi hz hlt

private theorem rest_signs {n : ℕ} (k : Fin 3) (e : Fin (n + 1) → ℕ × Bool)
    (hb : ∀ i, (e i).1 ≤ i) :
    (∀ p ∈ c4Rest k, ¬ SignedInvSeqContains e p) ↔
      ∀ i, (e i).2 = c4Tag k (e 0).2 i (e i).1 := by
  have h0 : (e 0).1 = 0 := Nat.le_zero.mp (hb 0)
  fin_cases k
  all_goals simp only [c4Rest, c4Tag, Fin.isValue]
  · constructor
    · intro ha i
      by_cases hi : i = 0
      · simp [hi]
      have hlt : (0 : Fin (n + 1)) < i := Fin.pos_iff_ne_zero.mpr hi
      have hn : (e i).2 = false := by
        cases hs : (e i).2
        · rfl
        · cases ht : (e 0).2 <;>
            exact (false_of_avoids_lt_eq_patterns_from_zero h0 ha hlt
              (by simp [ht, hs]) (by simp [ht, hs])).elim
      simp [hi, hn]
    · intro hs p hp
      simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      all_goals
        rintro ⟨i, j, hij, _, _, hj⟩
        have hj0 : j ≠ 0 := by exact ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)
        simp [hs j, hj0] at hj
  · constructor
    · intro ha i
      by_cases hi : i = 0
      · simp [hi, h0]
      have hlt : (0 : Fin (n + 1)) < i := Fin.pos_iff_ne_zero.mpr hi
      cases ht : (e 0).2 <;> cases hs : (e i).2
      · simp
      · exact (false_of_avoids_lt_eq_patterns_from_zero h0 ha hlt
          (by simp [ht, hs]) (by simp [ht, hs])).elim
      · have hz : (e i).1 ≠ 0 := by
          intro hz
          exact ha ⟨.eq, true, false⟩ (by simp)
            ⟨0, i, hlt, by simp [h0, hz], ht, hs⟩
        simp [hz]
      · have hz : (e i).1 = 0 := by
          by_contra hz
          exact false_of_avoids_lt_pattern_from_zero h0 ha hlt hz (by simp [ht, hs])
        simp [hz]
    · intro hs p hp
      simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      all_goals
        rintro ⟨i, j, hij, hc, hi, hj⟩
        first | rw [compare_lt_iff_lt] at hc | rw [compare_eq_iff_eq] at hc
        have hsi := hs i
        have hsj := hs j
        cases ht : (e 0).2 <;>
          simp only [ht, Bool.false_and, Bool.true_and] at hsi hsj
        all_goals simp_all
  · constructor
    · intro ha i
      by_cases hi : i = 0
      · simp [hi]
      have hlt : (0 : Fin (n + 1)) < i := Fin.pos_iff_ne_zero.mpr hi
      cases ht : (e 0).2 <;> cases hs : (e i).2
      · simp
      · exact (false_of_avoids_lt_eq_patterns_from_zero h0 ha hlt
          (by simp [ht, hs]) (by simp [ht, hs])).elim
      · exact (false_of_avoids_lt_eq_patterns_from_zero h0 ha hlt
          (by simp [ht, hs]) (by simp [ht, hs])).elim
      · simp
    · intro hs p hp
      simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      all_goals
        rintro ⟨i, j, _, _, hi, hj⟩
        simp_all

private theorem rest_count (k : Fin 3) (n : ℕ) :
    signedInvAvoidCount (c4Rest k) (n + 1) = 2 * (n + 1)! := by
  let D := (i : Fin (n + 1)) → Fin (i.val + 1)
  let A := {e : Fin (n + 1) → ℕ × Bool //
    (∀ i, (e i).1 ≤ i) ∧ ∀ p ∈ c4Rest k, ¬ SignedInvSeqContains e p}
  have ht (b : Bool) (a : D) : c4Tag (n := n) k b 0 (a 0).val = b := by
    have ha : (a (0 : Fin (n + 1))).val = 0 :=
      Nat.le_zero.mp (Nat.le_of_lt_succ (a (0 : Fin (n + 1))).isLt)
    simp [c4Tag, ha]
  let E : A ≃ Bool × D :=
    { toFun := fun e => ((e.val 0).2, fun i =>
        ⟨(e.val i).1, Nat.lt_succ_of_le (e.property.1 i)⟩)
      invFun := fun p => ⟨fun i => ((p.2 i).val, c4Tag k p.1 i (p.2 i).val),
        fun i => Nat.le_of_lt_succ (p.2 i).isLt,
        (rest_signs k _ (fun i => Nat.le_of_lt_succ (p.2 i).isLt)).mpr
          (by intro i; simp only [ht])⟩
      left_inv := fun e => Subtype.ext (funext fun i =>
        Prod.ext rfl ((rest_signs k e.val e.property.1).mp e.property.2 i).symm)
      right_inv := fun p => Prod.ext (ht p.1 p.2) (funext fun i => Fin.ext rfl) }
  rw [signedInvAvoidCount, Nat.card_congr E, Nat.card_prod, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, Fintype.card_bool, Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range fun i => i + 1, Finset.prod_range_add_one_eq_factorial]

@[expose] public section

/-- **Mansour–Safadi Theorem 3, class C4 (signed patterns 0̄1̄, 0̄0̄, 0̄0, 01̄).** A signed
inversion sequence of length $n$ is a word $e_1 \cdots e_n$ with $e_k \in \{0, \bar 0, 1, \bar 1,
\dots, k - 1, \overline{k - 1}\}$. It avoids a length-2 signed pattern $\tau_1\tau_2$ (one of $00$,
$01$, $10$, each letter possibly barred) when no $i < j$ have $|e_i|$, $|e_j|$ in the same order as
$|\tau_1|$, $|\tau_2|$ with $e_i$, $e_j$ barred exactly when $\tau_1$, $\tau_2$ are. Write
$\bar I_n(B)$ for the set of signed inversion sequences of length $n$ that avoid every pattern in
$B$. Let $B_1 = \{\bar 0\bar 1, \bar 0\bar 0, \bar 0 0, 0\bar 1\}$,
$B_2 = \{\bar 0\bar 1, \bar 0\bar 0, 0\bar 1, 0\bar 0\}$,
$B_3 = \{\bar 0\bar 1, \bar 0 0, 0\bar 1, 0\bar 0\}$ and
$B_4 = \{\bar 0 0, \bar 0 1, 0\bar 1, 0\bar 0\}$. Then
$|\bar I_n(B_1)| = |\bar I_n(B_2)| = |\bar I_n(B_3)| = |\bar I_n(B_4)|$ for every $n \ge 0$, and
$|\bar I_n(B_1)| = 2\,n!$ for every $n \ge 1$.

Together with $|\bar I_0(B)| = 1$, which holds for every $B$, this says that
$\sum_{n \ge 0} |\bar I_n(B_1)|\,x^n = 1 + 2\sum_{k \ge 1} k!\,x^k$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C4) (`integers-2026-A74-thm-3`). -/
public theorem signedInvSeq_wilf_and_gf_b0b1_b0b0_b00_0b1 :
    signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.eq, true, false⟩,
        ⟨.lt, false, true⟩} =
      signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
          ⟨.eq, false, true⟩} ∧
    signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
        ⟨.eq, false, true⟩} =
      signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, false, true⟩,
          ⟨.eq, false, true⟩} ∧
    signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, false, true⟩,
        ⟨.eq, false, true⟩} =
      signedInvAvoidCount {⟨.eq, true, false⟩, ⟨.lt, true, false⟩, ⟨.lt, false, true⟩,
          ⟨.eq, false, true⟩} ∧
    ∀ n, signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.eq, true, false⟩,
        ⟨.lt, false, true⟩} (n + 1) = 2 * (n + 1)! := by
  have h (k : Fin 3) : signedInvAvoidCount c4First = signedInvAvoidCount (c4Rest k) := by
    funext n
    cases n with
    | zero => simp only [signedInvAvoidCount_zero]
    | succ n => exact (first_count n).trans (rest_count k n).symm
  exact ⟨h 0, (h 0).symm.trans (h 1), (h 1).symm.trans (h 2), first_count⟩

end

end MetaMathlibExt
