/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Words.KeywordGraphDistance
public import MathlibExt.Combinatorics.Words.KeywordGraphSymmetries
public import MathlibExt.Combinatorics.Words.KeywordSimpleMapComm
public import MathlibExt.NumberTheory.Recurrences.MStepFibonacciPartialSums
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Keyword substitutions on binary words and partial sums of `m`-step Fibonacci numbers

This file proves the main structural and enumerative results of Bates, Morrison, Rogers,
Serafini, and Sood for keyword substitution equivalence classes on binary words:

* `MetaMathlibExt.even_count_min_of_keywordActsCompletely` (Lemma 8): parity of the smallest index
  in a non-commuting complete list bracketed by a smaller index.
* `MetaMathlibExt.keywordEquiv_append_iff` (Lemma 6): stability of keyword equivalence under left
  and right word concatenation.
* `MetaMathlibExt.card_quot_keywordEquiv_eq_sum_mStepFibonacci` (Theorem 1): the number of
  equivalence classes on length-`n` binary words equals the `n`-th partial sum of `m`-step
  Fibonacci numbers (for `m, n ≥ 1`).
* `MetaMathlibExt.card_singleton_classes_eq_iff` (Proposition 10): two keywords of length `m + 1`
  have equally many singleton classes at every length `n` if and only if they have the same
  prefix-suffix overlap lengths up to letterwise negation.

## References

* Erik Bates, Blan Morrison, Mason Rogers, Arianna Serafini and Anav Sood,
  *A New Combinatorial Interpretation of Partial Sums of m-Step Fibonacci Numbers*,
  Journal of Integer Sequences 28 (2025), Article 25.6.6 (arXiv `2503.11055v1`).
-/

namespace MetaMathlibExt

@[expose] public section

namespace KeywordSubstitutionClassesComplete

variable {m n : ℕ}

/-! ### Basic properties of `keywordSimpleMap`, `keywordListApply`, and `KeywordEquiv` -/

private theorem applicable_of_simpleMap_ne (a : Fin (m + 1) → Bool) (i : ℕ) (u : Fin n → Bool)
    (h : keywordSimpleMap a i u ≠ u) : KeywordApplicable a i u := by
  by_contra hna
  exact h (keywordSimpleMap_of_not_applicable a i u hna)

private theorem simpleMap_ne_of_applicable (a : Fin (m + 1) → Bool) (i : ℕ) (u : Fin n → Bool)
    (h : KeywordApplicable a i u) : keywordSimpleMap a i u ≠ u := by
  intro heq
  have hi : i < n := by obtain ⟨h1, _⟩ := h; omega
  have hval := congrFun heq ⟨i, hi⟩
  rw [keywordSimpleMap_apply_of_applicable a i u h, ite_eq_left (by simp)] at hval
  exact Bool.not_ne_self (u ⟨i, hi⟩) hval

private theorem simpleMap_ne_iff_applicable (a : Fin (m + 1) → Bool) (i : ℕ) (u : Fin n → Bool) :
    keywordSimpleMap a i u ≠ u ↔ KeywordApplicable a i u :=
  ⟨applicable_of_simpleMap_ne a i u, simpleMap_ne_of_applicable a i u⟩

private theorem simpleMap_apply_outside (a : Fin (m + 1) → Bool) (i : ℕ) (u : Fin n → Bool)
    (k : Fin n) (hk : ¬ (i ≤ k.val ∧ k.val ≤ i + m)) : keywordSimpleMap a i u k = u k := by
  by_cases ha : KeywordApplicable a i u
  · rw [keywordSimpleMap_apply_of_applicable a i u ha, ite_eq_right hk]
  · rw [keywordSimpleMap_of_not_applicable a i u ha]

private theorem applicable_simpleMap_self (a : Fin (m + 1) → Bool) (i : ℕ) (u : Fin n → Bool)
    (h : KeywordApplicable a i u) : KeywordApplicable a i (keywordSimpleMap a i u) := by
  obtain ⟨hin, hw⟩ := h
  refine ⟨hin, ?_⟩
  rcases hw with hw | hw
  · right
    intro t
    have hmem : i ≤ (⟨i + t, by have := t.isLt; omega⟩ : Fin n).val ∧
        (⟨i + t, by have := t.isLt; omega⟩ : Fin n).val ≤ i + m := by
      dsimp only; have := t.isLt; omega
    rw [keywordSimpleMap_apply_of_applicable a i u ⟨hin, Or.inl hw⟩, ite_eq_left hmem, hw t]
  · left
    intro t
    have hmem : i ≤ (⟨i + t, by have := t.isLt; omega⟩ : Fin n).val ∧
        (⟨i + t, by have := t.isLt; omega⟩ : Fin n).val ≤ i + m := by
      dsimp only; have := t.isLt; omega
    rw [keywordSimpleMap_apply_of_applicable a i u ⟨hin, Or.inr hw⟩, ite_eq_left hmem, hw t,
      Bool.not_not]

private theorem simpleMap_involutive (a : Fin (m + 1) → Bool) (i : ℕ) (u : Fin n → Bool) :
    keywordSimpleMap a i (keywordSimpleMap a i u) = u := by
  by_cases ha : KeywordApplicable a i u
  · funext k
    rw [keywordSimpleMap_apply_of_applicable a i _ (applicable_simpleMap_self a i u ha),
      keywordSimpleMap_apply_of_applicable a i u ha]
    split_ifs <;> simp
  · rw [keywordSimpleMap_of_not_applicable a i u ha, keywordSimpleMap_of_not_applicable a i u ha]

private theorem keywordListApply_append (a : Fin (m + 1) → Bool) (l₁ l₂ : List ℕ)
    (u : Fin n → Bool) :
    keywordListApply a (l₁ ++ l₂) u = keywordListApply a l₂ (keywordListApply a l₁ u) := by
  induction l₁ generalizing u with
  | nil => rfl
  | cons j t ih => exact ih (keywordSimpleMap a j u)

private theorem keywordActsCompletely_append (a : Fin (m + 1) → Bool) (l₁ l₂ : List ℕ)
    (u : Fin n → Bool) :
    KeywordActsCompletely a (l₁ ++ l₂) u ↔
      KeywordActsCompletely a l₁ u ∧ KeywordActsCompletely a l₂ (keywordListApply a l₁ u) := by
  induction l₁ generalizing u with
  | nil => simp [KeywordActsCompletely, keywordListApply]
  | cons j t ih =>
    simp only [List.cons_append, KeywordActsCompletely, keywordListApply, ih, and_assoc]

private theorem keywordEquiv_of_listApply (a : Fin (m + 1) → Bool) (l : List ℕ)
    (u : Fin n → Bool) : KeywordEquiv a u (keywordListApply a l u) := by
  induction l generalizing u with
  | nil => exact Relation.ReflTransGen.refl
  | cons j t ih =>
    exact Relation.ReflTransGen.head ⟨j, rfl⟩ (ih (keywordSimpleMap a j u))

private theorem exists_listApply_of_keywordEquiv (a : Fin (m + 1) → Bool) {u v : Fin n → Bool}
    (h : KeywordEquiv a u v) : ∃ l : List ℕ, keywordListApply a l u = v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], rfl⟩
  | head hstep _ ih =>
    obtain ⟨i, rfl⟩ := hstep
    obtain ⟨l, hl⟩ := ih
    exact ⟨i :: l, hl⟩

private theorem keywordEquiv_symm (a : Fin (m + 1) → Bool) {u v : Fin n → Bool}
    (h : KeywordEquiv a u v) : KeywordEquiv a v u := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | head hstep _ ih =>
    obtain ⟨i, rfl⟩ := hstep
    exact Relation.ReflTransGen.tail ih ⟨i, simpleMap_involutive a i _⟩

private theorem keywordEquiv_trans (a : Fin (m + 1) → Bool) {u v w : Fin n → Bool}
    (h1 : KeywordEquiv a u v) (h2 : KeywordEquiv a v w) : KeywordEquiv a u w :=
  Relation.ReflTransGen.trans h1 h2

private theorem keywordListApply_outside (a : Fin (m + 1) → Bool) (l : List ℕ) (u : Fin n → Bool)
    (k : Fin n) (hk : ∀ j ∈ l, ¬ (j ≤ k.val ∧ k.val ≤ j + m)) :
    keywordListApply a l u k = u k := by
  induction l generalizing u with
  | nil => rfl
  | cons j t ih =>
    rw [keywordListApply, ih _ (fun r hr => hk r (List.mem_cons_of_mem j hr)),
      simpleMap_apply_outside a j u k (hk j List.mem_cons_self)]

private theorem keywordListApply_comm_of_each_comm (a : Fin (m + 1) → Bool) (i : ℕ) (l : List ℕ)
    (h : ∀ j ∈ l, ∀ u : Fin n → Bool,
      keywordSimpleMap a i (keywordSimpleMap a j u) =
        keywordSimpleMap a j (keywordSimpleMap a i u))
    (u : Fin n → Bool) :
    keywordSimpleMap a i (keywordListApply a l u) =
      keywordListApply a l (keywordSimpleMap a i u) := by
  induction l generalizing u with
  | nil => rfl
  | cons j t ih =>
    simp only [keywordListApply]
    rw [ih (fun r hr => h r (List.mem_cons_of_mem j hr)), h j List.mem_cons_self]

/-- Parity of flips at a position `k` that lies in the window of `j` and no other element of `l`. -/
private theorem bit_at_unique_window (a : Fin (m + 1) → Bool) (l : List ℕ) (u : Fin n → Bool)
    (hacts : KeywordActsCompletely a l u) (j : ℕ) (k : Fin n)
    (hjk : j ≤ k.val ∧ k.val ≤ j + m)
    (hother : ∀ r ∈ l, r ≠ j → ¬ (r ≤ k.val ∧ k.val ≤ r + m)) :
    keywordListApply a l u k = xor (l.count j % 2 == 1) (u k) := by
  induction l generalizing u with
  | nil => simp [keywordListApply]
  | cons r t ih =>
    obtain ⟨hne, ht⟩ := hacts
    have ha := applicable_of_simpleMap_ne a r u hne
    have hrec := ih (keywordSimpleMap a r u) ht
      (fun s hs hsne => hother s (List.mem_cons_of_mem r hs) hsne)
    rw [keywordListApply, hrec]
    by_cases hrj : r = j
    · subst hrj
      rw [keywordSimpleMap_apply_of_applicable a r u ha, ite_eq_left hjk, List.count_cons_self]
      cases Nat.mod_two_eq_zero_or_one (t.count r) with
      | inl h0 =>
        have h1 : (t.count r + 1) % 2 = 1 := by omega
        simp [h0, h1]
      | inr h1 =>
        have h0 : (t.count r + 1) % 2 = 0 := by omega
        simp [h0, h1]
    · rw [simpleMap_apply_outside a r u k (hother r List.mem_cons_self hrj),
        List.count_cons_of_ne hrj]

/-! ### Reversal symmetry for `keywordSimpleMap`, `keywordListApply`, `KeywordActsCompletely` -/

private def revWord {k : ℕ} (u : Fin k → Bool) : Fin k → Bool := fun j => u j.rev

private theorem revWord_involutive {k : ℕ} (u : Fin k → Bool) : revWord (revWord u) = u := by
  funext j; simp [revWord]

private theorem applicable_revWord_iff (a : Fin (m + 1) → Bool) (i : ℕ) (hi : i + m < n)
    (u : Fin n → Bool) :
    KeywordApplicable (revWord a) (n - (i + m + 1)) (revWord u) ↔ KeywordApplicable a i u := by
  have hj : n - (i + m + 1) + m < n := by omega
  have hidx : ∀ (t : Fin (m + 1)) (h1 : n - (i + m + 1) + t.val < n)
      (h2 : i + t.rev.val < n),
      (⟨n - (i + m + 1) + t.val, h1⟩ : Fin n).rev = ⟨i + t.rev.val, h2⟩ := by
    intro t h1 h2
    apply Fin.ext
    simp only [Fin.val_rev]
    have := t.isLt
    omega
  constructor
  · rintro ⟨_, hw⟩
    refine ⟨hi, ?_⟩
    rcases hw with hw | hw
    · left; intro t
      have h := hw t.rev
      simp only [revWord, Fin.rev_rev] at h
      rw [hidx t.rev _ (by have := t.isLt; omega)] at h
      simpa only [Fin.rev_rev] using h
    · right; intro t
      have h := hw t.rev
      simp only [revWord, Fin.rev_rev] at h
      rw [hidx t.rev _ (by have := t.isLt; omega)] at h
      simpa only [Fin.rev_rev] using h
  · rintro ⟨_, hw⟩
    refine ⟨hj, ?_⟩
    rcases hw with hw | hw
    · left; intro t
      simpa only [revWord, hidx t _ (by have := t.rev.isLt; omega)] using hw t.rev
    · right; intro t
      simpa only [revWord, hidx t _ (by have := t.rev.isLt; omega)] using hw t.rev

private theorem simpleMap_revWord (a : Fin (m + 1) → Bool) (i : ℕ) (hi : i + m < n)
    (u : Fin n → Bool) :
    keywordSimpleMap (revWord a) (n - (i + m + 1)) (revWord u) =
      revWord (keywordSimpleMap a i u) := by
  by_cases ha : KeywordApplicable a i u
  · have har := (applicable_revWord_iff a i hi u).mpr ha
    funext k
    rw [keywordSimpleMap_apply_of_applicable _ _ _ har]
    unfold revWord
    rw [keywordSimpleMap_apply_of_applicable a i u ha]
    have hwin : (n - (i + m + 1) ≤ k.val ∧ k.val ≤ n - (i + m + 1) + m) ↔
        (i ≤ k.rev.val ∧ k.rev.val ≤ i + m) := by
      simp only [Fin.val_rev]; have := k.isLt; omega
    simp only [hwin]
  · have hnar := mt (applicable_revWord_iff a i hi u).mp ha
    rw [keywordSimpleMap_of_not_applicable _ _ _ hnar, keywordSimpleMap_of_not_applicable a i u ha]

private theorem keywordListApply_revWord (a : Fin (m + 1) → Bool) (l : List ℕ)
    (hl : ∀ j ∈ l, j + m < n) (u : Fin n → Bool) :
    keywordListApply (revWord a) (l.map fun j => n - (j + m + 1)) (revWord u) =
      revWord (keywordListApply a l u) := by
  induction l generalizing u with
  | nil => rfl
  | cons j t ih =>
    simp only [List.map_cons, keywordListApply]
    rw [simpleMap_revWord a j (hl j List.mem_cons_self) u,
      ih (fun r hr => hl r (List.mem_cons_of_mem j hr))]

private theorem keywordActsCompletely_revWord (a : Fin (m + 1) → Bool) (l : List ℕ)
    (hl : ∀ j ∈ l, j + m < n) (u : Fin n → Bool)
    (hacts : KeywordActsCompletely a l u) :
    KeywordActsCompletely (revWord a) (l.map fun j => n - (j + m + 1)) (revWord u) := by
  induction l generalizing u with
  | nil => trivial
  | cons j t ih =>
    obtain ⟨hne, ht⟩ := hacts
    have hj := hl j List.mem_cons_self
    simp only [List.map_cons, KeywordActsCompletely]
    rw [simpleMap_revWord a j hj u]
    refine ⟨fun heq => hne ?_, ih (fun r hr => hl r (List.mem_cons_of_mem j hr)) _ ht⟩
    have := congrArg revWord heq
    simpa only [revWord_involutive] using this

/-! ### Lemma 8 and its reversed counterpart -/

private theorem even_count_min_aux (a : Fin (m + 1) → Bool) (i : ℕ) (l : List ℕ)
    (hl : ∀ j ∈ l, i < j)
    (hcomm : (fun u : Fin n → Bool => keywordSimpleMap a i (keywordListApply a l u)) ≠
      fun u => keywordListApply a l (keywordSimpleMap a i u))
    (hacts : ∃ x : Fin n → Bool, KeywordActsCompletely a (i :: (l ++ [i])) x) :
    ∀ j ∈ l, (∀ j' ∈ l, j ≤ j') → Even (l.count j) := by
  obtain ⟨x, hx⟩ := hacts
  obtain ⟨hx_i, hx_rest⟩ := hx
  rw [keywordActsCompletely_append] at hx_rest
  obtain ⟨hx_l, hx_i2⟩ := hx_rest
  rw [keywordActsCompletely_singleton] at hx_i2
  have ha1 : KeywordApplicable a i x := applicable_of_simpleMap_ne a i x hx_i
  have ha2 : KeywordApplicable a i (keywordListApply a l (keywordSimpleMap a i x)) :=
    applicable_of_simpleMap_ne a i _ hx_i2
  have ha1' : KeywordApplicable a i (keywordSimpleMap a i x) :=
    applicable_simpleMap_self a i x ha1
  -- No map in `l` touches position `i`, so `keywordListApply a l` fixes bit `i`.
  have hin : i + m < n := ha1.choose
  have hbit_i : keywordListApply a l (keywordSimpleMap a i x) ⟨i, by omega⟩ =
      keywordSimpleMap a i x ⟨i, by omega⟩ :=
    keywordListApply_outside a l (keywordSimpleMap a i x) ⟨i, by omega⟩
      (fun r hr => by have := hl r hr; dsimp only; omega)
  -- Since both `y = φ_i x` and `φ_l y` match `a` or `!a` on `[i, i+m]` and agree at `i`,
  -- they agree on the entire window `[i, i+m]`.
  have hwin_eq : ∀ t : Fin (m + 1),
      keywordListApply a l (keywordSimpleMap a i x) ⟨i + t.val, by have := t.isLt; omega⟩ =
        keywordSimpleMap a i x ⟨i + t.val, by have := t.isLt; omega⟩ := by
    obtain ⟨_, hw1⟩ := ha1'
    obtain ⟨_, hw2⟩ := ha2
    have h0_eq : ∀ (f g : Fin (m + 1) → Bool),
        (∀ t, f t = a t) ∨ (∀ t, f t = !a t) →
        (∀ t, g t = a t) ∨ (∀ t, g t = !a t) →
        f 0 = g 0 → ∀ t, f t = g t := by
      intro f g hf hg h0 t
      rcases hf with hf | hf <;> rcases hg with hg | hg
      · rw [hf, hg]
      · exfalso; have := hf 0; have := hg 0; rw [this] at h0; rw [‹f 0 = a 0›] at h0
        exact Bool.not_ne_self (a 0) h0.symm
      · exfalso; have := hf 0; have := hg 0; rw [this] at h0; rw [‹f 0 = !a 0›] at h0
        exact Bool.not_ne_self (a 0) h0
      · rw [hf, hg]
    exact h0_eq _ _ hw2 hw1 (by simpa using hbit_i)
  intro j hj hmin
  -- Show `j ≤ i + m`: otherwise every `r ∈ l` has `r > i + m`, so every `φ_r` commutes with `φ_i`.
  have hj_le : j ≤ i + m := by
    by_contra hgt
    apply hcomm
    funext u
    refine keywordListApply_comm_of_each_comm a i l (fun r hr v => ?_) u
    have hri : i + m < r := by have := hmin r hr; omega
    by_cases hrn : r + m < n
    · have hcomm_ir := (keywordSimpleMap_comm_iff a i r (hl r hr) hrn).mpr (Or.inr (by omega))
      exact congrFun hcomm_ir v
    · have hna1 : ¬ KeywordApplicable a r v := fun ⟨h, _⟩ => hrn h
      have hna2 : ¬ KeywordApplicable a r (keywordSimpleMap a i v) := fun ⟨h, _⟩ => hrn h
      rw [keywordSimpleMap_of_not_applicable a r v hna1,
        keywordSimpleMap_of_not_applicable a r _ hna2]
  -- Position `j` lies inside `[i, i + m]`, and `j` is the unique element of `l` touching `j`.
  have hjn : j < n := by omega
  have hbit_j := bit_at_unique_window a l (keywordSimpleMap a i x) hx_l j ⟨j, hjn⟩
    (by dsimp only; omega)
    (fun r hr hrne => by have := hmin r hr; dsimp only; omega)
  have hfix_j : keywordListApply a l (keywordSimpleMap a i x) ⟨j, hjn⟩ =
      keywordSimpleMap a i x ⟨j, hjn⟩ := by
    have hij := hl j hj
    have h := hwin_eq ⟨j - i, by omega⟩
    have hfin : (⟨i + (j - i), by omega⟩ : Fin n) = ⟨j, hjn⟩ := Fin.ext (by dsimp only; omega)
    simpa only [hfin] using h
  rw [hfix_j] at hbit_j
  have hmod : l.count j % 2 = 0 := by
    cases h01 : Nat.mod_two_eq_zero_or_one (l.count j) with
    | inl h0 => exact h0
    | inr h1 =>
      exfalso
      simp only [h1, beq_self_eq_true, Bool.true_xor] at hbit_j
      exact Bool.not_ne_self _ hbit_j.symm
  exact Nat.even_iff.mpr hmod

/-- Reversed Lemma 8: if `l` has all indices `< j`, `φ_j` does not commute with `φ_l`, and
`j :: l ++ [j]` acts completely on some `x`, then the maximum element of `l` occurs an even
number of times in `l`. -/
private theorem even_count_max_of_keywordActsCompletely (a : Fin (m + 1) → Bool) (j : ℕ)
    (l : List ℕ) (hl : ∀ k ∈ l, k < j)
    (hcomm : (fun u : Fin n → Bool => keywordSimpleMap a j (keywordListApply a l u)) ≠
      fun u => keywordListApply a l (keywordSimpleMap a j u))
    (hacts : ∃ x : Fin n → Bool, KeywordActsCompletely a (j :: (l ++ [j])) x) :
    ∀ k ∈ l, (∀ k' ∈ l, k' ≤ k) → Even (l.count k) := by
  obtain ⟨x, hx⟩ := hacts
  have hj_n : j + m < n := (applicable_of_simpleMap_ne a j x hx.1).choose
  have hbounds : ∀ r ∈ j :: (l ++ [j]), r + m < n := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hj_n
    · rcases List.mem_append.mp hr with hr | hr
      · have := hl r hr; omega
      · simp only [List.mem_singleton] at hr; subst hr; exact hj_n
  have hl_bounds : ∀ r ∈ l, r + m < n := fun r hr => by have := hl r hr; omega
  let f : ℕ → ℕ := fun r => n - (r + m + 1)
  have hf_lt : ∀ r ∈ l, f j < f r := fun r hr => by
    have := hl r hr; dsimp [f]; omega
  have hacts_rev : KeywordActsCompletely (revWord a) (f j :: (l.map f ++ [f j])) (revWord x) := by
    have h := keywordActsCompletely_revWord a (j :: (l ++ [j])) hbounds x hx
    simpa only [f, List.map_cons, List.map_append, List.map_nil] using h
  have hcomm_rev :
      (fun u : Fin n → Bool => keywordSimpleMap (revWord a) (f j)
        (keywordListApply (revWord a) (l.map f) u)) ≠
      fun u => keywordListApply (revWord a) (l.map f)
        (keywordSimpleMap (revWord a) (f j) u) := by
    intro heq
    apply hcomm
    funext u
    have hu := congrFun heq (revWord u)
    rw [keywordListApply_revWord a l hl_bounds u, simpleMap_revWord a j hj_n _,
      simpleMap_revWord a j hj_n u, keywordListApply_revWord a l hl_bounds _] at hu
    have := congrArg revWord hu
    simpa only [revWord_involutive] using this
  have hmin_even := even_count_min_aux (revWord a) (f j) (l.map f)
    (fun r hr => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr; exact hf_lt s hs)
    hcomm_rev ⟨revWord x, hacts_rev⟩
  intro k hk hmax
  have hcount_eq : (l.map f).count (f k) = l.count k := by
    have hinj : ∀ r ∈ l, f r = f k → r = k := by
      intro r hr hfr
      have h1 := hl_bounds r hr
      have h2 := hl_bounds k hk
      dsimp [f] at hfr
      omega
    clear hmin_even hcomm_rev hacts_rev hf_lt hbounds hx hcomm hk hmax
    induction l with
    | nil => simp
    | cons r t ih =>
      simp only [List.map_cons, List.count_cons]
      have iht := ih (fun s hs => hl s (List.mem_cons_of_mem r hs))
        (fun s hs => hl_bounds s (List.mem_cons_of_mem r hs))
        (fun s hs hfs => hinj s (List.mem_cons_of_mem r hs) hfs)
      by_cases hrk : r = k
      · subst hrk; simp [iht]
      · have hfrk : f r ≠ f k := fun h => hrk (hinj r List.mem_cons_self h)
        simp [beq_false_of_ne hrk, beq_false_of_ne hfrk, iht]
  rw [← hcount_eq]
  refine hmin_even (f k) (List.mem_map_of_mem hk) (fun r hr => ?_)
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  have hsk := hmax s hs
  have hsn := hl_bounds s hs
  dsimp [f]
  omega

/-! ### Cancellation lemma and Lemma 6 (`keywordEquiv_append_iff`) -/

private theorem list_exists_max {l : List ℕ} (hne : l ≠ []) :
    ∃ k ∈ l, ∀ k' ∈ l, k' ≤ k := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil => exact ⟨a, List.mem_cons_self, fun k' hk' => by simp at hk'; omega⟩
    | cons b t' =>
      obtain ⟨k, hk, hmax⟩ := ih (List.cons_ne_nil b t')
      by_cases hak : k ≤ a
      · refine ⟨a, List.mem_cons_self, fun k' hk' => ?_⟩
        rcases List.mem_cons.mp hk' with rfl | hk'
        · exact le_rfl
        · exact le_trans (hmax k' hk') hak
      · refine ⟨k, List.mem_cons_of_mem a hk, fun k' hk' => ?_⟩
        rcases List.mem_cons.mp hk' with rfl | hk'
        · omega
        · exact hmax k' hk'

/-- Split a list containing at least two occurrences of `k` around two consecutive occurrences. -/
private theorem list_split_two_occurrences {k : ℕ} {l : List ℕ} (hc : 2 ≤ l.count k) :
    ∃ l₁ l₂ l₃ : List ℕ, l = l₁ ++ [k] ++ l₂ ++ [k] ++ l₃ ∧ k ∉ l₂ := by
  induction l with
  | nil => simp at hc
  | cons a t ih =>
    by_cases hak : a = k
    · subst hak
      simp only [List.count_cons_self] at hc
      have hmem : a ∈ t := List.count_pos_iff.mp (by omega)
      -- Split `t` at the FIRST occurrence of `a`
      have hfirst : ∀ (s : List ℕ), a ∈ s → ∃ l₂ l₃, s = l₂ ++ [a] ++ l₃ ∧ a ∉ l₂ := by
        intro s
        induction s with
        | nil => intro h; simp at h
        | cons b r ihr =>
          intro h
          by_cases hba : b = a
          · subst hba; exact ⟨[], r, by simp, by simp⟩
          · have hr : a ∈ r := by
              rcases List.mem_cons.mp h with rfl | h
              · exact absurd rfl hba
              · exact h
            obtain ⟨l₂, l₃, rfl, hnot⟩ := ihr hr
            exact ⟨b :: l₂, l₃, by simp, fun hm => by
              rcases List.mem_cons.mp hm with rfl | hm
              · exact hba rfl
              · exact hnot hm⟩
      obtain ⟨l₂, l₃, rfl, hnot⟩ := hfirst t hmem
      exact ⟨[], l₂, l₃, by simp, hnot⟩
    · simp only [List.count_cons_of_ne hak] at hc
      obtain ⟨l₁, l₂, l₃, rfl, hnot⟩ := ih hc
      exact ⟨a :: l₁, l₂, l₃, by simp only [List.cons_append], hnot⟩

/-- Any complete list of the form `j :: l ++ [j]` with all entries of `l` strictly below `j`
can be shortened to a list with the same effect on `y`. -/
private theorem exists_shorter_of_bracket_max (a : Fin (m + 1) → Bool) :
    ∀ N : ℕ, ∀ (j : ℕ) (l : List ℕ) (y : Fin n → Bool),
      l.length ≤ N →
      (∀ k ∈ l, k < j) →
      KeywordActsCompletely a (j :: (l ++ [j])) y →
      ∃ L' : List ℕ, L'.length < (j :: (l ++ [j])).length ∧
        keywordListApply a L' y = keywordListApply a (j :: (l ++ [j])) y := by
  intro N
  induction N with
  | zero =>
    intro j l y hlen _ _
    have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hl
    refine ⟨[], by simp, ?_⟩
    simp [keywordListApply, simpleMap_involutive]
  | succ N ih =>
    intro j l y hlen hlt hacts
    by_cases hcomm :
        (fun u : Fin n → Bool => keywordSimpleMap a j (keywordListApply a l u)) =
        fun u => keywordListApply a l (keywordSimpleMap a j u)
    · refine ⟨l, by simp, ?_⟩
      simp only [keywordListApply, keywordListApply_append]
      rw [congrFun hcomm (keywordSimpleMap a j y), simpleMap_involutive]
    · have hl_ne : l ≠ [] := by
        rintro rfl
        exact hcomm rfl
      obtain ⟨k, hk, hmax⟩ := list_exists_max hl_ne
      have heven := even_count_max_of_keywordActsCompletely a j l hlt hcomm ⟨y, hacts⟩ k hk hmax
      have hpos : 0 < l.count k := List.count_pos_iff.mpr hk
      have hge2 : 2 ≤ l.count k := by
        obtain ⟨r, hr⟩ := heven
        omega
      obtain ⟨l₁, l₂, l₃, hl_eq, hk_not⟩ := list_split_two_occurrences hge2
      have hl₂_lt : ∀ r ∈ l₂, r < k := by
        intro r hr
        have hrmem : r ∈ l := by rw [hl_eq]; simp [hr]
        have hle := hmax r hrmem
        have hne : r ≠ k := fun h => hk_not (h ▸ hr)
        omega
      have hl₂_len : l₂.length ≤ N := by
        have := congrArg List.length hl_eq
        simp only [List.length_append, List.length_singleton] at this
        omega
      -- Extract `KeywordActsCompletely a (k :: (l₂ ++ [k])) (keywordListApply a (j :: l₁) y)`
      have hacts_split : KeywordActsCompletely a
          ((j :: l₁) ++ (k :: (l₂ ++ [k])) ++ (l₃ ++ [j])) y := by
        have heq : j :: (l ++ [j]) = (j :: l₁) ++ (k :: (l₂ ++ [k])) ++ (l₃ ++ [j]) := by
          rw [hl_eq]; simp [List.append_assoc]
        rwa [← heq]
      rw [keywordActsCompletely_append, keywordActsCompletely_append] at hacts_split
      obtain ⟨⟨_, hacts_mid⟩, _⟩ := hacts_split
      obtain ⟨L'', hL''_len, hL''_eq⟩ := ih k l₂ _ hl₂_len hl₂_lt hacts_mid
      refine ⟨(j :: l₁) ++ L'' ++ (l₃ ++ [j]), ?_, ?_⟩
      · have heq : j :: (l ++ [j]) = (j :: l₁) ++ (k :: (l₂ ++ [k])) ++ (l₃ ++ [j]) := by
          rw [hl_eq]; simp [List.append_assoc]
        rw [heq]
        simp only [List.length_append] at hL''_len ⊢
        omega
      · have heq : j :: (l ++ [j]) = (j :: l₁) ++ (k :: (l₂ ++ [k])) ++ (l₃ ++ [j]) := by
          rw [hl_eq]; simp [List.append_assoc]
        rw [heq]
        simp only [keywordListApply_append, hL''_eq]

/-- Any non-complete list can be shortened while preserving its action on `u`. -/
private theorem exists_shorter_of_not_actsCompletely (a : Fin (m + 1) → Bool) (l : List ℕ)
    (u : Fin n → Bool) (hnot : ¬ KeywordActsCompletely a l u) :
    ∃ l' : List ℕ, l'.length < l.length ∧ keywordListApply a l' u = keywordListApply a l u := by
  induction l generalizing u with
  | nil => exact absurd trivial hnot
  | cons j t ih =>
    simp only [KeywordActsCompletely, not_and] at hnot
    by_cases hne : keywordSimpleMap a j u ≠ u
    · obtain ⟨t', ht'_len, ht'_eq⟩ := ih (keywordSimpleMap a j u) (hnot hne)
      exact ⟨j :: t', by simp [ht'_len], by simp [keywordListApply, ht'_eq]⟩
    · push Not at hne
      exact ⟨t, by simp, by simp [keywordListApply, hne]⟩

/-- Right-append lifts `KeywordApplicable` for indices strictly inside the left word. -/
private theorem applicable_append_right_iff {n' : ℕ} (a : Fin (m + 1) → Bool) (i : ℕ)
    (u : Fin n → Bool) (w : Fin n' → Bool) (hi : i + m < n) :
    KeywordApplicable a i (Fin.append u w) ↔ KeywordApplicable a i u := by
  have hcast : ∀ (t : Fin (m + 1)) (h1 : i + t.val < n + n') (h2 : i + t.val < n),
      Fin.append u w ⟨i + t.val, h1⟩ = u ⟨i + t.val, h2⟩ := by
    intro t h1 h2
    have h := Fin.append_left u w ⟨i + t.val, h2⟩
    simpa [Fin.castAdd] using h
  constructor
  · rintro ⟨_, hw⟩
    refine ⟨hi, ?_⟩
    rcases hw with hw | hw
    · left; intro t; rw [← hcast t (by have := t.isLt; omega)]; exact hw t
    · right; intro t; rw [← hcast t (by have := t.isLt; omega)]; exact hw t
  · rintro ⟨_, hw⟩
    refine ⟨by omega, ?_⟩
    rcases hw with hw | hw
    · left; intro t; rw [hcast t _ (by have := t.isLt; omega)]; exact hw t
    · right; intro t; rw [hcast t _ (by have := t.isLt; omega)]; exact hw t

private theorem simpleMap_append_right {n' : ℕ} (a : Fin (m + 1) → Bool) (i : ℕ)
    (u : Fin n → Bool) (w : Fin n' → Bool) (hi : i + m < n) :
    keywordSimpleMap a i (Fin.append u w) = Fin.append (keywordSimpleMap a i u) w := by
  by_cases ha : KeywordApplicable a i u
  · have haw := (applicable_append_right_iff a i u w hi).mpr ha
    funext k
    rw [keywordSimpleMap_apply_of_applicable a i _ haw]
    refine Fin.addCases (fun k₁ => ?_) (fun k₂ => ?_) k
    · simp only [Fin.append_left, Fin.val_castAdd]
      rw [keywordSimpleMap_apply_of_applicable a i u ha]
    · simp only [Fin.append_right, Fin.val_natAdd]
      rw [ite_eq_right (by omega)]
  · have hnaw := mt (applicable_append_right_iff a i u w hi).mp ha
    rw [keywordSimpleMap_of_not_applicable a i _ hnaw, keywordSimpleMap_of_not_applicable a i u ha]

private theorem keywordListApply_append_right {n' : ℕ} (a : Fin (m + 1) → Bool) (l : List ℕ)
    (hl : ∀ j ∈ l, j + m < n) (u : Fin n → Bool) (w : Fin n' → Bool) :
    keywordListApply a l (Fin.append u w) = Fin.append (keywordListApply a l u) w := by
  induction l generalizing u with
  | nil => rfl
  | cons j t ih =>
    simp only [keywordListApply]
    rw [simpleMap_append_right a j u w (hl j List.mem_cons_self),
      ih (fun r hr => hl r (List.mem_cons_of_mem j hr))]

private theorem keywordEquiv_append_right_iff {n' : ℕ} (a : Fin (m + 1) → Bool)
    (u v : Fin n → Bool) (w : Fin n' → Bool) :
    KeywordEquiv a u v ↔ KeywordEquiv a (Fin.append u w) (Fin.append v w) := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head x _ hstep _ ih =>
      obtain ⟨i, rfl⟩ := hstep
      by_cases hi : i + m < n
      · exact Relation.ReflTransGen.head ⟨i, simpleMap_append_right a i x w hi⟩ ih
      · have hna : ¬ KeywordApplicable a i x := by intro h; exact hi h.choose
        rw [keywordSimpleMap_of_not_applicable a i x hna] at ih
        exact ih
  · intro h
    obtain ⟨L, hL⟩ := exists_listApply_of_keywordEquiv a h
    -- Choose a list of minimum length mapping `Fin.append u w` to `Fin.append v w`.
    let P : ℕ → Prop := fun len =>
      ∃ l : List ℕ, l.length = len ∧ keywordListApply a l (Fin.append u w) = Fin.append v w
    have hP : ∃ len, P len := ⟨L.length, L, rfl, hL⟩
    classical
    let len₀ := Nat.find hP
    obtain ⟨l, hl_len, hl_eq⟩ := Nat.find_spec hP
    have hmin : ∀ l' : List ℕ,
        keywordListApply a l' (Fin.append u w) = Fin.append v w → l.length ≤ l'.length := by
      intro l' hl'
      rw [hl_len]
      exact Nat.find_min' hP ⟨l', rfl, hl'⟩
    have hacts : KeywordActsCompletely a l (Fin.append u w) := by
      by_contra hnot
      obtain ⟨l', hl'_len, hl'_eq⟩ := exists_shorter_of_not_actsCompletely a l _ hnot
      have := hmin l' (hl'_eq.trans hl_eq)
      omega
    -- Every index in `l` must satisfy `j + m < n`.
    have hl_in : ∀ j ∈ l, j + m < n := by
      by_contra hbad
      push Not at hbad
      have hl_ne : l ≠ [] := by rintro rfl; obtain ⟨j, hj, _⟩ := hbad; simp at hj
      obtain ⟨j_max, hj_mem, hj_max⟩ := list_exists_max hl_ne
      obtain ⟨j₀, hj₀_mem, hj₀_ge⟩ := hbad
      have hj_ge : n ≤ j_max + m := le_trans hj₀_ge (Nat.add_le_add_right (hj_max j₀ hj₀_mem) m)
      -- Since `l` acts completely, `j_max + m < n + n'`.
      have hj_lt : j_max + m < n + n' := by
        have hmem_acts : ∀ (s : List ℕ) (x : Fin (n + n') → Bool),
            KeywordActsCompletely a s x → ∀ r ∈ s, r + m < n + n' := by
          intro s
          induction s with
          | nil => intro _ _ r hr; simp at hr
          | cons r₀ t ihs =>
            intro x ⟨hne, ht⟩ r hr
            rcases List.mem_cons.mp hr with rfl | hr
            · exact (applicable_of_simpleMap_ne a r x hne).choose
            · exact ihs _ ht r hr
        exact hmem_acts l _ hacts j_max hj_mem
      -- Position `j_max + m` is inside `w`, so `(uw)_{j_max+m} = (vw)_{j_max+m}`.
      have hsame : keywordListApply a l (Fin.append u w) ⟨j_max + m, hj_lt⟩ =
          Fin.append u w ⟨j_max + m, hj_lt⟩ := by
        rw [hl_eq]
        have hk : (⟨j_max + m, hj_lt⟩ : Fin (n + n')) = Fin.natAdd n ⟨j_max + m - n, by omega⟩ :=
          Fin.ext (by simp [Fin.natAdd]; omega)
        rw [hk, Fin.append_right, Fin.append_right]
      have hbit := bit_at_unique_window a l (Fin.append u w) hacts j_max ⟨j_max + m, hj_lt⟩
        (by dsimp only; omega)
        (fun r hr hrne => by have := hj_max r hr; dsimp only; omega)
      rw [hsame] at hbit
      have hmod : l.count j_max % 2 = 0 := by
        cases h01 : Nat.mod_two_eq_zero_or_one (l.count j_max) with
        | inl h0 => exact h0
        | inr h1 =>
          exfalso
          simp only [h1, beq_self_eq_true, Bool.true_xor] at hbit
          exact Bool.not_ne_self _ hbit.symm
      have hpos : 0 < l.count j_max := List.count_pos_iff.mpr hj_mem
      have hge2 : 2 ≤ l.count j_max := by omega
      obtain ⟨l₁, l₂, l₃, hl_split, hnot_in⟩ := list_split_two_occurrences hge2
      have hl₂_lt : ∀ r ∈ l₂, r < j_max := by
        intro r hr
        have hrmem : r ∈ l := by rw [hl_split]; simp [hr]
        have hle := hj_max r hrmem
        have hne : r ≠ j_max := fun h => hnot_in (h ▸ hr)
        omega
      have hacts_split : KeywordActsCompletely a
          (l₁ ++ (j_max :: (l₂ ++ [j_max])) ++ l₃) (Fin.append u w) := by
        have heq : l = l₁ ++ (j_max :: (l₂ ++ [j_max])) ++ l₃ := by
          rw [hl_split]; simp [List.append_assoc]
        rwa [← heq]
      rw [keywordActsCompletely_append, keywordActsCompletely_append] at hacts_split
      obtain ⟨⟨_, hacts_mid⟩, _⟩ := hacts_split
      obtain ⟨L'', hL''_len, hL''_eq⟩ :=
        exists_shorter_of_bracket_max a l₂.length j_max l₂ _ le_rfl hl₂_lt hacts_mid
      have hshorter_eq :
          keywordListApply a (l₁ ++ L'' ++ l₃) (Fin.append u w) = Fin.append v w := by
        have heq : l = l₁ ++ (j_max :: (l₂ ++ [j_max])) ++ l₃ := by
          rw [hl_split]; simp [List.append_assoc]
        rw [← hl_eq, heq, keywordListApply_append, keywordListApply_append,
          keywordListApply_append, keywordListApply_append, hL''_eq]
      have hmin' := hmin (l₁ ++ L'' ++ l₃) hshorter_eq
      have hlen_eq : l.length = l₁.length + (j_max :: (l₂ ++ [j_max])).length + l₃.length := by
        have heq : l = l₁ ++ (j_max :: (l₂ ++ [j_max])) ++ l₃ := by
          rw [hl_split]; simp [List.append_assoc]
        rw [heq]; simp only [List.length_append, List.length_cons, List.length_nil]
      simp only [List.length_append] at hmin'
      omega
    -- Now every `j ∈ l` has `j + m < n`, so `keywordListApply a l u = v`.
    rw [keywordListApply_append_right a l hl_in u w] at hl_eq
    have huv : keywordListApply a l u = v := by
      funext k
      have hk := congrFun hl_eq (Fin.castAdd n' k)
      simpa only [Fin.append_left] using hk
    rw [← huv]
    exact keywordEquiv_of_listApply a l u

private theorem keywordEquiv_revWord_iff (a : Fin (m + 1) → Bool) (u v : Fin n → Bool) :
    KeywordEquiv (revWord a) (revWord u) (revWord v) ↔ KeywordEquiv a u v := by
  have fwd : ∀ (b : Fin (m + 1) → Bool) (x y : Fin n → Bool),
      KeywordEquiv b x y → KeywordEquiv (revWord b) (revWord x) (revWord y) := by
    intro b x y h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head z _ hstep _ ih =>
      obtain ⟨i, rfl⟩ := hstep
      by_cases hi : i + m < n
      · exact Relation.ReflTransGen.head ⟨n - (i + m + 1), simpleMap_revWord b i hi z⟩ ih
      · have hna : ¬ KeywordApplicable b i z := by intro h; exact hi h.choose
        rw [keywordSimpleMap_of_not_applicable b i z hna] at ih
        exact ih
  refine ⟨fun h => ?_, fwd a u v⟩
  simpa only [revWord_involutive] using fwd (revWord a) (revWord u) (revWord v) h

private theorem revWord_append {n' : ℕ} (w : Fin n' → Bool) (u : Fin n → Bool) :
    revWord (Fin.append w u) =
      (Fin.append (revWord u) (revWord w)) ∘ Fin.cast (Nat.add_comm n' n) := by
  funext k
  simp only [revWord, Function.comp_apply, Fin.cast]
  by_cases hk : k.val < n
  · have h1 : (⟨k.val, by omega⟩ : Fin (n + n')) = Fin.castAdd n' ⟨k.val, hk⟩ := rfl
    have h2 : k.rev = Fin.natAdd n' ⟨n - 1 - k.val, by omega⟩ := by
      apply Fin.ext; simp [Fin.val_rev, Fin.natAdd]; omega
    rw [h1, h2, Fin.append_left, Fin.append_right]
    congr 1; apply Fin.ext; simp [Fin.val_rev]; omega
  · have h1 : (⟨k.val, by omega⟩ : Fin (n + n')) = Fin.natAdd n ⟨k.val - n, by omega⟩ := by
      apply Fin.ext; simp [Fin.natAdd]; omega
    have h2 : k.rev = Fin.castAdd n ⟨n' + n - 1 - k.val, by omega⟩ := by
      apply Fin.ext; simp [Fin.val_rev, Fin.castAdd]; omega
    rw [h1, h2, Fin.append_right, Fin.append_left]
    congr 1; apply Fin.ext; simp [Fin.val_rev]; omega

private theorem keywordEquiv_comp_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (a : Fin (m + 1) → Bool)
    (u v : Fin n₂ → Bool) :
    KeywordEquiv a (u ∘ Fin.cast h) (v ∘ Fin.cast h) ↔ KeywordEquiv a u v := by
  subst h
  rfl

/-! ### Theorem 1 (`card_quot_keywordEquiv_eq_sum_mStepFibonacci`) -/

private theorem card_quot_of_le (a : Fin (m + 1) → Bool) {n : ℕ} (hn : n ≤ m) :
    Nat.card (Quot (KeywordEquiv (n := n) a)) = 2 ^ n := by
  have heq : ∀ u v : Fin n → Bool, KeywordEquiv a u v ↔ u = v := by
    intro u v
    refine ⟨fun h => ?_, fun h => h ▸ keywordEquiv_refl a u⟩
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | @head z _ hstep _ ih =>
      obtain ⟨i, rfl⟩ := hstep
      have hna : ¬ KeywordApplicable a i z := by intro h; have := h.choose; omega
      rwa [keywordSimpleMap_of_not_applicable a i z hna] at ih
  have e : Quot (KeywordEquiv (n := n) a) ≃ (Fin n → Bool) :=
    { toFun := Quot.lift id (fun _ _ h => (heq _ _).mp h)
      invFun := Quot.mk _
      left_inv := fun q => Quot.inductionOn q fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

private theorem keywordEquiv_quot_eq_iff (a : Fin (m + 1) → Bool) (u v : Fin n → Bool) :
    Quot.mk (KeywordEquiv a) u = Quot.mk (KeywordEquiv a) v ↔ KeywordEquiv a u v := by
  let setoid : Setoid (Fin n → Bool) :=
    ⟨KeywordEquiv a, ⟨keywordEquiv_refl a, keywordEquiv_symm a, keywordEquiv_trans a⟩⟩
  exact @Quotient.eq (Fin n → Bool) setoid u v

private theorem card_quot_recurrence (a : Fin (m + 1) → Bool) {n : ℕ} (hn : m + 1 ≤ n) :
    Nat.card (Quot (KeywordEquiv (n := n) a)) +
      Nat.card (Quot (KeywordEquiv (n := n - m - 1) a)) =
    2 * Nat.card (Quot (KeywordEquiv (n := n - 1) a)) := by
  classical
  -- Work with `n = k + 1` where `k = n - 1 ≥ m`.
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : m ≤ k := by omega
  have hsub : k + 1 - m - 1 = k - m := by omega
  have hsub1 : k + 1 - 1 = k := by omega
  rw [hsub, hsub1]
  let Q₁ := Quot (KeywordEquiv (n := k + 1) a)
  let Q₀ := Quot (KeywordEquiv (n := k) a)
  let Qm := Quot (KeywordEquiv (n := k - m) a)
  -- Helper: append one bit to a word of length `k`.
  let app1 : (Fin k → Bool) → Bool → (Fin (k + 1) → Bool) :=
    fun u b => Fin.append u (fun _ : Fin 1 => b)
  -- Map `f : Q₀ × Bool → Q₁` sending `([u], b) ↦ [app1 u b]`.
  let f : Q₀ × Bool → Q₁ := fun p =>
    Quot.lift (fun u => Quot.mk (KeywordEquiv a) (app1 u p.2))
      (fun u v huv => Quot.sound ((keywordEquiv_append_right_iff a u v _).mp huv)) p.1
  -- Partition `Q₁` into classes with fiber size 2 (`HasBoth`) and fiber size 1.
  let HasBoth : Q₁ → Prop := fun q =>
    ∃ u v : Fin k → Bool, Quot.mk (KeywordEquiv a) (app1 u false) = q ∧
      Quot.mk (KeywordEquiv a) (app1 v true) = q
  -- Every word of length `k + 1` is `app1 u b` for unique `u, b`.
  have hdecomp : ∀ w : Fin (k + 1) → Bool,
      ∃ (u : Fin k → Bool) (b : Bool), app1 u b = w := by
    intro w
    refine ⟨fun i => w (Fin.castAdd 1 i), w (Fin.last k), ?_⟩
    funext j
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · simp [app1]
    · have hj2 : j₂ = 0 := Subsingleton.elim j₂ 0
      subst hj2
      simp only [app1, Fin.append_right, Fin.last]
      congr 1
  -- `f` is injective on each fixed `b : Bool`.
  have hf_inj_b : ∀ (b : Bool) (q₁ q₂ : Q₀), f (q₁, b) = f (q₂, b) → q₁ = q₂ := by
    intro b q₁ q₂ h
    induction q₁ using Quot.inductionOn with
    | h u =>
      induction q₂ using Quot.inductionOn with
      | h v =>
        have h' : KeywordEquiv a (app1 u b) (app1 v b) :=
          (keywordEquiv_quot_eq_iff a _ _).mp h
        exact Quot.sound ((keywordEquiv_append_right_iff a u v _).mpr h')
  -- `Nat.card (Q₀ × Bool) = Nat.card Q₁ + Nat.card {q : Q₁ // HasBoth q}`.
  -- Build a bijection `Q₀ × Bool ≃ Q₁ ⊕ {q : Q₁ // HasBoth q}`!
  -- Send `(q, false) ↦ Sum.inl (f (q, false))`, and `(q, true)` to `Sum.inr` iff `HasBoth`.
  let eSplit : Q₀ × Bool ≃ Q₁ ⊕ {q : Q₁ // HasBoth q} :=
    Equiv.ofBijective
      (fun p => match p.2 with
        | false => Sum.inl (f p)
        | true => if h : HasBoth (f p) then Sum.inr ⟨f p, h⟩ else Sum.inl (f p))
      (by
        constructor
        · rintro ⟨q₁, b₁⟩ ⟨q₂, b₂⟩ heq
          cases b₁ <;> cases b₂
          · simp only [Sum.inl.injEq] at heq
            exact Prod.ext (hf_inj_b false q₁ q₂ heq) rfl
          · exfalso
            dsimp only at heq
            split_ifs at heq with h2
            simp only [Sum.inl.injEq] at heq
            apply h2
            induction q₁ using Quot.inductionOn with
            | h u =>
              induction q₂ using Quot.inductionOn with
              | h v => exact ⟨u, v, heq, rfl⟩
          · exfalso
            dsimp only at heq
            split_ifs at heq with h1
            simp only [Sum.inl.injEq] at heq
            apply h1
            induction q₁ using Quot.inductionOn with
            | h u =>
              induction q₂ using Quot.inductionOn with
              | h v => exact ⟨v, u, heq.symm, rfl⟩
          · dsimp only at heq
            split_ifs at heq with h1 h2
            · simp only [Sum.inr.injEq, Subtype.mk.injEq] at heq
              exact Prod.ext (hf_inj_b true q₁ q₂ heq) rfl
            · simp only [Sum.inl.injEq] at heq
              exact Prod.ext (hf_inj_b true q₁ q₂ heq) rfl
        · rintro (q | ⟨q, hq⟩)
          · induction q using Quot.inductionOn with
            | h w =>
              obtain ⟨u, b, rfl⟩ := hdecomp w
              cases b
              · exact ⟨(Quot.mk _ u, false), rfl⟩
              · by_cases hboth : HasBoth (Quot.mk (KeywordEquiv a) (app1 u true))
                · obtain ⟨u', _, hu', _⟩ := hboth
                  exact ⟨(Quot.mk _ u', false), congrArg Sum.inl hu'⟩
                · exact ⟨(Quot.mk _ u, true), by simp [f, hboth]⟩
          · have ⟨_, v, _, hv⟩ := hq
            refine ⟨(Quot.mk _ v, true), ?_⟩
            have hfv : f (Quot.mk _ v, true) = q := hv
            dsimp only
            simp only [hfv, hq, ↓reduceDIte])
  -- Show `Qm ≃ {q : Q₁ // HasBoth q}` via `[x] ↦ [x ++ a]`.
  have hcast_eq : (k - m) + (m + 1) = k + 1 := by omega
  let appA : (Fin (k - m) → Bool) → (Fin (k + 1) → Bool) :=
    fun x => (Fin.append x a) ∘ Fin.cast hcast_eq.symm
  have happA_equiv : ∀ x y : Fin (k - m) → Bool,
      KeywordEquiv a (appA x) (appA y) ↔ KeywordEquiv a x y := by
    intro x y
    rw [keywordEquiv_comp_cast hcast_eq.symm, ← keywordEquiv_append_right_iff a x y a]
  have happA_both : ∀ x : Fin (k - m) → Bool,
      HasBoth (Quot.mk (KeywordEquiv a) (appA x)) := by
    intro x
    -- `φ_{k - m}` is applicable to `appA x` and flips its last bit!
    have ha_app : KeywordApplicable a (k - m) (appA x) := by
      refine ⟨by omega, Or.inl fun t => ?_⟩
      simp only [appA, Function.comp_apply, Fin.cast]
      have hidx : (⟨k - m + t.val, by have := t.isLt; omega⟩ : Fin ((k - m) + (m + 1))) =
          Fin.natAdd (k - m) t := rfl
      rw [hidx, Fin.append_right]
    let w₁ := appA x
    let w₂ := keywordSimpleMap a (k - m) w₁
    have hw12 : KeywordEquiv a w₁ w₂ := Relation.ReflTransGen.single ⟨k - m, rfl⟩
    have hlast : w₂ (Fin.last k) = !w₁ (Fin.last k) := by
      dsimp [w₂]
      rw [keywordSimpleMap_apply_of_applicable a (k - m) w₁ ha_app,
        ite_eq_left (by simp [Fin.last]; omega)]
    obtain ⟨u₁, b₁, hu₁⟩ := hdecomp w₁
    obtain ⟨u₂, b₂, hu₂⟩ := hdecomp w₂
    have hlast_eq : Fin.last k = Fin.natAdd k (0 : Fin 1) := by
      apply Fin.ext; simp [Fin.last]
    have hb₁ : b₁ = w₁ (Fin.last k) := by
      have h := congrFun hu₁ (Fin.natAdd k 0)
      simp only [app1, Fin.append_right] at h
      rw [h, hlast_eq]
    have hb₂ : b₂ = w₂ (Fin.last k) := by
      have h := congrFun hu₂ (Fin.natAdd k 0)
      simp only [app1, Fin.append_right] at h
      rw [h, hlast_eq]
    have hq₂ : Quot.mk (KeywordEquiv a) w₂ = Quot.mk (KeywordEquiv a) w₁ :=
      (Quot.sound hw12).symm
    cases hb : w₁ (Fin.last k)
    · rw [hb] at hb₁ hlast; rw [hlast] at hb₂; simp only [Bool.not_false] at hb₂
      exact ⟨u₁, u₂, by rw [← hb₁, hu₁], by rw [← hb₂, hu₂, hq₂]⟩
    · rw [hb] at hb₁ hlast; rw [hlast] at hb₂; simp only [Bool.not_true] at hb₂
      exact ⟨u₂, u₁, by rw [← hb₂, hu₂, hq₂], by rw [← hb₁, hu₁]⟩
  let g : Qm → {q : Q₁ // HasBoth q} :=
    Quot.lift (fun x => ⟨Quot.mk (KeywordEquiv a) (appA x), happA_both x⟩)
      (fun x y hxy => Subtype.ext (Quot.sound ((happA_equiv x y).mpr hxy)))
  have hg_bij : Function.Bijective g := by
    constructor
    · intro q₁ q₂ heq
      induction q₁ using Quot.inductionOn with
      | h x =>
        induction q₂ using Quot.inductionOn with
        | h y =>
          have h' : KeywordEquiv a (appA x) (appA y) :=
            (keywordEquiv_quot_eq_iff a _ _).mp (congrArg Subtype.val heq)
          exact Quot.sound ((happA_equiv x y).mp h')
    · rintro ⟨q, u, v, hu, hv⟩
      -- `app1 u false ~ app1 v true`, so some step in a path applies `φ_{k - m}`!
      have huv : KeywordEquiv a (app1 u false) (app1 v true) :=
        (keywordEquiv_quot_eq_iff a _ _).mp (hu.trans hv.symm)
      obtain ⟨l, hl⟩ := exists_listApply_of_keywordEquiv a huv
      -- Find a word `y` in the class on which `KeywordApplicable a (k - m) y` holds.
      have hex : ∃ y : Fin (k + 1) → Bool,
          KeywordEquiv a (app1 u false) y ∧ KeywordApplicable a (k - m) y := by
        have hlast_ne : keywordListApply a l (app1 u false) (Fin.last k) ≠
            app1 u false (Fin.last k) := by
          rw [hl]
          have hlast_eq : Fin.last k = Fin.natAdd k (0 : Fin 1) := by
            apply Fin.ext; simp [Fin.last]
          rw [hlast_eq]; simp [app1]
        -- Walk along `l` to find the first step that changes bit `k`.
        have hwalk : ∀ (s : List ℕ) (w : Fin (k + 1) → Bool),
            keywordListApply a s w (Fin.last k) ≠ w (Fin.last k) →
            ∃ y, KeywordEquiv a w y ∧ KeywordApplicable a (k - m) y := by
          intro s
          induction s with
          | nil => intro w h; exact absurd rfl h
          | cons j t ihs =>
            intro w h
            by_cases hch : keywordSimpleMap a j w (Fin.last k) = w (Fin.last k)
            · rw [keywordListApply, ← hch] at h
              obtain ⟨y, hwy, hay⟩ := ihs _ h
              exact ⟨y, Relation.ReflTransGen.head ⟨j, rfl⟩ hwy, hay⟩
            · have ha : KeywordApplicable a j w :=
                applicable_of_simpleMap_ne a j w (fun heq => hch (congrFun heq _))
              have hj_eq : j = k - m := by
                have hjn : j + m < k + 1 := ha.choose
                have hjk : j ≤ k ∧ k ≤ j + m := by
                  by_contra hout
                  exact hch (simpleMap_apply_outside a j w (Fin.last k)
                    (by simpa [Fin.last] using hout))
                omega
              exact ⟨w, keywordEquiv_refl a w, hj_eq ▸ ha⟩
        exact hwalk l (app1 u false) hlast_ne
      obtain ⟨y, huy, hay⟩ := hex
      -- Replace `y` by `φ_{k-m} y` if needed so its suffix of length `m + 1` equals `a`.
      have hex_a : ∃ z : Fin (k + 1) → Bool,
          KeywordEquiv a (app1 u false) z ∧
          ∀ t : Fin (m + 1), z ⟨k - m + t.val, by have := t.isLt; omega⟩ = a t := by
        have ⟨_, hw⟩ := hay
        rcases hw with hw | hw
        · exact ⟨y, huy, hw⟩
        · refine ⟨keywordSimpleMap a (k - m) y,
            keywordEquiv_trans a huy (Relation.ReflTransGen.single ⟨k - m, rfl⟩), fun t => ?_⟩
          have hmem : k - m ≤ (⟨k - m + t.val, by have := t.isLt; omega⟩ : Fin (k + 1)).val ∧
              (⟨k - m + t.val, by have := t.isLt; omega⟩ : Fin (k + 1)).val ≤ k - m + m := by
            dsimp only; have := t.isLt; omega
          rw [keywordSimpleMap_apply_of_applicable a (k - m) y hay, ite_eq_left hmem, hw t,
            Bool.not_not]
      obtain ⟨z, huz, hz⟩ := hex_a
      let x : Fin (k - m) → Bool := fun j => z ⟨j.val, by have := j.isLt; omega⟩
      have hzx : appA x = z := by
        funext j
        simp only [appA, Function.comp_apply, Fin.cast]
        by_cases hj : j.val < k - m
        · have hidx : (⟨j.val, by omega⟩ : Fin ((k - m) + (m + 1))) =
              Fin.castAdd (m + 1) ⟨j.val, hj⟩ := rfl
          rw [hidx, Fin.append_left]
        · have hidx : (⟨j.val, by omega⟩ : Fin ((k - m) + (m + 1))) =
              Fin.natAdd (k - m) ⟨j.val - (k - m), by have := j.isLt; omega⟩ := by
            apply Fin.ext; simp [Fin.natAdd]; omega
          rw [hidx, Fin.append_right, ← hz ⟨j.val - (k - m), by have := j.isLt; omega⟩]
          congr 1; apply Fin.ext; dsimp only; omega
      refine ⟨Quot.mk _ x, Subtype.ext ?_⟩
      change Quot.mk (KeywordEquiv a) (appA x) = q
      rw [hzx, ← hu]
      exact (Quot.sound huz).symm
  have hcard_split : Nat.card (Q₀ × Bool) = Nat.card Q₁ + Nat.card {q : Q₁ // HasBoth q} := by
    rw [Nat.card_congr eSplit, Nat.card_sum]
  have hcard_prod : Nat.card (Q₀ × Bool) = 2 * Nat.card Q₀ := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]
  have hcard_g : Nat.card Qm = Nat.card {q : Q₁ // HasBoth q} :=
    Nat.card_congr (Equiv.ofBijective g hg_bij)
  dsimp only [Q₁, Q₀, Qm] at hcard_split hcard_prod hcard_g
  omega

/-! ### Proposition 10 (`card_singleton_classes_eq_iff`) -/

private def IsSingletonWord (a : Fin (m + 1) → Bool) (u : Fin n → Bool) : Prop :=
  ∀ i : ℕ, ¬ KeywordApplicable a i u

private theorem isSingletonWord_iff (a : Fin (m + 1) → Bool) (u : Fin n → Bool) :
    (∀ v, KeywordEquiv a u v → v = u) ↔ IsSingletonWord a u := by
  constructor
  · intro h i ha
    exact simpleMap_ne_of_applicable a i u ha
      (h (keywordSimpleMap a i u) (Relation.ReflTransGen.single ⟨i, rfl⟩))
  · intro h v huv
    induction huv using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ ih =>
      obtain ⟨i, rfl⟩ := hstep
      rw [keywordSimpleMap_of_not_applicable a i _ (h i)] at ih
      exact ih h

/-- Words of length `n` whose first occurrence of `a` or `!a` ends at the last letter. -/
private def IsFirstEndWord (a : Fin (m + 1) → Bool) (n : ℕ) (u : Fin n → Bool) : Prop :=
  m + 1 ≤ n ∧ KeywordApplicable a (n - (m + 1)) u ∧
    ∀ i < n - (m + 1), ¬ KeywordApplicable a i u

private def HasOverlap (a : Fin (m + 1) → Bool) (i : ℕ) : Prop :=
  (List.ofFn a).take i = (List.ofFn a).drop (m + 1 - i) ∨
    (List.ofFn a).take i = ((List.ofFn a).drop (m + 1 - i)).map not

private instance instDecidableHasOverlap (a : Fin (m + 1) → Bool) (i : ℕ) :
    Decidable (HasOverlap a i) := by
  unfold HasOverlap; infer_instance

private theorem hasOverlap_iff_exists_xor (a : Fin (m + 1) → Bool) {d : ℕ} (hd : d ≤ m) :
    HasOverlap a (m + 1 - d) ↔
      ∃ σ : Bool, ∀ (t : ℕ) (ht : d + t ≤ m),
        a ⟨t, by omega⟩ = xor σ (a ⟨d + t, by omega⟩) := by
  have hsub : m + 1 - (m + 1 - d) = d := by omega
  unfold HasOverlap
  rw [hsub]
  constructor
  · rintro (h | h)
    · refine ⟨false, fun t ht => ?_⟩
      have hget := congrArg (fun l => l[t]?) h
      simp only [List.getElem?_take, List.getElem?_drop, List.getElem?_ofFn,
        show t < m + 1 - d by omega, ↓reduceIte, show d + t < m + 1 by omega, ↓reduceDIte] at hget
      rw [dite_eq_left (by omega)] at hget
      simpa using hget
    · refine ⟨true, fun t ht => ?_⟩
      have hget := congrArg (fun l => l[t]?) h
      simp only [List.getElem?_take, List.getElem?_map, List.getElem?_drop, List.getElem?_ofFn,
        show t < m + 1 - d by omega, ↓reduceIte, show d + t < m + 1 by omega, ↓reduceDIte,
        Option.map_some] at hget
      rw [dite_eq_left (by omega)] at hget
      simpa using hget
  · rintro ⟨σ, hσ⟩
    cases σ
    · left
      rw [List.ext_getElem_iff]
      simp only [List.length_take, List.length_drop, List.length_ofFn, List.getElem_take,
        List.getElem_drop, List.getElem_ofFn]
      exact ⟨by omega, fun t _ h2 => by simpa using hσ t (by omega)⟩
    · right
      rw [List.ext_getElem_iff]
      simp only [List.length_take, List.length_drop, List.length_map, List.length_ofFn,
        List.getElem_take, List.getElem_map, List.getElem_drop, List.getElem_ofFn]
      exact ⟨by omega, fun t _ h2 => by simpa using hσ t (by omega)⟩

private noncomputable def singCount (a : Fin (m + 1) → Bool) (n : ℕ) : ℕ :=
  Nat.card {u : Fin n → Bool // IsSingletonWord a u}

private noncomputable def firstEndCount (a : Fin (m + 1) → Bool) (n : ℕ) : ℕ :=
  Nat.card {u : Fin n → Bool // IsFirstEndWord a n u}

private theorem singCount_succ_add_firstEndCount (a : Fin (m + 1) → Bool) (n : ℕ) :
    singCount a (n + 1) + firstEndCount a (n + 1) = 2 * singCount a n := by
  classical
  let app1 : (Fin n → Bool) → Bool → (Fin (n + 1) → Bool) :=
    fun u b => Fin.append u (fun _ : Fin 1 => b)
  let e : ({u : Fin n → Bool // IsSingletonWord a u} × Bool) ≃
      ({w : Fin (n + 1) → Bool // IsSingletonWord a w} ⊕
        {w : Fin (n + 1) → Bool // IsFirstEndWord a (n + 1) w}) :=
    Equiv.ofBijective
      (fun p =>
        let w := app1 p.1.1 p.2
        if hs : IsSingletonWord a w then Sum.inl ⟨w, hs⟩
        else Sum.inr ⟨w, by
          have hpre : ∀ i, i + m < n → ¬ KeywordApplicable a i w := fun i hi =>
            mt (applicable_append_right_iff a i p.1.1 _ hi).mp (p.1.2 i)
          -- Since `¬ IsSingletonWord a w`, some `i` is applicable; it must satisfy `i + m = n`.
          have hex : ∃ i, KeywordApplicable a i w := by
            unfold IsSingletonWord at hs; push Not at hs; exact hs
          obtain ⟨i, hai⟩ := hex
          have hi_lt : i + m < n + 1 := hai.choose
          have hi_ge : n ≤ i + m := by
            by_contra hlt; exact hpre i (by omega) hai
          have hmn : m + 1 ≤ n + 1 := by omega
          have hi_eq : i = n + 1 - (m + 1) := by omega
          refine ⟨hmn, hi_eq ▸ hai, fun j hj => hpre j (by omega)⟩⟩)
      (by
        constructor
        · rintro ⟨⟨u₁, hu₁⟩, b₁⟩ ⟨⟨u₂, hu₂⟩, b₂⟩ heq
          dsimp only at heq
          have happ : app1 u₁ b₁ = app1 u₂ b₂ := by
            split_ifs at heq with h1 h2
            · exact congrArg Subtype.val (Sum.inl.inj heq)
            · exact congrArg Subtype.val (Sum.inr.inj heq)
          have hu : u₁ = u₂ := by
            funext j
            have := congrFun happ (Fin.castAdd 1 j)
            simpa [app1] using this
          have hb : b₁ = b₂ := by
            have := congrFun happ (Fin.natAdd n 0)
            simpa [app1] using this
          exact Prod.ext (Subtype.ext hu) hb
        · rintro (⟨w, hw⟩ | ⟨w, hw⟩)
          · let u : Fin n → Bool := fun j => w (Fin.castAdd 1 j)
            let b : Bool := w (Fin.last n)
            have hwu : app1 u b = w := by
              funext j
              refine Fin.addCases (fun j₁ => by simp [app1, u]) (fun j₂ => ?_) j
              have hj2 : j₂ = 0 := Subsingleton.elim j₂ 0
              subst hj2
              simp only [app1, b, Fin.append_right, Fin.last]
              congr 1
            have hu_sing : IsSingletonWord a u := by
              intro i hai
              have hi : i + m < n := hai.choose
              exact hw i (hwu ▸ (applicable_append_right_iff a i u _ hi).mpr hai)
            refine ⟨(⟨u, hu_sing⟩, b), ?_⟩
            simp only [hwu, hw, ↓reduceDIte]
          · let u : Fin n → Bool := fun j => w (Fin.castAdd 1 j)
            let b : Bool := w (Fin.last n)
            have hwu : app1 u b = w := by
              funext j
              refine Fin.addCases (fun j₁ => by simp [app1, u]) (fun j₂ => ?_) j
              have hj2 : j₂ = 0 := Subsingleton.elim j₂ 0
              subst hj2
              simp only [app1, b, Fin.append_right, Fin.last]
              congr 1
            have hu_sing : IsSingletonWord a u := by
              intro i hai
              have hi : i + m < n := hai.choose
              exact hw.2.2 i (by omega) (hwu ▸ (applicable_append_right_iff a i u _ hi).mpr hai)
            have hnot_sing : ¬ IsSingletonWord a w := fun hs => hs _ hw.2.1
            refine ⟨(⟨u, hu_sing⟩, b), ?_⟩
            simp only [hwu, hnot_sing, ↓reduceDIte])
  have hcard := Nat.card_congr e
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm,
    Nat.card_sum] at hcard
  exact hcard.symm

private theorem singCount_of_le (a : Fin (m + 1) → Bool) {n : ℕ} (hn : n ≤ m) :
    singCount a n = 2 ^ n := by
  have hall : ∀ u : Fin n → Bool, IsSingletonWord a u := fun u i ⟨h, _⟩ => by omega
  let e : {u : Fin n → Bool // IsSingletonWord a u} ≃ (Fin n → Bool) :=
    ⟨Subtype.val, fun u => ⟨u, hall u⟩, fun _ => rfl, fun _ => rfl⟩
  rw [singCount, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

private theorem firstEndCount_of_le (a : Fin (m + 1) → Bool) {n : ℕ} (hn : n ≤ m) :
    firstEndCount a n = 0 := by
  have hempty : IsEmpty {u : Fin n → Bool // IsFirstEndWord a n u} :=
    ⟨fun ⟨_, h⟩ => by have := h.1; omega⟩
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

private theorem firstEndCount_eq_two (a : Fin (m + 1) → Bool) :
    firstEndCount a (m + 1) = 2 := by
  let e : Bool ≃ {u : Fin (m + 1) → Bool // IsFirstEndWord a (m + 1) u} :=
    Equiv.ofBijective
      (fun b => ⟨fun t => xor b (a t), ⟨le_rfl, ⟨by omega, by
        cases b
        · exact Or.inl fun t => by simp
        · exact Or.inr fun t => by simp⟩, fun i hi => by omega⟩⟩)
      (by
        constructor
        · intro b₁ b₂ heq
          have h0 := congrFun (congrArg Subtype.val heq) 0
          dsimp only at h0
          revert h0; cases b₁ <;> cases b₂ <;> cases a 0 <;> decide
        · rintro ⟨u, -, ⟨_, hw⟩, -⟩
          rcases hw with hw | hw
          · exact ⟨false, Subtype.ext (funext fun t => by simpa using (hw t).symm)⟩
          · exact ⟨true, Subtype.ext (funext fun t => by simpa using (hw t).symm)⟩)
  rw [firstEndCount, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Guibas-Odlyzko correlation identity for `singCount` and `firstEndCount`. -/
private theorem guibas_odlyzko (a : Fin (m + 1) → Bool) {n : ℕ} (hn : m + 1 ≤ n) :
    2 * singCount a (n - (m + 1)) =
      ∑ d ∈ Finset.range (m + 1),
        if HasOverlap a (m + 1 - d) then firstEndCount a (n - d) else 0 := by
  classical
  -- Set `W` of words of length `n` whose prefix of length `n - (m + 1)` avoids `{a, !a}`
  -- and whose suffix of length `m + 1` matches `{a, !a}`.
  let W := {w : Fin n → Bool //
    (∀ i, i + m < n - (m + 1) → ¬ KeywordApplicable a i w) ∧
    KeywordApplicable a (n - (m + 1)) w}
  have hcardW : Nat.card W = 2 * singCount a (n - (m + 1)) := by
    have hsum : (n - (m + 1)) + (m + 1) = n := by omega
    let mkW : ({u : Fin (n - (m + 1)) → Bool // IsSingletonWord a u} × Bool) → W :=
      fun ⟨⟨u, hu⟩, b⟩ =>
        ⟨(Fin.append u (fun t => xor b (a t))) ∘ Fin.cast hsum.symm, by
          constructor
          · intro i hi hai
            have hai' : KeywordApplicable a i (Fin.append u (fun t => xor b (a t))) := by
              obtain ⟨_, hw⟩ := hai
              refine ⟨by omega, ?_⟩
              rcases hw with hw | hw
              · left; intro t; exact hw t
              · right; intro t; exact hw t
            exact hu i ((applicable_append_right_iff a i u _ hi).mp hai')
          · refine ⟨by omega, ?_⟩
            cases b
            · left; intro t
              simp only [Function.comp_apply, Fin.cast]
              have hidx : (⟨n - (m + 1) + t.val, by have := t.isLt; omega⟩ :
                  Fin ((n - (m + 1)) + (m + 1))) = Fin.natAdd (n - (m + 1)) t := rfl
              rw [hidx, Fin.append_right]; simp
            · right; intro t
              simp only [Function.comp_apply, Fin.cast]
              have hidx : (⟨n - (m + 1) + t.val, by have := t.isLt; omega⟩ :
                  Fin ((n - (m + 1)) + (m + 1))) = Fin.natAdd (n - (m + 1)) t := rfl
              rw [hidx, Fin.append_right]; simp⟩
    have hbij : Function.Bijective mkW := by
      constructor
      · rintro ⟨⟨u₁, hu₁⟩, b₁⟩ ⟨⟨u₂, hu₂⟩, b₂⟩ heq
        have hfun := congrArg Subtype.val heq
        have hu : u₁ = u₂ := by
          funext j
          have hj := congrFun hfun ⟨j.val, by have := j.isLt; omega⟩
          simp only [mkW, Function.comp_apply, Fin.cast] at hj
          have hidx : (⟨j.val, by have := j.isLt; omega⟩ : Fin ((n - (m + 1)) + (m + 1))) =
              Fin.castAdd (m + 1) j := rfl
          simpa only [hidx, Fin.append_left] using hj
        have hb : b₁ = b₂ := by
          have hj := congrFun hfun ⟨n - (m + 1), by omega⟩
          simp only [mkW, Function.comp_apply, Fin.cast] at hj
          have hidx : (⟨n - (m + 1), by omega⟩ : Fin ((n - (m + 1)) + (m + 1))) =
              Fin.natAdd (n - (m + 1)) 0 := by apply Fin.ext; simp [Fin.natAdd]
          simp only [hidx, Fin.append_right] at hj
          revert hj; cases b₁ <;> cases b₂ <;> cases a 0 <;> decide
        exact Prod.ext (Subtype.ext hu) hb
      · rintro ⟨w, hpre, hsuf⟩
        let u : Fin (n - (m + 1)) → Bool := fun j => w ⟨j.val, by have := j.isLt; omega⟩
        obtain ⟨_, hw⟩ := hsuf
        have hu_sing : IsSingletonWord a u := by
          intro i hai
          have hi : i + m < n - (m + 1) := hai.choose
          refine hpre i hi ⟨by omega, ?_⟩
          obtain ⟨_, hwu⟩ := hai
          rcases hwu with hwu | hwu
          · left; intro t; exact hwu t
          · right; intro t; exact hwu t
        rcases hw with hw | hw
        · refine ⟨(⟨u, hu_sing⟩, false), Subtype.ext (funext fun j => ?_)⟩
          simp only [mkW, Function.comp_apply, Fin.cast]
          by_cases hj : j.val < n - (m + 1)
          · have hidx : (⟨j.val, by omega⟩ : Fin ((n - (m + 1)) + (m + 1))) =
                Fin.castAdd (m + 1) ⟨j.val, hj⟩ := rfl
            rw [hidx, Fin.append_left]
          · have hidx : (⟨j.val, by omega⟩ : Fin ((n - (m + 1)) + (m + 1))) =
                Fin.natAdd (n - (m + 1)) ⟨j.val - (n - (m + 1)), by have := j.isLt; omega⟩ := by
              apply Fin.ext; simp [Fin.natAdd]; omega
            rw [hidx, Fin.append_right, Bool.false_xor,
              ← hw ⟨j.val - (n - (m + 1)), by have := j.isLt; omega⟩]
            congr 1; apply Fin.ext; dsimp only; omega
        · refine ⟨(⟨u, hu_sing⟩, true), Subtype.ext (funext fun j => ?_)⟩
          simp only [mkW, Function.comp_apply, Fin.cast]
          by_cases hj : j.val < n - (m + 1)
          · have hidx : (⟨j.val, by omega⟩ : Fin ((n - (m + 1)) + (m + 1))) =
                Fin.castAdd (m + 1) ⟨j.val, hj⟩ := rfl
            rw [hidx, Fin.append_left]
          · have hidx : (⟨j.val, by omega⟩ : Fin ((n - (m + 1)) + (m + 1))) =
                Fin.natAdd (n - (m + 1)) ⟨j.val - (n - (m + 1)), by have := j.isLt; omega⟩ := by
              apply Fin.ext; simp [Fin.natAdd]; omega
            rw [hidx, Fin.append_right, Bool.true_xor,
              ← hw ⟨j.val - (n - (m + 1)), by have := j.isLt; omega⟩]
            congr 1; apply Fin.ext; dsimp only; omega
    rw [← Nat.card_congr (Equiv.ofBijective mkW hbij), Nat.card_prod,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]
    rfl
  -- Partition `W` by `d = (n - (m + 1)) - min_occurrence(w) ∈ Fin (m + 1)`.
  let minOcc : W → ℕ := fun w => Nat.find (⟨n - (m + 1), w.2.2⟩ : ∃ i, KeywordApplicable a i w.1)
  let dOf : W → Fin (m + 1) := fun w =>
    ⟨(n - (m + 1)) - minOcc w, by
      have hle : minOcc w ≤ n - (m + 1) := Nat.find_min' _ w.2.2
      have hge : n - (m + 1) ≤ minOcc w + m := by
        by_contra hlt
        exact w.2.1 (minOcc w) (by omega)
          (Nat.find_spec (⟨n - (m + 1), w.2.2⟩ : ∃ i, KeywordApplicable a i w.1))
      omega⟩
  -- For each `d : Fin (m + 1)`, the fiber `{w : W // dOf w = d}` has cardinality
  -- `if HasOverlap a (m + 1 - d.val) then firstEndCount a (n - d.val) else 0`.
  have hfiber : ∀ d : Fin (m + 1),
      Nat.card {w : W // dOf w = d} =
        if HasOverlap a (m + 1 - d.val) then firstEndCount a (n - d.val) else 0 := by
    intro d
    have hd : d.val ≤ m := by omega
    by_cases hov : HasOverlap a (m + 1 - d.val)
    · rw [ite_eq_left hov]
      obtain ⟨σ, hσ⟩ := (hasOverlap_iff_exists_xor a hd).mp hov
      -- Bijection between `{w : W // dOf w = d}` and `IsFirstEndWord a (n - d.val)`.
      let toV : {w : W // dOf w = d} →
          {v : Fin (n - d.val) → Bool // IsFirstEndWord a (n - d.val) v} :=
        fun ⟨w, hdw⟩ =>
          ⟨fun j => w.1 ⟨j.val, by have := j.isLt; omega⟩, by
            have hmin_spec := Nat.find_spec (⟨n - (m + 1), w.2.2⟩ : ∃ i, KeywordApplicable a i w.1)
            have hmin_le : minOcc w ≤ n - (m + 1) := Nat.find_min' _ w.2.2
            have hdval : (n - (m + 1)) - minOcc w = d.val := congrArg Fin.val hdw
            have hmin_eq : minOcc w = n - d.val - (m + 1) := by omega
            have hmn_d : m + 1 ≤ n - d.val := by omega
            refine ⟨hmn_d, ?_, ?_⟩
            · rw [← hmin_eq]
              obtain ⟨_, hw⟩ := hmin_spec
              refine ⟨by omega, ?_⟩
              rcases hw with hw | hw
              · left; intro t; exact hw t
              · right; intro t; exact hw t
            · intro i hi hai
              have hai' : KeywordApplicable a i w.1 := by
                obtain ⟨_, hw⟩ := hai
                refine ⟨by omega, ?_⟩
                rcases hw with hw | hw
                · left; intro t; exact hw t
                · right; intro t; exact hw t
              have hmin_def : minOcc w =
                  Nat.find (⟨n - (m + 1), w.2.2⟩ : ∃ i, KeywordApplicable a i w.1) := rfl
              exact Nat.find_min (⟨n - (m + 1), w.2.2⟩ : ∃ i, KeywordApplicable a i w.1)
                (by rw [← hmin_def]; omega) hai'⟩
      have hbij : Function.Bijective toV := by
        constructor
        · rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
          have hv := congrArg Subtype.val heq
          -- `w₁` and `w₂` agree on `[0, n - d.val)` and both match `{a, !a}` at `n - (m + 1)`.
          -- Since `n - (m + 1) < n - d.val`, they agree at `n - (m + 1)`, so they match the SAME
          -- polarity (`a` or `!a`) on `[n - (m + 1), n)`, hence agree everywhere!
          have hpre_eq : ∀ k : Fin n, k.val < n - d.val → w₁.1 k = w₂.1 k := fun k hk =>
            congrFun hv ⟨k.val, hk⟩
          have h0_eq : w₁.1 ⟨n - (m + 1), by omega⟩ = w₂.1 ⟨n - (m + 1), by omega⟩ :=
            hpre_eq ⟨n - (m + 1), by omega⟩ (by dsimp only; omega)
          have hsuf_eq : ∀ k : Fin n, n - (m + 1) ≤ k.val → w₁.1 k = w₂.1 k := by
            obtain ⟨_, h1⟩ := w₁.2.2
            obtain ⟨_, h2⟩ := w₂.2.2
            intro k hk
            let t : Fin (m + 1) := ⟨k.val - (n - (m + 1)), by have := k.isLt; omega⟩
            have hkt : (⟨n - (m + 1) + t.val, by have := t.isLt; omega⟩ : Fin n) = k :=
              Fin.ext (by dsimp [t]; omega)
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · rw [← hkt, h1 t, h2 t]
            · exfalso
              have e1 := h1 0; have e2 := h2 0
              simp only [Fin.val_zero, add_zero] at e1 e2
              rw [e1, e2] at h0_eq; exact Bool.not_ne_self _ h0_eq.symm
            · exfalso
              have e1 := h1 0; have e2 := h2 0
              simp only [Fin.val_zero, add_zero] at e1 e2
              rw [e1, e2] at h0_eq; exact Bool.not_ne_self _ h0_eq
            · rw [← hkt, h1 t, h2 t]
          apply Subtype.ext; apply Subtype.ext; funext k
          by_cases hk : k.val < n - d.val
          · exact hpre_eq k hk
          · exact hsuf_eq k (by omega)
        · rintro ⟨v, hmn_d, hv_app, hv_pre⟩
          -- Determine polarity `b` of `v` at `i₀ = n - d.val - (m + 1)`: `v(i₀ + t) = b ^^ a(t)`.
          let i₀ := n - d.val - (m + 1)
          have hb_ex : ∃ b : Bool, ∀ t : Fin (m + 1),
              v ⟨i₀ + t.val, by have := t.isLt; omega⟩ = xor b (a t) := by
            obtain ⟨_, hw⟩ := hv_app
            rcases hw with hw | hw
            · exact ⟨false, fun t => by simpa using hw t⟩
            · exact ⟨true, fun t => by simpa using hw t⟩
          obtain ⟨b, hb⟩ := hb_ex
          -- Extend `v` to `w : Fin n → Bool` using `(b ^^ σ) ^^ a` on `[n - (m + 1), n)`.
          let w : Fin n → Bool := fun k =>
            if hk : k.val < n - d.val then v ⟨k.val, hk⟩
            else xor (xor b σ) (a ⟨k.val - (n - (m + 1)), by have := k.isLt; omega⟩)
          have hw_suf : ∀ t : Fin (m + 1),
              w ⟨n - (m + 1) + t.val, by have := t.isLt; omega⟩ = xor (xor b σ) (a t) := by
            intro t
            dsimp [w]
            split_ifs with hk
            · -- Position `n - (m + 1) + t = i₀ + (d + t)` lies in the overlap!
              have hdt : d.val + t.val ≤ m := by omega
              have hfin : (⟨n - (m + 1) + t.val, hk⟩ : Fin (n - d.val)) =
                  ⟨i₀ + (d.val + t.val), by omega⟩ := Fin.ext (by dsimp [i₀]; omega)
              rw [hfin, hb ⟨d.val + t.val, by omega⟩]
              have hov_t := hσ t.val hdt
              -- `a t = σ ^^ a (d + t)` implies `b ^^ a (d + t) = (b ^^ σ) ^^ a t`.
              revert hov_t
              cases b <;> cases σ <;> cases a t <;> cases a ⟨d.val + t.val, by omega⟩ <;> decide
            · congr 2; apply Fin.ext; dsimp only; omega
          have hw_app_suf : KeywordApplicable a (n - (m + 1)) w := by
            refine ⟨by omega, ?_⟩
            cases hbs : xor b σ
            · left; intro t; simpa [hbs] using hw_suf t
            · right; intro t; simpa [hbs] using hw_suf t
          have hw_app_i₀ : KeywordApplicable a i₀ w := by
            obtain ⟨_, hw⟩ := hv_app
            refine ⟨by omega, ?_⟩
            rcases hw with hw | hw
            · left; intro t
              dsimp [w]; rw [dite_eq_left (by dsimp [i₀]; have := t.isLt; omega)]
              exact hw t
            · right; intro t
              dsimp [w]; rw [dite_eq_left (by dsimp [i₀]; have := t.isLt; omega)]
              exact hw t
          have hw_no_before : ∀ i < i₀, ¬ KeywordApplicable a i w := by
            intro i hi hai
            refine hv_pre i hi ⟨by omega, ?_⟩
            obtain ⟨_, hw⟩ := hai
            rcases hw with hw | hw
            · left; intro t
              have := hw t
              dsimp [w] at this
              rwa [dite_eq_left (by have := t.isLt; omega)] at this
            · right; intro t
              have := hw t
              dsimp [w] at this
              rwa [dite_eq_left (by have := t.isLt; omega)] at this
          have hw_W : (∀ i, i + m < n - (m + 1) → ¬ KeywordApplicable a i w) ∧
              KeywordApplicable a (n - (m + 1)) w :=
            ⟨fun i hi => hw_no_before i (by dsimp [i₀]; omega), hw_app_suf⟩
          have hd_eq : dOf ⟨w, hw_W⟩ = d := by
            apply Fin.ext
            dsimp [dOf]
            have hmin_eq : minOcc ⟨w, hw_W⟩ = i₀ := by
              refine le_antisymm (Nat.find_min' _ hw_app_i₀) ?_
              by_contra hlt
              have hmin_def : minOcc ⟨w, hw_W⟩ =
                  Nat.find (⟨n - (m + 1), hw_W.2⟩ : ∃ i, KeywordApplicable a i w) := rfl
              rw [hmin_def] at hlt
              exact hw_no_before _ (by omega)
                (Nat.find_spec (⟨n - (m + 1), hw_W.2⟩ : ∃ i, KeywordApplicable a i w))
            rw [hmin_eq]; dsimp [i₀]; omega
          refine ⟨⟨⟨w, hw_W⟩, hd_eq⟩, Subtype.ext (funext fun j => ?_)⟩
          simp only [toV, w, dite_eq_left j.isLt]
      exact Nat.card_congr (Equiv.ofBijective toV hbij)
    · rw [ite_eq_right hov]
      -- No `w : W` can have `dOf w = d` when `¬ HasOverlap a (m + 1 - d.val)`.
      have hempty : IsEmpty {w : W // dOf w = d} := by
        refine ⟨fun ⟨w, hdw⟩ => hov ?_⟩
        rw [hasOverlap_iff_exists_xor a hd]
        have hmin_spec := Nat.find_spec (⟨n - (m + 1), w.2.2⟩ : ∃ i, KeywordApplicable a i w.1)
        have hmin_le : minOcc w ≤ n - (m + 1) := Nat.find_min' _ w.2.2
        have hdval : (n - (m + 1)) - minOcc w = d.val := congrArg Fin.val hdw
        have h1 : ∃ b : Bool, ∀ t : Fin (m + 1),
            w.1 ⟨minOcc w + t.val, by have := t.isLt; omega⟩ = xor b (a t) := by
          obtain ⟨_, hw⟩ := hmin_spec
          rcases hw with hw | hw
          · exact ⟨false, fun t => by simpa using hw t⟩
          · exact ⟨true, fun t => by simpa using hw t⟩
        have h2 : ∃ c : Bool, ∀ t : Fin (m + 1),
            w.1 ⟨n - (m + 1) + t.val, by have := t.isLt; omega⟩ = xor c (a t) := by
          obtain ⟨_, hw⟩ := w.2.2
          rcases hw with hw | hw
          · exact ⟨false, fun t => by simpa using hw t⟩
          · exact ⟨true, fun t => by simpa using hw t⟩
        obtain ⟨b, hb⟩ := h1
        obtain ⟨c, hc⟩ := h2
        refine ⟨xor b c, fun t ht => ?_⟩
        have e1 := hb ⟨d.val + t, by omega⟩
        have e2 := hc ⟨t, by omega⟩
        have hfin : (⟨minOcc w + (d.val + t), by omega⟩ : Fin n) =
            ⟨n - (m + 1) + t, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hfin] at e1
        have heq := e1.symm.trans e2
        revert heq
        cases b <;> cases c <;> cases a ⟨t, by omega⟩ <;> cases a ⟨d.val + t, by omega⟩ <;> decide
      exact Nat.card_eq_zero.mpr (Or.inl hempty)
  -- Sum over `d : Fin (m + 1)` using `Equiv.sigmaFiberEquiv dOf`.
  rw [← hcardW, ← Nat.card_congr (Equiv.sigmaFiberEquiv dOf),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hsum_fin : ∑ d : Fin (m + 1), Fintype.card {w : W // dOf w = d} =
      ∑ d ∈ Finset.range (m + 1),
        if HasOverlap a (m + 1 - d) then firstEndCount a (n - d) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun d =>
      if HasOverlap a (m + 1 - d) then firstEndCount a (n - d) else 0)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Nat.card_eq_fintype_card, hfiber d]
  exact hsum_fin

end KeywordSubstitutionClassesComplete

open KeywordSubstitutionClassesComplete in
/-- **Parity of the smallest index in a non-commuting list.** Let $a$ be a binary keyword of
length $m + 1$, let $n$ and $i$ be natural numbers, and for each index $k$ let
$\varphi_k$ be the simple map of $a$ at letter $k$ on binary words of length $n$. Let
$l = [j_1, \dots, j_r]$ be a list of indices that are all greater than $i$, and let
$\varphi_l = \varphi_{j_r} \circ \dots \circ \varphi_{j_1}$ be the map that applies
$\varphi_{j_1}$ first. Suppose that $\varphi_i \circ \varphi_l \ne \varphi_l \circ \varphi_i$
as maps on words of length $n$, and that the list $[i, j_1, \dots, j_r, i]$, applied from left
to right, acts completely on some word of length $n$ (each map in turn changes the word). Then
every entry $j$ of $l$ with $j \le j'$ for all entries $j'$ of $l$ occurs an even number of
times in $l$.

Bates et al. (Lemma 8) assume $i < n$; the statement for all natural numbers $i$ (vacuous when
$i \ge n$ since $\varphi_i$ is then the identity) is derived here.

Source: Erik Bates, Blan Morrison, Mason Rogers, Arianna Serafini and Anav Sood,
*A New Combinatorial Interpretation of Partial Sums of m-Step Fibonacci Numbers*,
Journal of Integer Sequences 28 (2025), Article 25.6.6, Lemma 8
(`jis-2025-25.6.6-lem-8`). -/
public theorem even_count_min_of_keywordActsCompletely {m n : ℕ}
    (a : Fin (m + 1) → Bool) (i : ℕ) (l : List ℕ) (hl : ∀ j ∈ l, i < j)
    (hcomm : (fun u : Fin n → Bool => keywordSimpleMap a i (keywordListApply a l u)) ≠
      fun u => keywordListApply a l (keywordSimpleMap a i u))
    (hacts : ∃ x : Fin n → Bool, KeywordActsCompletely a (i :: (l ++ [i])) x) :
    ∀ j ∈ l, (∀ j' ∈ l, j ≤ j') → Even (l.count j) :=
  even_count_min_aux a i l hl hcomm hacts

open KeywordSubstitutionClassesComplete in
/-- **Keyword equivalence is stable under concatenation.** Let $a$ be a binary keyword, let $u$
and $v$ be binary words of length $n$, and let $w$ be a binary word of length $n'$. Writing $xy$
for the concatenation of words $x$ and $y$, we have $u \sim_a v$ if and only if
$uw \sim_a vw$, and $u \sim_a v$ if and only if $wu \sim_a wv$.

Source: Erik Bates, Blan Morrison, Mason Rogers, Arianna Serafini and Anav Sood,
*A New Combinatorial Interpretation of Partial Sums of m-Step Fibonacci Numbers*,
Journal of Integer Sequences 28 (2025), Article 25.6.6, Lemma 6
(`jis-2025-25.6.6-lem-6`). -/
public theorem keywordEquiv_append_iff {m n n' : ℕ} (a : Fin (m + 1) → Bool)
    (u v : Fin n → Bool) (w : Fin n' → Bool) :
    (KeywordEquiv a u v ↔ KeywordEquiv a (Fin.append u w) (Fin.append v w)) ∧
      (KeywordEquiv a u v ↔ KeywordEquiv a (Fin.append w u) (Fin.append w v)) := by
  refine ⟨keywordEquiv_append_right_iff a u v w, ?_⟩
  rw [← keywordEquiv_revWord_iff a u v,
    keywordEquiv_append_right_iff (revWord a) (revWord u) (revWord v) (revWord w),
    ← keywordEquiv_comp_cast (Nat.add_comm n' n),
    ← revWord_append w u, ← revWord_append w v, keywordEquiv_revWord_iff]

open KeywordSubstitutionClassesComplete in
/-- **Keyword classes are counted by partial sums of $m$-step Fibonacci numbers.** Let
$m \ge 1$, $n \ge 0$, and let $F_0, F_1, F_2, \dots$ be the $m$-step Fibonacci numbers:
$F_0 = 1$, $F_k = 2^{k-1}$ for $1 \le k \le m - 1$, and
$F_k = F_{k-1} + F_{k-2} + \dots + F_{k-m}$ for $k \ge m$. Then for every binary keyword $a$ of
length $m + 1$, the number of equivalence classes of the relation $\sim_a$ on binary words of
length $n$ is $F_0 + F_1 + \dots + F_n$.

Source: derived here for $n = 0$ (where the single empty word gives $1 = F_0$); the case $n \ge 1$
is Erik Bates, Blan Morrison, Mason Rogers, Arianna Serafini and Anav Sood,
*A New Combinatorial Interpretation of Partial Sums of m-Step Fibonacci Numbers*,
Journal of Integer Sequences 28 (2025), Article 25.6.6, Theorem 1
(`jis-2025-25.6.6-thm-1`). -/
public theorem card_quot_keywordEquiv_eq_sum_mStepFibonacci
    (m n : ℕ) (hm : 1 ≤ m) (F : ℕ → ℕ) (hF0 : F 0 = 1)
    (hFinit : ∀ k, 1 ≤ k → k ≤ m - 1 → F k = 2 ^ (k - 1))
    (hFrec : ∀ k, m ≤ k → F k = ∑ t ∈ Finset.Icc 1 m, F (k - t))
    (a : Fin (m + 1) → Bool) :
    Nat.card (Quot (KeywordEquiv (n := n) a)) = ∑ j ∈ Finset.range (n + 1), F j := by
  let S : ℕ → ℝ := fun k => (Nat.card (Quot (KeywordEquiv (n := k) a)) : ℝ)
  have hS := (sum_mStepFibonacci_iff_recurrence m hm F hF0 hFinit hFrec S).mpr ⟨?_, ?_⟩ n
  · dsimp [S] at hS
    exact_mod_cast hS
  · intro k hk
    dsimp [S]
    exact_mod_cast card_quot_of_le a hk
  · intro k hk
    dsimp [S]
    have hrec : (Nat.card (Quot (KeywordEquiv (n := k) a)) : ℝ) +
        (Nat.card (Quot (KeywordEquiv (n := k - m - 1) a)) : ℝ) =
        2 * (Nat.card (Quot (KeywordEquiv (n := k - 1) a)) : ℝ) := by
      exact_mod_cast card_quot_recurrence a hk
    linarith

open KeywordSubstitutionClassesComplete in
/-- **Keywords with equally many singleton classes.** Let $a$ and $b$ be binary keywords of
length $m + 1$. The relations $\sim_a$ and $\sim_b$ have the same number of one-element
equivalence classes on binary words of length $n$ for every $n \ge 0$ if and only if, for every
$i$ with $1 \le i \le m + 1$, the following holds for $a$ exactly when it holds for $b$: the
prefix of length $i$ of the keyword equals its suffix of length $i$ or the letterwise negation
of that suffix.

Source: Erik Bates, Blan Morrison, Mason Rogers, Arianna Serafini and Anav Sood,
*A New Combinatorial Interpretation of Partial Sums of m-Step Fibonacci Numbers*,
Journal of Integer Sequences 28 (2025), Article 25.6.6, Proposition 10
(`jis-2025-25.6.6-prop-10`). -/
public theorem card_singleton_classes_eq_iff {m : ℕ} (a b : Fin (m + 1) → Bool) :
    (∀ n : ℕ, Nat.card {u : Fin n → Bool // ∀ v, KeywordEquiv a u v → v = u} =
        Nat.card {u : Fin n → Bool // ∀ v, KeywordEquiv b u v → v = u}) ↔
      ∀ i, 1 ≤ i → i ≤ m + 1 →
        (((List.ofFn a).take i = (List.ofFn a).drop (m + 1 - i) ∨
            (List.ofFn a).take i = ((List.ofFn a).drop (m + 1 - i)).map not) ↔
          ((List.ofFn b).take i = (List.ofFn b).drop (m + 1 - i) ∨
            (List.ofFn b).take i = ((List.ofFn b).drop (m + 1 - i)).map not)) := by
  have hcard_eq : ∀ (c : Fin (m + 1) → Bool) (n : ℕ),
      Nat.card {u : Fin n → Bool // ∀ v, KeywordEquiv c u v → v = u} = singCount c n := by
    intro c n
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun u => isSingletonWord_iff c u))
  simp only [hcard_eq]
  change (∀ n, singCount a n = singCount b n) ↔
    ∀ i, 1 ≤ i → i ≤ m + 1 → (HasOverlap a i ↔ HasOverlap b i)
  have hov_top : ∀ c : Fin (m + 1) → Bool, HasOverlap c (m + 1) := by
    intro c; left; simp
  constructor
  · intro hsing
    have hf_eq : ∀ n, firstEndCount a n = firstEndCount b n := by
      intro n
      cases n with
      | zero => rw [firstEndCount_of_le a (Nat.zero_le m), firstEndCount_of_le b (Nat.zero_le m)]
      | succ n =>
        have ha := singCount_succ_add_firstEndCount a n
        have hb := singCount_succ_add_firstEndCount b n
        rw [hsing n, hsing (n + 1)] at ha
        omega
    -- Induct on `d = m + 1 - i` for `0 ≤ d ≤ m`.
    have hd_iff : ∀ d, d ≤ m → (HasOverlap a (m + 1 - d) ↔ HasOverlap b (m + 1 - d)) := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro hd
        by_cases hd0 : d = 0
        · subst hd0; simp [hov_top]
        · have hga := guibas_odlyzko a (n := m + 1 + d) (by omega)
          have hgb := guibas_odlyzko b (n := m + 1 + d) (by omega)
          rw [hsing] at hga
          have hsum_eq := hga.symm.trans hgb
          -- Split `Finset.range (m + 1)` into `< d`, `= d`, and `> d`.
          have hterm_eq : ∀ d' ∈ Finset.range (m + 1), d' ≠ d →
              (if HasOverlap a (m + 1 - d') then firstEndCount a (m + 1 + d - d') else 0) =
              (if HasOverlap b (m + 1 - d') then firstEndCount b (m + 1 + d - d') else 0) := by
            intro d' hd' hne
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · simp only [ih d' hlt (by omega), hf_eq]
            · have hle : m + 1 + d - d' ≤ m := by omega
              rw [firstEndCount_of_le a hle, firstEndCount_of_le b hle]
              simp
          have hd_mem : d ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
          rw [← Finset.add_sum_erase _ _ hd_mem, ← Finset.add_sum_erase _ _ hd_mem] at hsum_eq
          have herase :
              ∑ x ∈ (Finset.range (m + 1)).erase d,
                (if HasOverlap a (m + 1 - x) then firstEndCount a (m + 1 + d - x) else 0) =
              ∑ x ∈ (Finset.range (m + 1)).erase d,
                (if HasOverlap b (m + 1 - x) then firstEndCount b (m + 1 + d - x) else 0) :=
            Finset.sum_congr rfl fun x hx =>
              hterm_eq x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)
          rw [herase] at hsum_eq
          have hsub : m + 1 + d - d = m + 1 := by omega
          rw [hsub, firstEndCount_eq_two a, firstEndCount_eq_two b] at hsum_eq
          have hite : (if HasOverlap a (m + 1 - d) then 2 else 0) =
              (if HasOverlap b (m + 1 - d) then 2 else 0) := by omega
          by_cases ha : HasOverlap a (m + 1 - d) <;> by_cases hb : HasOverlap b (m + 1 - d)
          · exact iff_of_true ha hb
          · simp [ha, hb] at hite
          · simp [ha, hb] at hite
          · exact iff_of_false ha hb
    intro i hi1 hi2
    have h := hd_iff (m + 1 - i) (by omega)
    rwa [show m + 1 - (m + 1 - i) = i by omega] at h
  · intro hov
    -- Strong induction on `n`: both `singCount` and `firstEndCount` agree at `n`.
    have hboth : ∀ n, singCount a n = singCount b n ∧ firstEndCount a n = firstEndCount b n := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        by_cases hn : n ≤ m
        · exact ⟨(singCount_of_le a hn).trans (singCount_of_le b hn).symm,
            (firstEndCount_of_le a hn).trans (firstEndCount_of_le b hn).symm⟩
        · have hn' : m + 1 ≤ n := by omega
          have hga := guibas_odlyzko a hn'
          have hgb := guibas_odlyzko b hn'
          rw [(ih (n - (m + 1)) (by omega)).1] at hga
          have hsum_eq := hga.symm.trans hgb
          have h0_mem : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
          rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ h0_mem] at hsum_eq
          have herase :
              ∑ x ∈ (Finset.range (m + 1)).erase 0,
                (if HasOverlap a (m + 1 - x) then firstEndCount a (n - x) else 0) =
              ∑ x ∈ (Finset.range (m + 1)).erase 0,
                (if HasOverlap b (m + 1 - x) then firstEndCount b (n - x) else 0) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hx_lt : x < m + 1 := Finset.mem_range.mp (Finset.mem_of_mem_erase hx)
            have hx_ne : x ≠ 0 := Finset.ne_of_mem_erase hx
            simp only [hov (m + 1 - x) (by omega) (by omega), (ih (n - x) (by omega)).2]
          rw [herase, Nat.sub_zero, Nat.sub_zero, ite_eq_left (hov_top a),
            ite_eq_left (hov_top b)] at hsum_eq
          have hfn : firstEndCount a n = firstEndCount b n := by omega
          have hsn : singCount a n = singCount b n := by
            obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
            have ha := singCount_succ_add_firstEndCount a k
            have hb := singCount_succ_add_firstEndCount b k
            rw [(ih k (by omega)).1, hfn] at ha
            omega
          exact ⟨hsn, hfn⟩
    exact fun n => (hboth n).1

end

end MetaMathlibExt
