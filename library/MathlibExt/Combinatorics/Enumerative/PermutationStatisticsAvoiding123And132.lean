/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.TwoPatternAvoidanceCountsClassicalStatGF213231
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Ten classical statistics for permutations avoiding 123 and 132

A nonempty avoiding permutation must start at its greatest or second greatest value. Removing
that value leaves another avoider. We use three states, distinguished by whether the
first value is greatest and whether the first comparison is an ascent.

Source: Tian Han, *Joint Distributions of 10 Classical Statistics over Permutations Avoiding
Two Patterns of Length 3*, INTEGERS 26 (2026), A18, Theorem 2, pp. 4–7,
<https://math.colgate.edu/~integers/aa18/aa18.pdf#page=4>.
-/

namespace MetaMathlibExt
open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

namespace AvoidanceFrontStates

private abbrev Word (n : ℕ) := Equiv.Perm (Fin n)
private abbrev Avo {n} (w : Word n) := ¬ HasPattern w (pattern3 ![0, 1, 2]) ∧
  ¬ HasPattern w (pattern3 ![0, 2, 1])
private noncomputable abbrev front {n} (v : Fin (n + 2)) (w : Word (n + 1)) :=
  Equiv.Perm.decomposeFin'Symm v w
private abbrev topV (n : ℕ) := Fin.last (n + 1)
private abbrev nextV (n : ℕ) := (Fin.last n).castSucc
private abbrev R := MvPolynomial (Fin 10) ℚ

private def Free {n : ℕ} (σ : Word n) : Prop :=
  ∀ i j k, i < j → j < k → ¬ (σ i < σ j ∧ σ i < σ k)

private theorem free_iff {n : ℕ} (σ : Word n) :
    Free σ ↔ ¬ HasPattern σ (pattern3 ![0, 1, 2]) ∧ ¬ HasPattern σ (pattern3 ![0, 2, 1]) := by
  constructor
  · intro h
    constructor <;> rintro ⟨e, he, hv⟩ <;>
      exact h _ _ _ (he 0 1 (by decide)) (he 1 2 (by decide))
        ⟨(hv 0 1).2 (by decide), (hv 0 2).2 (by decide)⟩
  · rintro ⟨h123, h132⟩ i j k hij hjk ⟨hij', hik'⟩
    have he : StrictMono (![i, j, k] : Fin 3 → Fin n) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro a
      fin_cases a <;> assumption
    rcases lt_or_gt_of_ne (σ.injective.ne hjk.ne) with hjk' | hkj'
    · refine h123 ⟨![i, j, k], fun _ _ h => he h, ?_⟩
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [pattern3, hij', hik', hjk', hij'.not_gt, hik'.not_gt, hjk'.not_gt]
    · refine h132 ⟨![i, j, k], fun _ _ h => he h, ?_⟩
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [pattern3, hij', hik', hkj', hij'.not_gt, hik'.not_gt, hkj'.not_gt]

-- The leading entry has at most one larger successor. Conversely, removing this
-- entry preserves avoidance because the remaining values retain their relative order.
private theorem front_free {n} (v : Fin (n + 2)) (w : Word (n + 1)) :
    Avo (front v w) ↔ Avo w ∧ nextV n ≤ v := by
  unfold Avo; rw [← free_iff, ← free_iff]
  have z := Equiv.Perm.decomposeFin'Symm_zero v w
  have s := Equiv.Perm.decomposeFin'Symm_succ v w
  constructor
  · intro free
    refine ⟨fun i j k hij hjk h => free i.succ j.succ k.succ (by simpa) (by simpa)
      (by simpa only [front, s, Fin.succAbove_lt_succAbove_iff] using h), ?_⟩
    by_contra! hv
    let i := w.symm (Fin.last n); let j := w.symm ⟨n - 1, by omega⟩
    have jp : n - 1 < n := by change v.val < n at hv; omega
    have vi : v < v.succAbove (w i) := by simp [i, Fin.lt_succAbove_iff_le_castSucc, hv.le]
    have vj : v < v.succAbove (w j) := by
      rw [Fin.lt_succAbove_iff_le_castSucc]; simp only [j, Equiv.apply_symm_apply]
      change v.val ≤ n - 1
      change v.val < n at hv; omega
    have ne : i ≠ j := by
      intro eq; have := congrArg (fun a => (w a).val) eq; simp [i, j] at this; omega
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact free 0 i.succ j.succ (Fin.succ_pos _) (by simpa)
        (by simpa [front, z, s] using And.intro vi vj)
    · exact free 0 j.succ i.succ (Fin.succ_pos _) (by simpa)
        (by simpa [front, z, s] using And.intro vj vi)
  · rintro ⟨free, hv⟩ i j k hij hjk ⟨hij', hik'⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt hij)
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt hjk)
    cases i using Fin.cases with
    | zero =>
      simp only [front, z, s, Fin.lt_succAbove_iff_le_castSucc] at hij' hik'
      have top {i : Fin (n + 1)} (h : v ≤ (w i).castSucc) : w i = Fin.last n := by
        apply Fin.ext; change v.val ≤ (w i).val at h; change n ≤ v.val at hv
        change (w i).val = n; have := (w i).isLt; omega
      exact (Fin.succ_lt_succ_iff.mp hjk).ne (w.injective ((top hij').trans (top hik').symm))
    | succ i =>
      exact free i j k (by simpa using hij) (by simpa using hjk)
        (by simpa only [front, s, Fin.succAbove_lt_succAbove_iff] using And.intro hij' hik')

private noncomputable def weightedSum {n} (f : Word n → R) : R := by
  classical exact ∑ w, if Avo w then f w else 0

private theorem sum_split {n} (f : Word (n + 2) → R) :
    weightedSum f = weightedSum (fun w => f (front (topV n) w)) +
      weightedSum (fun w => f (front (nextV n) w)) := by
  classical
  unfold weightedSum
  rw [← Equiv.Perm.decomposeFin'.symm.sum_comp, Fintype.sum_prod_type_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro w _
  change (∑ i, if Avo (front i w) then f (front i w) else 0) = _
  simp only [front_free]; rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have h (i : Fin n) : ¬ nextV n ≤ i.castSucc.castSucc := by simp [nextV]
  simp [h, (Fin.castSucc_lt_last (Fin.last n)).le, add_comm]

private noncomputable def cnt {n} (P : Fin n → Prop) : ℕ := by
  classical exact (Finset.univ.filter P).card

private theorem cnt_congr {n} {P Q : Fin n → Prop} (eqn : ∀ i, P i ↔ Q i) : cnt P = cnt Q := by
  congr 1; funext i; exact propext (eqn i)

private theorem cnt_front {n} (P : Fin (n + 1) → Prop) [Decidable (P 0)] :
    cnt P = (if P 0 then 1 else 0) + cnt (fun i => P i.succ) := by
  classical simp only [cnt, Finset.card_filter, Fin.sum_univ_succ]; split_ifs <;> simp_all

private abbrev lm {n} (w : Word n) (i : Fin n) := ∀ j < i, w i < w j
private abbrev lx {n} (w : Word n) (i : Fin n) := ∀ j < i, w j < w i
private abbrev rm {n} (w : Word n) (i : Fin n) := ∀ j > i, w i < w j
private abbrev rx {n} (w : Word n) (i : Fin n) := ∀ j > i, w j < w i

private theorem below_front {n} (w : Word (n + 1)) (j) :
    (front (nextV n) w j.succ < nextV n ↔ w j ≠ Fin.last n) ∧
    (nextV n < front (nextV n) w j.succ ↔ w j = Fin.last n) := by
  simp only [front, Equiv.Perm.decomposeFin'Symm_succ, Fin.succAbove_lt_iff,
    Fin.lt_succAbove_iff_le_castSucc, nextV, Fin.castSucc_lt_castSucc_iff,
    Fin.castSucc_le_castSucc_iff, Fin.last_le_iff, Fin.lt_last_iff_ne_last, and_self]

private abbrev high {n} (w : Word (n + 1)) := w 0 = Fin.last n

private theorem left_min_step {n} (w : Word (n + 1)) (b : Bool) :
    let i := if b then nextV n else topV n
    cnt (lm (front i w)) = cnt (lm w) +
      (if b = true ∧ high w then 0 else 1) := by
  classical
  intro i
  rw [cnt_front (lm (front i w)), cnt_front (lm w), cnt_front (fun j => lm (front i w) j.succ)]
  have orig (j : Fin (n + 1)) : lm (front i w) j.succ ↔
      (i.succAbove (w j) < i ∧ lm w j) := by
    simp only [lm, Fin.forall_fin_succ, front, Equiv.Perm.decomposeFin'Symm_zero,
      Equiv.Perm.decomposeFin'Symm_succ, Fin.succ_pos, true_implies, Fin.succ_lt_succ_iff,
      Fin.succAbove_lt_succAbove_iff]
  have keep (j : Fin n) : lm (front i w) j.succ.succ ↔ lm w j.succ := by
    rw [orig, and_iff_right_of_imp]; intro h
    have low := h 0 (Fin.succ_pos _)
    rw [Fin.succAbove_lt_iff]; cases b <;> simp only [i, Bool.false_eq_true, ite_false, ite_true]
    · exact Fin.castSucc_lt_last _
    · apply Fin.castSucc_lt_castSucc_iff.mpr; exact low.trans_le (Fin.le_last _)
  rw [cnt_congr keep]
  have base {a : ℕ} (p : Word (a + 1)) : lm p 0 := by simp [lm]
  have first := base (front i w); have second := base w
  have other : lm (front i w) (Fin.succ 0) ↔ ¬(b = true ∧ high w) := by
    rw [orig, and_iff_left second, Fin.succAbove_lt_iff]
    cases b <;> simp [i, nextV, topV, Fin.lt_last_iff_ne_last, high]
  rw [ite_eq_left first, ite_eq_left second]; by_cases stop : b = true ∧ high w
  · rw [ite_eq_right (fun h => (other.mp h) stop), ite_eq_left stop]; omega
  · rw [ite_eq_left (other.mpr stop), ite_eq_right stop]; omega

private theorem left_max_step {n} (w : Word (n + 1)) (b : Bool) :
    let i := if b then nextV n else topV n
    cnt (lx (front i w)) = if b then 2 else 1 := by
  classical
  intro i; rw [cnt_front]; have first : lx (front i w) 0 := by simp [lx]
  rw [ite_eq_left first]; have old (j) : lx (front i w) j.succ ↔ b = true ∧ w j = Fin.last n := by
    unfold lx; rw [Fin.forall_fin_succ]
    simp only [Fin.succ_pos, true_implies, Fin.succ_lt_succ_iff,
      front, Equiv.Perm.decomposeFin'Symm_zero, Equiv.Perm.decomposeFin'Symm_succ,
      Fin.lt_succAbove_iff_le_castSucc, Fin.succAbove_lt_succAbove_iff]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, topV, Fin.last_le_iff,
      Fin.castSucc_ne_last, false_and, i, nextV, Fin.castSucc_le_castSucc_iff, true_and,
      and_iff_left_iff_imp]
    intro h k lt; rw [h, Fin.lt_last_iff_ne_last]
    exact fun eq => lt.ne (w.injective (eq.trans h.symm))
  rw [cnt_congr old]; cases b <;> simp [cnt, ← Equiv.eq_symm_apply, Finset.filter_eq']

private theorem right_ext_step {n} (w : Word (n + 2)) (b : Bool) :
    let i := if b then nextV (n + 1) else topV (n + 1)
    cnt (rx (front i w)) = cnt (rx w) + (if b then 0 else 1) ∧
    cnt (rm (front i w)) = cnt (rm w) := by
  classical
  intro i
  have rest (j) : (rx (front i w) j.succ ↔ rx w j) ∧ (rm (front i w) j.succ ↔ rm w j) := by
    simp only [rx, rm, Fin.forall_fin_succ, not_lt_of_ge (Fin.zero_le _), false_implies, true_and,
      Fin.succ_lt_succ_iff, front, Equiv.Perm.decomposeFin'Symm_succ,
      Fin.succAbove_lt_succAbove_iff]
  have mx : rx (front i w) 0 ↔ b = false := by
    unfold rx; rw [Fin.forall_fin_succ]
    simp only [lt_irrefl, false_implies, true_and, Fin.succ_pos, true_implies,
      front, Equiv.Perm.decomposeFin'Symm_zero, Equiv.Perm.decomposeFin'Symm_succ,
      Fin.succAbove_lt_iff]
    cases b <;> simp only [i, topV, nextV, Bool.false_eq_true, ite_false, ite_true,
      Fin.castSucc_lt_last, Fin.castSucc_lt_castSucc_iff, forall_const, iff_false,
      Bool.true_eq_false]
    intro h; exact (h (w.symm (Fin.last _))).ne (w.apply_symm_apply _)
  have mn : ¬ rm (front i w) 0 := by
    intro h; have h' := h (w.symm 0).succ (Fin.succ_pos _)
    simp only [front, Equiv.Perm.decomposeFin'Symm_zero, Equiv.Perm.decomposeFin'Symm_succ,
      Equiv.apply_symm_apply, Fin.lt_succAbove_iff_le_castSucc] at h'
    cases b <;> simp [i, topV, nextV] at h'
  rw [cnt_front (rx (front i w)), cnt_front (rm (front i w)), cnt_congr (fun j => (rest j).1),
    cnt_congr (fun j => (rest j).2), ite_eq_right mn]
  cases b <;> simp only [mx, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true,
      zero_add, add_zero, Nat.add_comm, and_self]


private abbrev rises {n} (w : Word (n + 2)) := w 0 < w (Fin.succ 0)
private noncomputable abbrev put {n} (b : Bool) (w : Word (n + 1)) :=
  front (if b then nextV n else topV n) w

private theorem head_shape {n} (w : Word (n + 1)) (b : Bool) :
    (high (put b w) ↔ b = false) ∧ (rises (put b w) ↔ b = true ∧ high w) := by
  unfold high rises put
  cases b <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true, front,
      Equiv.Perm.decomposeFin'Symm_zero,
    Equiv.Perm.decomposeFin'Symm_succ, topV, nextV, Fin.lt_succAbove_iff_le_castSucc] <;> simp

private theorem swap_head {n} (w : Word (n + 2)) : w (Fin.succ 0) < w 0 ↔ ¬ rises w := by
  exact lt_iff_le_and_ne.trans (by simp [rises, not_lt])

-- Leave out the left-to-right maximum marker: its final exponent is exactly
-- one or two according as the first entry is the largest or second largest.
private noncomputable def wt {n} (σ : Word n) : R :=
      MvPolynomial.X 0 ^ permAscents σ * MvPolynomial.X 1 ^ permDescents σ *
        MvPolynomial.X 3 ^ permRightToLeftMaxCount σ *
        MvPolynomial.X 4 ^ permLeftToRightMinCount σ *
        MvPolynomial.X 5 ^ permRightToLeftMinCount σ *
        MvPolynomial.X 6 ^ permDoubleAscents σ * MvPolynomial.X 7 ^ permDoubleDescents σ *
        MvPolynomial.X 8 ^ permPeaks σ * MvPolynomial.X 9 ^ permValleys σ
private noncomputable abbrev P : R := MvPolynomial.X 0
private noncomputable abbrev Q : R := MvPolynomial.X 1
private noncomputable abbrev U : R := MvPolynomial.X 2
private noncomputable abbrev V : R := MvPolynomial.X 3
private noncomputable abbrev S : R := MvPolynomial.X 4
private noncomputable abbrev T : R := MvPolynomial.X 5
private noncomputable abbrev Y : R := MvPolynomial.X 6
private noncomputable abbrev Z : R := MvPolynomial.X 7
private noncomputable abbrev L : R := MvPolynomial.X 8
private noncomputable abbrev M : R := MvPolynomial.X 9

-- Regard the two possible directions as relations, so the one - and two - comparison
-- statistics can all use the same shift under insertion of the leading value.
private def direction {n} (up : Bool) (a b : Fin n) : Prop := if up then a < b else b < a

private theorem direction_embed {n} (i : Fin (n + 1)) (up : Bool) (a b : Fin n) :
    direction up (i.succAbove a) (i.succAbove b) ↔ direction up a b := by
  cases up <;> simp [direction, Fin.succAbove_lt_succAbove_iff]

private def edgeAt {n} (w : Word n) (up : Bool) (i : Fin n) : Prop :=
  ∃ h : i.val + 1 < n, direction up (w i) (w ⟨i.val + 1, h⟩)

private def tripleAt {n} (w : Word n) (u v : Bool) (i : Fin n) : Prop :=
  ∃ h : i.val + 2 < n, direction u (w i) (w ⟨i.val + 1, by omega⟩) ∧
    direction v (w ⟨i.val + 1, by omega⟩) (w ⟨i.val + 2, h⟩)

private theorem shift_dir {n} (w : Word (n + 2)) (b u : Bool) (a c : Fin (n + 2)) :
    direction u (put b w a.succ) (put b w c.succ) ↔ direction u (w a) (w c) := by
  simp only [put, front, Equiv.Perm.decomposeFin'Symm_succ, direction_embed]

private theorem edge_keep {n} (w : Word (n + 2)) (b u : Bool) (j : Fin (n + 2)) :
    edgeAt (put b w) u j.succ ↔ edgeAt w u j := by
  unfold edgeAt
  constructor <;> rintro ⟨h, e⟩ <;> refine ⟨by simpa [Fin.val_succ] using h, ?_⟩
  · exact (shift_dir w b u j ⟨j.val + 1, by simpa using h⟩).mp e
  · exact (shift_dir w b u j ⟨j.val + 1, h⟩).mpr e

private theorem triple_keep {n} (w : Word (n + 2)) (b u v : Bool) (j : Fin (n + 2)) :
    tripleAt (put b w) u v j.succ ↔ tripleAt w u v j := by
  unfold tripleAt
  constructor <;> rintro ⟨h, e, f⟩ <;>
    have lt : j.val + 2 < n + 2 := by simpa [Fin.val_succ, Nat.add_right_comm] using h
  · exact ⟨lt, (shift_dir w b u j ⟨_, by omega⟩).mp e,
      (shift_dir w b v ⟨j.val + 1, by omega⟩ ⟨j.val + 2, lt⟩).mp f⟩
  · exact ⟨by simpa [Fin.val_succ, Nat.add_right_comm] using lt,
      (shift_dir w b u j ⟨j.val + 1, by omega⟩).mpr e,
      (shift_dir w b v ⟨j.val + 1, by omega⟩ ⟨j.val + 2, lt⟩).mpr f⟩

private abbrev agrees (u : Bool) (p : Prop) := if u then p else ¬ p

private theorem edge_front {n} (w : Word (n + 2)) (up : Bool) :
    direction up (w 0) (w (Fin.succ 0)) ↔ agrees up (rises w) := by
  cases up
  · exact swap_head w
  · rfl

private theorem edge_count {n} (b u : Bool) (w : Word (n + 2)) :
    cnt (edgeAt (put b w) u) = cnt (edgeAt w u) +
      (if agrees u (rises (put b w)) then 1 else 0) := by
  classical
  have hd : edgeAt (put b w) u 0 ↔ agrees u (rises (put b w)) := by
    simp only [edgeAt, Fin.val_zero, Nat.zero_add, show 1 < n + 2 + 1 by omega, exists_true_left]
    exact edge_front _ _
  rw [cnt_front, cnt_congr (edge_keep w b u)]; simp only [hd, Nat.add_comm]

private theorem triple_count {n} (b u v : Bool) (w : Word (n + 2)) :
    cnt (tripleAt (put b w) u v) = cnt (tripleAt w u v) +
      (if agrees u (rises (put b w)) ∧ agrees v (rises w) then 1 else 0) := by
  classical
  have hd : tripleAt (put b w) u v 0 ↔ agrees u (rises (put b w)) ∧ agrees v (rises w) := by
    simp only [tripleAt, Fin.val_zero, Nat.zero_add, show 2 < n + 2 + 1 by omega, exists_true_left]
    apply and_congr (edge_front _ _)
    change direction v ((put b w) (Fin.succ 0)) ((put b w) (Fin.succ (Fin.succ 0))) ↔ _
    simp only [put, front, Equiv.Perm.decomposeFin'Symm_succ, direction_embed]
    exact edge_front _ _
  rw [cnt_front, cnt_congr (triple_keep w b u v)]; simp only [hd, Nat.add_comm]

private theorem eq_asc {n} (w : Word n) : permAscents w = cnt (edgeAt w true) := by
  apply congrArg Finset.card; ext i; simp only [Finset.mem_filter]; rfl

private theorem eq_des {n} (w : Word n) : permDescents w = cnt (edgeAt w false) := by
  apply congrArg Finset.card; ext i; simp only [Finset.mem_filter]; rfl

private theorem eq_du {n} (w : Word n) : permDoubleAscents w = cnt (tripleAt w true true) := by
  apply congrArg Finset.card; ext i; simp only [Finset.mem_filter]; rfl

private theorem eq_dd {n} (w : Word n) : permDoubleDescents w = cnt (tripleAt w false false) := by
  apply congrArg Finset.card; ext i; simp only [Finset.mem_filter]; rfl

private theorem eq_pk {n} (w : Word n) : permPeaks w = cnt (tripleAt w true false) := by
  apply congrArg Finset.card; ext i; simp only [Finset.mem_filter]; rfl

private theorem eq_vl {n} (w : Word n) : permValleys w = cnt (tripleAt w false true) := by
  apply congrArg Finset.card; ext i; simp only [Finset.mem_filter]; rfl

private theorem eq_lx {n} (w : Word n) : permLeftToRightMaxCount w = cnt (lx w) := by
  classical
  unfold permLeftToRightMaxCount cnt lx
  apply congrArg Finset.card; ext i; simp only [Finset.mem_filter]

private theorem eq_lm {n} (w : Word n) : permLeftToRightMinCount w = cnt (lm w) := by
  classical
  unfold permLeftToRightMinCount cnt lm
  apply congrArg Finset.card; ext i; simp only [Finset.mem_filter]

private theorem eq_rx {n} (w : Word n) : permRightToLeftMaxCount w = cnt (rx w) := by
  classical
  unfold permRightToLeftMaxCount cnt rx
  apply congrArg Finset.card; ext i; simp only [Finset.mem_filter]

private theorem eq_rm {n} (w : Word n) : permRightToLeftMinCount w = cnt (rm w) := by
  classical
  unfold permRightToLeftMinCount cnt rm
  apply congrArg Finset.card; ext i; simp only [Finset.mem_filter]

private theorem not_rise_of_high {n} (w : Word (n + 2)) (h : high w) : ¬ rises w := by
  unfold rises; rw [h]; exact not_lt_of_ge (Fin.le_last _)

-- States 0, 1 and 2 stand respectively for a leading maximum, a leading
-- second maximum followed by a descent, and one followed by an ascent.
private noncomputable def cls {n} (w : Word (n + 2)) : Fin 3 :=
  if high w then 0 else if rises w then 2 else 1

private noncomputable def mult (b : Bool) (j : Fin 3) : R :=
  if b then (if j = 0 then P * L else if j = 1 then Q * S * Z else Q * S * M)
  else Q * S * V * (if j = 2 then M else Z)

private def dst (b : Bool) (j : Fin 3) : Fin 3 :=
  if b then (if j = 0 then 2 else 1) else 0

private theorem classify {n} (w : Word (n + 2)) (b : Bool) : cls (put b w) = dst b (cls w) := by
  have h := head_shape w b
  cases b <;> by_cases hi : high w <;> by_cases rise : rises w
  all_goals simp only [cls, dst, h.1, h.2, hi, rise, Bool.true_eq_false, Bool.false_eq_true,
      and_self, true_and, false_and, ite_true, ite_false]
  all_goals (split_ifs <;> first | rfl | contradiction)

private theorem wt_step {n} (w : Word (n + 2)) (b : Bool) :
    wt (put b w) = mult b (cls w) * wt w := by
  classical
  have left := left_min_step w b
  have right := right_ext_step w b
  change cnt (lm (put b w)) = _ at left
  change cnt (rx (put b w)) = _ ∧ cnt (rm (put b w)) = _ at right
  have shape := head_shape w b
  simp only [wt, eq_lm, eq_rm, eq_rx, eq_asc, eq_des, eq_du, eq_dd, eq_pk, eq_vl,
    edge_count, triple_count, agrees, ite_true, Bool.false_eq_true, ite_false,
    left, right.1, right.2, shape.2, pow_add]
  cases b <;> by_cases hi : high w <;> by_cases r : rises w
  all_goals try exact False.elim (not_rise_of_high w hi r)
  all_goals first
    | have hh' := iff_true_intro (show high w from hi)
    | have hh' := iff_false_intro (show ¬ high w from hi)
  all_goals simp only [mult, cls, hh', r, Bool.false_eq_true, ite_true, ite_false,
      not_true_eq_false, not_false_eq_true, and_self, and_false, and_true, pow_zero, pow_one,
      P, Q, S, V, L, M, Z]; norm_num; ring

private noncomputable def comp (j : Fin 3) (n : ℕ) := weightedSum (fun w : Word (n + 2) =>
  if cls w = j then wt w else 0)

private theorem comp_rec (j : Fin 3) (n : ℕ) : comp j (n + 1) =
    ∑ i : Fin 3, ((if dst false i = j then mult false i else 0) +
      (if dst true i = j then mult true i else 0)) * comp i n := by
  classical
  unfold comp; rw [sum_split]
  change weightedSum (fun w => if cls (put false w) = j then wt (put false w) else 0) +
    weightedSum (fun w => if cls (put true w) = j then wt (put true w) else 0) = _
  simp only [classify, wt_step, weightedSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro w _
  by_cases h : Avo w
  · rw [Finset.sum_eq_single (cls w)]
    · simp only [ite_true]; split_ifs <;> ring
    · intro b _ ne; simp [Ne.symm ne]
    · simp
  · simp [h]

private noncomputable def series (j : Fin 3) : PowerSeries R := PowerSeries.mk (comp j)

open PowerSeries

private theorem one_comp (j : Fin 3) : comp j 0 =
    if j = 0 then Q * V ^ 2 * S ^ 2 * T else if j = 2 then P * V * S * T ^ 2 else 0 := by
  classical
  have only (f : Word 1 → R) : weightedSum f = f 1 := by
    unfold weightedSum; have hu : ∀ w : Word 1, Avo w := by
      intro w; apply (free_iff _).mp; intro i j k hij; exact (hij.ne (Subsingleton.elim i j)).elim
    rw [Fintype.sum_unique]; rw [ite_eq_left (hu _)]; exact congrArg f (Subsingleton.elim _ _)
  unfold comp; rw [sum_split, only, only]
  let a := front (topV 0) (1 : Word 1); let b := front (nextV 0) (1 : Word 1)
  change (if cls a = j then wt a else 0) + (if cls b = j then wt b else 0) = _
  have hA : a = Equiv.swap 0 1 := by ext i; fin_cases i <;> decide +kernel
  have hB : b = 1 := by ext i; fin_cases i <;> decide +kernel
  rw [hA, hB]
  have acls : cls (Equiv.swap 0 1 : Word 2) = 0 := by decide +kernel
  have bcls : cls (1 : Word 2) = 2 := by decide +kernel
  have wa : wt (Equiv.swap 0 1 : Word 2) = Q * V ^ 2 * S ^ 2 * T := by
    unfold wt
    rw [show permAscents (Equiv.swap 0 1 : Word 2) = 0 by decide +kernel,
      show permDescents (Equiv.swap 0 1 : Word 2) = 1 by decide +kernel,
      show permRightToLeftMaxCount (Equiv.swap 0 1 : Word 2) = 2 by decide +kernel,
      show permLeftToRightMinCount (Equiv.swap 0 1 : Word 2) = 2 by decide +kernel,
      show permRightToLeftMinCount (Equiv.swap 0 1 : Word 2) = 1 by decide +kernel,
      show permDoubleAscents (Equiv.swap 0 1 : Word 2) = 0 by decide +kernel,
      show permDoubleDescents (Equiv.swap 0 1 : Word 2) = 0 by decide +kernel,
      show permPeaks (Equiv.swap 0 1 : Word 2) = 0 by decide +kernel,
      show permValleys (Equiv.swap 0 1 : Word 2) = 0 by decide +kernel]
    simp [Q, V, S, T]
  have wb : wt (1 : Word 2) = P * V * S * T ^ 2 := by
    unfold wt
    rw [show permAscents (1 : Word 2) = 1 by decide +kernel,
      show permDescents (1 : Word 2) = 0 by decide +kernel,
      show permRightToLeftMaxCount (1 : Word 2) = 1 by decide +kernel,
      show permLeftToRightMinCount (1 : Word 2) = 1 by decide +kernel,
      show permRightToLeftMinCount (1 : Word 2) = 2 by decide +kernel,
      show permDoubleAscents (1 : Word 2) = 0 by decide +kernel,
      show permDoubleDescents (1 : Word 2) = 0 by decide +kernel,
      show permPeaks (1 : Word 2) = 0 by decide +kernel,
      show permValleys (1 : Word 2) = 0 by decide +kernel]
    simp [P, V, S, T]
  rw [acls, bcls, wa, wb]; fin_cases j <;> simp


private theorem active_max {n} (w : Word (n + 2)) (h : Avo w) :
    permLeftToRightMaxCount w = if high w then 1 else 2 := by
  obtain ⟨⟨i, tail⟩, rfl⟩ := Equiv.Perm.decomposeFin'.symm.surjective w
  change Avo (front i tail) at h
  change permLeftToRightMaxCount (front i tail) = if high (front i tail) then 1 else 2
  have le := (front_free i tail).mp h |>.2
  have ends : i = topV n ∨ i = nextV n := by
    change n ≤ i.val at le; have := i.isLt
    rcases (by omega : i.val = n + 1 ∨ i.val = n) with e | e
    · exact .inl (Fin.ext e)
    · exact .inr (Fin.ext e)
  rcases ends with rfl | rfl
  · rw [eq_lx]
    have hi : high (front (topV n) tail) := (head_shape tail false).1.mpr rfl
    rw [ite_eq_left hi]; exact left_max_step tail false
  · rw [eq_lx]
    have lo : ¬high (front (nextV n) tail) :=
      fun h => Bool.noConfusion ((head_shape tail true).1.mp h)
    rw [ite_eq_right lo]; exact left_max_step tail true

private noncomputable abbrev G : PowerSeries R :=
  classicalStatGF (pattern3 ![0, 1, 2]) (pattern3 ![0, 2, 1])

private theorem coeff_full (n : ℕ) :
    coeff n G = weightedSum (fun w : Word n => U ^ permLeftToRightMaxCount w * wt w) := by
  classical
  simp only [G, classicalStatGF, coeff_mk, weightedSum, Finset.sum_filter, Avo, U, wt]
  apply Finset.sum_congr rfl; intro w _; split <;> ring

private theorem gf_shape : G = 1 + C (U * V * S * T) * X + X ^ 2 *
    (C U * series 0 + C (U ^ 2) * (series 1 + series 2)) := by
  apply PowerSeries.ext; intro n
  rw [coeff_full]; rcases n with _ | _ | n
  · classical
    simp only [weightedSum, Fintype.sum_unique, map_add, coeff_one, coeff_X_pow_mul', coeff_C_mul,
      coeff_X, Nat.reduceLeDiff, ite_true, ite_false, add_zero]
    have hh : Avo (default : Word 0) := by decide +kernel
    rw [ite_eq_left hh]; unfold wt
    norm_num [permAscents, permDescents, permLeftToRightMaxCount, permRightToLeftMaxCount,
      permLeftToRightMinCount, permRightToLeftMinCount, permDoubleAscents, permDoubleDescents,
      permPeaks, permValleys]
  · classical
    simp only [weightedSum, map_add, coeff_one, coeff_X_pow_mul', coeff_C_mul,
      coeff_X, Nat.reduceLeDiff, ite_true, ite_false, mul_one, add_zero, zero_add]
    let _ : Unique (Word 1) := uniqueOfSubsingleton (1 : Word 1)
    rw [Fintype.sum_unique]
    have hh : Avo (default : Word 1) := by decide +kernel
    rw [ite_eq_left hh]; unfold wt
    rw [show permAscents (default : Word 1) = 0 by decide +kernel,
      show permDescents (default : Word 1) = 0 by decide +kernel,
      show permLeftToRightMaxCount (default : Word 1) = 1 by decide +kernel,
      show permRightToLeftMaxCount (default : Word 1) = 1 by decide +kernel,
      show permLeftToRightMinCount (default : Word 1) = 1 by decide +kernel,
      show permRightToLeftMinCount (default : Word 1) = 1 by decide +kernel,
      show permDoubleAscents (default : Word 1) = 0 by decide +kernel,
      show permDoubleDescents (default : Word 1) = 0 by decide +kernel,
      show permPeaks (default : Word 1) = 0 by decide +kernel,
      show permValleys (default : Word 1) = 0 by decide +kernel]; simp [V, S, T]; ring
  · classical
    simp only [weightedSum, map_mul, series, Fin.isValue, mul_add, map_add, coeff_one,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, and_self, ↓reduceIte, coeff_succ_mul_X,
      coeff_mul_C, coeff_succ_C, zero_mul, add_zero, coeff_X_pow_mul', le_add_iff_nonneg_left,
      zero_le, Nat.reduceSubDiff, coeff_C_mul, coeff_mk, comp, Finset.mul_sum, mul_ite,
      mul_zero, ← Finset.sum_add_distrib, zero_add]
    apply Finset.sum_congr rfl; intro w _; by_cases h : Avo w
    · rw [ite_eq_left h, active_max _ h]; by_cases hi : high w <;> by_cases r : rises w <;>
        simp only [cls] <;> split_ifs <;> norm_num at *
    · simp [h]

private theorem series_state (j : Fin 3) : series j = C (comp j 0) + X *
    ∑ i : Fin 3, C ((if dst false i = j then mult false i else 0) +
      (if dst true i = j then mult true i else 0)) * series i := by
  let m (i : Fin 3) : R := (if dst false i = j then mult false i else 0) +
    (if dst true i = j then mult true i else 0)
  change series j = C (comp j 0) + X * ∑ i, C (m i) * series i
  apply PowerSeries.ext; intro n; cases n with
  | zero => simp [series]
  | succ n => simpa [series, coeff_C, coeff_C_mul] using
      (show comp j (n + 1) = ∑ i, m i * comp i n from comp_rec j n)

private noncomputable abbrev hh : PowerSeries R := C Q * C S * C Z * X
private noncomputable abbrev gg : PowerSeries R := C Q * C S * C M * X
private noncomputable abbrev cc : PowerSeries R := C P * C L * X
private noncomputable abbrev det : PowerSeries R := (1 - C V * hh) * (1 - hh) - C V * gg * cc
private noncomputable abbrev baseA : PowerSeries R := C Q * C V ^ 2 * C S ^ 2 * C T
private noncomputable abbrev baseR : PowerSeries R := C P * C V * C S * C T ^ 2

-- The constant terms are the weights of 21 and 12. Each multiplication by X
-- inserts one new first entry; the three rows collect the incoming transitions.
private theorem state_rows :
    (1 - C V * hh) * series 0 - C V * hh * series 1 - C V * gg * series 2 = baseA ∧
    (1 - hh) * series 1 - gg * series 2 = 0 ∧
    series 2 - cc * series 0 = baseR := by
  have row := series_state
  have a := row 0; have d := row 1; have r := row 2
  simp only [Fin.sum_univ_three, one_comp, dst, mult] at a d r
  norm_num [map_mul, map_add, map_pow] at a d r
  dsimp only [hh, gg, cc, baseA, baseR]
  exact ⟨by linear_combination a, by linear_combination d, by linear_combination r⟩

-- Eliminate the three states without dividing power series. The multipliers
-- below are the entries of the output row times the adjugate of the system.
private theorem resolvent : det * (C U * series 0 + C U ^ 2 * (series 1 + series 2)) =
    (C U * (1 - hh) + C U ^ 2 * (gg * cc + cc * (1 - hh))) * baseA +
    (C U * C V * gg + C U ^ 2 * (gg * (1 - C V * hh) + (1 - C V * hh) * (1 - hh))) * baseR := by
  obtain ⟨a, d, r⟩ := state_rows
  unfold det
  linear_combination
    (C U * (1 - hh) + C U ^ 2 * (gg * cc + cc * (1 - hh))) * a +
    (C U * C V * hh + C U ^ 2 * (1 - C V * hh - C V * gg * cc + C V * hh * cc)) * d +
    (C U * C V * gg + C U ^ 2 * (gg * (1 - C V * hh) + (1 - C V * hh) * (1 - hh))) * r

end AvoidanceFrontStates
open AvoidanceFrontStates PowerSeries

/-- **Ten classical statistics over permutations avoiding $123$ and $132$.** Let $F$ be the
joint generating function of the ten classical statistics over the permutations avoiding both
patterns $123$ and $132$: a formal power series in $x$ over
$\mathbb{Q}[p, q, u, v, s, t, y, z, \ell, m]$ in which $x$ marks the length and
$p, q, u, v, s, t, y, z, \ell, m$ mark the numbers of ascents, descents, left-to-right maxima,
right-to-left maxima, left-to-right minima, right-to-left minima, double ascents, double
descents, peaks and valleys, respectively. Then
$$
(1 - \ell m p q s v x^2 - q s x z - q s v x z + q^2 s^2 v x^2 z^2)\, F = 1 +
s x \bigl(t u v + p t^2 u^2 v x - q(\ell m p v x + z + v z)\bigr) +
q^2 s^3 t u v^2 x^3 \bigl(\ell p u x (m - z) + z(-1 - m p t u x + z + p t u x z)\bigr) +
q s^2 v x^2 \bigl(q z^2 + p t^2 u x \bigl(m(u + v) - u(1 + v) z\bigr) +
t u \bigl(-z - v(-1 + \ell p (m - u) x + z)\bigr)\bigr).
$$

Source: Han, *Joint Distributions of 10 Classical Statistics over Permutations
Avoiding Two Patterns of Length 3*, INTEGERS 26 (2026), Article A18, Theorem 2
(`integers-2026-A18-thm-2`). -/
public theorem classicalStatGF_123_132 :
    let x : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.X
    let p : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 0)
    let q : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 1)
    let u : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 2)
    let v : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 3)
    let s : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 4)
    let t : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 5)
    let y : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 6)
    let z : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 7)
    let ℓ : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 8)
    let m : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 9)
    (1 - ℓ * m * p * q * s * v * x ^ 2 - q * s * x * z - q * s * v * x * z + q ^ 2 * s ^ 2 * v *
        x ^ 2 * z ^ 2) *
        classicalStatGF (pattern3 ![0, 1, 2]) (pattern3 ![0, 2, 1]) =
      1 + s * x * (t * u * v + p * t ^ 2 * u ^ 2 * v * x - q * (ℓ * m * p * v * x + z + v * z))
        + q ^ 2 * s ^ 3 * t * u * v ^ 2 * x ^ 3 * (ℓ * p * u * x * (m - z) + z * (-1 - m * p * t * u
        * x + z + p * t * u * x * z)) + q * s ^ 2 * v * x ^ 2 * (q * z ^ 2 + p * t ^ 2 * u * x * (m
        * (u + v) - u * (1 + v) * z) + t * u * (-z - v * (-1 + ℓ * p * (m - u) * x + z))) := by
  dsimp only
  rw [show classicalStatGF (pattern3 ![0, 1, 2]) (pattern3 ![0, 2, 1]) = _ from gf_shape]
  have ident := resolvent
  simp only [det, hh, gg, cc, baseA, baseR, P, Q, U, V, S, T, Z, M, L] at ident
  simp only [map_mul, map_pow,U, V, S, T]
  linear_combination X ^ 2 * ident

end MetaMathlibExt
