/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination

/-!
# Signed inversion sequences in class C32

Classify a prefix by the letters its continuation may use. After a barred zero followed by
an ordinary letter, the ordinary magnitudes are positive and weakly decreasing and all bars
are zero. In the other mixed case the two pattern sets have different continuation rules.
Solving the two systems gives the same series at the empty prefix.
-/

namespace MetaMathlibExt.SignedClass32

open Finset PowerSeries

private abbrev Entry := ℕ × Bool
private abbrev patterns (v : Bool) : Finset SignedPattern2 :=
  {⟨.gt, true, !v⟩, ⟨.lt, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, false, false⟩}

private def pair (v : Bool) (x y : Entry) : Prop :=
  if x.2 then
    if y.2 then (if v then y.1 ≤ x.1 else x.1 = y.1)
    else (if v then x.1 < y.1 else x.1 ≠ y.1)
  else y.2 = true ∨ y.1 ≤ x.1

private lemma avoids_iff_pair {B : Finset SignedPattern2} {n : ℕ} (e : Fin n → Entry) :
    (∀ p ∈ B, ¬ SignedInvSeqContains e p) ↔
      ∀ i j, i < j → (⟨compare (e i).1 (e j).1, (e i).2, (e j).2⟩ : SignedPattern2) ∉ B := by
  simp only [signedInvSeqContains_iff]
  constructor
  · intro h i j hij hm
    exact h _ hm ⟨i, j, hij, rfl, rfl, rfl⟩
  · rintro h p hp ⟨i, j, hij, h₁, h₂, h₃⟩
    exact h i j hij (by simpa only [h₁, h₂, h₃] using hp)

private lemma avoids {n} (v : Bool) (w : Fin n → Entry) :
    (∀ p ∈ patterns v, ¬ SignedInvSeqContains w p) ↔ ∀ i j, i < j → pair v (w i) (w j) := by
  let tag (x y : Entry) : SignedPattern2 := ⟨compare x.1 y.1, x.2, y.2⟩
  have localRule (x y : Entry) : tag x y ∉ patterns v ↔ pair v x y := by
    rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
    cases v <;> cases b <;> cases d <;>
      simp [tag, patterns, pair, SignedPattern2.mk.injEq, compare_gt_iff_gt, compare_lt_iff_lt] <;>
      omega
  rw [avoids_iff_pair]
  exact forall_congr' fun i => forall_congr' fun j =>
    imp_congr_right fun _ => localRule (w i) (w j)

private inductive State where
  | root | bars | plains | pos (j : ℕ) | tail (a : ℕ)

-- In `pos j` the most recent unbarred magnitude is j+1. In `tail a` a bar of
-- magnitude a follows an initial ordinary zero; the rule for later bars depends on v.
private def allowed (v : Bool) (s : State) (y : Entry) : Prop := match s with
  | .root => True
  | .bars => if y.2 then y.1 = 0 else 0 < y.1
  | .plains => y.2 = true ∨ y.1 = 0
  | .pos j => if y.2 then y.1 = 0 else 0 < y.1 ∧ y.1 ≤ j + 1
  | .tail a => if v then y.2 = true ∧ y.1 ≤ a
    else if y.2 then y.1 = a else y.1 = 0 ∧ 0 < a

private instance (v s y) : Decidable (allowed v s y) := by
  cases s <;> cases v <;> cases y with | mk a b => cases b <;> unfold allowed <;> infer_instance

private def next (v : Bool) (s : State) (x : Entry) : State := match s with
  | .root => if x.2 then .bars else .plains
  | .bars => if x.2 then .bars else .pos (x.1 - 1)
  | .plains => if x.2 then .tail x.1 else .plains
  | .pos j => if x.2 then .pos j else .pos (x.1 - 1)
  | .tail a => if v then .tail x.1 else .tail a

private def valid (p : ℕ) : State → Prop
  | .root => p = 0
  | .pos j => j < p
  | .tail a => a ≤ p
  | _ => True

private lemma next_valid {v p s x} (hs : valid p s) (hb : x.1 ≤ p) (hx : allowed v s x) :
    valid (p + 1) (next v s x) := by
  rcases x with ⟨a, b⟩
  cases s <;> cases v <;> cases b <;> simp_all [valid, next, allowed] <;> omega

private lemma residual {v p s x} (hs : valid p s) (hb : x.1 ≤ p) (hx : allowed v s x) (y) :
    allowed v (next v s x) y ↔ allowed v s y ∧ pair v x y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  cases s <;> cases v <;> cases b <;> cases d <;> simp_all [valid, next, allowed, pair] <;> omega

private def Good (v : Bool) (p : ℕ) (s : State) {n} (w : Fin n → Entry) : Prop :=
  (∀ i, (w i).1 ≤ p + i.val ∧ allowed v s (w i)) ∧ ∀ i j, i < j → pair v (w i) (w j)

private abbrev Words (v p s n) := {w : Fin n → Entry // Good v p s w}
private instance (v p s n) : Finite (Words v p s n) :=
  Finite.of_injective (fun w i ↦ (⟨(w.val i).1, by have := (w.property.1 i).1; omega⟩,
    (w.val i).2) : Words v p s n → Fin n → Fin (p + n + 1) × Bool) (by
    intro a b h; apply Subtype.ext; funext i; exact Prod.ext
      (congrArg (fun f : Fin n → Fin (p + n + 1) × Bool ↦ (f i).1.val) h)
      (congrArg (fun f : Fin n → Fin (p + n + 1) × Bool ↦ (f i).2) h))

private abbrev entry {p} (y : Fin (p + 1) × Bool) : Entry := (y.1.val, y.2)
private abbrev Choices (v p s) := {y : Fin (p + 1) × Bool // allowed v s (entry y)}

private lemma cons_good {v p s n x} (hs : valid p s) (hx : x.1 ≤ p) (ha : allowed v s x)
    (w : Fin n → Entry) :
    Good v p s (Fin.cons (α := fun _ ↦ Entry) x w) ↔ Good v (p + 1) (next v s x) w := by
  simp only [Good, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, add_zero,
    Fin.val_succ, Fin.not_lt_zero, Fin.succ_lt_succ_iff,
    false_implies, hx, ha, true_and, and_true,
    residual hs hx ha, Nat.add_left_comm, Nat.add_comm]
  grind

private def split (v p s n) (hs : valid p s) : Words v p s (n + 1) ≃
    (y : Choices v p s) × Words v (p + 1) (next v s (entry y.val)) n where
  toFun w := by
    let y : Choices v p s := ⟨(⟨(w.val 0).1, by have := (w.property.1 0).1; simpa using this⟩,
      (w.val 0).2), (w.property.1 0).2⟩
    refine ⟨y, Fin.tail w.val, (cons_good hs (Nat.le_of_lt_succ y.val.1.isLt) y.property _).mp ?_⟩
    change Good v p s (Fin.cons (w.val 0) (Fin.tail w.val)); simpa using w.property
  invFun z := ⟨Fin.cons (entry z.1.val) z.2.val,
    (cons_good hs (Nat.le_of_lt_succ z.1.val.1.isLt) z.1.property _).mpr z.2.property⟩
  left_inv w := Subtype.ext (Fin.cons_self_tail w.val)
  right_inv := by rintro ⟨⟨⟨a, b⟩,h⟩,⟨w, hw⟩⟩; rfl

private def exits {M : Type*} [AddCommMonoid M] (v : Bool) (p : ℕ) (s : State)
    (f : State → M) : M :=
  match s with
  | .root => f .bars + f .plains
  | .bars => f .bars + ∑ a ∈ range p, f (.pos a)
  | .plains => f .plains + ∑ a ∈ range (p + 1), f (.tail a)
  | .pos j => f (.pos j) + ∑ a ∈ range (j + 1), f (.pos a)
  | .tail a => if v then ∑ b ∈ range (a + 1), f (.tail b)
    else f (.tail a) + if a = 0 then 0 else f (.tail a)

private lemma upto {M : Type*} [AddCommMonoid M] (f : ℕ → M) {p a : ℕ} (ha : a ≤ p) :
    (∑ i ∈ range (p + 1), if i ≤ a then f i else 0) = ∑ i ∈ range (a + 1), f i := by
  rw [← sum_filter]; congr 1; ext i; simp only [mem_filter, mem_range]; omega

private lemma exits_eq {M : Type*} [AddCommMonoid M] (v p s) (hs : valid p s) (f : State → M) :
    (∑ y : Choices v p s, f (next v s (entry y.val))) = exits v p s f := by
  classical
  rw [← sum_subtype (univ.filter (fun y : Fin (p + 1) × Bool ↦ allowed v s (entry y)))
    (fun _ ↦ by simp) (fun y ↦ f (next v s (entry y))), sum_filter,
    Fintype.sum_prod_type]
  rw [Fin.sum_univ_eq_sum_range (fun a ↦ ∑ b : Bool, if allowed v s (a, b)
    then f (next v s (a, b)) else 0) (p + 1)]
  simp only [Fintype.sum_bool, sum_add_distrib]
  cases s with
  | root => obtain rfl : p = 0 := hs; simp [allowed, next, exits]
  | bars =>
    simp only [allowed, next, exits, Bool.false_eq_true, ite_false, ite_true]
    rw [sum_ite_eq', ite_eq_left (mem_range.mpr (Nat.zero_lt_succ _)), sum_range_succ']
    simp
  | plains => simp [next, allowed, exits, add_comm]
  | pos j =>
    have hj : j + 1 ≤ p := hs
    simp only [allowed, next, exits, Bool.false_eq_true, ite_false, ite_true]
    rw [sum_ite_eq', ite_eq_left (mem_range.mpr (Nat.zero_lt_succ _))]
    have cut (a : ℕ) : (if 0 < a ∧ a ≤ j + 1 then f (.pos (a - 1)) else 0) =
        if a ≤ j + 1 then (if 0 < a then f (.pos (a - 1)) else 0) else 0 := by
      split_ifs <;> simp_all
    simp_rw [cut]
    rw [upto _ hj, sum_range_succ']; simp
  | tail a =>
    have ha : a ≤ p := hs
    cases v
    · by_cases hz : a = 0 <;> simp [next, allowed, exits, hz, show a < p + 1 by omega,
        show 0 < a ↔ a ≠ 0 by omega]
    · simp [allowed, next, exits, upto _ ha]

-- U and V count, respectively, tails with one or two choices at each step.
-- The geometric ratio for successive positive magnitudes is (1-X)/(1-2X).
private abbrev S := PowerSeries ℚ
private noncomputable abbrev U : S := invOfUnit (1 - X) 1
private noncomputable abbrev V : S := invOfUnit (1 - 2 * X) 1
private noncomputable abbrev D : S := 1 - 3 * X + X ^ 2
private noncomputable abbrev W : S := invOfUnit D 1
private noncomputable abbrev ratio : S := 1 + X * V
private noncomputable abbrev base : S := (1 - 2 * X) * W

private lemma hU : U * (1 - X) = 1 := invOfUnit_mul _ _ (by simp)
private lemma hV : V * (1 - 2 * X) = 1 := invOfUnit_mul _ _ (by simp)
private lemma hW : W * D = 1 := invOfUnit_mul _ _ (by simp [D])
private lemma ratio_eq : ratio = (1 - X) * V := by
  dsimp only [ratio]; linear_combination -hV
private lemma base_eq : base = 1 + X * ratio * base := by
  dsimp only [base]; rw [ratio_eq]
  have e := hW; dsimp only [D] at e
  linear_combination e - X * (1 - X) * W * hV

-- Continuation series with the empty continuation included. The two formulas for
-- an all-ordinary prefix differ, but at prefix length one they both give U * V.
private noncomputable def value (v : Bool) (p : ℕ) : State → S
  | .root => 1 + X * ((1 - X) * W + U * V)
  | .bars => ratio ^ p * base
  | .plains => if v then U ^ p * V else (1 + ((p : S) - 1) * X) * U * V
  | .pos j => V * ratio ^ j
  | .tail a => if v then U ^ (a + 1) else if a = 0 then U else V

private lemma geo_pos (n : ℕ) : 1 + X * (∑ a ∈ range n, V * ratio ^ a) = ratio ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ← add_assoc, ih, pow_succ]; dsimp only [ratio]; ring

private lemma geo_tail (n : ℕ) : 1 + X * (∑ a ∈ range n, U ^ (a + 1)) = U ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ← add_assoc, ih, pow_succ]
    linear_combination -U ^ n * hU

private lemma value_eq (v p s) (hs : valid p s) :
    value v p s = 1 + X * exits v p s (value v (p + 1)) := by
  cases s with
  | root =>
    obtain rfl : p = 0 := hs
    cases v <;> simp only [value, exits, Nat.zero_add, pow_one, ite_true, ite_false,
      Bool.false_eq_true, Nat.cast_one, sub_self, zero_mul, add_zero, one_mul, ratio_eq, base]
    all_goals linear_combination -X * (1 - X) * W * hV
  | bars =>
    simp only [value, exits, pow_succ]
    linear_combination ratio ^ p * base_eq - geo_pos p
  | pos j =>
    simp only [value, exits, mul_add, add_comm (V * ratio ^ j) _, ← add_assoc, geo_pos, pow_succ]
    dsimp only [ratio]; linear_combination (1 + X * V) ^ j * hV
  | plains =>
    cases v
    · simp only [value, exits, Bool.false_eq_true, ite_false, Nat.cast_add, Nat.cast_one,
        sum_range_succ', Nat.succ_ne_zero, ite_true, sum_const, card_range, nsmul_eq_mul]
      linear_combination (1 + ((p : S) - 2) * X) * V * hU + (1 + X * U) * hV
    · simp only [value, exits, ite_true]
      have step := geo_tail (p + 1)
      rw [pow_succ] at step ⊢
      linear_combination U ^ p * (U * hV - V * hU) - step
  | tail a =>
    cases v
    · by_cases h : a = 0
      · simp only [value, exits, Bool.false_eq_true, ite_false, h, ite_true, add_zero]
        linear_combination hU
      · simp only [value, exits, Bool.false_eq_true, ite_false, h]
        linear_combination hV
    · exact (geo_tail (a + 1)).symm

private lemma initial (v p s) : constantCoeff (value v p s) = 1 := by
  cases s <;> cases v <;> simp [value, base, ratio, U, V, W, D, apply_ite constantCoeff]

-- The equations determine every coefficient, since one extension is consumed at each step.
private lemma coefficients (v : Bool) (n : ℕ) : ∀ p s, valid p s →
    (Nat.card (Words v p s n) : ℚ) = coeff n (value v p s) := by
  induction n with
  | zero =>
    intro p s _
    have h1 : Nat.card (Words v p s 0) = 1 := Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun a b ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩,
       ⟨⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩⟩
    rw [h1, Nat.cast_one, coeff_zero_eq_constantCoeff]; exact (initial ..).symm
  | succ n ih =>
    intro p s hs
    have e := value_eq v p s hs
    rw [← exits_eq v p s hs] at e
    have c := congrArg (coeff (n + 1)) e
    rw [map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add, coeff_succ_X_mul,
      map_sum] at c
    rw [Nat.card_congr (split v p s n hs), Nat.card_sigma, Nat.cast_sum, c]
    exact sum_congr rfl fun y _ ↦ ih _ _ (next_valid hs (Nat.le_of_lt_succ y.val.1.isLt) y.property)

private lemma root_count (v : Bool) (n : ℕ) : (signedInvAvoidCount (patterns v) n : ℚ) =
    coeff n (value v 0 .root) := by
  rw [← coefficients v n 0 .root rfl, signedInvAvoidCount_eq_card]
  congr 1
  apply Nat.card_congr; apply Equiv.subtypeEquivRight; intro w
  rw [avoids]; simp [Good, allowed]

private lemma series (v : Bool) : signedInvAvoidGF (patterns v) = value v 0 .root := by
  ext n; exact (coeff_signedInvAvoidGF ..).trans (root_count v n)

private lemma cleared : (1 - X) * (1 - 2 * X) * D * value false 0 .root =
    1 - 4 * X + 5 * X ^ 2 - 3 * X ^ 3 := by
  have h : ((1 - X) * (1 - 2 * X)) * (U * V) = 1 := by
    rw [show ((1 - X) * (1 - 2 * X)) * (U * V) = (U * (1 - X)) * (V * (1 - 2 * X)) by ring,
      hU, hV, one_mul]
  calc
    _ = (1 - X) * (1 - 2 * X) * D + X * ((1 - X) ^ 2 * (1 - 2 * X) + D) := by
      dsimp only [value]; linear_combination X * (1 - X) ^ 2 * (1 - 2 * X) * hW + X * D * h
    _ = _ := by dsimp only [D]; ring

end MetaMathlibExt.SignedClass32

namespace MetaMathlibExt
open PowerSeries

open SignedClass32 in
/-- **Signed inversion sequences avoiding $\{\bar1\bar0, \bar0\bar1, \bar00, 01\}$.** For a set $B$
of length-2 signed patterns (a bar marks a barred letter), let $|\bar I_n(B)|$ be the number of
signed inversion sequences of length $n$ avoiding every pattern of $B$, and let
$F_B(x) = \sum_{n \ge 0} |\bar I_n(B)| x^n \in \mathbb{Q}[[x]]$. Let
$B = \{\bar1\bar0, \bar0\bar1, \bar00, 01\}$ and $C = \{\bar10, \bar0\bar1, \bar00, 01\}$. Then
$|\bar I_n(B)| = |\bar I_n(C)|$ for every $n \ge 0$, and
$(1 - x)(1 - 2x)(1 - 3x + x^2) F_B(x) = 1 - 4x + 5x^2 - 3x^3$, that is,
$F_B(x) = (1 - 4x + 5x^2 - 3x^3)/((1 - x)(1 - 2x)(1 - 3x + x^2))$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C32) (`integers-2026-A74-thm-3`). -/
public theorem signedInvSeq_wilf_and_gf_b1b0_b0b1_b00_01 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, false⟩,
        ⟨.lt, false, false⟩} =
      signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.eq, true, false⟩,
          ⟨.lt, false, false⟩} ∧
    ((1 - X) * (1 - 2 * X) * (1 - 3 * X + X ^ 2)) * signedInvAvoidGF {⟨.gt, true, true⟩,
        ⟨.lt, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, false, false⟩} =
      1 - 4 * X + 5 * X ^ 2 - 3 * X ^ 3 := by
  constructor
  · funext n; exact_mod_cast (root_count false n).trans (root_count true n).symm
  · change _ * signedInvAvoidGF (patterns false) = _
    rw [series]; exact cleared

end MetaMathlibExt
