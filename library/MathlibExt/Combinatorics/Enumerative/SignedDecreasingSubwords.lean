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
# Three forbidden signed patterns with decreasing ordinary subwords

The first ordinary letter bounds the subsequent ordinary letters. When a positive barred
letter follows an initial ordinary zero, the two classes behave differently: one freezes
its magnitude, and the other forces the continuation to consist of weakly decreasing bars.
We count the continuations of both classes, including the empty word.
-/

namespace MetaMathlibExt.SignedDecreasingSubwords

open Finset PowerSeries

private abbrev Entry := ℕ × Bool
private abbrev patterns (v : Bool) : Finset SignedPattern2 :=
  {⟨.gt, true, !v⟩, ⟨.lt, true, true⟩, ⟨.lt, false, false⟩}

private def pair (v : Bool) (x y : Entry) : Prop :=
  if x.2 then
    if y.2 then (if v then y.1 ≤ x.1 else x.1 = y.1)
    else (if v then x.1 ≤ y.1 else True)
  else y.2 = true ∨ y.1 ≤ x.1

private lemma avoids_iff_pair {B : Finset SignedPattern2} {n : ℕ} (e : Fin n → Entry) :
    (∀ p ∈ B, ¬ SignedInvSeqContains e p) ↔
      ∀ i j, i < j → ⟨compare (e i).1 (e j).1, (e i).2, (e j).2⟩ ∉ B := by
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
      simp [tag, patterns, pair, SignedPattern2.mk.injEq, compare_gt_iff_gt, compare_lt_iff_lt]
    omega
  rw [avoids_iff_pair]
  exact forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦ localRule (w i) (w j)

private inductive State where
  | empty | bars | plains | mixed (a : ℕ) | fixed (a : ℕ) | locked (a : ℕ)

-- Mixed continuations after an initial barred zero may use only barred zeros and ordinary
-- letters bounded by the last ordinary magnitude. After an initial ordinary zero, the first
-- bar either fixes the barred magnitude or, if it is positive in the second class, rules
-- out all further ordinary letters, even after the barred magnitude drops back to zero.
private def allowed (s : State) (y : Entry) : Prop := match s with
  | .empty => True
  | .bars => y.2 = false ∨ y.1 = 0
  | .plains => y.2 = true ∨ y.1 = 0
  | .mixed a => if y.2 then y.1 = 0 else y.1 ≤ a
  | .fixed a => if y.2 then y.1 = a else y.1 = 0
  | .locked a => y.2 = true ∧ y.1 ≤ a

private instance instDecidableAllowed (s y) : Decidable (allowed s y) := by
  cases s <;> cases y with | mk a b => cases b <;> unfold allowed <;> infer_instance

private def next (v : Bool) (s : State) (x : Entry) : State := match s with
  | .empty => if x.2 then .bars else .plains
  | .bars => if x.2 then .bars else .mixed x.1
  | .plains => if x.2 then (if v && x.1 != 0 then .locked x.1 else .fixed x.1) else .plains
  | .mixed a => if x.2 then .mixed a else .mixed x.1
  | .fixed a => .fixed a
  | .locked _ => .locked x.1

private def valid (v : Bool) (p : ℕ) : State → Prop
  | .empty => p = 0
  | .mixed a => a ≤ p
  | .fixed a => a ≤ p ∧ (v = false ∨ a = 0)
  | .locked a => v = true ∧ a ≤ p
  | _ => True

private lemma next_valid {v p s x} (hs : valid v p s) (hb : x.1 ≤ p) (hx : allowed s x) :
    valid v (p + 1) (next v s x) := by
  rcases x with ⟨a, b⟩
  cases s <;> cases v <;> cases b <;> by_cases h : a = 0 <;>
    simp_all [valid, next, allowed] <;> omega

private lemma residual {v p s x} (hs : valid v p s) (hb : x.1 ≤ p) (hx : allowed s x) (y) :
    allowed (next v s x) y ↔ allowed s y ∧ pair v x y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  cases s <;> cases v <;> cases b <;> cases d <;> by_cases h : a = 0 <;>
    simp_all [valid, next, allowed, pair] <;> omega

private def Good (v : Bool) (p : ℕ) (s : State) {n} (w : Fin n → Entry) : Prop :=
  (∀ i, (w i).1 ≤ p + i.val ∧ allowed s (w i)) ∧ ∀ i j, i < j → pair v (w i) (w j)

private abbrev Words (v p s n) := {w : Fin n → Entry // Good v p s w}
private instance instFiniteWords (v p s n) : Finite (Words v p s n) :=
  Finite.of_injective (fun w i ↦ (⟨(w.val i).1, by have := (w.property.1 i).1; omega⟩,
    (w.val i).2) : Words v p s n → Fin n → Fin (p + n + 1) × Bool) (by
    intro a b h; apply Subtype.ext; funext i; exact Prod.ext
      (congrArg (fun f : Fin n → Fin (p + n + 1) × Bool ↦ (f i).1.val) h)
      (congrArg (fun f : Fin n → Fin (p + n + 1) × Bool ↦ (f i).2) h))

private abbrev entry {p} (y : Fin (p + 1) × Bool) : Entry := (y.1.val, y.2)
private abbrev Choices (p s) := {y : Fin (p + 1) × Bool // allowed s (entry y)}

private lemma cons_good {v p s n x} (hs : valid v p s) (hx : x.1 ≤ p) (ha : allowed s x)
    (w : Fin n → Entry) :
    Good v p s (Fin.cons (α := fun _ ↦ Entry) x w) ↔ Good v (p + 1) (next v s x) w := by
  simp only [Good, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, add_zero,
    Fin.val_succ, Fin.not_lt_zero, Fin.succ_lt_succ_iff,
    false_implies, hx, ha, true_and, and_true,
    residual hs hx ha, Nat.add_left_comm, Nat.add_comm]
  grind

private def split (v p s n) (hs : valid v p s) : Words v p s (n + 1) ≃
    (y : Choices p s) × Words v (p + 1) (next v s (entry y.val)) n where
  toFun w := by
    let y : Choices p s := ⟨(⟨(w.val 0).1, by have := (w.property.1 0).1; simpa using this⟩,
      (w.val 0).2), (w.property.1 0).2⟩
    refine ⟨y, Fin.tail w.val, (cons_good hs (Nat.le_of_lt_succ y.val.1.isLt) y.property _).mp ?_⟩
    change Good v p s (Fin.cons (w.val 0) (Fin.tail w.val)); simpa using w.property
  invFun z := ⟨Fin.cons (entry z.1.val) z.2.val,
    (cons_good hs (Nat.le_of_lt_succ z.1.val.1.isLt) z.1.property _).mpr z.2.property⟩
  left_inv w := Subtype.ext (Fin.cons_self_tail w.val)
  right_inv := by rintro ⟨⟨⟨a, b⟩, h⟩, ⟨w, hw⟩⟩; rfl

private def exits {M : Type*} [AddCommMonoid M] (v : Bool) (p : ℕ) (s : State)
    (f : State → M) : M := match s with
  | .empty => f .bars + f .plains
  | .bars => f .bars + ∑ a ∈ range (p + 1), f (.mixed a)
  | .plains => f .plains +
      (if v then f (.fixed 0) + ∑ a ∈ range p, f (.locked (a + 1))
       else ∑ a ∈ range (p + 1), f (.fixed a))
  | .mixed a => f (.mixed a) + ∑ j ∈ range (a + 1), f (.mixed j)
  | .fixed a => f (.fixed a) + f (.fixed a)
  | .locked a => ∑ j ∈ range (a + 1), f (.locked j)

private lemma upto {M : Type*} [AddCommMonoid M] (f : ℕ → M) {p a : ℕ} (ha : a ≤ p) :
    (∑ i ∈ range (p + 1), if i ≤ a then f i else 0) = ∑ i ∈ range (a + 1), f i := by
  rw [← sum_filter]; congr 1; ext i; simp only [mem_filter, mem_range]; omega

private lemma exits_eq {M : Type*} [AddCommMonoid M] (v p s) (hs : valid v p s) (f : State → M) :
    (∑ y : Choices p s, f (next v s (entry y.val))) = exits v p s f := by
  classical
  rw [← sum_subtype (univ.filter (fun y : Fin (p + 1) × Bool ↦ allowed s (entry y)))
    (fun _ ↦ by simp) (fun y ↦ f (next v s (entry y))), sum_filter, Fintype.sum_prod_type]
  rw [Fin.sum_univ_eq_sum_range (fun a ↦ ∑ b : Bool, if allowed s (a, b)
    then f (next v s (a, b)) else 0) (p + 1)]
  simp only [Fintype.sum_bool, sum_add_distrib]
  cases s with
  | empty => obtain rfl : p = 0 := hs; simp [allowed, next, exits]
  | bars => simp [allowed, next, exits]
  | plains =>
    cases v
    · simp [allowed, next, exits, add_comm]
    · simp [allowed, next, exits, sum_range_succ', add_comm]
  | mixed a =>
    have h : a ≤ p := hs
    simp [allowed, next, exits, upto _ h]
  | fixed a =>
    have h : a ∈ range (p + 1) := mem_range.mpr (Nat.lt_succ_of_le hs.1)
    simp [allowed, next, exits, h]
  | locked a =>
    simp [allowed, next, exits, upto _ hs.2]

-- U and V are the continuation series for, respectively, one and two unconstrained
-- choices. The weakly decreasing magnitudes produce finite geometric sums of these series.
private abbrev S := PowerSeries ℚ
private noncomputable abbrev U : S := invOfUnit (1 - X) 1
private noncomputable abbrev V : S := invOfUnit (1 - 2 * X) 1
private noncomputable abbrev D : S := 1 - 3 * X + X ^ 2
private noncomputable abbrev W : S := invOfUnit D 1
private noncomputable abbrev ratio : S := 1 + X * V
private noncomputable abbrev base : S := (1 - 2 * X) * W
private noncomputable abbrev extra : S := X ^ 2 * U ^ 2 * V

private lemma hU : U * (1 - X) = 1 := invOfUnit_mul _ _ (by simp)
private lemma hV : V * (1 - 2 * X) = 1 := invOfUnit_mul _ _ (by simp)
private lemma hW : W * D = 1 := invOfUnit_mul _ _ (by simp [D])
private lemma ratio_eq : ratio = (1 - X) * V := by
  dsimp only [ratio]; linear_combination -hV
private lemma base_eq : base = 1 + X * ratio * base := by
  dsimp only [base]; rw [ratio_eq]
  have e := hW; dsimp only [D] at e
  linear_combination e - X * (1 - X) * W * hV
private lemma difference : V - U = X * U * V := by linear_combination U * hV - V * hU
private lemma extra_eq : extra - X * extra = X * (V - U) := by
  rw [difference]; dsimp only [extra]; linear_combination X ^ 2 * U * V * hU

-- For an all-ordinary prefix of length p the two continuation series differ in
-- general. They agree at p = 1, which is what the empty-prefix equation needs.
private noncomputable def value (v : Bool) (p : ℕ) : State → S
  | .empty => 1 + X * (ratio ^ 2 * base + (U * V + extra))
  | .bars => ratio ^ (p + 1) * base
  | .plains => (if v then U ^ p * V else (1 + X * ((p : S) + 1) * V) * U) + extra
  | .mixed a => V * ratio ^ a
  | .fixed _ => V
  | .locked a => U ^ (a + 1)

private lemma mixed_sum (n : ℕ) : 1 + X * (∑ a ∈ range n, V * ratio ^ a) = ratio ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ← add_assoc, ih, pow_succ]; dsimp only [ratio]; ring

private lemma locked_sum (n : ℕ) : 1 + X * (∑ a ∈ range n, U ^ (a + 1)) = U ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ← add_assoc, ih, pow_succ]
    linear_combination -U ^ n * hU

private lemma value_eq (v p s) (hs : valid v p s) :
    value v p s = 1 + X * exits v p s (value v (p + 1)) := by
  cases s with
  | empty =>
    obtain rfl : p = 0 := hs
    cases v <;> simp only [value, exits, Nat.zero_add, pow_one, ite_true, ite_false,
      Bool.false_eq_true, Nat.cast_one]
    linear_combination X * U * hV
  | bars =>
    simp only [value, exits, pow_succ ratio (p + 1)]
    linear_combination ratio ^ (p + 1) * base_eq - mixed_sum (p + 1)
  | mixed a =>
    simp only [value, exits, mul_add, add_comm (V * ratio ^ a) _, ← add_assoc, mixed_sum, pow_succ]
    dsimp only [ratio]; linear_combination (1 + X * V) ^ a * hV
  | plains =>
    cases v
    · simp only [value, exits, Bool.false_eq_true, ite_false, sum_const, card_range,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one, extra]
      linear_combination (1 + X * ((p : S) + 1) * V + X ^ 2 * V * U) * hU
    · simp only [value, exits, ite_true, pow_succ U p]
      have step := locked_sum (p + 1)
      rw [sum_range_succ', pow_succ U p] at step
      simp only [Nat.zero_add, pow_one] at step
      linear_combination U ^ p * difference + extra_eq - step
  | fixed a => simp only [value, exits]; linear_combination hV
  | locked a => exact (locked_sum (a + 1)).symm

private lemma initial (v p s) : constantCoeff (value v p s) = 1 := by
  cases s <;> cases v <;> simp [value, extra, base, ratio, U, V, W, D]

-- The equations determine every coefficient, since one extension is consumed at each step.
private lemma coefficients (v : Bool) (n : ℕ) : ∀ p s, valid v p s →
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
    coeff n (value v 0 .empty) := by
  rw [← coefficients v n 0 .empty rfl, signedInvAvoidCount_eq_card]
  congr 1
  apply Nat.card_congr; apply Equiv.subtypeEquivRight; intro w
  rw [avoids]; simp [Good, allowed]

private lemma series (v : Bool) : signedInvAvoidGF (patterns v) = value v 0 .empty := by
  ext n; exact (coeff_signedInvAvoidGF ..).trans (root_count v n)

private lemma cleared : (1 - 2 * X) * D * (1 - X) ^ 2 * value false 0 .empty =
    (1 - 2 * X) * D * (1 - X) ^ 2 + X * (1 - X) ^ 4 + X * (1 - X + X ^ 2) * D := by
  have bars : (1 - 2 * X) * D * (ratio ^ 2 * base) = (1 - X) ^ 2 := by
    rw [ratio_eq]; dsimp only [base]
    calc
      _ = (1 - X) ^ 2 * (V * (1 - 2 * X)) ^ 2 * (W * D) := by ring
      _ = _ := by rw [hV, hW]; ring
  have plains : (1 - 2 * X) * (1 - X) ^ 2 * (U * V + extra) = 1 - X + X ^ 2 := by
    dsimp only [extra]
    calc
      _ = (V * (1 - 2 * X)) *
          ((1 - X) * (U * (1 - X)) + X ^ 2 * (U * (1 - X)) ^ 2) := by ring
      _ = _ := by rw [hV, hU]; ring
  dsimp only [value]
  linear_combination X * (1 - X) ^ 2 * bars + X * D * plains

end MetaMathlibExt.SignedDecreasingSubwords

namespace MetaMathlibExt

open PowerSeries

open SignedDecreasingSubwords in
/-- **Signed inversion sequences avoiding $\{\bar1\bar0, \bar0\bar1, 01\}$.** For a set $B$ of
length-2 signed patterns (a bar marks a barred letter), let $|\bar I_n(B)|$ be the number of signed
inversion sequences of length $n$ avoiding every pattern of $B$, and let
$F_B(x) = \sum_{n \ge 0} |\bar I_n(B)| x^n \in \mathbb{Q}[[x]]$. Let
$B = \{\bar1\bar0, \bar0\bar1, 01\}$ and $C = \{\bar10, \bar0\bar1, 01\}$. Then
$|\bar I_n(B)| = |\bar I_n(C)|$ for every $n \ge 0$, and
$$
(1 - 2x)(1 - 3x + x^2)(1 - x)^2 F_B(x) = (1 - 2x)(1 - 3x + x^2)(1 - x)^2 + x(1 - x)^4 +
x(1 - x + x^2)(1 - 3x + x^2),
$$
that is,
$F_B(x) = 1 + \frac{x(1 - x)^2}{(1 - 2x)(1 - 3x + x^2)} + \frac{x(1 - x + x^2)}{(1 - 2x)(1 - x)^2}$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Lemma 5 (`integers-2026-A74-lem-5`). -/
public theorem signedInvSeq_wilf_and_gf_b1b0_b0b1_01 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, false, false⟩} =
      signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.lt, false, false⟩} ∧
    (1 - 2 * X) * (1 - 3 * X + X ^ 2) * (1 - X) ^ 2 * signedInvAvoidGF {⟨.gt, true, true⟩,
        ⟨.lt, true, true⟩, ⟨.lt, false, false⟩} =
      (1 - 2 * X) * (1 - 3 * X + X ^ 2) * (1 - X) ^ 2 + X * (1 - X) ^ 4 +
        X * (1 - X + X ^ 2) * (1 - 3 * X + X ^ 2) := by
  constructor
  · funext n; exact_mod_cast (root_count false n).trans (root_count true n).symm
  · change _ * signedInvAvoidGF (patterns false) = _
    rw [series]; exact cleared

end MetaMathlibExt
