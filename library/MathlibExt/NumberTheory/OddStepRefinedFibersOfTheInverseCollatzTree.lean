/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# The odd-step profile of a finite inverse Collatz tree
-/

namespace InverseHailstone
open Finset Function
private def T (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def weight (w : List Bool) : ℕ :=
  w.count true

private def bias : List Bool → ℕ
  | [] => 0
  | false :: w => bias w
  | true :: w => 3 * bias w + 2 ^ w.length

private def word (x : ℕ) : ℕ → List Bool
  | 0 => []
  | n + 1 => decide (T^[n] x % 2 = 1) :: word x n

private lemma wlen (x n : ℕ) : (word x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [word, ih]

private lemma wsum (x n : ℕ) : weight (word x n) = ∑ j ∈ range n, T^[j] x % 2 := by
  induction n with
  | zero => simp [word, weight]
  | succ n ih =>
    rw [sum_range_succ]; by_cases h : T^[n] x % 2 = 1
    · simpa [word, weight, h] using ih
    · have e : T^[n] x % 2 = 0 := by omega
      simpa [word, weight, e] using ih

private lemma identity (x n : ℕ) :
    2 ^ n * T^[n] x = 3 ^ (weight (word x n)) * x + bias (word x n) := by
  induction n with
  | zero => simp [word, weight, bias]
  | succ n ih =>
    let y := T^[n] x; rw [iterate_succ_apply', word, pow_succ]; by_cases e : y % 2 = 1
    · have step : 2 * T y = 3 * y + 1 := by dsimp [T]; split_ifs <;> omega
      change
        2 ^ n * 2 * T y =
          3 ^ (weight (decide (y % 2 = 1) :: word x n)) * x +
            bias (decide (y % 2 = 1) :: word x n)
      simp only [e, decide_true, weight, List.count_cons_self, bias, wlen, pow_succ]
      rw [mul_assoc, step]; change 2 ^ n * y = _ at ih; unfold weight at ih
      linear_combination (norm := ring_nf) 3 * ih
    · have step : 2 * T y = y := by dsimp [T]; split_ifs <;> omega
      change
        2 ^ n * 2 * T y =
          3 ^ (weight (decide (y % 2 = 1) :: word x n)) * x +
            bias (decide (y % 2 = 1) :: word x n)
      simp only [show decide (y % 2 = 1) = false from decide_eq_false e, weight,
        List.count_cons_of_ne (by decide : false ≠ true), bias]
      rw [mul_assoc, step]; exact ih

private def allowed (w : List Bool) (y : ℕ) : Prop :=
  2 ^ w.length * y ≡ bias w [MOD 3 ^ weight w]

private instance decAllowed (w : List Bool) (y : ℕ) : Decidable (allowed w y) :=
  inferInstanceAs (Decidable (2 ^ w.length * y ≡ bias w [MOD 3 ^ weight w]))

private lemma liftWord (w : List Bool) (y : ℕ) (hy : 0 < y) (h : allowed w y) :
    ∃ x : ℕ, 0 < x ∧ T^[w.length] x = y ∧ word x w.length = w := by
  induction w generalizing y with
  | nil => exact ⟨y, hy, rfl, rfl⟩
  | cons v w ih =>
    cases v with
    |
      false =>
      have eq : allowed w (2 * y) := by
        simpa [allowed, bias, weight, pow_succ, mul_assoc] using h
      obtain ⟨x, hx, z, k⟩ := ih (2 * y) (by omega) eq
      exact
        ⟨x, hx, by rw [List.length_cons, iterate_succ_apply', z]; simp [T], by
          simp [word, z, k]⟩
    | true =>
      let n := w.length; let m := 3 ^ weight w
      change (2 ^ (n + 1) * y) ≡ 3 * bias w + 2 ^ n [MOD 3 ^ (weight (true :: w))] at h
      have hh : 2 ^ n * (2 * y) ≡ 2 ^ n + 3 * bias w [MOD 3 * m] := by
        rw [mul_comm 3 m]
        simpa only [m, pow_succ, weight, List.count_cons_self, mul_assoc,
          add_comm (3 * bias w)] using h
      have mod3 : 2 ^ n * (2 * y) ≡ 2 ^ n * 1 [MOD 3] := by
        have q := hh.of_dvd (dvd_mul_right 3 m); simpa [Nat.ModEq, Nat.add_mod] using q
      have cy : 2 * y ≡ 1 [MOD 3] :=
        mod3.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow_right n)
      let u := (2 * y - 1) / 3
      have yu : 3 * u + 1 = 2 * y := by change (2 * y) % 3 = 1 at cy; dsimp [u]; omega
      have un : 0 < u := by omega
      have odd : u % 2 = 1 := by omega
      have eq : allowed w u := by
        apply Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
        change 3 * (2 ^ n * u) ≡ 3 * bias w [MOD 3 * m]
        apply Nat.ModEq.add_left_cancel' (2 ^ n)
        rw [← show 2 ^ n * (3 * u + 1) = 2 ^ n + 3 * (2 ^ n * u) by ring, yu]; exact hh
      obtain ⟨x, hx, z, k⟩ := ih u un eq; refine ⟨x, hx, ?_, ?_⟩
      · rw [List.length_cons, iterate_succ_apply', z]
        simp [T, show u % 2 ≠ 0 by omega, yu]
      · simp [word, z, k, odd]

private def ws : ℕ → ℕ → Finset (List Bool)
  | 0, h => if h = 0 then {[]} else ∅
  | n + 1, 0 => (ws n 0).image (false :: ·)
  | n + 1, h + 1 => (ws n (h + 1)).image (false :: ·) ∪ (ws n h).image (true :: ·)

private lemma disj (u v : Finset (List Bool)) :
    Disjoint (u.image (false :: ·)) (v.image (true :: ·)) := by
  simp [Finset.disjoint_left]

private lemma wmem (n h : ℕ) (w : List Bool) : w ∈ ws n h ↔ w.length = n ∧ weight w = h := by
  induction n generalizing h w with
  | zero => cases h <;> cases w <;> simp [ws, weight]
  | succ n ih =>
    cases h <;>
      cases w with
      | nil => simp [ws]
      | cons b w => cases b <;> simp [ws, ih, weight]

private lemma wcard (n h : ℕ) : (ws n h).card = n.choose h := by
  have inj (b : Bool) : Injective (List.cons b : List Bool → List Bool) := fun _ _ e =>
    (List.cons.inj e).2
  induction n generalizing h with
  | zero => cases h <;> simp [ws]
  | succ n ih =>
    cases h with
    | zero =>
      rw [ws, card_image_of_injective _ (inj _), ih, Nat.choose_zero_right,
        Nat.choose_zero_right]
    | succ h =>
      rw [ws, card_union_of_disjoint (disj ..), card_image_of_injective _ (inj _),
        card_image_of_injective _ (inj _), ih, ih, Nat.choose_succ_succ, add_comm]

private def num (n h y : ℕ) : ℕ :=
  ((ws n h).filter (fun w => allowed w y)).card

private lemma wordIff (w : List Bool) (y : ℕ) (hy : 0 < y) :
    allowed w y ↔ ∃ x : ℕ, 0 < x ∧ T^[w.length] x = y ∧ word x w.length = w := by
  constructor
  · exact liftWord w y hy
  · rintro ⟨x, _, z, k⟩; have e := identity x w.length
    rw [z, k] at e; change 2 ^ w.length * y ≡ bias w [MOD 3 ^ weight w]; rw [e]
    exact Nat.add_modEq_right_iff.mpr (dvd_mul_right ..)

private def starts (n h y : ℕ) : Finset ℕ :=
  (Icc 1 (2 ^ n * y)).filter (fun x => T^[n] x = y ∧ weight (word x n) = h)

private lemma bound (x n y : ℕ) (e : T^[n] x = y) : x ≤ 2 ^ n * y := by
  have a := identity x n; rw [e] at a
  have g : 1 ≤ 3 ^ weight (word x n) := Nat.one_le_pow _ _ (by decide)
  nlinarith

private lemma countStarts (n h y : ℕ) (hy : 0 < y) : (starts n h y).card = num n h y := by
  unfold num; apply card_bij (fun x _ => word x n)
  · intro x hx; obtain ⟨l, eq, k⟩ := mem_filter.mp hx; apply mem_filter.mpr
    refine
        ⟨(wmem ..).mpr ⟨wlen .., k⟩,
          (wordIff _ _ hy).mpr ⟨x, (mem_Icc.mp l).1, ?_, ?_⟩⟩ <;>
      rw [wlen]
    assumption
  · intro a ha b hb eq; have z := identity a n; have t := identity b n
    rw [(mem_filter.mp ha).2.1, eq] at z; rw [(mem_filter.mp hb).2.1] at t
    have tt := Nat.add_right_cancel (z.symm.trans t)
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) tt
  · intro w hw; obtain ⟨m, a⟩ := mem_filter.mp hw; obtain ⟨l, k⟩ := (wmem ..).mp m
    obtain ⟨x, hx, z, v⟩ := liftWord w y hy a; rw [l] at z v
    exact ⟨x, mem_filter.mpr ⟨mem_Icc.mpr ⟨hx, bound _ _ _ z⟩, z, v ▸ k⟩, v⟩

private noncomputable def residue (w : List Bool) : ZMod (3 ^ weight w) :=
  (((ZMod.unitOfCoprime (2 ^ w.length)
          (((by decide : Nat.Coprime 2 3).pow_left _).pow_right (weight w)))⁻¹).val) *
    bias w

private lemma admissible (w : List Bool) (y : ℕ) :
    allowed w y ↔ (y : ZMod (3 ^ weight w)) = residue w := by
  let z :=
    ZMod.unitOfCoprime (2 ^ w.length)
      (((by decide : Nat.Coprime 2 3).pow_left _).pow_right (weight w))
  change (2 ^ w.length * y ≡ bias w [MOD 3 ^ weight w]) ↔ _
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ←
    ZMod.coe_unitOfCoprime (2 ^ w.length)
      (((by decide : Nat.Coprime 2 3).pow_left _).pow_right (weight w))]
  change z.val * _ = _ ↔ _ = (z⁻¹).val * _; constructor
  · intro e; rw [← e, ← mul_assoc, Units.inv_mul, one_mul]
  · intro e; rw [e, ← mul_assoc, Units.mul_inv, one_mul]

private lemma period (n h y : ℕ) : num n h (y + 3 ^ h) = num n h y := by
  unfold num
  congr 1; apply filter_congr; intro w hw
  rw [admissible, admissible, Nat.cast_add, ← ((wmem ..).mp hw).2]
  simp only [ZMod.natCast_self, add_zero]

private lemma single (w : List Bool) (h : ℕ) (hw : weight w = h) :
    ((range (3 ^ h)).filter (allowed w)).card = 1 := by
  subst h
  have e : ((range (3 ^ weight w)).filter (allowed w)) = {(residue w).val} := by
    ext x; rw [mem_filter, mem_range, mem_singleton, admissible]; constructor
    · rintro ⟨lt, eq⟩; have g := congrArg ZMod.val eq
      rw [ZMod.val_natCast_of_lt lt] at g; exact g
    · rintro rfl; exact ⟨ZMod.val_lt _, ZMod.natCast_zmod_val _⟩
  rw [e, card_singleton]

private lemma mass (n h : ℕ) : ∑ y ∈ range (3 ^ h), num n h y = n.choose h := by
  calc
    _ = ∑ y ∈ range (3 ^ h), ∑ w ∈ ws n h, if allowed w y then 1 else 0 := by
      apply sum_congr rfl; intro y _; exact (sum_boole (R := ℕ) ..).symm
    _ = ∑ w ∈ ws n h, ∑ y ∈ range (3 ^ h), if allowed w y then 1 else 0 := sum_comm
    _ = (ws n h).card := by
      simp_rw [sum_boole, Nat.cast_id]
      rw [sum_congr rfl (fun w hw => single w h ((wmem ..).mp hw).2)]; simp
    _ = n.choose h := wcard ..

private lemma modNum (n h y : ℕ) : num n h y = num n h (y % (3 ^ h)) := by
  unfold num
  apply congrArg Finset.card; apply filter_congr; intro w hw
  have t := ((wmem ..).mp hw).2; rw [admissible, admissible, ← t, ZMod.natCast_mod]

set_option maxRecDepth 12000 in
private lemma twelve :
    ((range 81).filter (fun r => num 12 4 r = 0)).card = 27 ∧
      (∀ r : Fin 81, num 12 4 r ≤ 17 ∧ (num 12 4 r = 17 ↔ r = 44)) :=
  by decide +kernel

/-- **Inverse Collatz fibers with a fixed number of odd steps.**
Let $T(x)=x/2$ for even $x$ and $T(x)=(3x+1)/2$ for odd $x$.
Let $C(n,h,y)$ count positive $x$ with $T^n(x)=y$ and exactly $h$ odd
steps before reaching the positive endpoint $y$ at step $n$. Read a parity
word with its last step first. Its bias satisfies $B(\varnothing)=0$,
$B(0w)=B(w)$ and $B(1w)=3B(w)+2^{|w|}$. For a word of length $n$ and
weight $h$, the endpoint equation is $2^ny=3^hx+B(w)$. It yields exactly
one positive preimage if $2^ny\equiv B(w)\pmod{3^h}$ and none otherwise.

Thus $C(n,h,y+3^h)=C(n,h,y)$ and the sum over one period is
$\binom{n}{h}$. At $(n,h)=(12,4)$ the sum is 495. Exactly 27 of the 81
residues have empty fibers. Only $y\equiv44\pmod{81}$ attains the maximum
of seventeen.

Source: Jeffrey C. Lagarias, [The 3x+1 problem: an overview](https://arxiv.org/pdf/2111.02635#page=14),
backward steps on p. 4 and inverse trees on p. 14. The finite fiber law
and the residue counts are derived here. -/
public theorem odd_step_refined_fibers_of_the_inverse_collatz_tree :
    let T (x : ℕ) := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
    let C (n h y : ℕ) :=
      ((Icc 1 (2 ^ n * y)).filter
          (fun x => T^[n] x = y ∧ (∑ j ∈ range n, T^[j] x % 2) = h)).card
    ∃ (W : ℕ → ℕ → List Bool) (B : List Bool → ℕ),
      (∀ x, W x 0 = []) ∧
        (∀ x n, W x (n + 1) = decide (T^[n] x % 2 = 1) :: W x n) ∧
          B [] = 0 ∧
            (∀ w, B (false :: w) = B w ∧ B (true :: w) = 3 * B w + 2 ^ w.length) ∧
              (∀ x n, 2 ^ n * T^[n] x = 3 ^ (W x n).count true * x + B (W x n)) ∧
                (∀ w : List Bool,
                    ∃ r : ZMod (3 ^ w.count true),
                      ∀ y : ℕ,
                        0 < y →
                          ((y : ZMod (3 ^ w.count true)) = r ↔
                            ∃! x : ℕ, 0 < x ∧ T^[w.length] x = y ∧ W x w.length = w)) ∧
                  (∀ n h y : ℕ, 0 < y → C n h (y + 3 ^ h) = C n h y) ∧
                    (∀ n h : ℕ, (∑ r ∈ range (3 ^ h), C n h (r + 3 ^ h)) = n.choose h) ∧
                      (∀ y : ℕ, 0 < y → C 12 4 y ≤ 17 ∧ (C 12 4 y = 17 ↔ y % 81 = 44)) ∧
                        ((range 81).filter (fun r => C 12 4 (r + 81) = 0)).card = 27 := by
  intro t c
  have count (n h y : ℕ) (pos : 0 < y) : c n h y = num n h y := by
    change ((Icc 1 (2 ^ n * y)).filter _).card = _; rw [← countStarts n h y pos]
    apply congrArg Finset.card; apply filter_congr; intro x _; rw [wsum]; rfl
  refine
    ⟨fun x n => word x n, bias, fun _ => rfl, fun _ _ => rfl, rfl, fun _ => ⟨rfl, rfl⟩,
      identity, ?_, ?_, ?_, ?_, ?_⟩
  · intro w; refine ⟨residue w, ?_⟩; intro y pos
    change ((y : ZMod (3 ^ weight w)) = residue w) ↔ _
    rw [← admissible, wordIff w y pos]; constructor
    · rintro ⟨x, hx, eq, v⟩; refine ⟨x, ⟨hx, eq, v⟩, ?_⟩; rintro a ⟨_, eq', v'⟩
      change word a w.length = w at v'; change T^[w.length] a = y at eq'
      change T^[w.length] x = y at eq; have h := identity a w.length
      have k := identity x w.length; rw [eq', v'] at h; rw [eq, v] at k
      exact
        Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _)
          (Nat.add_right_cancel (h.symm.trans k))
    · exact ExistsUnique.exists
  · intro n h y pos; rw [count _ _ _ (Nat.add_pos_left pos _), count _ _ _ pos, period]
  · intro n h
    calc
      _ = ∑ r ∈ range (3 ^ h), num n h r := by
        apply sum_congr rfl; intro r _
        rw [count _ _ _ (by positivity), period]
      _ = n.choose h := mass ..
  · intro y pos; rw [count _ _ _ pos, modNum]; change num 12 4 (y % 81) ≤ 17 ∧ _
    have e := twelve.2 ⟨y % 81, by omega⟩
    exact
      ⟨e.1, e.2.trans (show (⟨y % 81, _⟩ : Fin 81) = 44 ↔ y % 81 = 44 from Fin.ext_iff)⟩
  · rw [show
        (range 81).filter (fun r => c 12 4 (r + 81) = 0) =
          (range 81).filter (fun r => num 12 4 r = 0)
        by
          apply filter_congr; intro r _; rw [count _ _ _ (by omega)]
          rw [show num 12 4 (r + 81) = _ from period 12 4 r]]
    exact twelve.1


end InverseHailstone
