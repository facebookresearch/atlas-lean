/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Monotone.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.List.Basic
public import MathlibExt.Combinatorics.InfiniteWord.FibonacciWord
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Words.FibonacciFactorization

@[expose] public section

section
namespace MetaMathlibExt

/-! # Fibonacci word as self-generating set modulo 2
-/

private def kYStep : ℕ → Bool → ℕ := fun y b => bif b then 4 * y + 1 else 2 * y + 1
private def kWeight : List Bool → ℕ
  | [] => 0
  | b :: t => (bif b then 2 else 1) + kWeight t
private def kStep : ℕ → Bool → ℕ := fun x b => bif b then 4 * x - 1 else 2 * x
private def kVal : List Bool → ℕ := fun w => w.foldl kStep 1
private def kCodes : ℕ → List (List Bool)
  | 0 => [[]]
  | 1 => [[false]]
  | (n + 2) => (kCodes n).map (List.cons true) ++ (kCodes (n + 1)).map (List.cons false)

/-- Putting the letter `b` in front of a code `u` multiplies `2 ^ kWeight u` by `4` if `b` is
`true` and by `2` if `b` is `false`. -/
private theorem kTwoPow_weight_cons (b : Bool) (u : List Bool) :
    2 ^ kWeight (b :: u) = (bif b then 4 else 2) * 2 ^ kWeight u := by
  cases b <;> simp [kWeight, pow_add]

/-- Reading the letter `b` sends `y` to `4 * y + 1` if `b` is `true` and to `2 * y + 1` if `b` is
`false`, written with one multiplier for both letters. -/
private theorem kYStep_eq (y : ℕ) (b : Bool) : kYStep y b = (bif b then 4 else 2) * y + 1 := by
  cases b <;> rfl

private theorem kY_affine : ∀ (l : List Bool) (y : ℕ),
    l.foldl kYStep y = 2 ^ (kWeight l) * y + l.foldl kYStep 0
  | [], y => by simp [kWeight]
  | b :: u, y => by
    rw [List.foldl_cons, List.foldl_cons, kY_affine u (kYStep y b), kY_affine u (kYStep 0 b),
      kTwoPow_weight_cons, kYStep_eq, kYStep_eq]
    ring

private theorem kR_lt : ∀ (w : List Bool), w.foldl kYStep 0 < 2 ^ (kWeight w)
  | [] => by simp [kWeight]
  | b :: u => by
    have ih := kR_lt u
    rw [List.foldl_cons, kY_affine, kTwoPow_weight_cons, kYStep_eq]
    cases b <;> dsimp only [cond] <;> omega

private theorem kStep_ge_one {x : ℕ} (hx : 1 ≤ x) (b : Bool) : 1 ≤ kStep x b := by
  cases b
  case true => change 1 ≤ 4 * x - 1; omega
  case false => change 1 ≤ 2 * x; omega

private theorem kFold_ge_one : ∀ (l : List Bool) (s : ℕ), 1 ≤ s → 1 ≤ l.foldl kStep s
  | [], s, hs => hs
  | b :: u, s, hs => by
    change 1 ≤ u.foldl kStep (kStep s b)
    exact kFold_ge_one u _ (kStep_ge_one hs b)

private theorem kVal_ge_one (w : List Bool) : 1 ≤ kVal w := kFold_ge_one w 1 le_rfl

private theorem kFoldY_gen : ∀ (w : List Bool) (s : ℕ), 1 ≤ s →
    2 * (w.foldl kStep s) - 1 = 2 ^ (kWeight w) * (2 * s - 1) + w.foldl kYStep 0
  | [], s, _ => by simp [kWeight]
  | b :: u, s, hs => by
    have hst : 2 * kStep s b - 1 = (bif b then 4 else 2) * (2 * s - 1) + 1 := by
      cases b <;> dsimp only [kStep, cond] <;> omega
    rw [List.foldl_cons, List.foldl_cons, kFoldY_gen u _ (kStep_ge_one hs b),
      kY_affine u (kYStep 0 b), kTwoPow_weight_cons, hst, kYStep_eq]
    ring

private theorem kVal_bounds (w : List Bool) :
    2 ^ (kWeight w) ≤ 2 * (kVal w) - 1 ∧ 2 * (kVal w) - 1 < 2 ^ (kWeight w + 1) := by
  have h := kFoldY_gen w 1 le_rfl
  have hR := kR_lt w
  have e2 : (2:ℕ) * 1 - 1 = 1 := rfl
  have eK : ∀ w : List Bool, kVal w = w.foldl kStep 1 := fun w => rfl
  rw [eK] at ⊢
  rw [e2] at h
  have hp : (2:ℕ) ^ (kWeight w + 1) = 2 * 2 ^ kWeight w := by
    rw [pow_add]; ring
  rw [hp]
  omega

private theorem kVal_lt_of_weight_lt {a b : List Bool} (h : kWeight a < kWeight b) :
    kVal a < kVal b := by
  have ha := kVal_bounds a
  have hb := kVal_bounds b
  have h1 := kVal_ge_one a
  have h2 := kVal_ge_one b
  have hp : (2:ℕ) ^ (kWeight a + 1) ≤ 2 ^ (kWeight b) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have eKa : kVal a = a.foldl kStep 1 := rfl
  have eKb : kVal b = b.foldl kStep 1 := rfl
  omega

private theorem kWeight_pos_of_cons (b : Bool) (t : List Bool) : 1 ≤ kWeight (b :: t) := by
  cases b
  case true => have e : kWeight (true :: t) = 2 + kWeight t := rfl; omega
  case false => have e : kWeight (false :: t) = 1 + kWeight t := rfl; omega

private theorem kWeight_eq_zero_iff (w : List Bool) : kWeight w = 0 ↔ w = [] := by
  constructor
  · cases w with
    | nil => intro _; rfl
    | cons b t => intro h; have hpos := kWeight_pos_of_cons b t; omega
  · intro h; rw [h]; rfl

private theorem kCodes_mem : ∀ (m : ℕ) (w : List Bool), w ∈ kCodes m ↔ kWeight w = m
  | 0, w => by rw [kWeight_eq_zero_iff]; exact List.mem_singleton
  | 1, [] => by simp [kCodes, kWeight]
  | 1, true :: t => by simp [kCodes, kWeight]; omega
  | 1, false :: t => by simp [kCodes, kWeight, ← kWeight_eq_zero_iff t]
  | _ + 2, [] => by simp [kCodes, kWeight]
  | n + 2, b :: t => by
    have h0 := kCodes_mem n t
    have h1 := kCodes_mem (n + 1) t
    cases b <;> simp [kCodes, kWeight, h0, h1] <;> omega

private theorem kVs_lt_of_R_lt {Vs1 Vs2 R1 R2 T : ℕ} (h1 : 1 ≤ Vs1) (h2 : 1 ≤ Vs2)
    (e1 : 2 * Vs1 - 1 = T + R1) (e2 : 2 * Vs2 - 1 = T + R2) :
    Vs1 < Vs2 ↔ R1 < R2 := by omega

private theorem kVal_cons_mono {a1 a2 : List Bool} {s : ℕ} (hs : 1 ≤ s)
    (hw : kWeight a1 = kWeight a2) (h : kVal a1 < kVal a2) :
    a1.foldl kStep s < a2.foldl kStep s := by
  have p1 := kFold_ge_one a1 s hs
  have p2 := kFold_ge_one a2 s hs
  have q1 := kVal_ge_one a1
  have q2 := kVal_ge_one a2
  have e1 := kFoldY_gen a1 s hs
  have e2 := kFoldY_gen a2 s hs
  have g1 := kFoldY_gen a1 1 le_rfl
  have g2 := kFoldY_gen a2 1 le_rfl
  rw [hw] at e1 g1
  have h' : a1.foldl kStep 1 < a2.foldl kStep 1 := h
  have k1 := (kVs_lt_of_R_lt p1 p2 e1 e2).mpr
  have k2 := (kVs_lt_of_R_lt q1 q2 g1 g2).mp
  exact k1 (k2 h')

/-- Putting the same letter `c` in front of two codes `a` and `b`, both in the list
`kCodes m`, keeps a strict order `kVal a < kVal b` of their values. -/
private theorem kBlock_mono (c : Bool) {a b : List Bool} {m : ℕ}
    (ha : a ∈ kCodes m) (hb : b ∈ kCodes m) (hlt : kVal a < kVal b) :
    kVal (c :: a) < kVal (c :: b) :=
  kVal_cons_mono (s := kStep 1 c) (kStep_ge_one le_rfl c)
    (((kCodes_mem m a).mp ha).trans ((kCodes_mem m b).mp hb).symm) hlt

private theorem kBlock_cross {a b : List Bool} {m : ℕ}
    (ha : a ∈ kCodes m) (hb : b ∈ kCodes (m + 1)) :
    kVal (true :: a) < kVal (false :: b) := by
  have wa := (kCodes_mem m a).mp ha
  have wb := (kCodes_mem (m + 1) b).mp hb
  have eA := kFoldY_gen a 3 (by norm_num)
  have eB := kFoldY_gen b 2 (by norm_num)
  have hRa := kR_lt a
  have pA := kFold_ge_one a 3 (by norm_num)
  have pB := kFold_ge_one b 2 (by norm_num)
  rw [wa] at eA hRa
  rw [wb] at eB
  have e53 : (2:ℕ) * 3 - 1 = 5 := rfl
  have e23 : (2:ℕ) * 2 - 1 = 3 := rfl
  rw [e53] at eA
  rw [e23] at eB
  have hpB : (2:ℕ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_add]; ring
  rw [hpB] at eB
  have g : a.foldl kStep 3 < b.foldl kStep 2 := by omega
  exact g

private theorem kCodes_pairwise_zero : ((kCodes 0).map kVal).Pairwise (· < ·) :=
  List.pairwise_singleton _ _

private theorem kCodes_pairwise_one : ((kCodes 1).map kVal).Pairwise (· < ·) :=
  List.pairwise_singleton _ _

private theorem kCodes_pairwise_step (n : ℕ)
    (ih0 : ((kCodes n).map kVal).Pairwise (· < ·))
    (ih1 : ((kCodes (n + 1)).map kVal).Pairwise (· < ·)) :
    ((kCodes (n + 2)).map kVal).Pairwise (· < ·) := by
  have h0 : kCodes (n + 2)
      = (kCodes n).map (List.cons true) ++ (kCodes (n + 1)).map (List.cons false) := rfl
  have hsplit : (kCodes (n + 2)).map kVal
      = ((kCodes n).map fun a => kVal (true :: a))
        ++ ((kCodes (n + 1)).map fun a => kVal (false :: a)) := by
    rw [h0, List.map_append, List.map_map, List.map_map]
    rfl
  rw [hsplit, List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map] at ih0 ⊢
    exact ih0.imp_of_mem (kBlock_mono true)
  · rw [List.pairwise_map] at ih1 ⊢
    exact ih1.imp_of_mem (kBlock_mono false)
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    exact kBlock_cross ha hb

private theorem kCodes_pairwise : ∀ m, ((kCodes m).map kVal).Pairwise (· < ·) := by
  intro m
  exact Nat.twoStepInduction (motive := fun m => ((kCodes m).map kVal).Pairwise (· < ·))
    kCodes_pairwise_zero kCodes_pairwise_one (fun n => kCodes_pairwise_step n) m

private def kL (N : ℕ) : List (List Bool) := (List.range N).flatMap kCodes

private theorem kL_mem (N : ℕ) (w : List Bool) : w ∈ kL N ↔ kWeight w < N := by
  unfold kL
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨m, hm, hw⟩
    rw [List.mem_range] at hm
    have hmw := (kCodes_mem m w).mp hw
    omega
  · intro h
    exact ⟨kWeight w, List.mem_range.mpr h, (kCodes_mem _ w).mpr rfl⟩

private theorem kL_succ (N : ℕ) : kL (N + 1) = kL N ++ kCodes N := by
  unfold kL
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

private theorem kL_pairwise : ∀ N, ((kL N).map kVal).Pairwise (· < ·)
  | 0 => by simp [kL]
  | N + 1 => by
    have ih := kL_pairwise N
    rw [kL_succ, List.map_append, List.pairwise_append]
    refine ⟨ih, kCodes_pairwise N, ?_⟩
    intro x hx y hy
    obtain ⟨wa, hwa, rfl⟩ := List.mem_map.mp hx
    obtain ⟨wb, hwb, rfl⟩ := List.mem_map.mp hy
    have h1 := (kL_mem N wa).mp hwa
    have h2 := (kCodes_mem N wb).mp hwb
    exact kVal_lt_of_weight_lt (by omega)

private theorem kL_below (N : ℕ) (wa wx : List Bool) (ha : wa ∈ kL N) (hx : wx ∉ kL N) :
    kVal wa < kVal wx := by
  have h1 := (kL_mem N wa).mp ha
  have h2 : N ≤ kWeight wx := by
    by_contra hc
    have hc' : kWeight wx < N := by omega
    exact hx ((kL_mem N wx).mpr hc')
  exact kVal_lt_of_weight_lt (by omega)

private theorem kFirst_eq : ∀ (l : List ℕ) (S : ℕ → ℕ) (K : Set ℕ),
    StrictMono S → Set.range S = K →
    l.Pairwise (· < ·) → (∀ x ∈ l, x ∈ K) →
    (∀ x ∈ l, ∀ y ∈ K, y ∉ l → x < y) →
    ∀ (i : ℕ) (hi : i < l.length), S i = l[i]'hi
  | [], _, _, _, _, _, _, _ => fun i hi => by simp at hi
  | a :: t, S, _, hS, rfl, hsorted, hmem, hbelow => fun i hi => by
    obtain ⟨hleast, hsorted_t⟩ := List.pairwise_cons.mp hsorted
    have hS0 : S 0 = a := by
      obtain ⟨n, hn⟩ := hmem a List.mem_cons_self
      have hle : S 0 ≤ a := hn ▸ hS.monotone n.zero_le
      by_contra hne
      have hnotin : S 0 ∉ a :: t := fun h =>
        (List.mem_cons.mp h).elim hne fun h => (hleast _ h).not_ge hle
      exact (hbelow a List.mem_cons_self _ ⟨0, rfl⟩ hnotin).not_ge hle
    have ih := kFirst_eq t (fun n => S (n + 1)) _ (fun x y hxy => hS (Nat.succ_lt_succ hxy)) rfl
      hsorted_t
      (fun x hx => by
        obtain ⟨n, rfl⟩ := hmem x (List.mem_cons_of_mem a hx)
        cases n with
        | zero => exact absurd hS0 (hleast _ hx).ne'
        | succ n => exact ⟨n, rfl⟩)
      (fun x hx => by
        rintro _ ⟨n, rfl⟩ hnot
        have hne : S (n + 1) ≠ a := hS0 ▸ (hS n.succ_pos).ne'
        exact hbelow x (List.mem_cons_of_mem a hx) _ ⟨n + 1, rfl⟩
          fun h => (List.mem_cons.mp h).elim hne hnot)
    cases i with
    | zero => exact hS0
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

/-- Read from a start value `s ≥ 1`, a word ending in the letter `c` has an odd value if `c` is
`true` and an even value if `c` is `false`. -/
private theorem kFold_append_mod_two (l : List Bool) (c : Bool) {s : ℕ} (hs : 1 ≤ s) :
    ((l ++ [c]).foldl kStep s) % 2 = c.toNat := by
  have ht := kFold_ge_one l s hs
  rw [List.foldl_append]
  cases c <;> dsimp only [List.foldl, kStep, cond, Bool.toNat] <;> omega

private theorem kFold_parity_congr : ∀ (a : List Bool) (s1 s2 : ℕ),
    1 ≤ s1 → 1 ≤ s2 → s1 % 2 = s2 % 2 →
    (a.foldl kStep s1) % 2 = (a.foldl kStep s2) % 2
  | [], s1, s2, _, _, h => h
  | b :: t, s1, s2, h1, h2, h => by
    change (t.foldl kStep (kStep s1 b)) % 2 = (t.foldl kStep (kStep s2 b)) % 2
    apply kFold_parity_congr
    · exact kStep_ge_one h1 b
    · exact kStep_ge_one h2 b
    · cases b <;> dsimp only [kStep, cond] <;> omega

private theorem kBit_cons_true (a : List Bool) : kVal (true :: a) % 2 = kVal a % 2 := by
  change (a.foldl kStep 3) % 2 = (a.foldl kStep 1) % 2
  exact kFold_parity_congr a 3 1 (by norm_num) le_rfl rfl

private theorem kBit_cons_false_of_ne {a : List Bool} (ha : a ≠ []) :
    kVal (false :: a) % 2 = kVal a % 2 := by
  rw [← List.dropLast_append_getLast ha]
  exact (kFold_append_mod_two _ _ one_le_two).trans (kFold_append_mod_two _ _ le_rfl).symm

private def kParLev (m : ℕ) : List Bool := (kCodes m).map fun w => decide (kVal w % 2 = 1)

private theorem kParLev_zero : kParLev 0 = [true] := rfl

private theorem kParLev_one : kParLev 1 = [false] := rfl

private theorem kParLev_add_two (n : ℕ) :
    kParLev (n + 2) = kParLev n ++ kParLev (n + 1) := by
  have h0 : kCodes (n + 2)
      = (kCodes n).map (List.cons true) ++ (kCodes (n + 1)).map (List.cons false) := rfl
  unfold kParLev
  rw [h0, List.map_append, List.map_map, List.map_map]
  congr 1
  · exact List.map_congr_left (fun a ha => by
      change decide (kVal (true :: a) % 2 = 1) = decide (kVal a % 2 = 1)
      rw [kBit_cons_true a])
  · exact List.map_congr_left (fun a ha => by
      have wa := (kCodes_mem (n + 1) a).mp ha
      have hane : a ≠ [] := by
        intro hcon
        rw [hcon] at wa
        simp [kWeight] at wa
      change decide (kVal (false :: a) % 2 = 1) = decide (kVal a % 2 = 1)
      rw [kBit_cons_false_of_ne hane])

private theorem kFibMorph_eq (s : List Bool) :
    fibMorph s = List.flatMap (fun b => bif b then [false] else [false, true]) s := by
  induction s with
  | nil => rfl
  | cons b t ih =>
    cases b <;> simp [fibMorph, fibSubst, ih]

private theorem kMorph_conj : ∀ (s : List Bool),
    fibMorph s ++ [false] = [false] ++ (fibMorph s.reverse).reverse
  | [] => by rfl
  | b :: t => by
    have hb : fibSubst b ++ [false] = [false] ++ (fibSubst b).reverse := by cases b <;> rfl
    have eK : fibMorph [b] = fibSubst b := List.append_nil _
    change fibSubst b ++ fibMorph t ++ [false] = _
    rw [List.reverse_cons, fibMorph_append, List.reverse_append, eK, List.append_assoc,
      kMorph_conj t, ← List.append_assoc, hb, List.append_assoc]

private def kTail : ℕ → List Bool
  | 0 => [false, true]
  | 1 => [true, false]
  | (n + 2) => kTail n

private theorem kMorph_tail : ∀ n, fibMorph (kTail n) = [false] ++ kTail (n + 1) := by
  intro n
  exact Nat.twoStepInduction
    (motive := fun n => fibMorph (kTail n) = [false] ++ kTail (n + 1))
    (by rfl) (by rfl)
    (fun n ih1 ih2 => by
      change fibMorph (kTail (n + 2)) = [false] ++ kTail (n + 3)
      have e1 : kTail (n + 2) = kTail n := rfl
      have e2 : kTail (n + 3) = kTail (n + 1) := rfl
      rw [e1, e2]
      exact ih1) n

private theorem kSwap : ∀ n, kTail n ++ fibWord n = (fibWord n).reverse ++ kTail (n + 1) := by
  intro n
  exact Nat.twoStepInduction
    (motive := fun n => kTail n ++ fibWord n = (fibWord n).reverse ++ kTail (n + 1))
    (by rfl) (by rfl)
    (fun n ih1 ih2 => by
      change kTail (n + 2) ++ fibWord (n + 2)
        = (fibWord (n + 2)).reverse ++ kTail (n + 3)
      have ih2' : kTail (n + 1) ++ fibWord (n + 1)
          = (fibWord (n + 1)).reverse ++ kTail (n + 2) := ih2
      have eT : kTail (n + 2) = kTail n := rfl
      have eT3 : kTail (n + 3) = kTail (n + 1) := rfl
      have eK2 : fibMorph (fibWord (n + 1)) = fibWord (n + 2) := rfl
      have eKt1 : fibMorph (kTail (n + 1)) = [false] ++ kTail n := kMorph_tail (n + 1)
      have eKt2 : fibMorph (kTail (n + 2)) = [false] ++ kTail (n + 1) := kMorph_tail (n + 2)
      have hconj := kMorph_conj ((fibWord (n + 1)).reverse)
      rw [List.reverse_reverse, eK2] at hconj
      have key : [false] ++ (kTail n ++ fibWord (n + 2))
          = [false] ++ ((fibWord (n + 2)).reverse ++ kTail (n + 1)) := by
        calc [false] ++ (kTail n ++ fibWord (n + 2))
            = ([false] ++ kTail n) ++ fibWord (n + 2) := by rw [List.append_assoc]
          _ = ([false] ++ kTail n) ++ fibMorph (fibWord (n + 1)) := by rw [eK2]
          _ = fibMorph (kTail (n + 1)) ++ fibMorph (fibWord (n + 1)) := by rw [eKt1]
          _ = fibMorph (kTail (n + 1) ++ fibWord (n + 1)) := by rw [fibMorph_append]
          _ = fibMorph ((fibWord (n + 1)).reverse ++ kTail (n + 2)) := by rw [ih2']
          _ = fibMorph ((fibWord (n + 1)).reverse) ++ fibMorph (kTail (n + 2)) := by
              rw [fibMorph_append]
          _ = fibMorph ((fibWord (n + 1)).reverse) ++ ([false] ++ kTail (n + 1)) := by
              rw [eKt2]
          _ = (fibMorph ((fibWord (n + 1)).reverse) ++ [false]) ++ kTail (n + 1) := by
              rw [List.append_assoc]
          _ = ([false] ++ (fibWord (n + 2)).reverse) ++ kTail (n + 1) := by rw [hconj]
          _ = [false] ++ ((fibWord (n + 2)).reverse ++ kTail (n + 1)) := by
              rw [List.append_assoc]
      rw [eT, eT3]
      simpa using congrArg List.tail key) n

private def kConcat : ℕ → List Bool
  | 0 => []
  | (n + 1) => kConcat n ++ (fibWord n).reverse

private theorem kConcat_tail : ∀ n, kConcat n ++ kTail n = fibWord (n + 1)
  | 0 => by rfl
  | (n + 1) => by
    have ih := kConcat_tail n
    have eC : kConcat (n + 1) = kConcat n ++ (fibWord n).reverse := rfl
    rw [eC, List.append_assoc, ← kSwap n, ← List.append_assoc, ih]
    exact (fibWord_add_two n).symm

/-- **Reversed finite Fibonacci words occur two stages later.** For the words generated by
$0 \mapsto 01$, $1 \mapsto 0$ starting at $f_0=0$, the reversal of $f_n$ is a contiguous
factor of $f_{n+2}$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018,
Lecture 1, “Strings”, Exercise 26(h), p. 16 (PDF p. 21),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise uses the opposite concatenation order and asks only for a later index.
Here the bound is $n+2$ for every natural index $n$, including zero. -/
theorem fibWord_reverse_isInfix_add_two (n : ℕ) :
    (fibWord n).reverse <:+: fibWord (n + 2) :=
  ⟨kConcat n, kTail (n + 1), kConcat_tail (n + 1)⟩

private theorem kParLev_eq : ∀ n, kParLev (n + 1) = (fibWord n).reverse := by
  intro n
  exact Nat.twoStepInduction (motive := fun n => kParLev (n + 1) = (fibWord n).reverse)
    (by rfl) (by rfl)
    (fun n ih1 ih2 => by
      change kParLev (n + 3) = (fibWord (n + 2)).reverse
      have e : kParLev (n + 3) = kParLev (n + 1) ++ kParLev (n + 2) :=
        kParLev_add_two (n + 1)
      have ih2' : kParLev (n + 2) = (fibWord (n + 1)).reverse := ih2
      have eF : fibWord (n + 2) = fibWord (n + 1) ++ fibWord n := fibWord_add_two n
      rw [e, ih1, ih2', ← List.reverse_append, eF]) n

private theorem kLPar_eq : ∀ N, ((kL N).map fun w => decide (kVal w % 2 = 1))
    = (List.range N).flatMap kParLev
  | 0 => by simp [kL]
  | N + 1 => by
    have ih := kLPar_eq N
    have eP : ((kCodes N).map fun w => decide (kVal w % 2 = 1)) = kParLev N := rfl
    rw [kL_succ, List.range_succ, List.map_append, List.flatMap_append, ih, eP,
      List.flatMap_singleton]

private theorem kRangePar_eq : ∀ k,
    (List.range (k + 2)).flatMap kParLev = [true] ++ kConcat (k + 1)
  | 0 => by rfl
  | k + 1 => by
    change (List.range (k + 3)).flatMap kParLev = [true] ++ kConcat (k + 2)
    have ih := kRangePar_eq k
    have hr : List.range (k + 3) = List.range (k + 2) ++ [k + 2] := List.range_succ
    have eC : kConcat (k + 2) = kConcat (k + 1) ++ (fibWord (k + 1)).reverse := rfl
    have eR : kParLev (k + 2) = (fibWord (k + 1)).reverse := kParLev_eq (k + 1)
    rw [hr, List.flatMap_append, ih, List.flatMap_singleton, eR, eC, List.append_assoc]

private theorem kPrefix_of_kConcat (k : ℕ) : fibWord k <+: kConcat (k + 1) := by
  obtain ⟨r1, hr1⟩ := fibWord_nested_succ k
  obtain ⟨r2, hr2⟩ := fibWord_prefix (k + 1) (k + 2) (by omega)
  have hFk2 : fibWord k <+: fibWord (k + 2) := by
    have eF : fibWord (k + 2) = fibWord k ++ (r1 ++ r2) := by
      rw [hr2, hr1, List.append_assoc]
    rw [eF]
    exact List.prefix_append _ _
  have hC : kConcat (k + 1) <+: fibWord (k + 2) := by
    have hct := kConcat_tail (k + 1)
    rw [← hct]
    exact List.prefix_append _ _
  have hlen : (fibWord k).length ≤ (kConcat (k + 1)).length := by
    have eC : kConcat (k + 1) = kConcat k ++ (fibWord k).reverse := rfl
    rw [eC, List.length_append, List.length_reverse]
    omega
  exact List.prefix_of_prefix_length_le hFk2 hC hlen

private theorem kGetPar (l : List (List Bool)) (i : ℕ) (h : i < l.length) :
    ((l.map fun w => decide (kVal w % 2 = 1))[i]'(by simpa using h))
    = decide (((l.map kVal)[i]'(by simpa using h)) % 2 = 1) := by
  rw [List.getElem_map, List.getElem_map]

/--
**Kimberling's set modulo 2 is the Fibonacci word.** Let $K$ be the set of natural numbers
obtained from $1$ by finitely many applications of the maps $x \mapsto 2x$ and
$x \mapsto 4x - 1$. Let $S$ be a strictly increasing sequence of natural numbers whose set
of values is $K$, and let $w$ be the binary sequence with $w(n) = 1$ if $S(n + 1)$ is odd
and $w(n) = 0$ if $S(n + 1)$ is even. Let $\varphi$ be the morphism of binary words with
$\varphi(0) = 01$ and $\varphi(1) = 0$. Then for every $k \ge 0$, the first
$|\varphi^k(0)|$ terms $w(0) w(1) \cdots$ of $w$ spell the word $\varphi^k(0)$. In other
words, $S$ modulo $2$ with its first term dropped is the infinite Fibonacci word.

The source gives a third proof of this theorem of Kimberling, via a transducer
construction; Allouche and Shallit also reproved it.

Source: Tomi Kärki, Anne Lacroix, and Michel Rigo, "On the Recognizability
of Self-Generating Sets," Journal of Integer Sequences 13 (2010),
Article 10.2.2, Theorem (section Kimberling set and the Fibonacci word,
label secKF), lines 710–714,
https://cs.uwaterloo.ca/journals/JIS/VOL13/Rigo/rigo6.tex
-/
theorem kimberling_set_mod_two_fibonacci_word
    (K : Set ℕ)
    (hK : K = { n | ∃ w : List Bool,
      w.foldl (fun x b => bif b then 4 * x - 1 else 2 * x) 1 = n })
    (S : ℕ → ℕ) (hS : StrictMono S ∧ Set.range S = K)
    (w : ℕ → Bool) (hw : ∀ n, w n = decide (S (n + 1) % 2 = 1))
    (φ : List Bool → List Bool)
    (hφ : φ = List.flatMap (fun b => bif b then [false] else [false, true])) :
    ∀ k : ℕ,
      List.ofFn (fun i : Fin (φ^[k] [false]).length => w ↑i) = φ^[k] [false] := by
  intro k
  have hFk : ∀ j, φ^[j] [false] = fibWord j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      change φ^[j.succ] [false] = fibWord (j + 1)
      have eK : fibWord (j + 1) = fibMorph (fibWord j) := rfl
      rw [Function.iterate_succ_apply', ih, hφ, ← kFibMorph_eq, ← eK]
  have hprefix := kPrefix_of_kConcat k
  have hCval : fibWord k = List.take (fibWord k).length (kConcat (k + 1)) :=
    (List.prefix_iff_eq_take.mp hprefix)
  have hLpar : ((kL (k + 2)).map fun w => decide (kVal w % 2 = 1))
      = [true] ++ kConcat (k + 1) := by
    rw [kLPar_eq, kRangePar_eq]
  have hSmem : ∀ x ∈ ((kL (k + 2)).map kVal), x ∈ K := by
    intro x hx
    obtain ⟨w0, hwL, rfl⟩ := List.mem_map.mp hx
    rw [hK]
    exact ⟨w0, rfl⟩
  have hSbelow : ∀ x ∈ ((kL (k + 2)).map kVal), ∀ y ∈ K,
      y ∉ ((kL (k + 2)).map kVal) → x < y := by
    intro x hx y hyK hynot
    obtain ⟨wa, hwaL, rfl⟩ := List.mem_map.mp hx
    rw [hK] at hyK
    obtain ⟨wu, rfl⟩ := hyK
    have hwu : wu ∉ kL (k + 2) := by
      intro hu
      exact hynot (List.mem_map.mpr ⟨wu, hu, rfl⟩)
    exact kL_below (k + 2) wa wu hwaL hwu
  have hSval : ∀ (i : ℕ) (hi : i < (((kL (k + 2)).map kVal).length)),
      S i = (((kL (k + 2)).map kVal)[i]'hi) :=
    kFirst_eq _ S K hS.1 hS.2 (kL_pairwise (k + 2)) hSmem hSbelow
  have hCPlen : (fibWord k).length ≤ (kConcat (k + 1)).length := hprefix.length_le
  have hLlen : (((kL (k + 2)).map kVal).length)
      = ((((kL (k + 2)).map fun w => decide (kVal w % 2 = 1))).length) := by
    simp
  have h1' : (((kL (k + 2)).map kVal).length) = 1 + (kConcat (k + 1)).length := by
    rw [hLlen, hLpar, List.length_append]
    rfl
  rw [hFk]
  apply List.ext_getElem
  · rw [List.length_ofFn]
  · intro i h1 h2
    rw [List.getElem_ofFn]
    change w i = (fibWord k)[i]'h2
    have hiF : i < (fibWord k).length := h2
    have hCL : i < (kConcat (k + 1)).length := by omega
    have hLL : i + 1 < (((kL (k + 2)).map kVal).length) := by omega
    have hPL : i + 1
        < ((((kL (k + 2)).map fun w => decide (kVal w % 2 = 1))).length) := by
      omega
    have hco : i + 1 < (kL (k + 2)).length := by
      have e : (((kL (k + 2)).map kVal).length) = (kL (k + 2)).length := by simp
      omega
    have hX : i + 1 < (([true] ++ kConcat (k + 1)).length) := by
      have e : (([true] ++ kConcat (k + 1)).length)
          = 1 + (kConcat (k + 1)).length := by
        rw [List.length_append]
        rfl
      omega
    calc w i = decide (S (i + 1) % 2 = 1) := hw i
      _ = ((((kL (k + 2)).map fun w => decide (kVal w % 2 = 1)))[i + 1]'hPL) := by
        rw [hSval (i + 1) hLL]
        exact (kGetPar (kL (k + 2)) (i + 1) hco).symm
      _ = (([true] ++ kConcat (k + 1))[i + 1]'hX) := by
        revert hPL
        rw [hLpar]
        intro hPL
        rfl
      _ = (kConcat (k + 1))[i]'hCL := by
        have h1le : ([true] : List Bool).length ≤ i + 1 := by
          have e1 : ([true] : List Bool).length = 1 := rfl
          omega
        exact List.getElem_append_right h1le (h₂ := hX)
      _ = (fibWord k)[i]'h2 := by
        revert h2
        rw [hCval]
        intro h2
        exact (List.getElem_take).symm

end MetaMathlibExt
end
