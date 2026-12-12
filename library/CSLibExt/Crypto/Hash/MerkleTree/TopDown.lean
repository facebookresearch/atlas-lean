/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Hash.MerkleTree

/-!
# Top-down equations for Merkle trees

The canonical bottom-up Merkle tree splits at the largest power of two strictly below
the leaf count. The root hashes the two subtree roots, and an authentication path ends
with the root of the other subtree.

These equations are adapted from the Lean formalization of RFC 9162 (Certificate
Transparency Version 2.0), Sections 2.1.1 and 2.1.3.1.
-/

namespace Cslib.Crypto.MerkleTree

/-- The largest power of two strictly below `n` when `1 < n`. It is `1` for `n ≤ 1`. -/
@[expose] public def splitPoint (n : Nat) : Nat := 2 ^ Nat.log2 (n - 1)

/-- The left subtree is strictly smaller than the entire tree. -/
public theorem splitPoint_lt (n : Nat) (hn : 1 < n) : splitPoint n < n := by
  have := Nat.log2_self_le (n := n - 1) (by omega)
  unfold splitPoint
  omega

/-- The right subtree has at most as many leaves as the left subtree. -/
public theorem le_two_mul_splitPoint (n : Nat) (hn : 1 < n) : n ≤ 2 * splitPoint n := by
  have := Nat.lt_log2_self (n := n - 1)
  unfold splitPoint
  rw [Nat.pow_succ] at this
  omega

/-- The split point is positive, including on the totalized inputs. -/
public theorem splitPoint_pos (n : Nat) : 0 < splitPoint n := Nat.two_pow_pos _

private theorem clog_split {n : Nat} (hn : 1 < n) :
    Nat.clog 2 n = Nat.log2 (n - 1) + 1 := by
  have hlo : Nat.log2 (n - 1) < Nat.clog 2 n :=
    (Nat.lt_clog_iff_pow_lt (by decide)).2 (splitPoint_lt n hn)
  have hhi : Nat.clog 2 n ≤ Nat.log2 (n - 1) + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_succ']
    exact le_two_mul_splitPoint n hn
  omega

private theorem level_append_even {A : Type*} (h : A → A → A) : ∀ (xs ys : List A),
    xs.length % 2 = 0 →
    level h (xs ++ ys) = level h xs ++ level h ys
  | [], _, _ => rfl
  | [_], _, he => by simp at he
  | a :: b :: xs, ys, he => by
    have hxs : xs.length % 2 = 0 := by
      simp only [List.length_cons] at he
      omega
    simp only [List.cons_append, level, level_append_even h xs ys hxs]

private theorem iterate_level_append {A : Type*} (h : A → A → A) (t : Nat) :
    ∀ (j : Nat) (xs ys : List A),
    xs.length = 2 ^ j → t ≤ j →
    (level h)^[t] (xs ++ ys) = (level h)^[t] xs ++ (level h)^[t] ys := by
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro j xs ys hx ht
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    simp only [Function.iterate_succ_apply]
    rw [level_append_even h xs ys (by rw [hx, Nat.pow_succ]; omega)]
    apply ih j
    · rw [length_level, hx, Nat.pow_succ]
      omega
    · omega

private theorem iterate_level_length_pos {A : Type*} (h : A → A → A) (k : Nat)
    {l : List A} (hl : 0 < l.length) :
    0 < ((level h)^[k] l).length := by
  induction k generalizing l with
  | zero => exact hl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    rw [length_level]
    omega

private theorem iterate_level_eq_singleton {A : Type*} (h : A → A → A) (k : Nat)
    {l : List A} (hl : 0 < l.length)
    (hk : l.length ≤ 2 ^ k) :
    ∃ a, (level h)^[k] l = [a] ∧ root h l = some a := by
  let j := Nat.clog 2 l.length
  have hj : j ≤ k := Nat.clog_le_of_le_pow hk
  have hlen : ((level h)^[j] l).length = 1 := by
    have hpos := iterate_level_length_pos h j hl
    have hle : ((level h)^[j] l).length ≤ 1 := length_iterate_level_clog_le_one h l
    omega
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
  refine ⟨a, ?_, ?_⟩
  · rw [show k = (k - j) + j by omega, Function.iterate_add_apply, ha]
    exact Function.iterate_fixed (f := level h) rfl _
  · change ((level h)^[j] l).head? = some a
    rw [ha]
    rfl

private theorem split_lengths {A : Type*} (l : List A) (hl : 1 < l.length) :
    (l.take (splitPoint l.length)).length = 2 ^ Nat.log2 (l.length - 1) ∧
      0 < (l.drop (splitPoint l.length)).length ∧
      (l.drop (splitPoint l.length)).length ≤ 2 ^ Nat.log2 (l.length - 1) := by
  have hlt := splitPoint_lt l.length hl
  have hle := le_two_mul_splitPoint l.length hl
  change (l.take (splitPoint l.length)).length = splitPoint l.length ∧
    0 < (l.drop (splitPoint l.length)).length ∧
    (l.drop (splitPoint l.length)).length ≤ splitPoint l.length
  rw [List.length_take, min_eq_left (Nat.le_of_lt hlt), List.length_drop]
  exact ⟨rfl, by omega, by omega⟩

private theorem iterate_level_split {A : Type*} (h : A → A → A) (l : List A) (hl : 1 < l.length) :
    ∃ a b, root h (l.take (splitPoint l.length)) = some a ∧
      root h (l.drop (splitPoint l.length)) = some b ∧
      (level h)^[Nat.log2 (l.length - 1)] l = [a, b] := by
  let j := Nat.log2 (l.length - 1)
  let xs := l.take (splitPoint l.length)
  let ys := l.drop (splitPoint l.length)
  obtain ⟨hx, hy0, hy⟩ := split_lengths l hl
  change xs.length = 2 ^ j at hx
  have hx0 : 0 < xs.length := hx ▸ Nat.two_pow_pos j
  obtain ⟨a, ha, hra⟩ := iterate_level_eq_singleton h j hx0 hx.le
  obtain ⟨b, hb, hrb⟩ := iterate_level_eq_singleton h j hy0 hy
  refine ⟨a, b, hra, hrb, ?_⟩
  calc
    (level h)^[j] l = (level h)^[j] (xs ++ ys) := by
      rw [show xs ++ ys = l from List.take_append_drop _ _]
    _ = [a, b] := by
      rw [iterate_level_append h j j xs ys hx le_rfl, ha, hb]
      rfl

/-- The root of a tree with at least two leaves hashes the two roots at the split point. -/
public theorem root_split {A : Type*} (h : A → A → A) (l : List A) (hl : 1 < l.length) :
    ∃ a b, root h (l.take (splitPoint l.length)) = some a ∧
      root h (l.drop (splitPoint l.length)) = some b ∧ root h l = some (h a b) := by
  obtain ⟨a, b, ha, hb, hab⟩ := iterate_level_split h l hl
  refine ⟨a, b, ha, hb, ?_⟩
  rw [root, clog_split hl, Function.iterate_succ_apply', hab]
  rfl

private theorem authPathAux_add {A : Type*} (h : A → A → A) (a b : Nat)
    (l : List A) (i : Nat) :
    authPathAux h (a + b) l i =
      authPathAux h a l i ++ authPathAux h b ((level h)^[a] l) (i / 2 ^ a) := by
  induction a generalizing l i with
  | zero => simp [authPathAux]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [authPathAux, Function.iterate_succ_apply]
    rw [ih, List.append_assoc, Nat.div_div_eq_div_mul, ← Nat.pow_succ']

private theorem authPathAux_singleton {A : Type*} (h : A → A → A) (k : Nat) (a : A) :
    authPathAux h k [a] 0 = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [authPathAux, level, ih]

private theorem authPathAux_eq_authPath {A : Type*} (h : A → A → A) (k : Nat)
    {l : List A} {i : Nat} (hi : i < l.length) (hk : l.length ≤ 2 ^ k) :
    authPathAux h k l i = authPath h l i := by
  let j := Nat.clog 2 l.length
  have hj : j ≤ k := Nat.clog_le_of_le_pow hk
  obtain ⟨a, ha, _⟩ := iterate_level_eq_singleton h j (by omega)
    (Nat.le_pow_clog (by decide) l.length)
  have hd : i / 2 ^ j = 0 :=
    Nat.div_eq_of_lt (hi.trans_le (Nat.le_pow_clog (by decide) l.length))
  rw [show k = j + (k - j) by omega, authPathAux_add, ha, hd, authPathAux_singleton,
    List.append_nil]
  rfl

private theorem authPathAux_left {A : Type*} (h : A → A → A) (t : Nat) :
    ∀ (j i : Nat) (xs ys : List A),
    xs.length = 2 ^ j → t ≤ j → i < 2 ^ j →
    authPathAux h t (xs ++ ys) i = authPathAux h t xs i := by
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro j i xs ys hx ht hi
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    simp only [authPathAux]
    congr 1
    · by_cases he : i % 2 = 0
      · have hi' : i + 1 < xs.length := by
          rw [hx, Nat.pow_succ]
          rw [Nat.pow_succ] at hi
          omega
        simp only [he, ite_true, List.getElem?_append_left hi']
      · have hi' : i - 1 < xs.length := by omega
        simp only [he, ite_false, List.getElem?_append_left hi']
    · rw [level_append_even h xs ys (by rw [hx, Nat.pow_succ]; omega)]
      apply ih j
      · rw [length_level, hx, Nat.pow_succ]
        omega
      · omega
      · rw [Nat.pow_succ] at hi
        omega

private theorem authPathAux_right {A : Type*} (h : A → A → A) (t : Nat) :
    ∀ (j i : Nat) (xs ys : List A),
    xs.length = 2 ^ j → t ≤ j → i < ys.length → ys.length ≤ 2 ^ j →
    authPathAux h t (xs ++ ys) (2 ^ j + i) = authPathAux h t ys i := by
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro j i xs ys hx ht hi hy
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hp : (2 ^ (j + 1) + i) % 2 = i % 2 := by
      rw [Nat.pow_succ]
      omega
    simp only [authPathAux, hp]
    congr 1
    · by_cases he : i % 2 = 0
      · simp only [he, ite_true]
        rw [show 2 ^ (j + 1) + i + 1 = xs.length + (i + 1) by omega,
          List.getElem?_append_right (by omega)]
        simp
      · simp only [he, ite_false]
        rw [show 2 ^ (j + 1) + i - 1 = xs.length + (i - 1) by omega,
          List.getElem?_append_right (by omega)]
        simp
    · rw [level_append_even h xs ys (by rw [hx, Nat.pow_succ]; omega),
        show (2 ^ (j + 1) + i) / 2 = 2 ^ j + i / 2 by rw [Nat.pow_succ]; omega]
      apply ih j
      · rw [length_level, hx, Nat.pow_succ]
        omega
      · omega
      · rw [length_level]
        omega
      · rw [length_level]
        rw [Nat.pow_succ] at hy
        omega

/-- A leaf in the left subtree keeps its index and appends the right subtree's root to its
authentication path. -/
public theorem authPath_split_left {A : Type*} (h : A → A → A) (l : List A) (i : Nat)
    (hl : 1 < l.length) (hi : i < splitPoint l.length) :
    authPath h l i = authPath h (l.take (splitPoint l.length)) i ++
      (root h (l.drop (splitPoint l.length))).toList := by
  let j := Nat.log2 (l.length - 1)
  let xs := l.take (splitPoint l.length)
  let ys := l.drop (splitPoint l.length)
  have hcat : xs ++ ys = l := List.take_append_drop _ _
  have hx : xs.length = 2 ^ j := (split_lengths l hl).1
  obtain ⟨a, b, _, hb, hab⟩ := iterate_level_split h l hl
  have hpath : authPathAux h j l i = authPath h xs i := by
    calc
      _ = authPathAux h j (xs ++ ys) i := by rw [hcat]
      _ = authPathAux h j xs i := authPathAux_left h j j i xs ys hx le_rfl hi
      _ = authPath h xs i := authPathAux_eq_authPath h j (hx.symm ▸ hi) hx.le
  have hd : i / 2 ^ j = 0 := Nat.div_eq_of_lt hi
  rw [authPath, clog_split hl, authPathAux_add, hab, hd, hpath, hb]
  rfl

/-- A leaf in the right subtree subtracts the split point from its index and appends the left
subtree's root to its authentication path. -/
public theorem authPath_split_right {A : Type*} (h : A → A → A) (l : List A) (i : Nat)
    (hl : 1 < l.length) (hs : splitPoint l.length ≤ i) (hi : i < l.length) :
    authPath h l i = authPath h (l.drop (splitPoint l.length)) (i - splitPoint l.length) ++
      (root h (l.take (splitPoint l.length))).toList := by
  let j := Nat.log2 (l.length - 1)
  let xs := l.take (splitPoint l.length)
  let ys := l.drop (splitPoint l.length)
  let r := i - splitPoint l.length
  have hcat : xs ++ ys = l := List.take_append_drop _ _
  obtain ⟨hx, _, hy⟩ := split_lengths l hl
  obtain ⟨a, b, ha, _, hab⟩ := iterate_level_split h l hl
  have hidx : 2 ^ j + r = i := Nat.add_sub_of_le hs
  have hr : r < ys.length := by
    change i - splitPoint l.length < (l.drop (splitPoint l.length)).length
    rw [List.length_drop]
    omega
  have hpath : authPathAux h j l i = authPath h ys r := by
    calc
      _ = authPathAux h j (xs ++ ys) (2 ^ j + r) := by rw [hcat, hidx]
      _ = authPathAux h j ys r := authPathAux_right h j j r xs ys hx le_rfl hr hy
      _ = authPath h ys r := authPathAux_eq_authPath h j hr hy
  have hd : i / 2 ^ j = 1 := by
    have hn := le_two_mul_splitPoint l.length hl
    change l.length ≤ 2 * 2 ^ j at hn
    have hs' : 2 ^ j ≤ i := hs
    apply Nat.div_eq_of_lt_le <;> omega
  rw [authPath, clog_split hl, authPathAux_add, hab, hd, hpath, ha]
  rfl

end Cslib.Crypto.MerkleTree
