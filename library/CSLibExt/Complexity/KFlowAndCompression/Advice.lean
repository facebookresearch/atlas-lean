/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KFlowAndCompression.Amplification
import Mathlib.Tactic

/-!
# Coin rosters for a short answer

The inner rosters are fixed simultaneously for every query, answer and branch, one roster
per level. The outer roster has to give the prescribed verdict only at promised queries.
-/

@[expose] public section

namespace Cslib.Complexity.AndCompression

open Finset MathlibExt.Complexity.AffineHash

variable {n t m : ℕ}

/-- Binary matrix entries laid out one row at a time. -/
def rows (r : Fin 64 → Word t) : Bits (64 * t) := fun i =>
  let p := finProdFinEquiv.symm i
  if r p.1 p.2 then 1 else 0

/-- Consecutive coordinates for the outputs, then the padding word. -/
def paddedRows (z : (Fin 64 → Word m) × Word (64 * t)) : Bits (64 * m + 64 * t) :=
  Fin.append (rows z.1) (fun i => if z.2 i then 1 else 0)

/-- The rosters for one slot. -/
abbrev Coins (n t m : ℕ) :=
  (∀ k : Fin (64 * t + 1), Roster (n + 64 * m + 64) (64 * t) k.val) ×
    Roster n (64 * m + 64 * t) (64 * t + 56)

/-- Two applications of the size test, first to individual fibers and then to the
projection. -/
noncomputable def verdict (h : Coins n t m) (f : Bool → Word t → Word m) : Bool :=
  accepts (paddedRows (t := t) (m := m)) h.2 (projection (d := 64 * t) fun b y k =>
    accepts (rows (t := t)) (h.1 k) (fiber (copies f b) y))

private theorem rows_injective : Function.Injective (rows (t := t)) := by
  intro r r' h
  funext i j
  have he := congrFun h (finProdFinEquiv (i,j))
  simp only [rows, Equiv.symm_apply_apply] at he
  cases hi : r i j <;> cases hj : r' i j <;> simp_all

private theorem paddedRows_injective : Function.Injective (paddedRows (t := t) (m := m)) := by
  intro z z' h
  apply Prod.ext
  · apply rows_injective
    funext i
    simpa [paddedRows] using congrFun h (Fin.castAdd (64 * t) i)
  · funext i
    have he := congrFun h (Fin.natAdd (64 * m) i)
    simp only [paddedRows, Fin.append_right] at he
    cases hi : z.2 i <;> cases hj : z'.2 i <;> simp_all

/-- One choice of coins for all `n`-bit queries. Disjoint answers pass, close answers fail. -/
theorem exists_coins (f : Word n → Bool → Word t → Word m) :
    ∃ h : Coins n t m, ∀ x,
      ((∀ b b' r r', f x b r = f x b' r' → b = b') → verdict h (f x) = true) ∧
      (Close (f x) → verdict h (f x) = false) := by
  let X := Word n × (Fin 64 → Word m) × Word 64
  have hx : Fintype.card X ≤ 2 ^ (n + 64 * m + 64) := by
    simp [X, Word, pow_add, mul_comm 64 m, pow_mul, mul_assoc]
  let S := fun z : X => fiber (copies (f z.1) z.2.2) z.2.1
  choose inner hi using fun k : Fin (64 * t + 1) => exists_roster hx rows_injective S k.val
  let test := fun x b y (k : Fin (64 * t + 1)) =>
    accepts rows (inner k) (fiber (copies (f x) b) y)
  have ht (x b y k) : Accurate k.val (fiber (copies (f x) b) y).card (test x b y k) :=
    hi k (x, y, b)
  have hn : Fintype.card (Word n) ≤ 2 ^ n := by simp [Word]
  obtain ⟨outer, ho⟩ := exists_roster hn paddedRows_injective (fun x => projection (test x))
    (64 * t + 56)
  refine ⟨(inner, outer), fun x => ⟨fun hd => (ho x).1 (Or.inl ?_), fun hc => ?_⟩⟩
  · have hr : Fintype.card (Fin 64 → Word t) = 2 ^ (64 * t) := by
      simp [Word, mul_comm 64 t, pow_mul]
    have hb : Fintype.card (Word 64) = 2 ^ 64 := by simp [Word]
    have hdis (b b' : Word 64) (r r') (he : copies (f x) b r = copies (f x) b' r') : b = b' :=
      funext fun i => hd _ _ _ _ (congrFun he i)
    have hs := disjoint_lower _ hr.le _ (ht x) hdis
    rw [hr, hb] at hs
    rw [pow_add]
    omega
  · apply Bool.eq_false_iff.mpr
    exact fun hv => (not_le_of_gt (close_upper _ hc _ (ht x))) ((ho x).2 hv)

end Cslib.Complexity.AndCompression
