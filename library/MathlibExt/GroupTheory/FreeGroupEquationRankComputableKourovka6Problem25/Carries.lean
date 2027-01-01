/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.WLOG

/-!
# Shortening sums of run lengths

Each expression is a list of indices, possibly repeated. Two columns of the same carry vector
let us delete a strip of bits from every length while preserving equalities of expression sums.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.WordCompression

variable {I : Type}

/-- Bound on a parameter after shortening at most `n` sums of at most `n` terms. -/
def runBound (n : ℕ) : ℕ := 2 ^ ((n + 1) ^ n + 1)

private def upperBits (x : I → ℕ) (d : ℕ) (e : List I) :=
  (e.map fun i => x i / d).sum

private lemma carry_bounds (x : I → ℕ) {d : ℕ} (hd : 0 < d) (e : List I) :
    upperBits x d e ≤ (e.map x).sum / d ∧
      (e.map x).sum / d ≤ upperBits x d e + e.length := by
  induction e with
  | nil => simp [upperBits]
  | cons i e ih =>
    have hadd := Nat.add_div (a := x i) (b := (e.map x).sum) hd
    simp only [upperBits, List.map_cons, List.sum_cons, List.length_cons] at *
    split at hadd <;> omega

private def cutBits (x : I → ℕ) (d f : ℕ) (i : I) := x i % d + d * (x i / f)

private lemma cut_balance (x : I → ℕ) (d f : ℕ) (e : List I) :
    (e.map (cutBits x d f)).sum + d * upperBits x d e =
      (e.map x).sum + d * upperBits x f e := by
  induction e with
  | nil => simp [upperBits]
  | cons i e ih =>
    have := Nat.mod_add_div (x i) d
    simp only [upperBits, List.map_cons, List.sum_cons, Nat.mul_add, cutBits] at *
    omega

private lemma cut_eq (x : I → ℕ) {d f : ℕ} (hd : 0 < d) (hf : 0 < f)
    {a b : List I} (hab : (a.map x).sum = (b.map x).sum)
    (ha : (a.map x).sum / d - upperBits x d a = (a.map x).sum / f - upperBits x f a)
    (hb : (b.map x).sum / d - upperBits x d b = (b.map x).sum / f - upperBits x f b) :
    (a.map (cutBits x d f)).sum = (b.map (cutBits x d f)).sum := by
  have he : upperBits x d a + upperBits x f b = upperBits x d b + upperBits x f a := by
    have had := (carry_bounds x hd a).1
    have haf := (carry_bounds x hf a).1
    have hbd := (carry_bounds x hd b).1
    have hbf := (carry_bounds x hf b).1
    rw [hab] at had haf ha
    omega
  have hm := congrArg (d * ·) he
  simp only [Nat.mul_add] at hm
  have ha' := cut_balance x d f a
  have hb' := cut_balance x d f b
  omega

private lemma small [Finite I] (x : I → ℕ) (es : List (List I)) {n : ℕ}
    (hcount : es.length ≤ n) (hsize : ∀ e ∈ es, e.length ≤ n) :
    ∃ y : I → ℕ, (∀ i, y i < runBound n) ∧ (∀ i, y i % 2 = x i % 2) ∧
      (∀ i, x i ≤ 1 → y i = x i) ∧
      ∀ a ∈ es, ∀ b ∈ es, (a.map x).sum = (b.map x).sum → (a.map y).sum = (b.map y).sum := by
  classical
  let := Fintype.ofFinite I
  let feasible (y : I → ℕ) := (∀ i, y i % 2 = x i % 2) ∧ (∀ i, x i ≤ 1 → y i = x i) ∧
    ∀ a ∈ es, ∀ b ∈ es, (a.map x).sum = (b.map x).sum → (a.map y).sum = (b.map y).sum
  have ex : ∃ s : ℕ, ∃ y, feasible y ∧ ∑ i, y i = s :=
    ⟨_, x, ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ => id⟩, rfl⟩
  obtain ⟨y, hy, hmin⟩ := Nat.find_spec ex
  refine ⟨y, ?_, hy⟩
  let m := (n + 1) ^ n
  let depth (j : Fin (m + 1)) := 2 ^ (j.val + 1)
  have pos (j) : 0 < depth j := Nat.pow_pos (by decide)
  let carry (j) (k : Fin es.length) : Fin (n + 1) :=
    ⟨((es.get k).map y).sum / depth j - upperBits y (depth j) (es.get k), by
      have := (carry_bounds y (pos j) (es.get k)).2
      have := hsize _ (List.get_mem es k)
      omega⟩
  have card : Fintype.card (Fin es.length → Fin (n + 1)) < Fintype.card (Fin (m + 1)) := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using
      Nat.lt_succ_of_le (Nat.pow_le_pow_right (by omega : 0 < n + 1) hcount)
  obtain ⟨a, b, ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt carry card
  wlog lt : a < b generalizing a b
  · exact this b a ne.symm same.symm (lt_of_le_of_ne (le_of_not_gt lt) ne.symm)
  have gap : depth a * 2 ≤ depth b := by
    unfold depth
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ lt)
  have two : 2 ≤ depth a := Nat.le_self_pow (by omega) 2
  let z := cutBits y (depth a) (depth b)
  have hz : feasible z := by
    refine ⟨fun i => ?_, fun i hi => ?_, fun u hu v hv he => ?_⟩
    · have dvd : 2 ∣ depth a := by simp [depth, pow_succ]
      rw [← hy.1 i]
      dsimp [z, cutBits]
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd,
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dvd _), Nat.add_zero, Nat.mod_mod]
    · simp [z, cutBits, hy.2.1 i hi, Nat.mod_eq_of_lt (show x i < depth a by omega),
        Nat.div_eq_of_lt (show x i < depth b by omega)]
    · have h (e) (hm : e ∈ es) : (e.map y).sum / depth a - upperBits y (depth a) e =
          (e.map y).sum / depth b - upperBits y (depth b) e := by
        obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hm
        exact congrArg Fin.val (congrFun same k)
      exact cut_eq y (pos a) (pos b) (hy.2.2 u hu v hv he) (h u hu) (h v hv)
  intro i
  by_contra! h
  have hi : depth a ≤ y i :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) a.isLt).trans h
  have half (j) : y j / depth b ≤ y j / depth a / 2 := by
    rw [Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_left gap (Nat.mul_pos (pos a) (by decide))
  have weak (j) : z j ≤ y j := by
    have hhalf := half j
    have := Nat.mul_le_mul_left (depth a) (hhalf.trans (Nat.div_le_self _ _))
    have := Nat.mod_add_div (y j) (depth a)
    dsimp [z, cutBits]
    omega
  have strict : z i < y i := by
    have hhalf := half i
    have hpos := Nat.div_pos hi (pos a)
    have ltdiv := hhalf.trans_lt (Nat.div_lt_self hpos (by decide))
    have := Nat.mul_lt_mul_of_pos_left ltdiv (pos a)
    have := Nat.mod_add_div (y i) (depth a)
    dsimp [z, cutBits]
    omega
  have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => weak j)
    ⟨i, Finset.mem_univ i, strict⟩
  rw [hmin] at hlt
  exact (not_le_of_gt hlt) (Nat.find_min' ex ⟨z, hz, rfl⟩)

/-- Given a finite parameter type and at most `n` sums of at most `n` terms each, replace
each parameter by a value below `runBound n`, fixing zeros, ones and parities. On these
sums the replacement acts by a single function preserving parity and bounded by
`n * runBound n + 1` on all natural numbers. -/
theorem shortenSums [Finite I] (x : I → ℕ) (es : List (List I)) {n : ℕ}
    (hcount : es.length ≤ n) (hsize : ∀ e ∈ es, e.length ≤ n) :
    ∃ (y : I → ℕ) (f : ℕ → ℕ), (∀ i, y i < runBound n) ∧ (∀ i, y i % 2 = x i % 2) ∧
      (∀ i, x i ≤ 1 → y i = x i) ∧ (∀ k, f k ≤ n * runBound n + 1) ∧
      (∀ k, f k % 2 = k % 2) ∧ ∀ e ∈ es, f (e.map x).sum = (e.map y).sum := by
  classical
  obtain ⟨y, hy, hp, hfix, he⟩ := small x es hcount hsize
  have parity (e : List I) : (e.map y).sum % 2 = (e.map x).sum % 2 := by
    induction e with
    | nil => rfl
    | cons i e ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.add_mod, hp, ih, ← Nat.add_mod]
  have bound (e : List I) : (e.map y).sum ≤ e.length * runBound n := by
    induction e with
    | nil => simp
    | cons i e ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have := hy i
      omega
  have aux (k : ℕ) : ∃ t, t ≤ n * runBound n + 1 ∧ t % 2 = k % 2 ∧
      ∀ e ∈ es, (e.map x).sum = k → t = (e.map y).sum := by
    by_cases h : ∃ e ∈ es, (e.map x).sum = k
    · obtain ⟨e, hmem, rfl⟩ := h
      refine ⟨_, ?_, parity e, fun a ha h => he e hmem a ha h.symm⟩
      exact (bound e).trans ((Nat.mul_le_mul_right _ (hsize e hmem)).trans (Nat.le_succ _))
    · exact ⟨k % 2, by omega, Nat.mod_mod _ _, fun e he eq => (h ⟨e, he, eq⟩).elim⟩
  choose f hf using aux
  exact ⟨y, f, hy, hp, hfix, fun k => (hf k).1, fun k => (hf k).2.1,
    fun e h => (hf _).2.2 e h rfl⟩

end MathlibExt.GroupTheory.WordCompression
