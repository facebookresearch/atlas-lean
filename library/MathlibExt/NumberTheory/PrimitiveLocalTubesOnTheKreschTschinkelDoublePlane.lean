/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic

/-!
# Primitive dyadic and ternary fibers on a weighted double plane
-/

namespace DoublePlaneTubes
open Finset
private def f (x y z : ℤ) : ℤ :=
  -6 * x ^ 4 - 3 * y ^ 4 + 2 * z ^ 4

private abbrev eqn (m x y z w : ℕ) : Prop :=
  (w : ℤ) ^ 2 ≡ f x y z [ZMOD (m : ℤ)]

private abbrev prim (p x y z : ℕ) : Prop :=
  ¬p ∣ x ∨ ¬p ∣ y ∨ ¬p ∣ z

private lemma mod16 :
    ∀ x y z w : Fin 16,
      (w.val ^ 2 + 6 * x.val ^ 4 + 3 * y.val ^ 4) % 16 = (2 * z.val ^ 4) % 16 →
        prim 2 x y z → (¬2 ∣ x.val ∧ ¬2 ∣ y.val ∧ ¬2 ∣ z.val) :=
  by decide +kernel

private lemma mod9 :
    ∀ x y z w : Fin 9,
      (w.val ^ 2 + 6 * x.val ^ 4 + 3 * y.val ^ 4) % 9 = (2 * z.val ^ 4) % 9 →
        prim 3 x y z → (¬3 ∣ x.val ∧ ¬3 ∣ y.val ∧ 3 ∣ z.val ∧ 3 ∣ w.val) :=
  by decide +kernel

private lemma reduce {m d x y z w : ℕ} (dv : d ∣ m) (e : eqn m x y z w) :
    ((w % d) ^ 2 + 6 * (x % d) ^ 4 + 3 * (y % d) ^ 4) % d = (2 * (z % d) ^ 4) % d := by
  have a : w ^ 2 + 6 * x ^ 4 + 3 * y ^ 4 ≡ 2 * z ^ 4 [MOD m] := by
    rw [← Int.natCast_modEq_iff]; push_cast; unfold eqn f at e
    rw [Int.modEq_iff_dvd] at e ⊢; convert e using 1; ring
  have u :=
    ((Nat.mod_modEq w d).pow 2).add (((Nat.mod_modEq x d).pow 4).mul_left 6) |>.add
      (((Nat.mod_modEq y d).pow 4).mul_left 3)
  exact u.trans ((a.of_dvd dv).trans (((Nat.mod_modEq z d).pow 4).mul_left 2).symm)

private lemma masks {m x y z w : ℕ} (p : prim 2 x y z) (d : 16 ∣ m) (e : eqn m x y z w) :
    ¬2 ∣ x ∧ ¬2 ∣ y ∧ ¬2 ∣ z := by
  let a (i : ℕ) : Fin 16 := ⟨i % 16, Nat.mod_lt _ (by decide)⟩
  have b (i : ℕ) : 2 ∣ i % 16 ↔ 2 ∣ i := by omega
  have q := mod16 (a x) (a y) (a z) (a w) (reduce d e); simp only [a, prim, b] at p q ⊢
  exact q p

private lemma masks3 {m x y z w : ℕ} (p : prim 3 x y z) (d : 9 ∣ m) (e : eqn m x y z w) :
    ¬3 ∣ x ∧ ¬3 ∣ y ∧ 3 ∣ z ∧ 3 ∣ w := by
  let a (i : ℕ) : Fin 9 := ⟨i % 9, Nat.mod_lt _ (by decide)⟩
  have b (i : ℕ) : 3 ∣ i % 9 ↔ 3 ∣ i := by omega
  have q := mod9 (a x) (a y) (a z) (a w) (reduce d e); simp only [a, prim, b] at p q ⊢
  exact q p

private lemma oddF {x y z : ℕ} (p : ¬2 ∣ x ∧ ¬2 ∣ y ∧ ¬2 ∣ z) : f x y z ≡ 1 [ZMOD 8] := by
  let a (n : ℕ) : Fin 8 := ⟨n % 8, Nat.mod_lt _ (by decide)⟩
  have l :
    ∀ x y z : Fin 8,
      (¬2 ∣ x.val ∧ ¬2 ∣ y.val ∧ ¬2 ∣ z.val) → f x.val y.val z.val ≡ 1 [ZMOD 8] :=
    by decide +kernel
  have c (n : ℕ) : (n : ℤ) ≡ ((a n).val : ℤ) [ZMOD 8] :=
    Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _).symm
  have d :=
    (((c x).pow 4).mul_left (-6)).sub (((c y).pow 4).mul_left 3) |>.add
      (((c z).pow 4).mul_left 2)
  exact d.trans (l (a x) (a y) (a z) (by dsimp [a]; omega))

private abbrev wc (p m x y z : ℕ) :=
  ((univ : Finset (Fin m)).filter fun w => prim p x y z ∧ eqn m x y z w.val).card

private abbrev yc (p m x z w : ℕ) :=
  ((univ : Finset (Fin m)).filter fun y => prim p x y.val z ∧ eqn m x y.val z w).card

private abbrev ys (m : ℕ) (u : ℤ) :=
  ((univ : Finset (Fin m)).filter fun y => (y.val : ℤ) ^ 4 ≡ u [ZMOD (m : ℤ)]).card

private abbrev ws (m : ℕ) (u : ℤ) :=
  ((univ : Finset (Fin m)).filter fun y => (y.val : ℤ) ^ 2 ≡ u [ZMOD (m : ℤ)]).card

private lemma atTwo (k x y z : ℕ) (hk : 4 ≤ k)
    (sq : ∀ u : ℤ, u ≡ 1 [ZMOD 8] → ws (2 ^ k) u = 4) :
    wc 2 (2 ^ k) x y z = if ¬2 ∣ x then (if (¬2 ∣ y) ∧ (¬2 ∣ z) then 4 else 0) else 0 := by
  have d : 16 ∣ 2 ^ k := Nat.pow_dvd_pow _ hk; by_cases h : (¬2 ∣ x) ∧ (¬2 ∣ y) ∧ (¬2 ∣ z)
  · have p : prim 2 x y z := Or.inl h.1
    simpa [wc, ws, eqn, p, h.1, h.2.1, h.2.2] using sq (f x y z) (oddF h)
  · have no : ∀ w : Fin (2 ^ k), ¬(prim 2 x y z ∧ eqn (2 ^ k) x y z w.val) :=
      fun w ⟨p, e⟩ => h (masks p d e)
    simp only [wc, Finset.filter_false_of_mem fun i _ => no i, card_empty]
    split_ifs <;> tauto

private lemma cancel (m x y a b : ℕ) :
    eqn (3 * m) x y (3 * a) (3 * b) ↔
      (y : ℤ) ^ 4 ≡ -2 * (x : ℤ) ^ 4 + 54 * (a : ℤ) ^ 4 - 3 * (b : ℤ) ^ 2 [ZMOD
        (m : ℤ)] := by
  unfold eqn f; rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]; push_cast
  rw [show
      -(6 : ℤ) * x ^ 4 - 3 * y ^ 4 + 2 * (3 * (a : ℤ)) ^ 4 - (3 * (b : ℤ)) ^ 2 =
        3 * ((-2 * (x : ℤ) ^ 4 + 54 * (a : ℤ) ^ 4 - 3 * (b : ℤ) ^ 2) - y ^ 4)
      by
  ring]
  exact Int.mul_dvd_mul_iff_left (by decide : (3 : ℤ) ≠ 0)

private lemma countLifts (m n : ℕ) (p : 0 < m) (u : ℤ) :
    ((univ : Finset (Fin (m * n))).filter fun y =>
          (y.val : ℤ) ^ 4 ≡ u [ZMOD (m : ℤ)]).card =
      n * ys m u := by
  let E := finProdFinEquiv (m := n) (n := m)
  let G : Finset (Fin m) := univ.filter fun y => (y.val : ℤ) ^ 4 ≡ u [ZMOD (m : ℤ)]
  have eq :
    ((univ : Finset (Fin (m * n))).filter fun y => (y.val : ℤ) ^ 4 ≡ u [ZMOD (m : ℤ)]) =
      ((univ : Finset (Fin n)) ×ˢ G).map
        ((E.trans (finCongr (Nat.mul_comm n m))).toEmbedding) := by
    ext y; rw [mem_filter, mem_map]; simp only [mem_univ, true_and]
    let i : Fin n :=
      ⟨y.val / m,
        (Nat.div_lt_iff_lt_mul p).mpr (by simpa only [Nat.mul_comm n m] using y.isLt)⟩
    let j : Fin m := ⟨y.val % m, Nat.mod_lt _ p⟩
    have e : (E.trans (finCongr (Nat.mul_comm n m))) (i, j) = y := by
      apply Fin.ext
      change y.val % m + m * (y.val / m) = y.val; exact Nat.mod_add_div ..
    have v : (j.val : ℤ) ≡ (y.val : ℤ) [ZMOD (m : ℤ)] :=
      Int.natCast_modEq_iff.mpr (Nat.mod_modEq ..)
    have iff : j ∈ G ↔ (y.val : ℤ) ^ 4 ≡ u [ZMOD (m : ℤ)] := by
      simp only [G, mem_filter, mem_univ, true_and]
      exact ⟨fun a => (v.pow 4).symm.trans a, fun b => (v.pow 4).trans b⟩
    constructor
    · intro h; exact ⟨(i, j), mem_product.mpr ⟨mem_univ _, iff.mpr h⟩, e⟩
    · rintro ⟨k, h, eq⟩
      have z : k = (i, j) :=
        (E.trans (finCongr (Nat.mul_comm n m))).injective (eq.trans e.symm)
      subst k; exact iff.mp (mem_product.mp h).2
  rw [eq, card_map, card_product, card_univ, Fintype.card_fin]

private lemma atThree (k x z w : ℕ) (hk : 2 ≤ k)
    (four : ∀ u : ℤ, u ≡ 1 [ZMOD 3] → ys (3 ^ (k - 1)) u = 2) :
    yc 3 (3 ^ k) x z w = if (¬3 ∣ x) ∧ 3 ∣ z ∧ 3 ∣ w then 6 else 0 := by
  split_ifs with h
  · obtain ⟨hx, ⟨a, rfl⟩, ⟨b, rfl⟩⟩ := h; let m := 3 ^ (k - 1)
    let u : ℤ := -2 * (x : ℤ) ^ 4 + 54 * (a : ℤ) ^ 4 - 3 * (b : ℤ) ^ 2
    have mk : 3 ^ k = 3 * m := by dsimp [m]; rw [← pow_succ']; congr 1; omega
    have iu : u ≡ 1 [ZMOD 3] := by
      have q : (x : ℤ) ^ 4 ≡ 1 [ZMOD 3] := by
        change (((x ^ 4 : ℕ) : ℤ)) ≡ ((1 : ℕ) : ℤ) [ZMOD (3 : ℕ)]
        rw [Int.natCast_modEq_iff]; let i : Fin 3 := ⟨x % 3, by omega⟩
        have f :=
          (by decide : ∀ i : Fin 3, i.val ≠ 0 → i.val ^ 4 ≡ 1 [MOD 3]) i
            (by dsimp [i]; omega)
        exact ((Nat.mod_modEq x 3).pow 4).symm.trans f
      have v := q.mul_left (-2); rw [Int.modEq_iff_dvd] at v ⊢; obtain ⟨d, e⟩ := v
      exact ⟨d - 18 * (a : ℤ) ^ 4 + (b : ℤ) ^ 2 + 1, by dsimp [u]; linarith⟩
    have eq :
      ((univ : Finset (Fin (3 ^ k))).filter fun y =>
          prim 3 x y.val (3 * a) ∧ eqn (3 ^ k) x y.val (3 * a) (3 * b)) =
        (univ.filter fun y : Fin (3 ^ k) => (y.val : ℤ) ^ 4 ≡ u [ZMOD (m : ℤ)]) := by
      ext y; simp only [mem_filter, mem_univ, true_and]
      have v (b0 : ℕ) :
        eqn (3 ^ k) x b0 (3 * a) (3 * b) ↔ (b0 : ℤ) ^ 4 ≡ u [ZMOD (m : ℤ)] := by
        rw [mk]
        exact cancel ..
      rw [v]; exact and_iff_right (Or.inl hx)
    change Finset.card _ = 6
    rw [eq, show 3 ^ k = m * 3 from mk.trans (mul_comm ..),
      countLifts _ _ (pow_pos (by decide) _), four _ iu]
  · apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro y e
    obtain ⟨p, q⟩ := (mem_filter.mp e).2; have s := masks3 p (Nat.pow_dvd_pow 3 hk) q
    exact h ⟨s.1, s.2.2⟩

private lemma sumtest {m : ℕ} (P : Fin m → Prop) [DecidablePred P] (v : ℕ) :
    (∑ x : Fin m, if P x then v else 0) = ((univ : Finset (Fin m)).filter P).card * v :=
  by rw [← sum_filter]; simp

private lemma multiples (p n : ℕ) (hp : 0 < p) :
    ((univ : Finset (Fin (n * p))).filter fun i => p ∣ i.val).card = n := by
  let E := finProdFinEquiv (m := n) (n := p); let z : Fin p := ⟨0, hp⟩
  have eq :
    ((univ : Finset (Fin (n * p))).filter fun i => p ∣ i.val) =
      ((univ : Finset (Fin n)) ×ˢ { z }).map E.toEmbedding := by
    ext y; rw [mem_filter, mem_map]; simp only [mem_univ, true_and]; constructor
    · intro h; let i : Fin n := ⟨y.val / p, (Nat.div_lt_iff_lt_mul hp).mpr y.isLt⟩
      refine ⟨(i, z), by simp, ?_⟩; apply Fin.ext; change 0 + p * (y.val / p) = y.val
      rw [zero_add, Nat.mul_div_cancel' h]
    · rintro ⟨⟨i, j⟩, h, rfl⟩; have e : j = z := mem_singleton.mp (mem_product.mp h).2
      subst j; change p ∣ 0 + p * i.val; simp
  rw [eq, card_map, card_product, card_singleton, card_univ, Fintype.card_fin, mul_one]

private lemma num (p k : ℕ) (hp : 0 < p) :
    ((univ : Finset (Fin (p ^ (k + 1)))).filter fun x => p ∣ x.val).card = p ^ k ∧
      ((univ : Finset (Fin (p ^ (k + 1)))).filter fun x => ¬p ∣ x.val).card =
        (p - 1) * p ^ k := by
  have z : ((univ : Finset (Fin (p ^ (k + 1)))).filter fun x => p ∣ x.val).card = p ^ k :=
    by rw [pow_succ]; exact multiples p _ hp
  have e :=
    Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (p ^ (k + 1)))))
      (fun x => p ∣ x.val)
  rw [z, card_univ, Fintype.card_fin, pow_succ] at e; constructor
  · exact z
  · have u : 1 + (p - 1) = p := by omega
    have v := Nat.mul_add (p ^ k) 1 (p - 1); rw [u, mul_one, mul_comm _ (p - 1)] at v
    exact Nat.add_left_cancel (e.trans v)

private lemma total2 (k : ℕ) (hk : 3 ≤ k)
    (sq : ∀ u : ℤ, u ≡ 1 [ZMOD 8] → ws (2 ^ (k + 1)) u = 4) :
    let m := 2 ^ (k + 1)
    (∑ y : Fin m, ∑ z : Fin m, wc 2 m 1 y.val z.val) = 2 ^ (2 * (k + 1)) ∧
      (∑ x : Fin m, ∑ y : Fin m, ∑ z : Fin m, wc 2 m x.val y.val z.val) =
        4 * 2 ^ (3 * k) := by
  intro m; have c := (num 2 k (by decide)).2
  change ((univ : Finset (Fin m)).filter fun x => ¬2 ∣ x.val).card = 1 * 2 ^ k at c
  rw [one_mul] at c
  have row (x : ℕ) :
    (∑ y : Fin m, ∑ z : Fin m, wc 2 m x y.val z.val) =
      (if ¬2 ∣ x then 2 ^ k * (2 ^ k * 4) else 0) := by
    have l (x y z : ℕ) :
      wc 2 m x y z = if ¬2 ∣ x then (if (¬2 ∣ y) ∧ (¬2 ∣ z) then 4 else 0) else 0 :=
      atTwo _ _ _ _ (by omega) sq
    simp only [l, ite_and]; by_cases h : 2 ∣ x
    · simp [h]
    · simp only [h, not_false_eq_true, ite_true, sum_ite_irrel, sum_const_zero, sumtest,
        c]
  simp only [row]; rw [sumtest, c]; norm_num; constructor <;> ring

private lemma total3 (k : ℕ) (hk : 1 ≤ k)
    (four : ∀ u : ℤ, u ≡ 1 [ZMOD 3] → ys (3 ^ k) u = 2) :
    let m := 3 ^ (k + 1)
    (∑ z : Fin m, ∑ w : Fin m, yc 3 m 1 z.val w.val) = 6 * 3 ^ (2 * k) ∧
      (∑ x : Fin m, ∑ z : Fin m, ∑ w : Fin m, yc 3 m x.val z.val w.val) =
        12 * 3 ^ (3 * k) := by
  intro m; obtain ⟨a, b⟩ := num 3 k (by decide)
  change ((univ : Finset (Fin m)).filter fun x => (3 ∣ x.val)).card = 3 ^ k at a
  change ((univ : Finset (Fin m)).filter fun x => ¬3 ∣ x.val).card = 2 * 3 ^ k at b
  have row (x : ℕ) :
    (∑ z : Fin m, ∑ w : Fin m, yc 3 m x z.val w.val) =
      (if ¬3 ∣ x then 3 ^ k * (3 ^ k * 6) else 0) := by
    have l (x z w : ℕ) : yc 3 m x z w = if (¬3 ∣ x) ∧ 3 ∣ z ∧ 3 ∣ w then 6 else 0 :=
      atThree _ _ _ _ (by omega) four
    simp only [l, ite_and]; by_cases h : 3 ∣ x
    · simp [h]
    · simp only [h, not_false_eq_true, ite_true, sum_ite_irrel, sum_const_zero, sumtest,
        a]
  simp only [row]; rw [sumtest, b]; norm_num; constructor <;> ring

private lemma scale {R : Type*} [CommRing R] (u x y z w : R)
    (e : w ^ 2 = -6 * x ^ 4 - 3 * y ^ 4 + 2 * z ^ 4) :
    (u ^ 2 * w) ^ 2 = -6 * (u * x) ^ 4 - 3 * (u * y) ^ 4 + 2 * (u * z) ^ 4 := by
  linear_combination u ^ 4 * e

private lemma dyadicRoot (u : ℤ) (one : u ≡ 1 [ZMOD 8]) (k : ℕ) :
    ∃ r : ℤ, r ≡ 1 [ZMOD 2] ∧ r ^ 2 ≡ u [ZMOD (8 : ℤ) * 2 ^ k] := by
  induction k with
  | zero => exact ⟨1, .rfl, by simpa using one.symm⟩
  | succ k ih =>
    obtain ⟨r, odd, e⟩ := ih; obtain ⟨v, h⟩ := Int.modEq_iff_dvd.mp e
    obtain ⟨s, z⟩ := Int.modEq_iff_dvd.mp odd
    refine ⟨r + 4 * 2 ^ k * v, ?_, ?_⟩
    · apply Int.modEq_iff_dvd.mpr; exact ⟨s - 2 * 2 ^ k * v, by linear_combination z⟩
    · apply Int.modEq_iff_dvd.mpr; refine ⟨s * v - 2 ^ k * v ^ 2, ?_⟩; rw [pow_succ]
      linear_combination h + (8 * 2 ^ k * v) * z

private lemma ternaryRoot (u : ℤ) (one : u ≡ 1 [ZMOD 3]) (k : ℕ) :
    ∃ r : ℤ, r ≡ 1 [ZMOD 3] ∧ r ^ 4 ≡ u [ZMOD (3 : ℤ) * 3 ^ k] := by
  induction k with
  | zero => exact ⟨1, .rfl, by simpa using one.symm⟩
  | succ k ih =>
    obtain ⟨r, rr, e⟩ := ih; let M : ℤ := 3 ^ k; obtain ⟨z, h⟩ := Int.modEq_iff_dvd.mp e
    have c : (4 * r ^ 3 : ℤ) ≡ 1 [ZMOD 3] := by
      simpa using ((rr.pow 3).mul_left 4).trans (by decide : (4 * 1 ^ 3 : ℤ) ≡ 1 [ZMOD 3])
    obtain ⟨s, v⟩ := Int.modEq_iff_dvd.mp c
    refine ⟨r + 3 * M * z, ?_, ?_⟩
    · exact
        (show r + 3 * M * z ≡ r [ZMOD 3] from
              Int.modEq_iff_dvd.mpr ⟨-M * z, by ring⟩).trans
          rr
    · apply Int.modEq_iff_dvd.mpr
      refine
        ⟨s * z - 6 * r ^ 2 * M * z ^ 2 - 12 * r * M ^ 2 * z ^ 3 - 9 * M ^ 3 * z ^ 4, ?_⟩
      rw [pow_succ]; change u - r ^ 4 = 3 * M * z at h; change _ = 3 * (M * 3) * _
      linear_combination h + (3 * M * z) * v

private lemma split2 {r x : ℤ} (odd : r ≡ 1 [ZMOD 2]) (M : ℕ) (even : 2 ∣ M)
    (pow : ∃ k : ℕ, M = 2 ^ k) :
    x ^ 2 ≡ r ^ 2 [ZMOD 2 * (M : ℤ)] ↔ x ≡ r [ZMOD (M : ℤ)] ∨ x ≡ -r [ZMOD (M : ℤ)] := by
  have par (u v : ℤ) (h : u ≡ v [ZMOD (M : ℤ)]) : u ≡ v [ZMOD 2] :=
    h.of_dvd (by exact_mod_cast even)
  have suff (v : ℤ) (od : v ≡ 1 [ZMOD 2]) (e : x ≡ v [ZMOD (M : ℤ)]) :
    x ^ 2 ≡ v ^ 2 [ZMOD 2 * (M : ℤ)] := by
    obtain ⟨j, h⟩ := Int.modEq_iff_dvd.mp e
    have z : 2 ∣ v + x := by
      have q := (par x v e).trans od; change x % 2 = 1 % 2 at q
      change v % 2 = 1 % 2 at od; omega
    obtain ⟨s, t⟩ := z; apply Int.modEq_iff_dvd.mpr; refine ⟨j * s, ?_⟩
    linear_combination (v + x) * h + (M : ℤ) * j * t
  constructor
  · intro e; have e2 := e.of_dvd (dvd_mul_right (2 : ℤ) _)
    have xp : x % 2 = 1 := by
      by_contra! no; have z : x ≡ 0 [ZMOD 2] := by change x % 2 = 0 % 2; omega
      have bad : (0 : ℤ) ^ 2 ≡ 1 ^ 2 [ZMOD 2] :=
        (z.pow 2).symm.trans (e2.trans (odd.pow 2))
      exact (by decide : ¬(0 : ℤ) ^ 2 ≡ 1 ^ 2 [ZMOD 2]) bad
    have d : (2 * (M : ℤ)) ∣ (r - x) * (r + x) := by
      rw [show (r - x) * (r + x) = r ^ 2 - x ^ 2 by ring]; exact Int.modEq_iff_dvd.mp e
    have pick (a b : ℤ) (ha : a % 4 = 2) (z : 2 * (M : ℤ) ∣ a * b) : (M : ℤ) ∣ b := by
      obtain ⟨k, rfl⟩ := pow; obtain ⟨l, hl⟩ := (show 2 ∣ a from by omega)
      have cop : IsCoprime l 2 := by
        have v : l % 2 = 1 := by omega
        exact ⟨1, -(l / 2), by omega⟩
      have zz : (2 : ℤ) ^ k ∣ l * b := by
        rw [hl, mul_assoc] at z
        exact (Int.mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp (by simpa using z)
      exact (cop.pow_right).symm.dvd_of_dvd_mul_left zz
    change r % 2 = 1 % 2 at odd; have q : (r - x) % 4 = 2 ∨ (r + x) % 4 = 2 := by omega
    rcases q with q | q
    · right; apply Int.modEq_iff_dvd.mpr; convert dvd_neg.mpr (pick _ _ q d) using 1; ring
    · left; exact Int.modEq_iff_dvd.mpr (pick _ _ q ((mul_comm (r - x) (r + x)) ▸ d))
  · rintro (h | h)
    · exact suff r odd h
    · have od : (-r) ≡ 1 [ZMOD 2] := by
        change (-r) % 2 = 1 % 2
        change r % 2 = 1 % 2 at odd; omega
      simpa using suff (-r) od h

private lemma split3 {r x : ℤ} (rr : r ≡ 1 [ZMOD 3]) (k : ℕ) (pos : 0 < k) :
    x ^ 4 ≡ r ^ 4 [ZMOD (3 : ℤ) ^ k] ↔
      x ≡ r [ZMOD (3 : ℤ) ^ k] ∨ x ≡ -r [ZMOD (3 : ℤ) ^ k] := by
  constructor
  · intro e
    have d : ((3 : ℤ) ^ k) ∣ (r - x) * (r + x) * (r ^ 2 + x ^ 2) := by
      rw [show (r - x) * (r + x) * (r ^ 2 + x ^ 2) = r ^ 4 - x ^ 4 by
      ring]
      exact Int.modEq_iff_dvd.mp e
    have p : 3 ∣ (3 : ℤ) ^ k := dvd_pow_self 3 pos.ne'
    have eq : x ^ 4 ≡ 1 ^ 4 [ZMOD 3] := (e.of_dvd p).trans (rr.pow 4)
    have nx : x % 3 ≠ 0 := by
      intro h; have z : x ≡ 0 [ZMOD 3] := h
      exact (by decide : ¬(0 : ℤ) ^ 4 ≡ 1 ^ 4 [ZMOD 3]) ((z.pow 4).symm.trans eq)
    have cop (b : ℤ) (z : ¬3 ∣ b) : IsCoprime ((3 : ℤ) ^ k) b := by
      apply IsCoprime.pow_left
      exact
        (Int.isCoprime_iff_gcd_eq_one.mpr
          (by
            rw [show Int.gcd 3 b = Nat.gcd 3 b.natAbs from rfl]
            exact
              ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr
                  (fun h => z (Int.natCast_dvd.mpr h))).gcd_eq_one))
    have xs : x ^ 2 ≡ 1 [ZMOD 3] := by
      have z : x ≡ 1 [ZMOD 3] ∨ x ≡ -1 [ZMOD 3] := by
        change x % 3 = 1 % 3 ∨ x % 3 = (-1) % 3; omega
      rcases z with z | z <;> simpa using z.pow 2
    have sq : r ^ 2 + x ^ 2 ≡ 1 ^ 2 + 1 [ZMOD 3] := (rr.pow 2).add xs
    have v : (3 : ℤ) ^ k ∣ (r - x) * (r + x) :=
      (cop _
            (by
              change (r ^ 2 + x ^ 2) % 3 = (1 ^ 2 + 1) % 3 at sq
              omega)).dvd_of_dvd_mul_right
        d
    by_cases h : 3 ∣ r + x
    · right
      have u :=
        (cop (r - x) (by change r % 3 = 1 % 3 at rr; omega)).dvd_of_dvd_mul_left v
      apply Int.modEq_iff_dvd.mpr; convert dvd_neg.mpr u using 1; ring
    · left; exact Int.modEq_iff_dvd.mpr ((cop _ h).dvd_of_dvd_mul_right v)
  · rintro (a | a)
    · exact a.pow 4
    · have e := a.pow 4; rw [show (-r) ^ 4 = r ^ 4 by ring] at e; exact e

private lemma classCount (m n : ℕ) (mp : 0 < m) (a : ℤ) :
    ((univ : Finset (Fin (n * m))).filter fun x => (x.val : ℤ) ≡ a [ZMOD (m : ℤ)]).card =
      n := by
  let r : Fin m :=
    ⟨(a % (m : ℤ)).toNat, by
      have h := Int.emod_lt_of_pos a (show 0 < (m : ℤ) by positivity); omega⟩
  have e : (r.val : ℤ) = a % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  let E := finProdFinEquiv (m := n) (n := m)
  have seteq :
    ((univ : Finset (Fin (n * m))).filter fun x => (x.val : ℤ) ≡ a [ZMOD (m : ℤ)]) =
      ((univ : Finset (Fin n)) ×ˢ { r }).map E.toEmbedding := by
    ext y; rw [mem_filter, mem_map]; simp only [mem_univ, true_and]; constructor
    · intro h; let i : Fin n := ⟨y.val / m, (Nat.div_lt_iff_lt_mul mp).mpr y.isLt⟩
      refine ⟨(i, r), by simp, ?_⟩; apply Fin.ext; change r.val + m * (y.val / m) = y.val
      have z : r.val = y.val % m := by exact_mod_cast e.trans h.symm
      rw [z, Nat.mod_add_div]
    · rintro ⟨⟨i, j⟩, h, rfl⟩; obtain hj : j = r := mem_singleton.mp (mem_product.mp h).2
      subst j; change ((r.val + m * i.val : ℕ) : ℤ) % (m : ℤ) = a % (m : ℤ); push_cast
      rw [Int.add_mul_emod_self_left, e, Int.emod_emod]
  rw [seteq, card_map, card_product, card_univ, Fintype.card_fin, card_singleton, mul_one]

private lemma twoClasses (m n : ℕ) (mp : 0 < m) (a : ℤ) (sep : ¬a ≡ -a [ZMOD (m : ℤ)])
    (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ x : ℕ, P x ↔ (x : ℤ) ≡ a [ZMOD (m : ℤ)] ∨ (x : ℤ) ≡ -a [ZMOD (m : ℤ)]) :
    ((univ : Finset (Fin (n * m))).filter fun x => P x.val).card = 2 * n := by
  let C (r : ℤ) : Finset (Fin (n * m)) :=
    univ.filter fun x => (x.val : ℤ) ≡ r [ZMOD (m : ℤ)]
  have d : Disjoint (C a) (C (-a)) :=
    Finset.disjoint_left.mpr
      (fun _ u v => sep ((mem_filter.mp u).2.symm.trans (mem_filter.mp v).2))
  have e : ((univ : Finset (Fin (n * m))).filter fun x => P x.val) = C a ∪ C (-a) := by
    ext x; simp [C, h]
  rw [e, card_union_of_disjoint d]; change _ + _ = 2 * n
  rw [show (C a).card = n from classCount m n mp a,
    show (C (-a)).card = n from classCount m n mp (-a)]
  omega

private lemma squareCount (k : ℕ) (hk : 3 ≤ k) (u : ℤ) (hu : u ≡ 1 [ZMOD 8]) :
    ws (2 ^ k) u = 4 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk; let m := 4 * 2 ^ j
  have mp : 0 < m := by dsimp [m]; positivity
  have e : 2 ^ (3 + j) = 2 * m := by dsimp [m]; rw [pow_add]; ring
  obtain ⟨r, rr, rt⟩ := dyadicRoot u hu j; change r ^ 2 ≡ u [ZMOD 8 * 2 ^ j] at rt
  have q : ((2 * m : ℕ) : ℤ) = 8 * 2 ^ j := by dsimp [m]; ring
  have h (x : ℕ) :
    (x : ℤ) ^ 2 ≡ u [ZMOD ((2 * m : ℕ) : ℤ)] ↔
      (x : ℤ) ≡ r [ZMOD (m : ℤ)] ∨ (x : ℤ) ≡ -r [ZMOD (m : ℤ)] := by
    have a :=
      split2 (x := (x : ℤ)) rr m
        (by dsimp [m]; exact dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _)
        ⟨2 + j, by dsimp [m]; rw [pow_add]; ring⟩
    push_cast at q ⊢; rw [← q] at rt
    exact (show _ ↔ _ from ⟨fun v => v.trans rt.symm, fun v => v.trans rt⟩).trans a
  have sep : ¬r ≡ -r [ZMOD (m : ℤ)] := by
    intro z
    have a := z.of_dvd (show (4 : ℤ) ∣ (m : ℤ) by dsimp [m]; exact dvd_mul_right ..)
    change r % 4 = (-r) % 4 at a; change r % 2 = 1 % 2 at rr; omega
  rw [e]; exact twoClasses m 2 mp r sep _ h

private lemma fourthCount (k : ℕ) (hk : 0 < k) (u : ℤ) (hu : u ≡ 1 [ZMOD 3]) :
    ys (3 ^ k) u = 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; let m := 3 ^ (j + 1)
  have mp : 0 < m := pow_pos (by decide) _; obtain ⟨r, rr, rt⟩ := ternaryRoot u hu j
  have q : (m : ℤ) = 3 * 3 ^ j := by dsimp [m]; ring
  have h (x : ℕ) :
    (x : ℤ) ^ 4 ≡ u [ZMOD (m : ℤ)] ↔
      (x : ℤ) ≡ r [ZMOD (m : ℤ)] ∨ (x : ℤ) ≡ -r [ZMOD (m : ℤ)] := by
    have a := split3 (x := (x : ℤ)) rr (j + 1) (by omega); rw [← q] at rt
    exact
      (show _ ↔ _ from ⟨fun v => v.trans rt.symm, fun v => v.trans rt⟩).trans
        (by simpa [m] using a)
  have sep : ¬r ≡ -r [ZMOD (m : ℤ)] := by
    intro z
    have a := z.of_dvd (show (3 : ℤ) ∣ (m : ℤ) by rw [q]; exact dvd_mul_right ..)
    change r % 3 = (-r) % 3 at a; change r % 3 = 1 % 3 at rr; omega
  have b := twoClasses m 1 mp r sep (fun y : ℕ => (y : ℤ) ^ 4 ≡ u [ZMOD (m : ℤ)]) h
  change
    ((univ : Finset (Fin m)).filter fun x => (x.val : ℤ) ^ 4 ≡ u [ZMOD (m : ℤ)]).card = 2
  let G (l : ℕ) :=
    ((univ : Finset (Fin l)).filter fun x => (x.val : ℤ) ^ 4 ≡ u [ZMOD (m : ℤ)]).card
  change G (1 * m) = 2 * 1 at b; rw [one_mul, mul_one] at b; exact b

open Polynomial in
private lemma localRoots : (∃ w : ℚ_[2], w ^ 2 = -7) ∧ ∃ y : ℚ_[3], y ^ 4 = -2 := by
  let F : ℤ[X] := X ^ 2 + 7; let G : ℤ[X] := X ^ 4 + 2
  have a : aeval (1 : ℤ_[2]) F = (2 : ℤ_[2]) ^ 3 := by norm_num [F, map_ofNat]
  have b : aeval (1 : ℤ_[2]) F.derivative = 2 := by
    norm_num [F, derivative_pow, map_ofNat]
  have c : aeval (1 : ℤ_[3]) G = 3 := by norm_num [G, map_ofNat]
  have d : aeval (1 : ℤ_[3]) G.derivative = 4 := by
    norm_num [G, derivative_pow, map_ofNat]
  have s : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := PadicInt.norm_p
  have t : ‖(3 : ℤ_[3])‖ = (3 : ℝ)⁻¹ := PadicInt.norm_p
  have e : ‖(4 : ℤ_[3])‖ = 1 :=
    PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 3 4)
  obtain ⟨w, h, _⟩ :=
    hensels_lemma (F := F) (a := (1 : ℤ_[2])) (by rw [a, b, norm_pow, s]; norm_num)
  obtain ⟨y, j, _⟩ :=
    hensels_lemma (F := G) (a := (1 : ℤ_[3])) (by rw [c, d, t, e]; norm_num)
  have hw : w ^ 2 = -7 := by
    have z : w ^ 2 + 7 = 0 := by simpa [F, map_ofNat] using h
    exact eq_neg_of_add_eq_zero_left z
  have hy : y ^ 4 = -2 := by
    have z : y ^ 4 + 2 = 0 := by simpa [G, map_ofNat] using j
    exact eq_neg_of_add_eq_zero_left z
  exact
    ⟨⟨w, by
        simpa only [PadicInt.coe_pow, PadicInt.coe_neg,
          show ((7 : ℤ_[2]) : ℚ_[2]) = 7 from PadicInt.coe_natCast 7] using
          congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) hw⟩,
      ⟨y, by
        simpa only [PadicInt.coe_pow, PadicInt.coe_neg,
          show ((2 : ℤ_[3]) : ℚ_[3]) = 2 from PadicInt.coe_natCast 2] using
          congrArg (fun x : ℤ_[3] => (x : ℚ_[3])) hy⟩⟩

/-- **Two local tubes of a degree-two del Pezzo surface.**
The weighted double plane $w^2=-6x^4-3y^4+2z^4$ has weights $(1,1,1,2)$.
Primitive means at least one of $x,y,z$ is a unit. Modulo $2^k$ for $k\ge4$,
precisely the odd triples $(x,y,z)$ occur. There are four values of $w$ for
each triple, or $4\cdot2^{3k-3}$ primitive quadruples in total. Modulo $3^k$
for $k\ge2$, the permitted triples $(x,z,w)$ have $x$ a unit and $3\mid z,w$.
For each such triple there are six values of $y$, giving $12\cdot3^{3k-3}$
primitive quadruples. In both cases weighting by a unit $u$ sends a point to
$(ux,uy,uz,u^2w)$. Every orbit has one representative with $x=1$; the orbit
counts are $2^{2k}$ and $6\cdot3^{2k-2}$, respectively. Hensel lifting gives
points $(1,1,1,\sqrt{-7})$ at two and $(1,\sqrt[4]{-2},0,0)$ at three.

Source: B. Poonen, [Rational Points on Varieties](https://math.mit.edu/~poonen/papers/Qpoints.pdf#page=299),
§9.4.10, p. 285. The surface is the Kresch–Tschinkel example. The residue
counts concern its two local fibers, not its global obstruction. -/
public theorem primitive_local_tubes_on_the_kresch_tschinkel_double_plane :
    let R (p m x y z w : ℕ) : Prop :=
      ((¬p ∣ x) ∨ (¬p ∣ y) ∨ (¬p ∣ z)) ∧
        (w : ℤ) ^ 2 ≡ -6 * (x : ℤ) ^ 4 - 3 * (y : ℤ) ^ 4 + 2 * (z : ℤ) ^ 4 [ZMOD (m : ℤ)]
    let W (m x y z : ℕ) :=
      ((univ : Finset (Fin m)).filter fun w => R 2 m x y z w.val).card
    let Y (m x z w : ℕ) :=
      ((univ : Finset (Fin m)).filter fun y => R 3 m x y.val z w).card
    (∀ k : ℕ,
        3 ≤ k →
          let m := 2 ^ (k + 1)
          (∀ x y z,
              W m x y z = if ¬2 ∣ x then (if (¬2 ∣ y) ∧ (¬2 ∣ z) then 4 else 0) else 0) ∧
            (∑ y : Fin m, ∑ z : Fin m, W m 1 y z) = 2 ^ (2 * (k + 1)) ∧
              (∑ x : Fin m, ∑ y : Fin m, ∑ z : Fin m, W m x y z) = 4 * 2 ^ (3 * k)) ∧
      (∀ k : ℕ,
          1 ≤ k →
            let m := 3 ^ (k + 1)
            (∀ x z w, Y m x z w = if (¬3 ∣ x) ∧ 3 ∣ z ∧ 3 ∣ w then 6 else 0) ∧
              (∑ z : Fin m, ∑ w : Fin m, Y m 1 z w) = 6 * 3 ^ (2 * k) ∧
                (∑ x : Fin m, ∑ z : Fin m, ∑ w : Fin m, Y m x z w) = 12 * 3 ^ (3 * k)) ∧
        (∀ (m : ℕ) (x y z w : ZMod m),
            IsUnit x →
              w ^ 2 = -6 * x ^ 4 - 3 * y ^ 4 + 2 * z ^ 4 →
                ∃! u : (ZMod m)ˣ,
                  (u : ZMod m) * x = 1 ∧
                    ((u : ZMod m) ^ 2 * w) ^ 2 =
                      -6 * ((u : ZMod m) * x) ^ 4 - 3 * ((u : ZMod m) * y) ^ 4 +
                        2 * ((u : ZMod m) * z) ^ 4) ∧
          (∃ w : ℚ_[2], w ^ 2 = -6 * (1 : ℚ_[2]) ^ 4 - 3 * 1 ^ 4 + 2 * 1 ^ 4) ∧
            ∃ y : ℚ_[3], (0 : ℚ_[3]) ^ 2 = -6 * 1 ^ 4 - 3 * y ^ 4 + 2 * 0 ^ 4 := by
  intro _ _ _; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk _; have h := squareCount (k + 1) (by omega)
    exact ⟨fun x y z => atTwo _ _ _ _ (by omega) h, total2 _ hk h⟩
  · intro k hk _; have h := fourthCount k hk
    exact ⟨fun x z w => atThree _ _ _ _ (by omega) h, total3 _ hk h⟩
  · rintro m x y z w ⟨v, rfl⟩ e; refine ⟨v⁻¹, ⟨v.inv_mul, scale _ _ _ _ _ e⟩, ?_⟩
    rintro u ⟨h, _⟩; apply eq_inv_of_mul_eq_one_left; exact Units.ext h
  · obtain ⟨w, h⟩ := localRoots.1; exact ⟨w, by rw [h]; norm_num⟩
  · obtain ⟨y, h⟩ := localRoots.2; exact ⟨y, by rw [h]; norm_num⟩


end DoublePlaneTubes
