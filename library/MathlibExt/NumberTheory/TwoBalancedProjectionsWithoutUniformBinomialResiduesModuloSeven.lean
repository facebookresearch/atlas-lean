/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Two balanced projections without uniform binomial residues modulo seven -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def counts (n : ℕ) (e : Fin 6) : ℕ :=
  ((range (n + 1)).filter (fun j ↦ (n.choose j : ZMod 7) = (3 : ZMod 7) ^ e.val)).card

private def two (n : ℕ) : Prop :=
  counts n 0 + counts n 2 + counts n 4 = counts n 1 + counts n 3 + counts n 5

private def three (n : ℕ) : Prop :=
  counts n 0 + counts n 3 = counts n 1 + counts n 4 ∧
    counts n 1 + counts n 4 = counts n 2 + counts n 5

private abbrev F :=
  ZMod 7

private abbrev E :=
  QuadraticAlgebra ℤ (-1) 1

private instance primeSeven : Fact (Nat.Prime 7) :=
  ⟨by decide⟩

private def chi (s : Fin 3) (x : F) : E :=
  let val : Fin 3 → Fin 7 → E :=
    ![![(⟨0, 0⟩ : E), (⟨1, 0⟩ : E), (⟨1, 0⟩ : E), (⟨-1, 0⟩ : E), (⟨1, 0⟩ : E), (⟨-1, 0⟩ : E),
        (⟨-1, 0⟩ : E)],
      ![(⟨0, 0⟩ : E), (⟨1, 0⟩ : E), (⟨0, -1⟩ : E), (⟨-1, 1⟩ : E), (⟨-1, 1⟩ : E),
        (⟨0, -1⟩ : E), (⟨1, 0⟩ : E)],
      ![(⟨0, 0⟩ : E), (⟨1, 0⟩ : E), (⟨-1, 1⟩ : E), (⟨0, 1⟩ : E), (⟨0, -1⟩ : E), (⟨1, -1⟩ : E),
        (⟨-1, 0⟩ : E)]];
  val s (Fin.ofNat 7 x.val)

private theorem chiMul (s : Fin 3) (x y : F) : chi s (x * y) = chi s x * chi s y :=
  (by decide +kernel : ∀ s : Fin 3, ∀ x y : F, chi s (x * y) = chi s x * chi s y) s x y

private theorem chiZero (s : Fin 3) : chi s 0 = 0 :=
  (by decide +kernel : ∀ s : Fin 3, chi s 0 = 0) s

private def sumC (s : Fin 3) (n : ℕ) :=
  ∑ j ∈ range (n + 1), chi s (n.choose j : F)

private def digitC (s : Fin 3) (d : Fin 7) :=
  ∑ b ∈ range 7, chi s (d.val.choose b : F)

private theorem blocks (g : ℕ → E) (l : ℕ) :
    (∑ j ∈ range (7 * l), g j) = ∑ a ∈ range l, ∑ b ∈ range 7, g (7 * a + b) := by
  induction l with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih,
      sum_range_succ (fun a ↦ ∑ b ∈ range 7, g (7 * a + b)) n]

private theorem step (s : Fin 3) (n : ℕ) :
    sumC s n = sumC s (n / 7) * digitC s ⟨n % 7, Nat.mod_lt _ (by decide)⟩ := by
  let d : Fin 7 := ⟨n % 7, Nat.mod_lt _ (by decide)⟩
  have eq : sumC s n = ∑ j ∈ range (7 * (n / 7 + 1)), chi s (n.choose j : F) := by
    apply sum_subset (range_mono (by
    omega)); intro j _ out
    rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at out; omega), Nat.cast_zero,
      chiZero]
  rw [eq, blocks]; unfold sumC digitC; rw [Finset.sum_mul]; apply sum_congr rfl; intro a _;
  rw [Finset.mul_sum]; apply sum_congr rfl; intro b hb; have lt := mem_range.mp hb
  have luc : (n.choose (7 * a + b) : F) = (((n % 7).choose b : F) * ((n / 7).choose a : F)) := by
    have h :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := 7 * a + b) (p := 7);
    rw [← ZMod.natCast_eq_natCast_iff] at h;
    rw [show (7 * a + b) % 7 = b by omega, show (7 * a + b) / 7 = a by omega,
      Nat.cast_mul] at h;
    exact h
  rw [luc, chiMul, mul_comm]

private theorem sep (x y : E) : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  have pos (v : E) : QuadraticAlgebra.norm v = 0 → v = 0 := by
    intro h; rw [QuadraticAlgebra.norm_def] at h; ext
    · change v.re = 0; by_contra ne;
      nlinarith [sq_nonneg (v.re + v.im), sq_nonneg v.im, sq_pos_of_ne_zero ne]
    · change v.im = 0; by_contra ne;
      nlinarith [sq_nonneg (v.re + v.im), sq_nonneg v.re, sq_pos_of_ne_zero ne]
  constructor
  · intro h; have v := congrArg QuadraticAlgebra.norm h; rw [map_mul] at v;
    change _ * _ = 0 at v; exact (mul_eq_zero.mp v).imp (pos _) (pos _)
  · rintro (rfl | rfl) <;> simp

private theorem kills (x : Fin 7) :
    (digitC 0 x = 0 ↔ x.val = 3) ∧ (digitC 1 x = 0 ↔ x.val = 5) ∧ digitC 2 x ≠ 0 :=
  (by decide +kernel :
      ∀ x : Fin 7,
        (digitC 0 x = 0 ↔ x.val = 3) ∧ (digitC 1 x = 0 ↔ x.val = 5) ∧ digitC 2 x ≠ 0)
    x

private theorem allN (n : ℕ) :
    (sumC 0 n = 0 ↔ 3 ∈ Nat.digits 7 n) ∧
      (sumC 1 n = 0 ↔ 5 ∈ Nat.digits 7 n) ∧ sumC 2 n ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n; decide +kernel
    · obtain ⟨u, v, w⟩ := ih (n / 7) (Nat.div_lt_self (by
      omega) (by decide))
      let d : Fin 7 := ⟨n % 7, Nat.mod_lt _ (by decide)⟩; obtain ⟨k, l, m⟩ := kills d
      have dig : Nat.digits 7 n = d.val :: Nat.digits 7 (n / 7) :=
        Nat.digits_eq_cons_digits_div (by decide) hn
      refine ⟨?_, ?_, ?_⟩
      · calc
          sumC 0 n = 0 ↔ sumC 0 (n / 7) * digitC 0 d = 0 := by rw [step 0 n]
          _ ↔ sumC 0 (n / 7) = 0 ∨ digitC 0 d = 0 := sep _ _
          _ ↔ 3 ∈ Nat.digits 7 (n / 7) ∨ d.val = 3 := or_congr u k
          _ ↔ 3 ∈ Nat.digits 7 n := by
            rw [dig, List.mem_cons]
            exact or_comm.trans (or_congr eq_comm Iff.rfl)
      · calc
          sumC 1 n = 0 ↔ sumC 1 (n / 7) * digitC 1 d = 0 := by rw [step 1 n]
          _ ↔ sumC 1 (n / 7) = 0 ∨ digitC 1 d = 0 := sep _ _
          _ ↔ 5 ∈ Nat.digits 7 (n / 7) ∨ d.val = 5 := or_congr v l
          _ ↔ 5 ∈ Nat.digits 7 n := by
            rw [dig, List.mem_cons]
            exact or_comm.trans (or_congr eq_comm Iff.rfl)
      · intro e; have z : sumC 2 (n / 7) * digitC 2 d = 0 := (step 2 n).symm.trans e;
        exact ((sep _ _).mp z).elim w m

private def classes (n : ℕ) (x : F) :=
  ((range (n + 1)).filter (fun j ↦ (n.choose j : F) = x)).card

private theorem groupC (s : Fin 3) (n : ℕ) : sumC s n = ∑ r : F, classes n r • chi s r := by
  unfold sumC;
  rw [←
    sum_fiberwise (range (n + 1)) (fun j ↦ (n.choose j : F))
      (fun j ↦ chi s (n.choose j : F))];
  apply sum_congr rfl; intro r _
  calc
    _ = ∑ _j ∈ (range (n + 1)).filter (fun j ↦ (n.choose j : F) = r), chi s r := by
      apply sum_congr rfl; intro j hj; rw [(mem_filter.mp hj).2]
    _ = _ := by simp [classes]

private def chars (s : Fin 3) (e : Fin 6) : E :=
  chi s ((3 : F) ^ e.val)

private theorem expanded (s : Fin 3) (n : ℕ) :
    sumC s n = ∑ e : Fin 6, counts n e • chars s e := by
  rw [groupC]; let f : Fin 6 → F := fun e ↦ (3 : F) ^ e.val
  have span : (univ : Finset F) = insert 0 ((univ : Finset (Fin 6)).image f) := by
    decide +kernel
  rw [span, sum_insert (by decide +kernel : (0 : F) ∉ (univ : Finset (Fin 6)).image f),
    chiZero, smul_zero, zero_add, sum_image]
  · rfl
  · intro a _ b _ eq;
    exact (by unfold Function.Injective; decide +kernel : Function.Injective f) eq

private def sumV (s : Fin 3) (c : Fin 6 → ℕ) :=
  ∑ e : Fin 6, c e • chars s e

private theorem value (s : Fin 3) (n : ℕ) : sumC s n = sumV s (counts n) :=
  expanded _ _

private def reH : E →+ ℤ :=
  ⟨⟨QuadraticAlgebra.re, rfl⟩, fun _ _ ↦ rfl⟩

private def imH : E →+ ℤ :=
  ⟨⟨QuadraticAlgebra.im, rfl⟩, fun _ _ ↦ rfl⟩

private theorem coords (s : Fin 3) (c : Fin 6 → ℕ) :
    (sumV s c).re = ∑ i : Fin 6, (c i : ℤ) * (chars s i).re := by
  change reH (∑ e : Fin 6, c e • chars s e) = _; rw [map_sum]; apply sum_congr rfl; intro i _;
  exact (map_nsmul _ _ _).trans (nsmul_eq_mul _ _)

private theorem coordsI (s : Fin 3) (c : Fin 6 → ℕ) :
    (sumV s c).im = ∑ i : Fin 6, (c i : ℤ) * (chars s i).im := by
  change imH (∑ e : Fin 6, c e • chars s e) = _; rw [map_sum]; apply sum_congr rfl; intro i _;
  exact (map_nsmul _ _ _).trans (nsmul_eq_mul _ _)

private def realC : Fin 3 → Fin 6 → ℤ :=
  ![![1, -1, 1, -1, 1, -1], ![1, -1, 0, 1, -1, 0], ![1, 0, -1, -1, 0, 1]]

private def imagC : Fin 3 → Fin 6 → ℤ :=
  ![![0, 0, 0, 0, 0, 0], ![0, 1, -1, 0, 1, -1], ![0, 1, 1, 0, -1, -1]]

private theorem wr (s : Fin 3) (i : Fin 6) : (chars s i).re = realC s i :=
  (by decide +kernel : ∀ s : Fin 3, ∀ i : Fin 6, (chars s i).re = realC s i) s i

private theorem wi (s : Fin 3) (i : Fin 6) : (chars s i).im = imagC s i :=
  (by decide +kernel : ∀ s : Fin 3, ∀ i : Fin 6, (chars s i).im = imagC s i) s i

private theorem balance2 (n : ℕ) : two n ↔ sumC 0 n = 0 := by
  rw [value, QuadraticAlgebra.ext_iff, coords, coordsI]; simp_rw [wr, wi];
  simp [two, Fin.sum_univ_succ, realC, imagC]; omega

private theorem balance3 (n : ℕ) : three n ↔ sumC 1 n = 0 := by
  rw [value, QuadraticAlgebra.ext_iff, coords, coordsI]; simp_rw [wr, wi];
  simp [three, Fin.sum_univ_succ, realC, imagC]; omega

private theorem notFlat (n : ℕ) : ¬∀ i : Fin 6, counts n i = counts n 0 := by
  intro h
  apply (allN n).2.2; rw [value, QuadraticAlgebra.ext_iff, coords, coordsI]; simp_rw [wr, wi];
  simp [Fin.sum_univ_succ, realC, imagC, h]

/-- **Two balanced projections without uniform binomial residues modulo seven**

Let $v_n(e)$ count $0\le j\le n$ for which $\binom nj\equiv3^e\pmod7$, with $0\le e<6$.
The two totals over even and odd $e$ are equal exactly when the base-seven digits of $n$
include 3. The three totals over $e$ modulo three are equal exactly when the digits include 5.
Yet the six individual counts are never all equal. The smallest $n$ satisfying both balance
conditions is $26=3\cdot7+5$, where the counts in order of $e$ are $8,8,4,0,0,4$.

Source: A. Granville, [*Zaphod Beeblebrox's Brain and the Fifty-ninth Row of Pascal's Triangle*](https://dms.umontreal.ca/~andrew/PDF/beeb.pdf#page=14),
American Mathematical Monthly 99(4) (1992), §§3–4, pp. 328–330, on self-similarity modulo a
prime. The projection criteria and the nonuniformity at seven are derived here from the digit
distributions. -/
public theorem two_balanced_projections_without_uniform_binomial_residues_modulo_seven :
    let counts (n : ℕ) (e : Fin 6) : ℕ :=
      ((range (n + 1)).filter (fun j ↦ (n.choose j : ZMod 7) = (3 : ZMod 7) ^ e.val)).card
    let two (n : ℕ) : Prop :=
      counts n 0 + counts n 2 + counts n 4 = counts n 1 + counts n 3 + counts n 5
    let three (n : ℕ) : Prop :=
      counts n 0 + counts n 3 = counts n 1 + counts n 4 ∧
        counts n 1 + counts n 4 = counts n 2 + counts n 5
    (∀ n : ℕ,
        (two n ↔ 3 ∈ Nat.digits 7 n) ∧
          (three n ↔ 5 ∈ Nat.digits 7 n) ∧ ¬∀ e : Fin 6, counts n e = counts n 0) ∧
      two 26 ∧
        three 26 ∧ (∀ n : ℕ, two n → three n → 26 ≤ n) ∧ counts 26 = ![8, 8, 4, 0, 0, 4] := by
  intro counts two three
  have h :
    ∀ n : ℕ,
      (two n ↔ 3 ∈ Nat.digits 7 n) ∧
        (three n ↔ 5 ∈ Nat.digits 7 n) ∧ ¬∀ e : Fin 6, counts n e = counts n 0 :=
    fun n ↦ ⟨(balance2 n).trans (allN n).1, (balance3 n).trans (allN n).2.1, notFlat n⟩
  refine ⟨h, (h 26).1.mpr (by decide +kernel), (h 26).2.1.mpr (by decide +kernel), ?_, ?_⟩
  · intro n a b; by_contra! lt;
    exact
      (by decide +kernel : ∀ t : Fin 26, 3 ∈ Nat.digits 7 t.val → 5 ∉ Nat.digits 7 t.val)
        ⟨n, lt⟩ ((h _).1.mp a) ((h _).2.1.mp b)
  · change MetaMathlibExt.counts 26 = _; unfold MetaMathlibExt.counts;
    rw [Nat.choose_eq_fast_choose]; decide +kernel

end MetaMathlibExt
