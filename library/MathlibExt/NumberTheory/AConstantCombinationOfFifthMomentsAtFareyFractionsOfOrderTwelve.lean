/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # A constant combination of fifth moments at Farey fractions of order twelve -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def num (u v : ℤ) (p : ℤ × ℤ × ℤ) : ℤ :=
  -p.1 * u ^ 2 + p.2.1 * u * v + p.2.2 * v ^ 2

private def good (d u v : ℤ) (p : ℤ × ℤ × ℤ) : Prop :=
  0 < p.1 ∧ p.2.1 ^ 2 + 4 * p.1 * p.2.2 = d ∧ 0 < num u v p

private def mom (A : Finset (ℤ × ℤ × ℤ)) (u v : ℤ) (k : ℕ) : ℚ :=
  (∑ p ∈ A, ((num u v p : ℤ) : ℚ) ^ k) / (v : ℚ) ^ (2 * k)

private def small (u v : ℕ) : Prop :=
  1 ≤ v ∧ v ≤ 12 ∧ 2 * u ≤ v ∧ Nat.Coprime u v

private def e5 : List ℤ :=
  [1, 1, 1, 5, 11, 31, 59, 179]

private def e13 : List ℤ :=
  [1, 1, 1, 3, 3, 3, 9, 9, 13, 23, 51, 81, 129, 299, 347, 467]

private abbrev T :=
  ℤ × ℤ × ℤ

private def uv : Fin 24 → ℕ × ℕ :=
  ![(0, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 5), (1, 6), (1, 7), (2, 7), (3, 7), (1, 8),
    (3, 8), (1, 9), (2, 9), (4, 9), (1, 10), (3, 10), (1, 11), (2, 11), (3, 11), (4, 11),
    (5, 11), (1, 12), (5, 12)]

private theorem grid (u v : ℕ) (h : small u v) : ∃ i : Fin 24, (u, v) = uv i := by
  rcases h with ⟨a, b, c, e⟩; let x : Fin 7 := ⟨u, by omega⟩; let y : Fin 13 := ⟨v, by omega⟩
  exact
    (by decide +kernel :
        ∀ x : Fin 7,
          ∀ y : Fin 13,
            1 ≤ y.val →
              2 * x.val ≤ y.val →
                Nat.Coprime x.val y.val → ∃ i : Fin 24, (x.val, y.val) = uv i)
      x y a c e

private def sols (d u v : ℕ) : Finset T :=
  (((List.range (8 * v + 1)).flatMap
      (fun (j : ℕ) ↦
        let h : ℤ := (j : ℤ) - 4 * (v : ℤ);
        let N : ℤ := (d : ℤ) * (v : ℤ) ^ 2 - h ^ 2;
        if N ≤ 0 ∨ N % 4 ≠ 0 then []
        else
          ((List.range ((N / 4).toNat + 1)).filterMap
            (fun (A : ℕ) ↦
              let b : ℤ := (h + 2 * (A : ℤ) * u) / v;
              let c : ℤ := ((d : ℤ) - b ^ 2) / (4 * (A : ℤ));
              if
                  0 < A ∧
                    (h + 2 * (A : ℤ) * u) % v = 0 ∧
                      b ^ 2 + 4 * A * c = d ∧ 0 < num u v ((A : ℤ), b, c) then
                some ((A : ℤ), b, c)
              else none))))).toFinset

private theorem criterion (d u v : ℕ) (hd : d ≤ 13) (hv : 0 < v) (p : T) :
    p ∈ sols d u v ↔ good d u v p := by
  rcases p with ⟨a, b, c⟩; let w : ℤ := (v : ℤ); let t : ℤ := (u : ℤ);
  let e := num t w (a, b, c); let h := b * w - 2 * a * t
  have idn : h ^ 2 + 4 * a * e = (b ^ 2 + 4 * a * c) * w ^ 2 := by unfold h e num; ring
  constructor
  · intro mem; unfold sols at mem;
    rcases List.mem_flatMap.mp (List.mem_toFinset.mp mem) with ⟨j, _, mem⟩; dsimp only at mem;
    split_ifs at mem with bad
    · simp at mem
    · obtain ⟨A, hA, eq⟩ := List.mem_filterMap.mp mem; split_ifs at eq with hc;
      simp only [Option.some.injEq] at eq; rw [← eq];
      exact ⟨by change (0 : ℤ) < (A : ℤ); exact_mod_cast hc.1, hc.2.2.1, hc.2.2.2⟩
  · rintro ⟨ha, hdisc, he⟩; change 0 < a at ha; change b ^ 2 + 4 * a * c = d at hdisc;
    change 0 < e at he; rw [hdisc] at idn; have hw : 0 < w := by unfold w; exact_mod_cast hv
    have bound : h ^ 2 < 16 * w ^ 2 := by
      have z : 0 < 4 * a * e := by positivity
      have ds : (d : ℤ) ≤ 13 := by exact_mod_cast hd
      nlinarith [mul_nonneg (sub_nonneg.mpr ds) (sq_nonneg w), sq_nonneg w]
    have lo : -4 * w < h := by
      by_contra! hn
      nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ -h + 4 * w by linarith)]
    have hi : h < 4 * w := by
      by_contra! hn
      nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ h + 4 * w by linarith)]
    let j : ℕ := (h + 4 * w).toNat;
    have hj : (j : ℤ) = h + 4 * w := Int.toNat_of_nonneg (by
    omega)
    have jlt : j < 8 * v + 1 := by
      change (h + 4 * (v : ℤ)).toNat < 8 * v + 1
      unfold w at hi lo; omega
    unfold sols; apply List.mem_toFinset.mpr; apply List.mem_flatMap.mpr;
    refine ⟨j, List.mem_range.mpr jlt, ?_⟩; dsimp only;
    have hh : (j : ℤ) - 4 * (v : ℤ) = h := by change (j : ℤ) - 4 * w = h; rw [hj]; ring
    rw [hh];
    have N : (d : ℤ) * (v : ℤ) ^ 2 - h ^ 2 = 4 * (a * e) := by
      change (d : ℤ) * w ^ 2 - h ^ 2 = _; linear_combination -idn
    rw [N]; have pos : 0 < a * e := mul_pos ha he;
    simp only [show ¬(4 * (a * e) ≤ 0 ∨ 4 * (a * e) % 4 ≠ 0) by omega, ↓reduceIte];
    apply List.mem_filterMap.mpr
    let A := a.toNat; have cast : (A : ℤ) = a := Int.toNat_of_nonneg ha.le;
    have bd : h + 2 * a * u = b * w := by unfold h t; ring
    refine ⟨A, List.mem_range.mpr ?_, ?_⟩
    · have le : a ≤ a * e := by nlinarith [mul_nonneg ha.le (show 0 ≤ e - 1 by omega)]
      omega
    · rw [cast, bd];
      have vb : b * w / (v : ℤ) = b := Int.mul_ediv_cancel _ (by
      omega : w ≠ 0)
      have ac : ((d : ℤ) - b ^ 2) = c * (4 * a) := by linear_combination -hdisc
      rw [vb, ac, Int.mul_ediv_cancel _ (by positivity : 4 * a ≠ 0)];
      have hn : 0 < A := by omega
      simpa [w, hdisc, hn] using he

private def dataA : Fin 24 → Fin 2 → Finset T :=
  ![![{(1, -1, 1), (1, 1, 1)},
      {(1, -3, 1), (1, -1, 3), (1, 1, 3), (1, 3, 1), (3, -1, 1), (3, 1, 1)}],
    ![{(1, -1, 1), (1, 1, 1), (1, 3, -1), (5, 5, -1)},
      {(1, -1, 3), (1, 1, 3), (1, 3, 1), (3, 1, 1), (3, 5, -1), (9, 7, -1), (9, 11, -3),
        (13, 13, -3)}],
    ![{(1, -1, 1), (1, 1, 1), (5, 5, -1), (11, 7, -1)},
      {(1, -1, 3), (1, 1, 3), (1, 3, 1), (3, -1, 1), (3, 1, 1), (3, 5, -1), (9, 7, -1),
        (17, 9, -1), (23, 17, -3), (29, 19, -3)}],
    ![{(1, -1, 1), (1, 1, 1), (11, 7, -1), (19, 9, -1)},
      {(1, -3, 1), (1, -1, 3), (1, 1, 3), (1, 3, 1), (3, -1, 1), (3, 1, 1), (3, 5, -1),
        (9, 7, -1), (17, 9, -1), (27, 11, -1), (43, 23, -3), (51, 25, -3)}],
    ![{(1, -1, 1), (1, 1, 1), (19, 9, -1), (29, 11, -1)},
      {(1, -3, 1), (1, -1, 3), (1, 1, 3), (1, 3, 1), (3, -1, 1), (3, 1, 1), (9, 7, -1),
        (17, 9, -1), (27, 11, -1), (39, 13, -1), (69, 29, -3), (79, 31, -3)}],
    ![{(1, -1, 1), (1, 1, 1), (1, 3, -1), (5, 5, -1), (11, 7, -1), (31, 25, -5)},
      {(1, -1, 3), (1, 1, 3), (1, 3, 1), (3, -1, 1), (3, 1, 1), (3, 5, -1), (9, 7, -1),
        (13, 13, -3), (23, 17, -3), (51, 43, -9), (61, 47, -9), (81, 65, -13)}],
    ![{(1, -1, 1), (1, 1, 1), (29, 11, -1), (41, 13, -1)},
      {(1, -3, 1), (1, -1, 3), (1, 1, 3), (1, 3, 1), (3, -1, 1), (3, 1, 1), (17, 9, -1),
        (27, 11, -1), (39, 13, -1), (53, 15, -1), (101, 35, -3), (113, 37, -3)}],
    ![{(1, -1, 1), (1, 1, 1), (41, 13, -1), (55, 15, -1)},
      {(1, -3, 1), (1, -1, 3), (1, 1, 3), (1, 3, 1), (3, -1, 1), (3, 1, 1), (27, 11, -1),
        (39, 13, -1), (53, 15, -1), (69, 17, -1), (139, 41, -3), (153, 43, -3)}],
    ![{(1, -1, 1), (1, 1, 1), (5, 5, -1), (11, 7, -1), (19, 9, -1), (61, 35, -5)},
      {(1, -3, 1), (1, -1, 3), (1, 1, 3), (1, 3, 1), (3, -1, 1), (3, 1, 1), (3, 5, -1),
        (9, 7, -1), (17, 9, -1), (29, 19, -3), (43, 23, -3), (103, 61, -9), (117, 65, -9),
        (159, 91, -13)}],
    ![{(1, -1, 1), (1, 1, 1), (1, 3, -1), (5, 5, -1), (31, 25, -5), (59, 51, -11)},
      {(1, -1, 3), (1, 1, 3), (1, 3, 1), (3, -1, 1), (3, 1, 1), (3, 5, -1), (9, 7, -1),
        (9, 11, -3), (13, 13, -3), (23, 17, -3), (51, 43, -9), (87, 77, -17), (129, 109, -23),
        (157, 135, -29)}],
    ![{(1, -1, 1), (1, 1, 1), (55, 15, -1), (71, 17, -1)},
      {(1, -3, 1), (1, -1, 3), (1, 1, 3), (1, 3, 1), (3, -1, 1), (3, 1, 1), (39, 13, -1),
        (53, 15, -1), (69, 17, -1), (87, 19, -1), (183, 47, -3), (199, 49, -3)}],
    ![{(1, -1, 1), (1, 1, 1), (5, 5, -1), (11, 7, -1), (31, 25, -5), (79, 59, -11)},
      {(1, -1, 3), (1, 1, 3), (1, 3, 1), (3, -1, 1), (3, 1, 1), (3, 5, -1), (9, 7, -1),
        (13, 13, -3), (23, 17, -3), (29, 19, -3), (61, 47, -9), (127, 93, -17),
        (159, 121, -23), (207, 155, -29)}],
    ![{(1, -1, 1), (1, 1, 1), (71, 17, -1), (89, 19, -1)},
      {(1, -3, 1), (1, -1, 3), (1, 1, 3), (1, 3, 1), (3, -1, 1), (3, 1, 1), (53, 15, -1),
        (69, 17, -1), (87, 19, -1), (107, 21, -1), (233, 53, -3), (251, 55, -3)}],
    ![{(1, -1, 1), (1, 1, 1), (11, 7, -1), (19, 9, -1), (29, 11, -1), (101, 45, -5)},
      {(1, -3, 1), (1, -1, 3), (1, 1, 3), (1, 3, 1), (3, -1, 1), (3, 1, 1), (9, 7, -1),
        (17, 9, -1), (27, 11, -1), (51, 25, -3), (69, 29, -3), (173, 79, -9), (191, 83, -9),
        (263, 117, -13)}],
    ![{(1, -1, 1), (1, 1, 1), (1, 3, -1), (5, 5, -1), (59, 51, -11), (95, 85, -19)},
      {(1, -1, 3), (1, 1, 3), (1, 3, 1), (3, 1, 1), (3, 5, -1), (9, 7, -1), (9, 11, -3),
        (13, 13, -3), (23, 17, -3), (51, 43, -9), (87, 77, -17), (131, 119, -27),
        (221, 195, -43), (257, 229, -51)}],
    ![{(1, -1, 1), (1, 1, 1), (89, 19, -1), (109, 21, -1)},
      {(1, -3, 1), (1, -1, 3), (1, 1, 3), (1, 3, 1), (3, -1, 1), (3, 1, 1), (69, 17, -1),
        (87, 19, -1), (107, 21, -1), (129, 23, -1), (289, 59, -3), (309, 61, -3)}],
    ![{(1, -1, 1), (1, 1, 1), (5, 5, -1), (11, 7, -1), (61, 35, -5), (121, 73, -11)},
      {(1, -3, 1), (1, -1, 3), (1, 1, 3), (1, 3, 1), (3, -1, 1), (3, 1, 1), (3, 5, -1),
        (9, 7, -1), (17, 9, -1), (23, 17, -3), (29, 19, -3), (43, 23, -3), (103, 61, -9),
        (181, 111, -17), (261, 155, -23), (321, 193, -29)}],
    ![{(1, -1, 1), (1, 1, 1), (109, 21, -1), (131, 23, -1)},
      {(1, -3, 1), (1, -1, 3), (1, 1, 3), (1, 3, 1), (3, -1, 1), (3, 1, 1), (87, 19, -1),
        (107, 21, -1), (129, 23, -1), (153, 25, -1), (351, 65, -3), (373, 67, -3)}],
    ![{(1, -1, 1), (1, 1, 1), (19, 9, -1), (29, 11, -1), (41, 13, -1), (151, 55, -5)},
      {(1, -3, 1), (1, -1, 3), (1, 1, 3), (1, 3, 1), (3, -1, 1), (3, 1, 1), (17, 9, -1),
        (27, 11, -1), (39, 13, -1), (79, 31, -3), (101, 35, -3), (261, 97, -9),
        (283, 101, -9), (393, 143, -13)}],
    ![{(1, -1, 1), (1, 1, 1), (11, 7, -1), (19, 9, -1), (61, 35, -5), (149, 81, -11)},
      {(1, -3, 1), (1, -1, 3), (1, 1, 3), (1, 3, 1), (3, -1, 1), (3, 1, 1), (3, 5, -1),
        (9, 7, -1), (17, 9, -1), (29, 19, -3), (43, 23, -3), (51, 25, -3), (117, 65, -9),
        (237, 127, -17), (303, 167, -23), (391, 213, -29)}],
    ![{(1, -1, 1), (1, 1, 1), (5, 5, -1), (11, 7, -1), (79, 59, -11), (145, 105, -19)},
      {(1, -1, 3), (1, 1, 3), (1, 3, 1), (3, -1, 1), (3, 1, 1), (3, 5, -1), (9, 7, -1),
        (13, 13, -3), (17, 9, -1), (23, 17, -3), (29, 19, -3), (61, 47, -9), (127, 93, -17),
        (211, 151, -27), (321, 235, -43), (387, 281, -51)}],
    ![{(1, -1, 1), (1, 1, 1), (1, 3, -1), (5, 5, -1), (95, 85, -19), (139, 127, -29)},
      {(1, -1, 3), (1, 1, 3), (1, 3, 1), (3, 1, 1), (3, 5, -1), (9, 7, -1), (9, 11, -3),
        (13, 13, -3), (51, 43, -9), (87, 77, -17), (131, 119, -27), (183, 169, -39),
        (337, 305, -69), (381, 347, -79)}],
    ![{(1, -1, 1), (1, 1, 1), (131, 23, -1), (155, 25, -1)},
      {(1, -3, 1), (1, -1, 3), (1, 1, 3), (1, 3, 1), (3, -1, 1), (3, 1, 1), (107, 21, -1),
        (129, 23, -1), (153, 25, -1), (179, 27, -1), (419, 71, -3), (443, 73, -3)}],
    ![{(1, -1, 1), (1, 1, 1), (1, 3, -1), (5, 5, -1), (11, 7, -1), (31, 25, -5),
        (59, 51, -11), (179, 149, -31)},
      {(1, -1, 3), (1, 1, 3), (1, 3, 1), (3, -1, 1), (3, 1, 1), (3, 5, -1), (9, 7, -1),
        (9, 11, -3), (13, 13, -3), (23, 17, -3), (51, 43, -9), (81, 65, -13), (129, 109, -23),
        (299, 247, -51), (347, 291, -61), (467, 389, -81)}]]

private theorem cert0 :
    sols 5 (uv 0).1 (uv 0).2 = dataA 0 0 ∧ sols 13 (uv 0).1 (uv 0).2 = dataA 0 1 := by
  decide +kernel

private theorem cert1 :
    sols 5 (uv 1).1 (uv 1).2 = dataA 1 0 ∧ sols 13 (uv 1).1 (uv 1).2 = dataA 1 1 := by
  decide +kernel

private theorem cert2 :
    sols 5 (uv 2).1 (uv 2).2 = dataA 2 0 ∧ sols 13 (uv 2).1 (uv 2).2 = dataA 2 1 := by
  decide +kernel

private theorem cert3 :
    sols 5 (uv 3).1 (uv 3).2 = dataA 3 0 ∧ sols 13 (uv 3).1 (uv 3).2 = dataA 3 1 := by
  decide +kernel

private theorem cert4 :
    sols 5 (uv 4).1 (uv 4).2 = dataA 4 0 ∧ sols 13 (uv 4).1 (uv 4).2 = dataA 4 1 := by
  decide +kernel

private theorem cert5 :
    sols 5 (uv 5).1 (uv 5).2 = dataA 5 0 ∧ sols 13 (uv 5).1 (uv 5).2 = dataA 5 1 := by
  decide +kernel

private theorem cert6 :
    sols 5 (uv 6).1 (uv 6).2 = dataA 6 0 ∧ sols 13 (uv 6).1 (uv 6).2 = dataA 6 1 := by
  decide +kernel

private theorem cert7 :
    sols 5 (uv 7).1 (uv 7).2 = dataA 7 0 ∧ sols 13 (uv 7).1 (uv 7).2 = dataA 7 1 := by
  decide +kernel

private theorem cert8 :
    sols 5 (uv 8).1 (uv 8).2 = dataA 8 0 ∧ sols 13 (uv 8).1 (uv 8).2 = dataA 8 1 := by
  decide +kernel

private theorem cert9 :
    sols 5 (uv 9).1 (uv 9).2 = dataA 9 0 ∧ sols 13 (uv 9).1 (uv 9).2 = dataA 9 1 := by
  decide +kernel

private theorem cert10 :
    sols 5 (uv 10).1 (uv 10).2 = dataA 10 0 ∧ sols 13 (uv 10).1 (uv 10).2 = dataA 10 1 := by
  decide +kernel

private theorem cert11 :
    sols 5 (uv 11).1 (uv 11).2 = dataA 11 0 ∧ sols 13 (uv 11).1 (uv 11).2 = dataA 11 1 := by
  decide +kernel

private theorem cert12 :
    sols 5 (uv 12).1 (uv 12).2 = dataA 12 0 ∧ sols 13 (uv 12).1 (uv 12).2 = dataA 12 1 := by
  decide +kernel

private theorem cert13 :
    sols 5 (uv 13).1 (uv 13).2 = dataA 13 0 ∧ sols 13 (uv 13).1 (uv 13).2 = dataA 13 1 := by
  decide +kernel

private theorem cert14 :
    sols 5 (uv 14).1 (uv 14).2 = dataA 14 0 ∧ sols 13 (uv 14).1 (uv 14).2 = dataA 14 1 := by
  decide +kernel

private theorem cert15 :
    sols 5 (uv 15).1 (uv 15).2 = dataA 15 0 ∧ sols 13 (uv 15).1 (uv 15).2 = dataA 15 1 := by
  decide +kernel

private theorem cert16 :
    sols 5 (uv 16).1 (uv 16).2 = dataA 16 0 ∧ sols 13 (uv 16).1 (uv 16).2 = dataA 16 1 := by
  decide +kernel

private theorem cert17 :
    sols 5 (uv 17).1 (uv 17).2 = dataA 17 0 ∧ sols 13 (uv 17).1 (uv 17).2 = dataA 17 1 := by
  decide +kernel

private theorem cert18 :
    sols 5 (uv 18).1 (uv 18).2 = dataA 18 0 ∧ sols 13 (uv 18).1 (uv 18).2 = dataA 18 1 := by
  decide +kernel

private theorem cert19 :
    sols 5 (uv 19).1 (uv 19).2 = dataA 19 0 ∧ sols 13 (uv 19).1 (uv 19).2 = dataA 19 1 := by
  decide +kernel

private theorem cert20 :
    sols 5 (uv 20).1 (uv 20).2 = dataA 20 0 ∧ sols 13 (uv 20).1 (uv 20).2 = dataA 20 1 := by
  decide +kernel

private theorem cert21 :
    sols 5 (uv 21).1 (uv 21).2 = dataA 21 0 ∧ sols 13 (uv 21).1 (uv 21).2 = dataA 21 1 := by
  decide +kernel

private theorem cert22 :
    sols 5 (uv 22).1 (uv 22).2 = dataA 22 0 ∧ sols 13 (uv 22).1 (uv 22).2 = dataA 22 1 := by
  decide +kernel

private theorem cert23 :
    sols 5 (uv 23).1 (uv 23).2 = dataA 23 0 ∧ sols 13 (uv 23).1 (uv 23).2 = dataA 23 1 := by
  decide +kernel

private theorem actual (i : Fin 24) :
    sols 5 (uv i).1 (uv i).2 = dataA i 0 ∧ sols 13 (uv i).1 (uv i).2 = dataA i 1 := by
  fin_cases i
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8
  · exact cert9
  · exact cert10
  · exact cert11
  · exact cert12
  · exact cert13
  · exact cert14
  · exact cert15
  · exact cert16
  · exact cert17
  · exact cert18
  · exact cert19
  · exact cert20
  · exact cert21
  · exact cert22
  · exact cert23

private theorem M (u v : ℕ) (h : small u v) :
    ∃ A B : Finset T,
      (∀ p, p ∈ A ↔ good 5 u v p) ∧
        (∀ p, p ∈ B ↔ good 13 u v p) ∧
          mom A u v 1 = 2 ∧
            mom A u v 3 = 2 ∧
              mom B u v 1 = 10 ∧
                mom B u v 3 = 58 ∧
                  11 * mom A u v 5 + mom B u v 5 = 512 ∧
                    ((u, v) = (0, 1) → mom A u v 5 = 2 ∧ mom B u v 5 = 490) ∧
                      ((u, v) = (1, 2) →
                          mom A u v 5 = 391 / 128 ∧ mom B u v 5 = 61235 / 128) ∧
                        ((u, v) = (5, 12) →
                          A.val.map (num u v) = e5 ∧ B.val.map (num u v) = e13) := by
  obtain ⟨i, eq⟩ := grid _ _ h; have eu := congrArg Prod.fst eq
  have ev := congrArg Prod.snd eq; change u = _ at eu; change v = _ at ev;
  have hv : 0 < v := h.1;
  refine
    ⟨sols 5 u v, sols 13 u v, criterion _ _ _ (by decide) hv, criterion _ _ _ (by decide) hv,
      ?_⟩;
  rw [eu, ev, (actual i).1, (actual i).2]; fin_cases i <;> decide +kernel

/-- **A constant combination of fifth moments at Farey fractions of order twelve**

For a reduced fraction $x=u/v$ with $0\le 2u\le v\le12$ and $v>0$, let $S_{D,k}$
sum $Q(x)^k$ over all $Q(X)=-AX^2+bX+c$ with integer coefficients $A,b,c$,
$A>0$, $b^2+4Ac=D$, and $Q(x)>0$.
Writing $e=v^2Q(x)$ gives $(bv-2Au)^2+4Ae=Dv^2$, bounding every summand.
At each such fraction $S_{5,1}=S_{5,3}=2$, $S_{13,1}=10$, $S_{13,3}=58$, and
$11S_{5,5}+S_{13,5}=512$. The fifth moments are $(2,490)$ at zero and
$(391/128,61235/128)$ at one half. At $5/12$ the positive numerators for $D=5$ are
$1,1,1,5,11,31,59,179$; for $D=13$ they are $1,1,1,3,3,3,9,9,13,23,51,81,129,299,347,467$.

Source: Don Zagier, [Quantum modular forms](https://people.mpim-bonn.mpg.de/zagier/files/qmf/fulltext.pdf#page=7),
Example 2, pp. 7–8, equations (15)–(17). The constant combination and the complete
sums on the stated interval of fractions are derived here. -/
public theorem a_constant_combination_of_fifth_moments_at_farey_fractions_of_order_twelve :
    let num (u v : ℤ) (p : ℤ × ℤ × ℤ) : ℤ := -p.1 * u ^ 2 + p.2.1 * u * v + p.2.2 * v ^ 2
    let good (d u v : ℤ) (p : ℤ × ℤ × ℤ) : Prop :=
      0 < p.1 ∧ p.2.1 ^ 2 + 4 * p.1 * p.2.2 = d ∧ 0 < num u v p
    let mom (A : Finset (ℤ × ℤ × ℤ)) (u v : ℤ) (k : ℕ) : ℚ :=
      (∑ p ∈ A, ((num u v p : ℤ) : ℚ) ^ k) / (v : ℚ) ^ (2 * k)
    let small (u v : ℕ) : Prop := 1 ≤ v ∧ v ≤ 12 ∧ 2 * u ≤ v ∧ Nat.Coprime u v
    let e5 : List ℤ := [1, 1, 1, 5, 11, 31, 59, 179]
    let e13 : List ℤ := [1, 1, 1, 3, 3, 3, 9, 9, 13, 23, 51, 81, 129, 299, 347, 467]
    ∀ u v : ℕ,
      small u v →
        ∃ A B : Finset (ℤ × ℤ × ℤ),
          (∀ p, p ∈ A ↔ good 5 u v p) ∧
            (∀ p, p ∈ B ↔ good 13 u v p) ∧
              mom A u v 1 = 2 ∧
                mom A u v 3 = 2 ∧
                  mom B u v 1 = 10 ∧
                    mom B u v 3 = 58 ∧
                      11 * mom A u v 5 + mom B u v 5 = 512 ∧
                        ((u, v) = (0, 1) → mom A u v 5 = 2 ∧ mom B u v 5 = 490) ∧
                          ((u, v) = (1, 2) →
                              mom A u v 5 = 391 / 128 ∧ mom B u v 5 = 61235 / 128) ∧
                            ((u, v) = (5, 12) →
                              A.val.map (num u v) = e5 ∧ B.val.map (num u v) = e13) := by
  intro num good mom small e5 e13
  exact M

end MetaMathlibExt
