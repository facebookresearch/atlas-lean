/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib

/-! # Four extension-field counts for a genus-four zeta numerator -/

namespace MetaMathlibExt
open Finset
private def curve {K : Type} [Field K] (x y : K) :=
  y ^ 2 + (2 * x ^ 5 + 2 * x ^ 4 + x ^ 3 + x ^ 2 - 3 * x - 1) * y + x ^ 10

private def coef {K : Type} [Field K] (x : K) :=
  2 * x ^ 5 + 2 * x ^ 4 + x ^ 3 + x ^ 2 - 3 * x - 1

private def disc {K : Type} [Field K] (x : K) :=
  (coef x) ^ 2 - 4 * x ^ 10

private theorem completed (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (two : (2 : K) ≠ 0) :
    (univ.filter (fun P : K × K ↦ curve P.1 P.2 = 0)).card =
      (univ.filter (fun P : K × K ↦ P.2 ^ 2 = disc P.1)).card := by
  let E : (K × K) ≃ (K × K) :=
    { toFun := fun p ↦ (p.1, 2 * p.2 + coef p.1),
      invFun := fun p ↦ (p.1, (p.2 - coef p.1) / 2),
      left_inv := by rintro ⟨x, y⟩; dsimp; congr 1; field_simp; ring,
      right_inv := by rintro ⟨x, y⟩; dsimp; congr 1; field_simp; ring }
  apply Finset.card_equiv E; intro p; rcases p with ⟨x, y⟩;
  simp only [mem_filter, mem_univ, true_and];
  change curve x y = 0 ↔ (2 * y + coef x) ^ 2 = disc x
  have e : (2 * y + coef x) ^ 2 - disc x = 4 * curve x y := by unfold disc coef curve; ring
  have four : (4 : K) ≠ 0 := by convert pow_ne_zero 2 two using 1; norm_num
  calc
    curve x y = 0 ↔ (4 : K) * curve x y = 0 := by simp [four]
    _ ↔ (2 * y + coef x) ^ 2 = disc x := by rw [← e, sub_eq_zero]

private def model (d q count : ℕ) (modulus : List ℕ) :=
  ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K),
    Fintype.card K = q ∧
      (3 : K) = 0 ∧
        (∃ u : K,
            modulus.foldr (fun (c : ℕ) (v : K) ↦ (c : K) + u * v) 0 = 0 ∧
              ∀ z : K, ∃ cs : Fin d → Fin 3, z = ∑ i : Fin d, (cs i : ℕ) * u ^ i.val) ∧
          1 + (univ.filter (fun P : K × K ↦ curve P.1 P.2 = 0)).card = count

private theorem pack (d q n : ℕ) (l : List ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (u : K) (coords : K → Fin d → Fin 3) (size : Fintype.card K = q) (ch : (3 : K) = 0)
    (root : l.foldr (fun (c : ℕ) (v : K) ↦ (c : K) + u * v) 0 = 0)
    (sp : ∀ z : K, z = ∑ i : Fin d, ((coords z i).val : K) * u ^ i.val)
    (ct : 1 + (univ.filter (fun P : K × K ↦ curve P.1 P.2 = 0)).card = n) : model d q n l :=
  ⟨K, inferInstance, inferInstance, inferInstance, size, ch,
    ⟨u, root, fun z ↦ ⟨coords z, sp z⟩⟩, ct⟩

private structure F1 where
  a : ZMod 3
  deriving DecidableEq, Fintype

private def add1 (x y : F1) : F1 :=
  ⟨x.a + y.a⟩

private def neg1 (x : F1) : F1 :=
  ⟨-x.a⟩

private def mul1 (x y : F1) : F1 :=
  ⟨x.a * y.a⟩

private def one1 : F1 :=
  ⟨1⟩

private def zero1 : F1 :=
  ⟨0⟩

private def power1 (x : F1) : ℕ → F1
  | 0 => one1
  | k + 1 => mul1 (power1 x k) x

private abbrev fld1 : Field F1 := by
  letI addE : Add F1 := ⟨add1⟩; letI negE : Neg F1 := ⟨neg1⟩; letI mulE : Mul F1 := ⟨mul1⟩
  letI zeroE : Zero F1 := ⟨zero1⟩; letI oneE : One F1 := ⟨one1⟩;
  letI invE : Inv F1 := ⟨fun x ↦ power1 x 1⟩
  apply Field.ofMinimalAxioms
  · intro x y z; change add1 (add1 x y) z = add1 x (add1 y z); simp only [add1, add_assoc]
  · intro x; change add1 zero1 x = x; cases x; simp [add1, zero1]
  · intro x; change add1 (neg1 x) x = zero1; simp [add1, neg1, zero1]
  · intro x y z; change mul1 (mul1 x y) z = mul1 x (mul1 y z); unfold mul1; dsimp only;
    congr 1; ring
  · intro x y; change mul1 x y = mul1 y x; unfold mul1; congr 1; ring
  · intro x; change mul1 one1 x = x; cases x; simp [mul1, one1]
  · exact (by decide +kernel : ∀ x : F1, x ≠ zero1 → mul1 x (power1 x 1) = one1)
  · exact (by decide +kernel : power1 zero1 1 = zero1)
  · intro x y z; change mul1 x (add1 y z) = add1 (mul1 x y) (mul1 x z); unfold mul1 add1;
    dsimp only; congr 1; ring
  · exact ⟨zero1, one1, by decide +kernel⟩

private def coords1 (z : F1) : Fin 1 → Fin 3 :=
  ![z.a]

section
private local instance eulerModel1 : Field F1 :=
  fld1

private def gen1 : F1 :=
  ⟨0⟩

private theorem card1 : Fintype.card F1 = 3 := by decide +kernel

private theorem char1 : (3 : F1) = 0 := by decide +kernel

private theorem relation1 :
    ([0, 1] : List ℕ).foldr (fun (c : ℕ) (v : F1) ↦ (c : F1) + gen1 * v) 0 = 0 := by
  decide +kernel

private theorem span1 : ∀ z : F1, z = ∑ i : Fin 1, ((coords1 z i).val : F1) * gen1 ^ i.val :=
  by decide +kernel

private theorem count1 : 1 + (univ.filter (fun P : F1 × F1 ↦ curve P.1 P.2 = 0)).card = 5 :=
  by decide +kernel

private theorem witness1 : model 1 3 5 [0, 1] :=
  pack 1 3 5 [0, 1] F1 gen1 coords1 card1 char1 relation1 span1 count1

end

private structure F2 where
  a : ZMod 3
  b : ZMod 3
  deriving DecidableEq, Fintype

private def add2 (x y : F2) : F2 :=
  ⟨x.a + y.a, x.b + y.b⟩

private def neg2 (x : F2) : F2 :=
  ⟨-x.a, -x.b⟩

private def mul2 (x y : F2) : F2 :=
  ⟨x.a * y.a - 1 * x.b * y.b, x.a * y.b + x.b * y.a⟩

private def one2 : F2 :=
  ⟨1, 0⟩

private def zero2 : F2 :=
  ⟨0, 0⟩

private def power2 (x : F2) : ℕ → F2
  | 0 => one2
  | k + 1 => mul2 (power2 x k) x

private abbrev fld2 : Field F2 := by
  letI addE : Add F2 := ⟨add2⟩; letI negE : Neg F2 := ⟨neg2⟩; letI mulE : Mul F2 := ⟨mul2⟩
  letI zeroE : Zero F2 := ⟨zero2⟩; letI oneE : One F2 := ⟨one2⟩;
  letI invE : Inv F2 := ⟨fun x ↦ power2 x 7⟩
  apply Field.ofMinimalAxioms
  · intro x y z; change add2 (add2 x y) z = add2 x (add2 y z); simp only [add2, add_assoc]
  · intro x; change add2 zero2 x = x; cases x; simp [add2, zero2]
  · intro x; change add2 (neg2 x) x = zero2; simp [add2, neg2, zero2]
  · intro x y z; change mul2 (mul2 x y) z = mul2 x (mul2 y z); unfold mul2; dsimp only;
    congr 1 <;> ring
  · intro x y; change mul2 x y = mul2 y x; unfold mul2; congr 1 <;> ring
  · intro x; change mul2 one2 x = x; cases x; simp [mul2, one2]
  · exact (by decide +kernel : ∀ x : F2, x ≠ zero2 → mul2 x (power2 x 7) = one2)
  · exact (by decide +kernel : power2 zero2 7 = zero2)
  · intro x y z; change mul2 x (add2 y z) = add2 (mul2 x y) (mul2 x z); unfold mul2 add2;
    dsimp only; congr 1 <;> ring
  · exact ⟨zero2, one2, by decide +kernel⟩

private def coords2 (z : F2) : Fin 2 → Fin 3 :=
  ![z.a, z.b]

section
private local instance eulerModel2 : Field F2 :=
  fld2

private def gen2 : F2 :=
  ⟨0, 1⟩

private theorem card2 : Fintype.card F2 = 9 := by decide +kernel

private theorem char2 : (3 : F2) = 0 := by decide +kernel

private theorem relation2 :
    ([1, 0, 1] : List ℕ).foldr (fun (c : ℕ) (v : F2) ↦ (c : F2) + gen2 * v) 0 = 0 := by
  decide +kernel

private theorem span2 : ∀ z : F2, z = ∑ i : Fin 2, ((coords2 z i).val : F2) * gen2 ^ i.val :=
  by decide +kernel

private theorem count2 : 1 + (univ.filter (fun P : F2 × F2 ↦ curve P.1 P.2 = 0)).card = 13 :=
  by decide +kernel

private theorem witness2 : model 2 9 13 [1, 0, 1] :=
  pack 2 9 13 [1, 0, 1] F2 gen2 coords2 card2 char2 relation2 span2 count2

end

private structure F3 where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  deriving DecidableEq, Fintype

private def add3 (x y : F3) : F3 :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩

private def neg3 (x : F3) : F3 :=
  ⟨-x.a, -x.b, -x.c⟩

private def mul3 (x y : F3) : F3 :=
  ⟨x.a * y.a - 1 * x.b * y.c - 1 * x.c * y.b,
    x.a * y.b + x.b * y.a - 2 * x.b * y.c - 2 * x.c * y.b - 1 * x.c * y.c,
    x.a * y.c + x.b * y.b + x.c * y.a - 2 * x.c * y.c⟩

private def one3 : F3 :=
  ⟨1, 0, 0⟩

private def zero3 : F3 :=
  ⟨0, 0, 0⟩

private def power3 (x : F3) : ℕ → F3
  | 0 => one3
  | k + 1 => mul3 (power3 x k) x

private abbrev fld3 : Field F3 := by
  letI addE : Add F3 := ⟨add3⟩; letI negE : Neg F3 := ⟨neg3⟩; letI mulE : Mul F3 := ⟨mul3⟩
  letI zeroE : Zero F3 := ⟨zero3⟩; letI oneE : One F3 := ⟨one3⟩;
  letI invE : Inv F3 := ⟨fun x ↦ power3 x 25⟩
  apply Field.ofMinimalAxioms
  · intro x y z; change add3 (add3 x y) z = add3 x (add3 y z); simp only [add3, add_assoc]
  · intro x; change add3 zero3 x = x; cases x; simp [add3, zero3]
  · intro x; change add3 (neg3 x) x = zero3; simp [add3, neg3, zero3]
  · intro x y z; change mul3 (mul3 x y) z = mul3 x (mul3 y z); unfold mul3; dsimp only;
    congr 1 <;> ring
  · intro x y; change mul3 x y = mul3 y x; unfold mul3; congr 1 <;> ring
  · intro x; change mul3 one3 x = x; cases x; simp [mul3, one3]
  · exact (by decide +kernel : ∀ x : F3, x ≠ zero3 → mul3 x (power3 x 25) = one3)
  · exact (by decide +kernel : power3 zero3 25 = zero3)
  · intro x y z; change mul3 x (add3 y z) = add3 (mul3 x y) (mul3 x z); unfold mul3 add3;
    dsimp only; congr 1 <;> ring
  · exact ⟨zero3, one3, by decide +kernel⟩

private def coords3 (z : F3) : Fin 3 → Fin 3 :=
  ![z.a, z.b, z.c]

section
private local instance eulerModel3 : Field F3 :=
  fld3

private def gen3 : F3 :=
  ⟨0, 1, 0⟩

private theorem card3 : Fintype.card F3 = 27 := by decide +kernel

private theorem char3 : (3 : F3) = 0 := by decide +kernel

private theorem relation3 :
    ([1, 2, 0, 1] : List ℕ).foldr (fun (c : ℕ) (v : F3) ↦ (c : F3) + gen3 * v) 0 = 0 := by
  decide +kernel

private theorem span3 : ∀ z : F3, z = ∑ i : Fin 3, ((coords3 z i).val : F3) * gen3 ^ i.val :=
  by decide +kernel

private theorem count3 : 1 + (univ.filter (fun P : F3 × F3 ↦ curve P.1 P.2 = 0)).card = 38 :=
  by decide +kernel

private theorem witness3 : model 3 27 38 [1, 2, 0, 1] :=
  pack 3 27 38 [1, 2, 0, 1] F3 gen3 coords3 card3 char3 relation3 span3 count3

end

private structure F4 where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  d : ZMod 3
  deriving DecidableEq, Fintype

private def add4 (x y : F4) : F4 :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

private def neg4 (x : F4) : F4 :=
  ⟨-x.a, -x.b, -x.c, -x.d⟩

private def mul4 (x y : F4) : F4 :=
  ⟨x.a * y.a - 2 * x.b * y.d - 2 * x.c * y.c - 2 * x.d * y.b,
    x.a * y.b + x.b * y.a - 1 * x.b * y.d - 1 * x.c * y.c - 2 * x.c * y.d - 1 * x.d * y.b -
      2 * x.d * y.c,
    x.a * y.c + x.b * y.b + x.c * y.a - 1 * x.c * y.d - 1 * x.d * y.c - 2 * x.d * y.d,
    x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a - 1 * x.d * y.d⟩

private def one4 : F4 :=
  ⟨1, 0, 0, 0⟩

private def zero4 : F4 :=
  ⟨0, 0, 0, 0⟩

private def power4 (x : F4) : ℕ → F4
  | 0 => one4
  | k + 1 => mul4 (power4 x k) x

private abbrev fld4 : Field F4 := by
  letI addE : Add F4 := ⟨add4⟩; letI negE : Neg F4 := ⟨neg4⟩; letI mulE : Mul F4 := ⟨mul4⟩
  letI zeroE : Zero F4 := ⟨zero4⟩; letI oneE : One F4 := ⟨one4⟩;
  letI invE : Inv F4 := ⟨fun x ↦ power4 x 79⟩
  apply Field.ofMinimalAxioms
  · intro x y z; change add4 (add4 x y) z = add4 x (add4 y z); simp only [add4, add_assoc]
  · intro x; change add4 zero4 x = x; cases x; simp [add4, zero4]
  · intro x; change add4 (neg4 x) x = zero4; simp [add4, neg4, zero4]
  · intro x y z; change mul4 (mul4 x y) z = mul4 x (mul4 y z); unfold mul4; dsimp only;
    congr 1 <;> ring
  · intro x y; change mul4 x y = mul4 y x; unfold mul4; congr 1 <;> ring
  · intro x; change mul4 one4 x = x; cases x; simp [mul4, one4]
  · exact (by decide +kernel : ∀ x : F4, x ≠ zero4 → mul4 x (power4 x 79) = one4)
  · exact (by decide +kernel : power4 zero4 79 = zero4)
  · intro x y z; change mul4 x (add4 y z) = add4 (mul4 x y) (mul4 x z); unfold mul4 add4;
    dsimp only; congr 1 <;> ring
  · exact ⟨zero4, one4, by decide +kernel⟩

private def coords4 (z : F4) : Fin 4 → Fin 3 :=
  ![z.a, z.b, z.c, z.d]

section
private local instance eulerModel4 : Field F4 :=
  fld4

private def gen4 : F4 :=
  ⟨0, 1, 0, 0⟩

private theorem card4 : Fintype.card F4 = 81 := by decide +kernel

private theorem char4 : (3 : F4) = 0 := by decide +kernel

private theorem relation4 :
    ([2, 1, 0, 0, 1] : List ℕ).foldr (fun (c : ℕ) (v : F4) ↦ (c : F4) + gen4 * v) 0 = 0 := by
  decide +kernel

private theorem span4 : ∀ z : F4, z = ∑ i : Fin 4, ((coords4 z i).val : F4) * gen4 ^ i.val :=
  by decide +kernel

private def rank4 (x : F4) :=
  x.a.val + 3 * x.b.val + 9 * x.c.val + 27 * x.d.val

private def squares4 : Array ℕ :=
  #[0, 1, 1, 9, 16, 13, 9, 13, 16, 7, 26, 17, 70, 59, 74, 43, 29, 50, 7, 17, 26, 43, 50, 29,
    70, 74, 59, 63, 37, 10, 77, 45, 24, 79, 47, 23, 76, 41, 5, 33, 22, 64, 2, 75, 42, 55, 38,
    20, 12, 73, 34, 44, 18, 57, 63, 10, 37, 79, 23, 47, 77, 24, 45, 55, 20, 38, 44, 57, 18,
    12, 34, 73, 76, 5, 41, 2, 42, 75, 33, 64, 22]

private def discriminants4 : Array ℕ :=
  #[1, 0, 0, 4, 34, 75, 65, 58, 17, 33, 15, 7, 63, 72, 70, 5, 56, 50, 1, 59, 43, 41, 71, 29,
    1, 47, 76, 28, 13, 42, 65, 15, 42, 9, 21, 79, 29, 80, 5, 40, 10, 75, 0, 0, 42, 1, 26, 76,
    49, 64, 42, 11, 72, 75, 35, 25, 38, 1, 20, 43, 14, 21, 42, 12, 36, 55, 35, 36, 75, 11, 46,
    74, 50, 8, 41, 0, 0, 75, 14, 19, 23]

private theorem inj4 : Function.Injective rank4 := by
  unfold Function.Injective
  decide +kernel

private theorem evalSq4 : ∀ y : F4, rank4 (y ^ 2) = squares4[rank4 y]?.getD 0 := by
  decide +kernel

private theorem evalDisc4 : ∀ x : F4, rank4 (disc x) = discriminants4[rank4 x]?.getD 0 := by
  decide +kernel

private theorem count4 : 1 + (univ.filter (fun P : F4 × F4 ↦ curve P.1 P.2 = 0)).card = 101 := by
  rw [completed F4 (by decide +kernel)]
  have eq :
    (univ.filter (fun P : F4 × F4 ↦ P.2 ^ 2 = disc P.1)) =
      univ.filter
        (fun P : F4 × F4 ↦ squares4[rank4 P.2]?.getD 0 = discriminants4[rank4 P.1]?.getD 0) :=
    by apply filter_congr; intro P _; rw [← evalSq4, ← evalDisc4]; exact inj4.eq_iff.symm
  rw [eq]; decide +kernel

private theorem witness4 : model 4 81 101 [2, 1, 0, 0, 1] :=
  pack 4 81 101 [2, 1, 0, 0, 1] F4 gen4 coords4 card4 char4 relation4 span4 count4

end

private theorem newton (c : ℕ → ℤ) (h : c 0 = 1) (s : Fin 4 → ℤ)
    (hs : s = ![-1, -3, -10, -19])
    (r :
      ∀ k : Fin 4,
        ((k.val : ℤ) + 1) * c (k.val + 1) =
          -∑ j ∈ range (k.val + 1), c (k.val - j) * s ⟨j % 4, Nat.mod_lt _ (by decide)⟩)
    (rr : ∀ i : Fin 4, c (5 + i.val) = (3 : ℤ) ^ (i.val + 1) * c (3 - i.val)) :
    (List.range 9).map c = [1, 1, 2, 5, 10, 15, 18, 27, 81] := by
  subst s; have h1 := r 0; have h2 := r 1; have h3 := r 2; have h4 := r 3
  norm_num [sum_range_succ, h] at h1 h2 h3 h4
  have a : c 1 = 1 := by omega
  have b : c 2 = 2 := by omega
  have e : c 3 = 5 := by omega
  have f : c 4 = 10 := by omega
  have g := rr 0; have i := rr 1; have j := rr 2; have k := rr 3;
  norm_num [a, b, e, h] at g i j k
  change [c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7, c 8] = _; rw [h, a, b, e, f, g, i, j, k]

private theorem bezout {K : Type} [Field K] (hp : (3 : K) = 0) (x : K) :
    let H : K :=
      8 * x ^ 9 + 8 * x ^ 8 + 8 * x ^ 7 - 7 * x ^ 6 - 14 * x ^ 5 - 9 * x ^ 4 - 8 * x ^ 3 +
            7 * x ^ 2 +
          6 * x +
        1
    let D : K :=
      72 * x ^ 8 + 64 * x ^ 7 + 56 * x ^ 6 - 42 * x ^ 5 - 70 * x ^ 4 - 36 * x ^ 3 -
            24 * x ^ 2 +
          14 * x +
        6
    (-x ^ 6 + x ^ 5 - x ^ 3 + 1) * H + (-x ^ 8 - x ^ 7 - x ^ 6 + x) * D = 1 := by
  intro h d; dsimp [h, d]
  linear_combination
    (-24 * x ^ 16 - 48 * x ^ 15 - 64 * x ^ 14 - 26 * x ^ 13 + 21 * x ^ 12 + 49 * x ^ 11 +
                          39 * x ^ 10 +
                        44 * x ^ 9 +
                      25 * x ^ 8 +
                    18 * x ^ 7 -
                  14 * x ^ 6 -
                30 * x ^ 5 -
              17 * x ^ 4 -
            11 * x ^ 3 +
          7 * x ^ 2 +
        4 * x) *
      hp

/-- **A genus-four Euler numerator from four finite-field counts at three**

For $f=2x^5+2x^4+x^3+x^2-3x-1$, the curve $y^2+f(x)y+x^{10}=0$ has squarefree
branch polynomial $f^2-4x^{10}$ of degree nine in characteristic 3. Its single point
at infinity has $Y/X^5=-1$. Over the fields of sizes $3,9,27,81$ the respective counts,
including that point, are $5,13,38,101$. The extension coordinates use roots of
$u^2+1,u^3+2u+1,u^4+u+2$ and their powers through degrees $1,2,3$, respectively.
The four power sums $3^r+1-N_r$ are $-1,-3,-10,-19$. **Conditional conclusion:** if a
zeta numerator satisfies the Newton identities through degree four and reciprocal symmetry,
its coefficients in ascending degree are $1,1,2,5,10,15,18,27,81$ and its value at one
is 160. The finite counts are unconditional; no analytic formula is proved.

Source: Tim Dokchitser, Rob de Jeu and Don Zagier, [Numerical verification of Beilinson’s conjecture for K₂ of hyperelliptic curves](https://arxiv.org/pdf/math/0405040#page=34),
§2, p. 3, Example 10.7, p. 30 and the first genus-four equation on p. 34. -/
public theorem a_three_adic_euler_numerator_from_four_genus_four_point_counts :
    let degrees : Fin 4 → ℕ := ![1, 2, 3, 4]
    let totals : Fin 4 → ℕ := ![5, 13, 38, 101]
    let mods : Fin 4 → List ℕ := ![[0, 1], [1, 0, 1], [1, 2, 0, 1], [2, 1, 0, 0, 1]]
    let sums : Fin 4 → ℤ := fun i ↦ 3 ^ (degrees i) + 1 - (totals i : ℤ)
    (∀ i : Fin 4,
        ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K),
          Fintype.card K = 3 ^ (degrees i) ∧
            (3 : K) = 0 ∧
              (∃ u : K,
                  (mods i).foldr (fun (c : ℕ) (v : K) ↦ (c : K) + u * v) 0 = 0 ∧
                    ∀ z : K,
                      ∃ cs : Fin (degrees i) → Fin 3,
                        z = ∑ j : Fin (degrees i), (cs j : ℕ) * u ^ j.val) ∧
                1 +
                    (univ.filter
                        (fun P : K × K ↦
                          let x := P.1;
                          let y := P.2;
                          y ^ 2 + (2 * x ^ 5 + 2 * x ^ 4 + x ^ 3 + x ^ 2 - 3 * x - 1) * y +
                              x ^ 10 =
                            0)).card =
                  totals i) ∧
      (∀ (K : Type) [Field K],
          (3 : K) = 0 →
            (∀ v : K, v ^ 2 + 2 * v + 1 = 0 ↔ v = -1) ∧
              (8 : K) ≠ 0 ∧
                ∀ x : K,
                  let h : K :=
                    (2 * x ^ 5 + 2 * x ^ 4 + x ^ 3 + x ^ 2 - 3 * x - 1) ^ 2 - 4 * x ^ 10
                  let d : K :=
                    72 * x ^ 8 + 64 * x ^ 7 + 56 * x ^ 6 - 42 * x ^ 5 - 70 * x ^ 4 -
                            36 * x ^ 3 -
                          24 * x ^ 2 +
                        14 * x +
                      6
                  h =
                      8 * x ^ 9 + 8 * x ^ 8 + 8 * x ^ 7 - 7 * x ^ 6 - 14 * x ^ 5 - 9 * x ^ 4 -
                              8 * x ^ 3 +
                            7 * x ^ 2 +
                          6 * x +
                        1 ∧
                    ((h = 0 ∧ d = 0) → False)) ∧
        sums = ![-1, -3, -10, -19] ∧
          (∀ c : ℕ → ℤ,
            c 0 = 1 →
              (∀ k : Fin 4,
                  ((k.val : ℤ) + 1) * c (k.val + 1) =
                    -∑ j ∈ range (k.val + 1),
                        c (k.val - j) * sums ⟨j % 4, Nat.mod_lt _ (by decide)⟩) →
                (∀ i : Fin 4, c (5 + i.val) = (3 : ℤ) ^ (i.val + 1) * c (3 - i.val)) →
                  (List.range 9).map c = [1, 1, 2, 5, 10, 15, 18, 27, 81] ∧
                    ((List.range 9).map c).sum = 160) := by
  intro d ns mods s; have es : s = ![-1, -3, -10, -19] := by decide +kernel
  refine ⟨?_, ?_, es, ?_⟩
  · intro i; fin_cases i
    · exact witness1
    · exact witness2
    · exact witness3
    · exact witness4
  · intro K field hp; refine ⟨?_, ?_, ?_⟩
    · intro v;
      rw [show v ^ 2 + 2 * v + 1 = (v + 1) ^ 2 by ring, pow_eq_zero_iff (by decide : 2 ≠ 0)];
      constructor <;> intro e <;> linear_combination e
    · intro h; apply (one_ne_zero : (1 : K) ≠ 0); linear_combination 3 * hp - h
    · intro x h der;
      have e :
        h =
          8 * x ^ 9 + 8 * x ^ 8 + 8 * x ^ 7 - 7 * x ^ 6 - 14 * x ^ 5 - 9 * x ^ 4 - 8 * x ^ 3 +
                7 * x ^ 2 +
              6 * x +
            1 :=
        by dsimp [h]; ring
      refine ⟨e, ?_⟩; rintro ⟨z, w⟩; have u := bezout hp x; dsimp only at u;
      rw [← e, z,
        show
          72 * x ^ 8 + 64 * x ^ 7 + 56 * x ^ 6 - 42 * x ^ 5 - 70 * x ^ 4 - 36 * x ^ 3 -
                  24 * x ^ 2 +
                14 * x +
              6 =
            0
          from w] at u;
      simp at u
  · intro c h r rr; have all := newton c h s es r rr; exact ⟨all, by rw [all]; decide⟩

end MetaMathlibExt
