/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.BitVec
public import Mathlib.Data.FinEnum
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Cubic discriminants and base points of conic pencils over two -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def add8 : Fin 8 → Fin 8 → Fin 8 := fun x y ↦
  Fin.ofNat 8
    (((![16434824, 14570689, 11788826, 9924691, 6852524, 4988389, 2206526, 342391] :
            Fin 8 → ℕ)
          x >>>
        (3 * y.val)) %
      8)

private def mul8 : Fin 8 → Fin 8 → Fin 8 := fun x y ↦
  Fin.ofNat 8
    (((![0, 16434824, 12369168, 4619160, 3501792, 13609064, 9032688, 7542136] : Fin 8 → ℕ)
          x >>>
        (3 * y.val)) %
      8)

private def bc (x : BitVec 6) (j : Fin 6) : Fin 8 :=
  if x.getLsbD j.val then 1 else 0

private def pt (v : Fin 73) : Fin 8 × Fin 8 × Fin 8 :=
  if v.val < 64 then (1, Fin.ofNat 8 (v.val / 8), Fin.ofNat 8 v.val)
  else if v.val < 72 then (0, 1, Fin.ofNat 8 (v.val - 64)) else (0, 0, 1)

private def linear (p : BitVec 6 × BitVec 6) (t : Fin 8) (j : Fin 6) : Fin 8 :=
  add8 (bc p.1 j) (mul8 t (bc p.2 j))

private def qval (a : Fin 6 → Fin 8) (p : Fin 8 × Fin 8 × Fin 8) : Fin 8 :=
  let x := p.1;
  let y := p.2.1;
  let z := p.2.2;
  let tm (j : Fin 6) (b c : Fin 8) := mul8 (a j) (mul8 b c);
  add8 (add8 (add8 (tm 0 x x) (tm 1 y y)) (tm 2 z z))
    (add8 (tm 3 x y) (add8 (tm 4 x z) (tm 5 y z)))

private def sing (a : Fin 6 → Fin 8) (p : Fin 8 × Fin 8 × Fin 8) : Bool :=
  let x := p.1;
  let y := p.2.1;
  let z := p.2.2;
  decide
    (qval a p = 0 ∧
      add8 (mul8 (a 3) y) (mul8 (a 4) z) = 0 ∧
        add8 (mul8 (a 3) x) (mul8 (a 5) z) = 0 ∧ add8 (mul8 (a 4) x) (mul8 (a 5) y) = 0)

private def smooth (f : BitVec 6) : Bool :=
  qval (bc f) (bc f 5, bc f 4, bc f 3) != 0

private def pencils : Finset (BitVec 6 × BitVec 6) :=
  univ.filter (fun p ↦ 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < (p.1 ^^^ p.2))

private def reg (p : BitVec 6 × BitVec 6) : ℕ :=
  (smooth p.1).toNat + (smooth p.2).toNat + (smooth (p.1 ^^^ p.2)).toNat

private def good : Finset (BitVec 6 × BitVec 6) :=
  pencils.filter (fun p ↦ reg p = 3)

private def base (p : BitVec 6 × BitVec 6) : Finset (Fin 73) :=
  univ.filter (fun i ↦ qval (bc p.1) (pt i) = 0 ∧ qval (bc p.2) (pt i) = 0)

private def frob (i : Fin 73) : Fin 73 :=
  let p := pt i;
  let y := mul8 p.2.1 p.2.1;
  let z := mul8 p.2.2 p.2.2;
  if p.1 = 1 then Fin.ofNat 73 (8 * y.val + z.val)
  else if p.2.1 = 1 then Fin.ofNat 73 (64 + z.val) else 72

private noncomputable def coeffP (p : BitVec 6 × BitVec 6) (i : Fin 6) :
    Polynomial (ZMod 2) :=
  let b (x : BitVec 6) : ZMod 2 := if x.getLsbD i.val then 1 else 0;
  Polynomial.C (b p.1) + Polynomial.X * Polynomial.C (b p.2)

private noncomputable def disc (p : BitVec 6 × BitVec 6) : Polynomial (ZMod 2) :=
  let v := coeffP p;
  v 0 * (v 5) ^ 2 + v 1 * (v 4) ^ 2 + v 2 * (v 3) ^ 2 + v 3 * v 4 * v 5

private structure E where
  v : Fin 8
  deriving DecidableEq, Fintype

private def en : Fin 8 ≃ E :=
  ⟨E.mk, E.v, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance zE : Zero E :=
  ⟨⟨0⟩⟩

private instance oE : One E :=
  ⟨⟨1⟩⟩

private def sums : Fin 8 → Fin 8 → Fin 8 := fun i j ↦
  Fin.ofNat 8
    ((((![16434824, 14570689, 11788826, 9924691, 6852524, 4988389, 2206526, 342391] :
            Fin 8 → ℕ)
          i) >>>
        (3 * j.val)) %
      8)

private def prods : Fin 8 → Fin 8 → Fin 8 := fun i j ↦
  Fin.ofNat 8
    ((((![0, 16434824, 12369168, 4619160, 3501792, 13609064, 9032688, 7542136] : Fin 8 → ℕ)
          i) >>>
        (3 * j.val)) %
      8)

private def negs : Fin 8 → Fin 8 :=
  ![0, 1, 2, 3, 4, 5, 6, 7]

private def invs : Fin 8 → Fin 8 :=
  ![0, 1, 5, 6, 7, 2, 3, 4]

private instance aE : Add E :=
  ⟨fun a b ↦ ⟨sums a.v b.v⟩⟩

private instance mE : Mul E :=
  ⟨fun a b ↦ ⟨prods a.v b.v⟩⟩

private instance nE : Neg E :=
  ⟨fun a ↦ ⟨negs a.v⟩⟩

private instance iE : Inv E :=
  ⟨fun a ↦ ⟨invs a.v⟩⟩

private instance fieldE : Field E := by
  apply Field.ofMinimalAxioms
  · rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide +kernel
  · rintro ⟨a⟩; revert a; decide +kernel
  · rintro ⟨a⟩; revert a; decide +kernel
  · rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide +kernel
  · rintro ⟨a⟩ ⟨b⟩; revert a b; decide +kernel
  · rintro ⟨a⟩; revert a; decide +kernel
  · rintro ⟨a⟩; revert a; decide +kernel
  · decide +kernel
  · rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide +kernel
  · exact ⟨0, 1, by decide⟩

private theorem realize (K : Type) [Field K] [Fintype K] (h : Fintype.card K = 8) :
    Nonempty (E ≃+* K) :=
  ⟨FiniteField.ringEquivOfCardEq (K := E) (K' := K) (by rw [h]; decide)⟩

private theorem identify (K : Type) [Field K] [Fintype K] (h : Fintype.card K = 8) :
    ∃ e : Fin 8 ≃ K,
      e 0 = 0 ∧
        e 1 = 1 ∧
          (∀ x y : Fin 8, e (add8 x y) = e x + e y ∧ e (mul8 x y) = e x * e y) ∧
            e 2 ^ 3 = e 2 + 1 := by
  obtain ⟨f⟩ := realize K h; refine ⟨en.trans f.toEquiv, f.map_zero, f.map_one, ?_, ?_⟩
  · intro x y; exact ⟨f.map_add (en x) (en y), f.map_mul (en x) (en y)⟩
  · have e : en 2 ^ 3 = en 2 + 1 := by decide +kernel
    change f (en 2) ^ 3 = f (en 2) + 1; rw [← map_pow, e, map_add, map_one]

private abbrev B :=
  BitVec 6

private abbrev U :=
  B × B

private abbrev F :=
  ZMod 2

private abbrev R :=
  Polynomial F

private def cf0 (x : B) (j : Fin 6) : F :=
  if x.getLsbD j.val then 1 else 0

private def co (p : U) : Fin 4 → F :=
  ![(cf0 p.1 0 * (cf0 p.1 5) ^ 2 + cf0 p.1 1 * (cf0 p.1 4) ^ 2 + cf0 p.1 2 * (cf0 p.1 3) ^ 2 +
      cf0 p.1 3 * cf0 p.1 4 * cf0 p.1 5),
    (cf0 p.2 0 * (cf0 p.1 5) ^ 2 + cf0 p.2 1 * (cf0 p.1 4) ^ 2 + cf0 p.2 2 * (cf0 p.1 3) ^ 2 +
          cf0 p.1 3 * cf0 p.1 4 * cf0 p.2 5 +
        cf0 p.1 3 * cf0 p.2 4 * cf0 p.1 5 +
      cf0 p.2 3 * cf0 p.1 4 * cf0 p.1 5),
    (cf0 p.1 0 * (cf0 p.2 5) ^ 2 + cf0 p.1 1 * (cf0 p.2 4) ^ 2 + cf0 p.1 2 * (cf0 p.2 3) ^ 2 +
          cf0 p.1 3 * cf0 p.2 4 * cf0 p.2 5 +
        cf0 p.2 3 * cf0 p.1 4 * cf0 p.2 5 +
      cf0 p.2 3 * cf0 p.2 4 * cf0 p.1 5),
    (cf0 p.2 0 * (cf0 p.2 5) ^ 2 + cf0 p.2 1 * (cf0 p.2 4) ^ 2 + cf0 p.2 2 * (cf0 p.2 3) ^ 2 +
      cf0 p.2 3 * cf0 p.2 4 * cf0 p.2 5)]

private def tag (p : U) : Bool :=
  decide (co p 1 = 1)

private theorem ds (p : U) :
    disc p =
      Polynomial.C (co p 0) + Polynomial.X * Polynomial.C (co p 1) +
          Polynomial.X ^ 2 * Polynomial.C (co p 2) +
        Polynomial.X ^ 3 * Polynomial.C (co p 3) := by
  change
    disc p =
      Polynomial.C
              (cf0 p.1 0 * (cf0 p.1 5) ^ 2 + cf0 p.1 1 * (cf0 p.1 4) ^ 2 +
                  cf0 p.1 2 * (cf0 p.1 3) ^ 2 +
                cf0 p.1 3 * cf0 p.1 4 * cf0 p.1 5) +
            Polynomial.X *
              Polynomial.C
                (cf0 p.2 0 * (cf0 p.1 5) ^ 2 + cf0 p.2 1 * (cf0 p.1 4) ^ 2 +
                        cf0 p.2 2 * (cf0 p.1 3) ^ 2 +
                      cf0 p.1 3 * cf0 p.1 4 * cf0 p.2 5 +
                    cf0 p.1 3 * cf0 p.2 4 * cf0 p.1 5 +
                  cf0 p.2 3 * cf0 p.1 4 * cf0 p.1 5) +
          Polynomial.X ^ 2 *
            Polynomial.C
              (cf0 p.1 0 * (cf0 p.2 5) ^ 2 + cf0 p.1 1 * (cf0 p.2 4) ^ 2 +
                      cf0 p.1 2 * (cf0 p.2 3) ^ 2 +
                    cf0 p.1 3 * cf0 p.2 4 * cf0 p.2 5 +
                  cf0 p.2 3 * cf0 p.1 4 * cf0 p.2 5 +
                cf0 p.2 3 * cf0 p.2 4 * cf0 p.1 5) +
        Polynomial.X ^ 3 *
          Polynomial.C
            (cf0 p.2 0 * (cf0 p.2 5) ^ 2 + cf0 p.2 1 * (cf0 p.2 4) ^ 2 +
                cf0 p.2 2 * (cf0 p.2 3) ^ 2 +
              cf0 p.2 3 * cf0 p.2 4 * cf0 p.2 5)
  unfold disc coeffP cf0; simp only [add_pow_char _ _ 2, mul_pow, map_add, map_mul, map_pow];
  ring

private def pens : Fin 56 → U :=
  ![(12, 22), (12, 23), (12, 37), (12, 39), (12, 49), (12, 50), (13, 22), (13, 23), (13, 33),
    (13, 35), (13, 53), (13, 54), (14, 18), (14, 19), (14, 37), (14, 39), (14, 53), (14, 54),
    (15, 18), (15, 19), (15, 33), (15, 35), (15, 49), (15, 50), (18, 35), (18, 39), (18, 41),
    (18, 44), (19, 33), (19, 37), (19, 43), (19, 46), (22, 35), (22, 39), (22, 43), (22, 46),
    (23, 33), (23, 37), (23, 41), (23, 44), (26, 33), (26, 39), (26, 43), (26, 44), (27, 35),
    (27, 37), (27, 41), (27, 46), (28, 33), (28, 39), (28, 41), (28, 46), (29, 35), (29, 37),
    (29, 43), (29, 44)]

private def bs : Array ℕ :=
  #[4503616811433985, 2305851807454200320, 20752595881163751424, 4503616811434496,
    18451247690520985600, 2305851807454199809, 9007233622867970, 1152925903727100160,
    19599669977436651520, 9007233622868224, 18455751307332419584, 1152925903727099906,
    1126174785798145, 288300745164325120, 37181788892583428096, 1126174785798400,
    36894614322204901376, 288300745164324865, 576601490328650240, 2252349571596290,
    2252349571596800, 37470089637747752960, 576601490328649730, 36895740496990699520,
    4722943084359973863424, 1126174785798656, 4722367609044431011840, 576601490328649729,
    4722368735219216809984, 288300745164324866, 4722654783614809538560, 2252349571596544,
    36902495381041971200, 4503616811433986, 36897991764230537216, 9007233622867969,
    1152925903727100416, 39199339954873303040, 2305851807454200064, 38046414051146203136,
    4723519408773372313600, 4503616811434240, 4722370986486456647680, 1152925903727099905,
    4722375490103268081664, 2305851807454199810, 4724672334677099413504, 9007233622868480,
    18448996423281147904, 1126174785798146, 18447870248495349760, 2252349571596289,
    576601490328649984, 18735044818873876480, 288300745164325376, 19023345564038201344]

private def bb (j : Fin 56) (i : Fin 73) : Bool :=
  bs[j.val]!.testBit i.val

private def orbit0 : Fin 56 → Fin 73 :=
  ![0, 9, 64, 9, 64, 0, 1, 8, 64, 8, 64, 1, 0, 8, 65, 8, 65, 0, 9, 1, 9, 65, 1, 65, 72, 9, 72,
    0, 72, 1, 72, 8, 65, 1, 65, 0, 9, 65, 8, 65, 72, 8, 72, 0, 72, 1, 72, 9, 64, 1, 64, 0, 8,
    64, 9, 64]

private def orbit3 : Fin 56 → Fin 73 :=
  ![22, 31, 31, 22, 22, 31, 23, 30, 30, 23, 23, 30, 20, 28, 28, 20, 20, 28, 29, 21, 21, 29,
    29, 21, 29, 20, 20, 29, 21, 28, 28, 21, 23, 22, 22, 23, 30, 31, 31, 30, 30, 22, 22, 30,
    23, 31, 31, 23, 21, 20, 20, 21, 29, 28, 28, 29]

private theorem cover : good = univ.image pens := by decide +kernel

private theorem pensInj : Function.Injective pens := by
  intro i j h
  exact (by decide +kernel : ∀ i j : Fin 56, pens i = pens j → i = j) i j h

private theorem valueCheck (j : Fin 56) (i : Fin 73) : bb j i = true ↔ i ∈ base (pens j) := by
  exact
    (by decide +kernel : ∀ j : Fin 56, ∀ i : Fin 73, bb j i = true ↔ i ∈ base (pens j)) j i

private theorem bEq (j : Fin 56) :
    base (pens j) = (univ.filter (fun i : Fin 73 ↦ bb j i = true)) := by
  ext i
  simp only [mem_filter, mem_univ, true_and]; exact (valueCheck j i).symm

private def has (p : U) (t : Fin 8) : Bool :=
  (List.finRange 73).any (fun i ↦ sing (linear p t) (pt i))

private theorem hasEq (p : U) (t : Fin 8) :
    has p t = true ↔ ∃ i : Fin 73, sing (linear p t) (pt i) = true := by
  simp [has, List.any_eq_true]

private def vtest (j : Fin 56) : Prop :=
  let p := pens j;
  ((univ : Finset (Fin 8)).filter (fun t ↦ has p t = true)).card = 3 ∧
    ∀ t : Fin 8,
      has p t = true ↔ add8 (mul8 t (mul8 t t)) (add8 (if tag p then t else mul8 t t) 1) = 0

private theorem cg0 : ∀ t : Fin 4, vtest (Fin.ofNat 56 (0 + t.val)) := by
  unfold vtest
  decide +kernel

private theorem cg1 : ∀ t : Fin 4, vtest (Fin.ofNat 56 (4 + t.val)) := by
  unfold vtest
  decide +kernel

private theorem cg2 : ∀ t : Fin 4, vtest (Fin.ofNat 56 (8 + t.val)) := by
  unfold vtest
  decide +kernel

private theorem cg3 : ∀ t : Fin 4, vtest (Fin.ofNat 56 (12 + t.val)) := by
  unfold vtest
  decide +kernel

private theorem cg4 : ∀ t : Fin 4, vtest (Fin.ofNat 56 (16 + t.val)) := by
  unfold vtest
  decide +kernel

private theorem cg5 : ∀ t : Fin 4, vtest (Fin.ofNat 56 (20 + t.val)) := by
  unfold vtest
  decide +kernel

private theorem cg6 : ∀ t : Fin 4, vtest (Fin.ofNat 56 (24 + t.val)) := by
  unfold vtest
  decide +kernel

private theorem cg7 : ∀ t : Fin 4, vtest (Fin.ofNat 56 (28 + t.val)) := by
  unfold vtest
  decide +kernel

private theorem cg8 : ∀ t : Fin 4, vtest (Fin.ofNat 56 (32 + t.val)) := by
  unfold vtest
  decide +kernel

private theorem cg9 : ∀ t : Fin 4, vtest (Fin.ofNat 56 (36 + t.val)) := by
  unfold vtest
  decide +kernel

private theorem cg10 : ∀ t : Fin 4, vtest (Fin.ofNat 56 (40 + t.val)) := by
  unfold vtest
  decide +kernel

private theorem cg11 : ∀ t : Fin 4, vtest (Fin.ofNat 56 (44 + t.val)) := by
  unfold vtest
  decide +kernel

private theorem cg12 : ∀ t : Fin 4, vtest (Fin.ofNat 56 (48 + t.val)) := by
  unfold vtest
  decide +kernel

private theorem cg13 : ∀ t : Fin 4, vtest (Fin.ofNat 56 (52 + t.val)) := by
  unfold vtest
  decide +kernel

private theorem gtest (j : Fin 56) : vtest j := by
  let b : Fin 14 := ⟨j.val / 4, by omega⟩; let t : Fin 4 := Fin.ofNat 4 j.val;
  have h : ∀ b : Fin 14, vtest (Fin.ofNat 56 (4 * b.val + t.val)) := by
    intro b; fin_cases b
    · exact cg0 t
    · exact cg1 t
    · exact cg2 t
    · exact cg3 t
    · exact cg4 t
    · exact cg5 t
    · exact cg6 t
    · exact cg7 t
    · exact cg8 t
    · exact cg9 t
    · exact cg10 t
    · exact cg11 t
    · exact cg12 t
    · exact cg13 t
  have e : Fin.ofNat 56 (4 * b.val + t.val) = j := by
    apply Fin.ext
    change (4 * (j.val / 4) + j.val % 4) % 56 = j.val; omega
  have a := h b; rw [e] at a; exact a

private theorem discr (j : Fin 56) :
    disc (pens j) =
      Polynomial.X ^ 3 + (if tag (pens j) then Polynomial.X else Polynomial.X ^ 2) + 1 := by
  have z :
    ∀ j : Fin 56, co (pens j) = if tag (pens j) then ![1, 1, 0, 1] else ![1, 0, 1, 1] := by
    decide +kernel
  rw [ds, z]; cases h : tag (pens j) <;> simp <;> ring

private theorem rationalCount (i : Fin 73) (h : frob i = i) :
    (good.filter (fun p ↦ i ∈ base p)).card = 8 := by
  rw [cover, Finset.filter_image, Finset.card_image_of_injective _ pensInj];
  simp_rw [← valueCheck];
  exact
    (by decide +kernel :
        ∀ i : Fin 73,
          frob i = i → ((univ : Finset (Fin 56)).filter (fun j ↦ bb j i = true)).card = 8)
      i h

private theorem dataP (j : Fin 56) :
    let p := pens j;
    (base p).card = 4 ∧
      (∃ i k : Fin 73, frob i = i ∧ frob k ≠ k ∧ base p = {i, k, frob k, frob (frob k)}) ∧
        (((univ : Finset (Fin 8)).filter
                (fun t ↦ ∃ i : Fin 73, sing (linear p t) (pt i) = true)).card =
            3) ∧
          ∀ t : Fin 8,
            (∃ i : Fin 73, sing (linear p t) (pt i) = true) ↔
              add8 (mul8 t (mul8 t t)) (add8 (if tag p then t else mul8 t t) 1) = 0 := by
  dsimp only; rw [bEq]; simp_rw [← hasEq]; have s := gtest j
  refine
    ⟨(by decide +kernel :
          ∀ j : Fin 56, ((univ : Finset (Fin 73)).filter (fun i ↦ bb j i = true)).card = 4)
        j,
      ?_, s.1, s.2⟩
  exact
    ⟨orbit0 j, orbit3 j,
      (by decide +kernel :
          ∀ j : Fin 56,
            frob (orbit0 j) = orbit0 j ∧
              frob (orbit3 j) ≠ orbit3 j ∧
                ((univ : Finset (Fin 73)).filter (fun i ↦ bb j i = true)) =
                  {orbit0 j, orbit3 j, frob (orbit3 j), frob (frob (orbit3 j))})
        j⟩

/-- **Cubic discriminants and base points of conic pencils over two**

Order ternary quadratics $Ax^2+By^2+Cz^2+Dxy+Exz+Fyz$ over $\mathbb F_2$ by the integer
$A+2B+4C+8D+16E+32F$. Take the least two nonzero forms $f,g$ in each pencil. Among 651
pencils the numbers with zero, one, two, and three smooth rational conics are 105, 280,
210, and 56. Of the nonzero forms, 28 are smooth. Singularity is tested by the cubic
$AF^2+BE^2+CD^2+DEF$ and the vanishing of the form and its partial derivatives.

For each of the 56 pencils with three smooth rational members, the common points over the
field of eight elements are one rational point and three conjugate points. Each rational
point occurs for eight pencils. The discriminant of $f+Tg$ is $T^3+T+1$ for 28 pencils and
$T^3+T^2+1$ for 28. In either case the three roots in $\mathbb F_8$ give precisely the
singular parameters there. Projective representatives have first nonzero coordinate one.

Source: Bjorn Poonen, [Sieve methods for varieties over finite fields and arithmetic schemes](https://math.mit.edu/~poonen/papers/sieve.pdf#page=6),
author's preprint of 7 January 2006, §6 p. 4 and §9 p. 6, on singularities, pencils, and their
axes. The finite discriminants, base points, and pencil counts are derived here. -/
public theorem cubic_discriminants_and_base_points_of_conic_pencils_over_two :
    let add8 : Fin 8 → Fin 8 → Fin 8 := fun x y ↦
      Fin.ofNat 8
        (((![16434824, 14570689, 11788826, 9924691, 6852524, 4988389, 2206526, 342391] :
                Fin 8 → ℕ)
              x >>>
            (3 * y.val)) %
          8)
    let mul8 : Fin 8 → Fin 8 → Fin 8 := fun x y ↦
      Fin.ofNat 8
        (((![0, 16434824, 12369168, 4619160, 3501792, 13609064, 9032688, 7542136] : Fin 8 → ℕ)
              x >>>
            (3 * y.val)) %
          8)
    let bc (x : BitVec 6) (j : Fin 6) : Fin 8 := if x.getLsbD j.val then 1 else 0
    let pt (v : Fin 73) : Fin 8 × Fin 8 × Fin 8 :=
      if v.val < 64 then (1, Fin.ofNat 8 (v.val / 8), Fin.ofNat 8 v.val)
      else if v.val < 72 then (0, 1, Fin.ofNat 8 (v.val - 64)) else (0, 0, 1)
    let linear (p : BitVec 6 × BitVec 6) (t : Fin 8) (j : Fin 6) : Fin 8 :=
      add8 (bc p.1 j) (mul8 t (bc p.2 j))
    let qval (a : Fin 6 → Fin 8) (p : Fin 8 × Fin 8 × Fin 8) : Fin 8 :=
      let x := p.1;
      let y := p.2.1;
      let z := p.2.2;
      let tm (j : Fin 6) (b c : Fin 8) := mul8 (a j) (mul8 b c);
      add8 (add8 (add8 (tm 0 x x) (tm 1 y y)) (tm 2 z z))
        (add8 (tm 3 x y) (add8 (tm 4 x z) (tm 5 y z)))
    let sing (a : Fin 6 → Fin 8) (p : Fin 8 × Fin 8 × Fin 8) : Bool :=
      let x := p.1;
      let y := p.2.1;
      let z := p.2.2;
      decide
        (qval a p = 0 ∧
          add8 (mul8 (a 3) y) (mul8 (a 4) z) = 0 ∧
            add8 (mul8 (a 3) x) (mul8 (a 5) z) = 0 ∧ add8 (mul8 (a 4) x) (mul8 (a 5) y) = 0)
    let smooth (f : BitVec 6) : Bool := qval (bc f) (bc f 5, bc f 4, bc f 3) != 0
    let pencils : Finset (BitVec 6 × BitVec 6) :=
      univ.filter (fun p ↦ 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < (p.1 ^^^ p.2))
    let reg (p : BitVec 6 × BitVec 6) : ℕ :=
      (smooth p.1).toNat + (smooth p.2).toNat + (smooth (p.1 ^^^ p.2)).toNat
    let good : Finset (BitVec 6 × BitVec 6) := pencils.filter (fun p ↦ reg p = 3)
    let base (p : BitVec 6 × BitVec 6) : Finset (Fin 73) :=
      univ.filter (fun i ↦ qval (bc p.1) (pt i) = 0 ∧ qval (bc p.2) (pt i) = 0)
    let frob (i : Fin 73) : Fin 73 :=
      let p := pt i;
      let y := mul8 p.2.1 p.2.1;
      let z := mul8 p.2.2 p.2.2;
      if p.1 = 1 then Fin.ofNat 73 (8 * y.val + z.val)
      else if p.2.1 = 1 then Fin.ofNat 73 (64 + z.val) else 72
    let coeffP (p : BitVec 6 × BitVec 6) (i : Fin 6) : Polynomial (ZMod 2) :=
      let b (x : BitVec 6) : ZMod 2 := if x.getLsbD i.val then 1 else 0;
      Polynomial.C (b p.1) + Polynomial.X * Polynomial.C (b p.2)
    let disc (p : BitVec 6 × BitVec 6) : Polynomial (ZMod 2) :=
      let v := coeffP p;
      v 0 * (v 5) ^ 2 + v 1 * (v 4) ^ 2 + v 2 * (v 3) ^ 2 + v 3 * v 4 * v 5
    (∀ (K : Type) [_f : Field K] [_ft : Fintype K],
        Fintype.card K = 8 →
          ∃ e : Fin 8 ≃ K,
            e 0 = 0 ∧
              e 1 = 1 ∧
                (∀ x y : Fin 8, e (add8 x y) = e x + e y ∧ e (mul8 x y) = e x * e y) ∧
                  e 2 ^ 3 = e 2 + 1) ∧
      Function.Injective pt ∧
        (∀ p : Fin 8 × Fin 8 × Fin 8,
            (p.1 = 1 ∨ p.1 = 0 ∧ (p.2.1 = 1 ∨ p.2.1 = 0 ∧ p.2.2 = 1)) ↔
              ∃ i : Fin 73, pt i = p) ∧
          (∀ i : Fin 73,
              let p := pt i;
              pt (frob i) = (mul8 p.1 p.1, mul8 p.2.1 p.2.1, mul8 p.2.2 p.2.2) ∧
                frob (frob (frob i)) = i ∧
                  (frob i = i ↔ p.1.val ≤ 1 ∧ p.2.1.val ≤ 1 ∧ p.2.2.val ≤ 1)) ∧
            (∀ f : BitVec 6,
                smooth f = false ↔ ∃ i : Fin 73, frob i = i ∧ sing (bc f) (pt i) = true) ∧
              ((univ : Finset (BitVec 6)).filter (fun f ↦ smooth f = true)).card = 28 ∧
                pencils.card = 651 ∧
                  (∀ i : Fin 4,
                      (pencils.filter (fun p ↦ reg p = i.val)).card =
                        (![105, 280, 210, 56] : Fin 4 → ℕ) i) ∧
                    ∃ tag : (BitVec 6 × BitVec 6) → Bool,
                      (good.filter (fun p ↦ tag p = true)).card = 28 ∧
                        (good.filter (fun p ↦ tag p = false)).card = 28 ∧
                          (∀ i : Fin 73,
                              frob i = i → (good.filter (fun p ↦ i ∈ base p)).card = 8) ∧
                            ∀ p ∈ good,
                              let extra :=
                                if tag p then (Polynomial.X : Polynomial (ZMod 2))
                                else Polynomial.X ^ 2;
                              disc p = Polynomial.X ^ 3 + extra + 1 ∧
                                (base p).card = 4 ∧
                                  (∃ i j : Fin 73,
                                      frob i = i ∧
                                        frob j ≠ j ∧ base p = {i, j, frob j, frob (frob j)}) ∧
                                    (((univ : Finset (Fin 8)).filter
                                            (fun t ↦
                                              ∃ i : Fin 73,
                                                sing (linear p t) (pt i) = true)).card =
                                        3) ∧
                                      ∀ t : Fin 8,
                                        (∃ i : Fin 73, sing (linear p t) (pt i) = true) ↔
                                          add8 (mul8 t (mul8 t t))
                                              (add8 (if tag p then t else mul8 t t) 1) =
                                            0 := by
  intro add8 mul8 bc pt linear qval sing smooth pencils reg good base frob coeffP disc
  refine ⟨identify, ?_, ?_, ?_, ?_, ?_, ?_, ?_, tag, ?_, ?_, rationalCount, ?_⟩
  · intro i j e;
    exact
      (by decide +kernel : ∀ i j : Fin 73, MetaMathlibExt.pt i = MetaMathlibExt.pt j → i = j)
        i j e
  · exact
      (by decide +kernel :
        ∀ p : Fin 8 × Fin 8 × Fin 8,
          (p.1 = 1 ∨ p.1 = 0 ∧ (p.2.1 = 1 ∨ p.2.1 = 0 ∧ p.2.2 = 1)) ↔
            ∃ i : Fin 73, MetaMathlibExt.pt i = p)
  · exact
      (by decide +kernel :
        ∀ i : Fin 73,
          let p := MetaMathlibExt.pt i;
          MetaMathlibExt.pt (MetaMathlibExt.frob i) =
              (MetaMathlibExt.mul8 p.1 p.1, MetaMathlibExt.mul8 p.2.1 p.2.1,
                MetaMathlibExt.mul8 p.2.2 p.2.2) ∧
            MetaMathlibExt.frob (MetaMathlibExt.frob (MetaMathlibExt.frob i)) = i ∧
              (MetaMathlibExt.frob i = i ↔ p.1.val ≤ 1 ∧ p.2.1.val ≤ 1 ∧ p.2.2.val ≤ 1))
  · exact
      (by decide +kernel :
        ∀ f : B,
          MetaMathlibExt.smooth f = false ↔
            ∃ i : Fin 73,
              MetaMathlibExt.frob i = i ∧
                MetaMathlibExt.sing (MetaMathlibExt.bc f) (MetaMathlibExt.pt i) = true)
  · exact
      (by decide +kernel :
        ((univ : Finset B).filter (fun f ↦ MetaMathlibExt.smooth f = true)).card = 28)
  · exact (by decide +kernel : MetaMathlibExt.pencils.card = 651)
  · exact
      (by decide +kernel :
        ∀ i : Fin 4,
          (MetaMathlibExt.pencils.filter (fun p ↦ MetaMathlibExt.reg p = i.val)).card =
            (![105, 280, 210, 56] : Fin 4 → ℕ) i)
  · exact (by decide +kernel : (MetaMathlibExt.good.filter (fun p ↦ tag p = true)).card = 28)
  · exact (by decide +kernel : (MetaMathlibExt.good.filter (fun p ↦ tag p = false)).card = 28)
  · intro p h z; have gh : p ∈ MetaMathlibExt.good := h; rw [cover] at gh;
    obtain ⟨j, _, rfl⟩ := mem_image.mp gh; exact ⟨discr j, dataP j⟩

end MetaMathlibExt
