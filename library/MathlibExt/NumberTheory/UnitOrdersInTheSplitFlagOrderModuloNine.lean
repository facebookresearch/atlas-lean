/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # A split quaternion flag order at level nine -/

namespace MetaMathlibExt
set_option maxRecDepth 65536
open Finset
private abbrev R :=
  ZMod 9

private abbrev V :=
  R × R × R × R

private def one : V :=
  (1, 0, 0, 1)

private def w : V :=
  (0, 1, 1, 0)

private def mul (x y : V) : V :=
  (x.1 * y.1 + 3 * x.2.1 * y.2.2.1, x.1 * y.2.1 + x.2.1 * y.2.2.2,
    x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1, 3 * x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)

private def det (x : V) :=
  x.1 * x.2.2.2 - 3 * x.2.1 * x.2.2.1

private def good (x : V) :=
  x.1.val % 3 ≠ 0 ∧ x.2.2.2.val % 3 ≠ 0

private abbrev rad (x : V) :=
  x.1.val % 3 = 0 ∧ x.2.2.2.val % 3 = 0

private def unit (x : V) :=
  ∃ y : V, mul x y = one ∧ mul y x = one

private def inv (x : V) : V :=
  let d := (det x) ^ 5;
  (d * x.2.2.2, -d * x.2.1, -d * x.2.2.1, d * x.1)

private theorem detM (x y : V) : det (mul x y) = det x * det y := by
  unfold det mul; dsimp
  ring

private theorem uiff (x : V) : unit x ↔ good x := by
  constructor
  · rintro ⟨y, h, _⟩; have d := congrArg det h; rw [detM] at d
    exact
      (by decide +kernel :
          ∀ x : V, (∃ t : R, det x * t = 1) → x.1.val % 3 ≠ 0 ∧ x.2.2.2.val % 3 ≠ 0)
        x ⟨det y, d⟩
  · intro h;
    exact
      ⟨inv x,
        (by decide +kernel :
            ∀ x : V,
              (x.1.val % 3 ≠ 0 ∧ x.2.2.2.val % 3 ≠ 0) →
                mul x (inv x) = one ∧ mul (inv x) x = one)
          x h⟩

private theorem jiff (x : V) : rad x ↔ ∀ y : V, unit (one - mul y x) := by
  constructor
  · rintro ⟨ha, hd⟩ y; rw [uiff];
    have step : (∀ a b c : R, a.val % 3 = 0 → (1 - (b * a + 3 * c)).val % 3 ≠ 0) := by
      decide +kernel
    exact
      ⟨by simpa [one, mul, mul_assoc] using step _ y.1 (y.2.1 * x.2.2.1) ha, by
        simpa [one, mul, mul_assoc, add_comm] using step _ y.2.2.2 (y.2.2.1 * x.2.1) hd⟩
  · intro h; let y : V := (x.1 ^ 5, 0, 0, x.2.2.2 ^ 5); have z := (uiff _).mp (h y);
    exact
      (by unfold good rad; decide +kernel :
          ∀ x : V, good (one - mul (x.1 ^ 5, 0, 0, x.2.2.2 ^ 5) x) → rad x)
        x z

private def pw (x : V) (n : ℕ) : V :=
  Nat.rec one (fun _ t ↦ mul t x) n

private abbrev rangeP (k : Fin 5) (x : V) :=
  ![True, rad x,
      x.1.val % 3 = 0 ∧ x.2.1.val % 3 = 0 ∧ x.2.2.1.val % 3 = 0 ∧ x.2.2.2.val % 3 = 0,
      x.1 = 0 ∧ x.2.2.2 = 0 ∧ x.2.1.val % 3 = 0 ∧ x.2.2.1.val % 3 = 0, x = (0 : V)]
    k

private def pre (k : Fin 5) (x : V) : V :=
  let h (v : R) : R := ((v.val / 3 : ℕ) : R);
  ![x, (x.2.2.1, h x.2.2.2, h x.1, x.2.1), (h x.1, h x.2.1, h x.2.2.1, h x.2.2.2),
      (h x.2.2.1, 0, 0, h x.2.1), 0]
    k

private def flip (x : V) : V :=
  (x.2.2.2, x.2.2.1, x.2.1, x.1)

private theorem rc1 : ∀ k : Fin 5, ∀ y : V, rangeP k (mul (pw w k.val) y) := by
  intro k
  fin_cases k <;> dsimp [rangeP, rad] <;> decide +kernel

private theorem rc2 : ∀ k : Fin 5, ∀ y : V, rangeP k y → mul (pw w k.val) (pre k y) = y := by
  intro k; fin_cases k <;> dsimp [rangeP, rad] <;> decide +kernel

private theorem rangeCert (k : Fin 5) (x : V) : (∃ y, mul (pw w k.val) y = x) ↔ rangeP k x := by
  constructor
  · rintro ⟨y, rfl⟩; exact rc1 k y
  · intro hy; exact ⟨pre k x, rc2 k x hy⟩

private theorem rangeLR (k : Fin 5) :
    Set.range (mul (pw w k.val)) = Set.range (fun x ↦ mul x (pw w k.val)) := by
  have eq (z : V) :
    mul (pw w k.val) z = mul (if k.val % 2 = 1 then flip z else z) (pw w k.val) := by
    fin_cases k <;> rcases z with ⟨a, b, c, d⟩ <;> simp [pw, one, w, mul, flip] <;>
        ring_nf <;>
      norm_num
  ext z; constructor
  · rintro ⟨y, rfl⟩; exact ⟨_, (eq y).symm⟩
  · rintro ⟨y, rfl⟩; refine ⟨if k.val % 2 = 1 then flip y else y, ?_⟩; rw [eq];
    split_ifs <;> rfl

private def orderN (x : V) :=
  ((List.range' 1 18).find? (fun k ↦ pw x k = one)).getD 0

private def census (p : V → Bool) :=
  ((List.finRange 6).map fun i ↦
    (univ.filter (fun x : V ↦ p x ∧ orderN x = (![1, 2, 3, 6, 9, 18] i : ℕ))).card)

private def unitsB (x : V) : Bool :=
  decide (x.1.val % 3 ≠ 0 ∧ x.2.2.2.val % 3 ≠ 0)

private def princB (x : V) : Bool :=
  decide (x.1.val % 3 = 1 ∧ x.2.2.2.val % 3 = 1)

private def seek (x y : V) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if y = one then n else seek x (mul y x) (n + 1) k

private theorem seekEq (x : V) (n k : ℕ) :
    seek x (pw x n) n k = ((List.range' n k).find? (fun j ↦ pw x j = one)).getD 0 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [seek, List.range'_succ, List.find?_cons]; by_cases h : pw x n = one
    · simp [h]
    · simp only [ite_eq_right h, decide_eq_false h]
      rw [← show pw x (n + 1) = mul (pw x n) x from rfl]; exact ih (n + 1)

private def first (x : V) :=
  seek x x 1 18

private theorem firstEq : first = orderN := by
  funext x; unfold first orderN;
  have e : pw x 1 = x := by rcases x with ⟨a, b, c, d⟩; simp [pw, mul, one]
  exact (congrArg (fun y ↦ seek x y 1 18) e.symm).trans (seekEq _ _ _)

private def hist (o : V → ℕ) (u : V → Bool) :=
  (List.finRange 6).map fun i ↦
    (univ.filter (fun x : V ↦ u x ∧ o x = (![1, 2, 3, 6, 9, 18] i : ℕ))).card

private theorem arithmetic :
    (univ.filter (fun x ↦ unitsB x = true)).card = 2916 ∧
      hist first unitsB = [1, 163, 242, 1538, 486, 486] ∧
        hist first princB = [1, 0, 242, 0, 486, 0] ∧
          (∀ x : V, unitsB x → first x ∈ ([1, 2, 3, 6, 9, 18] : List ℕ)) :=
  by unfold hist; decide +kernel

private def layerB (k : Fin 5) (x : V) : Bool :=
  ![true, decide (rad x),
      decide
        (x.1.val % 3 = 0 ∧ x.2.1.val % 3 = 0 ∧ x.2.2.1.val % 3 = 0 ∧ x.2.2.2.val % 3 = 0),
      decide (x.1 = 0 ∧ x.2.2.2 = 0 ∧ x.2.1.val % 3 = 0 ∧ x.2.2.1.val % 3 = 0),
      decide (x = 0)]
    k

private def layer (k : Fin 5) :=
  univ.filter fun x : V ↦ layerB k x = true

private theorem sizesNum : ∀ k : Fin 5, (layer k).card = (![6561, 729, 81, 9, 1] k : ℕ) := by
  decide +kernel

private theorem sizes (k : Fin 5) :
    (Set.range (mul (pw w k.val))).ncard = ![6561, 729, 81, 9, 1] k := by
  have eq : Set.range (mul (pw w k.val)) = ↑(layer k) := by
    ext z
    change (∃ y, mul (pw w k.val) y = z) ↔ z ∈ layer k; rw [rangeCert];
    fin_cases k <;> simp [layer, layerB, rangeP]
  rw [eq, Set.ncard_coe_finset]; exact sizesNum k

private theorem assocM (x y z : V) : mul (mul x y) z = mul x (mul y z) := by
  rcases x with ⟨a, b, c, d⟩; rcases y with ⟨e, f, g, h⟩; rcases z with ⟨i, j, k, l⟩;
  simp only [mul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring⟩

/-- **Unit orders in the split flag order modulo nine**

Write $O=\bigl\{\begin{pmatrix}a&b\\3c&d\end{pmatrix}:a,b,c,d\in\mathbb Z\bigr\}$.
In $O/9O$ each of $a,b,c,d$ is retained modulo nine. A unit is characterized by
$3\nmid ad$. The radical $J$ has $3\mid a,d$, with quotient
$\mathbb F_3\times\mathbb F_3$ on the two diagonal coordinates. It is generated on both
sides by $s=\begin{pmatrix}0&1\\3&0\end{pmatrix}$, with $s^2=3$. The sizes of
$O/9O,J,J^2,J^3,J^4$ are $6561,729,81,9,1$. Of 2916 units, the orders $1,2,3,6,9,18$
occur $1,163,242,1538,486,486$ times. No other order occurs; in $1+J$ the counts for
these same orders are $1,0,242,0,486,0$.

Source: John Voight, [Quaternion Algebras](https://jvoight.github.io/quat-book.pdf#page=357),
Example 21.3.5 and (21.3.6), p. 337. The computations here are for the finite quotient. -/
public theorem unit_orders_in_the_split_flag_order_modulo_nine :
    let V := ZMod 9 × ZMod 9 × ZMod 9 × ZMod 9
    let e : V := (1, 0, 0, 1);
    let s : V := (0, 1, 1, 0)
    let m (x y : V) : V :=
      (x.1 * y.1 + 3 * x.2.1 * y.2.2.1, x.1 * y.2.1 + x.2.1 * y.2.2.2,
        x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1, 3 * x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)
    let u (x : V) := ∃ y : V, m x y = e ∧ m y x = e
    let good (x : V) : Bool := decide (x.1.val % 3 ≠ 0 ∧ x.2.2.2.val % 3 ≠ 0)
    let principal (x : V) : Bool := decide (x.1.val % 3 = 1 ∧ x.2.2.2.val % 3 = 1)
    let p (x : V) (n : ℕ) := Nat.rec e (fun _ y ↦ m y x) n
    let n (x : V) := ((List.range' 1 18).find? (fun j ↦ p x j = e)).getD 0
    let h (f : V → Bool) :=
      (List.finRange 6).map fun i ↦
        (univ.filter (fun x : V ↦ f x ∧ n x = (![1, 2, 3, 6, 9, 18] i : ℕ))).card
    (∀ x y z, m (m x y) z = m x (m y z)) ∧
      (∀ x, u x ↔ x.1.val % 3 ≠ 0 ∧ x.2.2.2.val % 3 ≠ 0) ∧
        (∀ x, (x.1.val % 3 = 0 ∧ x.2.2.2.val % 3 = 0) ↔ ∀ y, u (e - m y x)) ∧
          (∀ x, (x.1.val % 3 = 0 ∧ x.2.2.2.val % 3 = 0) ↔ ∃ y, m s y = x) ∧
            m s s = (3, 0, 0, 3) ∧
              (∀ k : Fin 5,
                  Set.range (m (p s k.val)) = Set.range (fun y ↦ m y (p s k.val)) ∧
                    (Set.range (m (p s k.val))).ncard = ![6561, 729, 81, 9, 1] k) ∧
                (univ.filter (fun x ↦ good x = true)).card = 2916 ∧
                  h good = [1, 163, 242, 1538, 486, 486] ∧
                    h principal = [1, 0, 242, 0, 486, 0] ∧
                      ∀ x, good x → n x ∈ ([1, 2, 3, 6, 9, 18] : List ℕ) := by
  intro v e s m u good principal p n h
  have e1 : pw w 1 = w := by decide +kernel
  refine ⟨assocM, uiff, jiff, ?_, by decide +kernel, ?_, ?_⟩
  · intro x; have z := rangeCert 1 x; change (∃ y, mul (pw w 1) y = x) ↔ rad x at z;
    rw [e1] at z; exact z.symm
  · intro k; change Set.range (mul (pw w k.val)) = _ ∧ _; exact ⟨rangeLR k, sizes k⟩
  · have a := arithmetic; rw [firstEq] at a; exact a

end MetaMathlibExt
