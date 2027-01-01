/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Infinitesimal additive laws through total degree twenty-seven
-/
namespace TernaryFirstOrderLaws
open Finset Matrix
private abbrev T :=
  Fin 26

private abbrev I :=
  Fin 13

private abbrev K :=
  ZMod 3

private instance instTernaryPrime : Fact (Nat.Prime 3) :=
  ⟨by decide⟩

private def tag : T → I → ℕ :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
    ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 33],
    ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 33],
    ![2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 33, 34],
    ![0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 33, 35],
    ![0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 33, 35, 36],
    ![2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 33, 34, 35],
    ![0, 5, 6, 7, 8, 9, 10, 11, 12, 33, 35, 36, 38],
    ![0, 5, 6, 7, 8, 9, 10, 11, 12, 33, 35, 36, 39],
    ![2, 6, 7, 8, 9, 10, 11, 12, 33, 34, 35, 36, 99],
    ![0, 6, 7, 8, 9, 10, 11, 12, 33, 35, 36, 38, 41],
    ![0, 7, 8, 9, 10, 11, 12, 33, 35, 36, 38, 39, 42],
    ![2, 7, 8, 9, 10, 11, 12, 33, 34, 35, 36, 38, 99],
    ![0, 8, 9, 10, 11, 12, 33, 35, 36, 38, 39, 41, 44],
    ![0, 8, 9, 10, 11, 12, 33, 35, 36, 38, 39, 42, 45],
    ![8, 9, 10, 11, 12, 33, 34, 35, 36, 38, 39, 99, 102],
    ![0, 9, 10, 11, 12, 33, 35, 36, 38, 39, 41, 44, 47],
    ![0, 10, 11, 12, 33, 35, 36, 38, 39, 41, 42, 45, 48],
    ![2, 10, 11, 12, 33, 34, 35, 36, 38, 39, 41, 99, 105],
    ![0, 11, 12, 33, 35, 36, 38, 39, 41, 42, 44, 47, 50],
    ![0, 11, 12, 33, 35, 36, 38, 39, 41, 42, 45, 48, 51],
    ![2, 12, 33, 34, 35, 36, 38, 39, 41, 42, 99, 105, 108],
    ![0, 12, 33, 35, 36, 38, 39, 41, 42, 44, 47, 50, 53],
    ![0, 33, 35, 36, 38, 39, 41, 42, 44, 45, 48, 51, 54],
    ![8, 33, 34, 35, 36, 38, 39, 41, 42, 44, 99, 102, 105]]

private def codes : T → I → ℕ :=
  ![![1, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683, 59049, 177147, 531441],
    ![1, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683, 59049, 177147, 531441],
    ![1, 1062882, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683, 59049, 177147],
    ![1, 1062884, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683, 59049, 177147],
    ![1062882, 1417176, 1, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683, 59049],
    ![1, 354294, 531443, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683, 59049],
    ![1, 118100, 1062883, 177149, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683],
    ![354294, 472392, 1, 708588, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683],
    ![1, 39366, 531441, 59049, 354294, 3, 9, 27, 81, 243, 729, 2187, 6561],
    ![1, 39368, 1062882, 59049, 354294, 3, 9, 27, 81, 243, 729, 2187, 6561],
    ![39366, 52488, 1, 59049, 354294, 1062882, 3, 9, 27, 81, 243, 729, 2187],
    ![1, 13122, 531442, 19684, 118098, 177147, 3, 9, 27, 81, 243, 729, 2187],
    ![1, 4376, 1062884, 6562, 39368, 354294, 59049, 3, 9, 27, 81, 243, 729],
    ![13122, 17496, 1, 32805, 131220, 1062884, 177147, 3, 9, 27, 81, 243, 729],
    ![1, 1458, 531443, 2189, 13122, 177148, 19684, 118098, 3, 9, 27, 81, 243],
    ![1, 1460, 1062883, 2189, 13123, 354296, 19684, 118100, 3, 9, 27, 81, 243],
    ![1458, 1944, 1062882, 2916, 13851, 1417176, 21141, 119556, 1, 3, 9, 27, 81],
    ![1, 486, 531441, 729, 4374, 177147, 6561, 39366, 59051, 3, 9, 27, 81],
    ![1, 164, 1062882, 243, 1458, 354294, 2187, 13122, 118099, 19685, 3, 9, 27],
    ![486, 648, 1, 729, 4374, 354294, 6561, 39366, 531443, 59292, 3, 9, 27],
    ![1, 54, 531442, 82, 486, 177147, 729, 4374, 59051, 6563, 39366, 3, 9],
    ![1, 56, 1062884, 82, 488, 354294, 729, 4374, 118099, 6563, 39367, 3, 9],
    ![54, 72, 1, 135, 540, 118100, 729, 4374, 1062883, 6588, 39393, 177149, 3],
    ![1, 18, 531443, 29, 162, 177148, 244, 1458, 59051, 2189, 13122, 19684, 3],
    ![1, 8, 1062883, 11, 55, 354296, 82, 488, 118099, 731, 4375, 39368, 6562],
    ![18, 24, 354294, 36, 171, 472392, 261, 1476, 1, 2196, 13131, 708588, 19701]]

private def pivot : T → I :=
  ![0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 0, 0, 2, 0, 0, 8, 0, 0, 2, 0, 0, 2, 0, 0, 8]

private def gcdB : T → ℕ :=
  ![2, 3, 2, 5, 1, 7, 2, 3, 1, 11, 1, 13, 1, 1, 2, 17, 1, 19, 1, 1, 1, 23, 1, 5, 1, 3]

private def degree (t : T) : ℕ :=
  t.val + 2

private def ix (n a : ℕ) : I :=
  ⟨(min a (n - a) - 1) % 13, by omega⟩

private def canon (t : T) (i : I) : K :=
  if i.val < degree t / 2 then ((Nat.choose (degree t) (i.val + 1) / gcdB t : ℕ) : K)
  else 0

private def v (t : T) (i : I) : K :=
  canon t i / canon t (pivot t)

private def co (x : I → K) (n a : ℕ) : K :=
  x (ix n a)

private def good (t : T) (x : I → K) : Prop :=
  (∀ i : I, degree t / 2 ≤ i.val → x i = 0) ∧
    ∀ a b : Fin 28,
      0 < a.val →
        0 < b.val →
          a.val + b.val < degree t →
            (Nat.choose (a.val + b.val) a.val : K) * co x (degree t) (a.val + b.val) =
              (Nat.choose (degree t - a.val) b.val : K) * co x (degree t) a.val

private instance instCocycleTest (t : T) (x : I → K) : Decidable (good t x) := by
  unfold good; infer_instance

private def codeIx (b : ℕ) : I :=
  ⟨b % 13, by omega⟩

private def entry (n z : ℕ) (j : I) : K :=
  let a := z / 32
  let b := z % 32
  if a = 0 then if j = codeIx b then 1 else 0
  else
    (if j = ix n (a + b) then (Nat.choose (a + b) a : K) else 0) -
      (if j = ix n a then (Nat.choose (n - a) b : K) else 0)

private def mat (t : T) : Matrix I I K := fun i j => entry (degree t) (tag t i) j

private lemma dot (n z : ℕ) (x : I → K) :
    ∑ j : I, entry n z j * x j =
      if z / 32 = 0 then x (codeIx (z % 32))
      else
        (Nat.choose (z / 32 + z % 32) (z / 32) : K) * x (ix n (z / 32 + z % 32)) -
          (Nat.choose (n - z / 32) (z % 32) : K) * x (ix n (z / 32)) :=
  by by_cases h : z / 32 = 0 <;> simp [entry, h, ite_mul, sub_mul, sum_sub_distrib]

private def inv (t : T) : Matrix I I K := fun i j => (codes t i / 3 ^ j.val % 3 : ℕ)

private lemma invOK (t : T) : inv t * mat t = 1 := by
  ext i j
  change ∑ k : I, inv t i k * mat t k j = (if i = j then 1 else 0)
  exact
    (by decide +kernel :
        ∀ t : T, ∀ i j : I, ∑ k : I, inv t i k * mat t k j = (if i = j then 1 else 0))
      t i j

private lemma tickets :
    (∀ t : T, tag t 0 = (pivot t).val ∧ v t (pivot t) = 1) ∧
      (∀ t : T, good t (v t)) ∧
        ∀ t : T,
          ∀ i : I,
            i ≠ 0 →
              let z := tag t i
              let a := z / 32
              let b := z % 32
              if a = 0 then degree t / 2 ≤ b ∧ b < 13 else 0 < b ∧ a + b < degree t := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩; intro t
  fin_cases t <;> decide +kernel

private lemma coord (t : T) (x : I → K) (h : good t x) (i : I) :
    (mat t *ᵥ x) i = if i = 0 then x (pivot t) else 0 := by
  change ∑ j : I, entry (degree t) (tag t i) j * x j = _
  rw [dot]; by_cases hi : i = 0
  · subst i; rw [(tickets.1 t).1]
    have bd : (pivot t).val < 32 := by have : (pivot t).val < 13 := (pivot t).isLt; omega
    simp [Nat.div_eq_of_lt bd, Nat.mod_eq_of_lt bd, codeIx,
      Nat.mod_eq_of_lt (pivot t).isLt]
  · simp only [hi, ↓reduceIte]; let z := tag t i; let a := z / 32; let b := z % 32
    have u := tickets.2.2 t i hi
    change (if a = 0 then degree t / 2 ≤ b ∧ b < 13 else 0 < b ∧ a + b < degree t) at u
    change
      (if a = 0 then x (codeIx b)
        else
          (Nat.choose (a + b) a : K) * x (ix (degree t) (a + b)) -
            (Nat.choose (degree t - a) b : K) * x (ix (degree t) a)) =
        0
    by_cases ha : a = 0
    · simp only [ha, ↓reduceIte] at u ⊢
      exact h.1 _ (by simpa [codeIx, Nat.mod_eq_of_lt u.2] using u.1)
    · simp only [ha, ↓reduceIte] at u ⊢
      let aa : Fin 28 := ⟨a, by have := t.isLt; unfold degree at u; omega⟩
      let bb : Fin 28 := ⟨b, by have := t.isLt; unfold degree at u; omega⟩
      exact sub_eq_zero.mpr (h.2 aa bb (by dsimp [aa]; omega) u.1 u.2)

private lemma law (t : T) (x : I → K) : good t x ↔ ∀ i, x i = x (pivot t) * v t i := by
  constructor
  · intro h
    have e : mat t *ᵥ x = x (pivot t) • (mat t *ᵥ v t) := by
      ext i
      change (mat t *ᵥ x) i = x (pivot t) * (mat t *ᵥ v t) i
      rw [coord t x h, coord t (v t) (tickets.2.1 t)]
      by_cases hi : i = 0 <;> simp [hi, (tickets.1 t).2]
    have f := congrArg (fun y => inv t *ᵥ y) e
    simp only [mulVec_smul, Matrix.mulVec_mulVec, invOK, one_mulVec] at f
    exact fun i => congrFun f i
  · intro eq; obtain ⟨z, p⟩ := tickets.2.1 t
    refine ⟨fun i hi => by rw [eq i, z i hi, mul_zero], ?_⟩; intro a b ha hb hc
    unfold co at *; rw [eq, eq (ix (degree t) a.val)]
    linear_combination x (pivot t) * p a b ha hb hc

private abbrev All :=
  { x : T → I → K // ∀ t, good t (x t) }

private def coeffEq : All ≃ (T → K)
    where
  toFun x := fun t => x.val t (pivot t)
  invFun
    s :=
    ⟨fun t i => s t * v t i, fun t =>
      (law t _).mpr (fun i => by dsimp only; rw [(tickets.1 t).2, mul_one])⟩
  left_inv x := by apply Subtype.ext; funext t i; exact ((law t _).mp (x.2 t) i).symm
  right_inv
    s := by funext t; change s t * v t (pivot t) = s t; rw [(tickets.1 t).2, mul_one]

private def raw (t : T) (i : I) : K :=
  if i.val < degree t / 2 then (Nat.choose (degree t) (i.val + 1) : K) else 0

private def ex : Fin 3 → T :=
  ![1, 7, 25]

private def rest : Fin 23 → T :=
  ![0, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]

private def exceptIdx (t : T) : Fin 3 :=
  if t = 1 then 0 else if t = 7 then 1 else 2

private def isEx (t : T) : Bool :=
  decide (t = 1 ∨ t = 7 ∨ t = 25)

private def otherIdx (t : T) : Fin 23 :=
  ⟨(if t.val < 1 then t.val else if t.val < 7 then t.val - 1 else t.val - 2) % 23, by
    omega⟩

private lemma splitData :
    (∀ j : Fin 3, isEx (ex j) = true ∧ exceptIdx (ex j) = j) ∧
      (∀ j : Fin 23, isEx (rest j) = false ∧ otherIdx (rest j) = j) ∧
        (∀ t : T, if isEx t then ex (exceptIdx t) = t else rest (otherIdx t) = t) ∧
          (∀ t : T, (raw t (pivot t) = 0 ↔ isEx t = true)) ∧
            (∀ t i, raw t i = raw t (pivot t) * v t i) ∧
              ∀ t : T,
                gcdB t =
                  (((range (degree t - 1)).gcd fun i => Nat.choose (degree t) (i + 1))) := by
  refine
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by
      decide +kernel, ?_⟩
  decide +kernel

private def splitEq : (T → K) ≃ ((Fin 3 → K) × (Fin 23 → K))
    where
  toFun x := (fun j => x (ex j), fun j => x (rest j))
  invFun y := fun t => if isEx t then y.1 (exceptIdx t) else y.2 (otherIdx t)
  left_inv
    x := by
    funext t
    change (if isEx t then x (ex (exceptIdx t)) else x (rest (otherIdx t))) = x t
    have e := splitData.2.2.1 t; split_ifs at e ⊢ <;> rw [e]
  right_inv
    y := by
    apply Prod.ext <;> funext j
    · simp only [(splitData.1 j).1, (splitData.1 j).2, ↓reduceIte]
    · simp only [(splitData.2.1 j).1, (splitData.2.1 j).2, Bool.false_eq_true, ↓reduceIte]

private def changeable (a b : All) : Prop :=
  ∃ g : T → K, ∀ t i, b.val t i = a.val t i + g t * raw t i

private lemma classes (a b : All) :
    changeable a b ↔ (splitEq (coeffEq a)).1 = (splitEq (coeffEq b)).1 := by
  constructor
  · rintro ⟨g, h⟩; funext j
    change a.val (ex j) (pivot (ex j)) = b.val (ex j) (pivot (ex j))
    rw [h, (splitData.2.2.2.1 _).mpr (splitData.1 j).1, mul_zero, add_zero]
  · intro h; refine ⟨fun t => (coeffEq b t - coeffEq a t) / raw t (pivot t), ?_⟩
    intro t i
    have z :
      coeffEq b t =
        coeffEq a t + ((coeffEq b t - coeffEq a t) / raw t (pivot t)) * raw t (pivot t) := by
      by_cases he : raw t (pivot t) = 0
      · have ht : isEx t = true := (splitData.2.2.2.1 t).mp he
        have q := splitData.2.2.1 t; simp only [ht, ↓reduceIte] at q
        have e := congrFun h (exceptIdx t)
        change coeffEq a (ex (exceptIdx t)) = coeffEq b (ex (exceptIdx t)) at e
        rw [q] at e; rw [he, mul_zero, add_zero]; exact e.symm
      · field_simp; ring
    have ea := (law t _).mp (a.2 t) i; have eb := (law t _).mp (b.2 t) i
    change a.val t i = coeffEq a t * v t i at ea
    change b.val t i = coeffEq b t * v t i at eb
    rw [ea, eb, splitData.2.2.2.2.1 t i]; linear_combination v t i * z

private def separate :=
  coeffEq.trans splitEq

private def fixedClass (a : Fin 3 → K) : (Fin 23 → K) ≃ { x : All // (separate x).1 = a }
    where
  toFun b := ⟨separate.symm (a, b), by rw [Equiv.apply_symm_apply]⟩
  invFun x := (separate x.val).2
  left_inv
    b := by change (separate (separate.symm (a, b))).2 = b; rw [Equiv.apply_symm_apply]
  right_inv
    x := by
    apply Subtype.ext; apply separate.injective
    change separate (separate.symm (a, (separate x.val).2)) = separate x.val
    rw [Equiv.apply_symm_apply]; exact Prod.ext x.2.symm rfl

private lemma total :
    Nat.card All = 3 ^ 26 ∧
      (∀ a : Fin 3 → K, Nat.card { x : All // (separate x).1 = a } = 3 ^ 23) ∧
        Nat.card (Fin 3 → K) = 27 := by
  refine
      ⟨(Nat.card_congr coeffEq).trans ?_, fun a =>
        (Nat.card_congr (fixedClass a).symm).trans ?_, ?_⟩ <;>
    simp [Nat.card_eq_fintype_card, ZMod.card]

/-- **Symmetric additive cocycles through degree twenty-seven.**
Over $R=\mathbf F_3[\epsilon]/(\epsilon^2)$ discard terms of total degree greater
than $27$. Take the coefficients of $P$ and $g$ in $\mathbf F_3$, reducing modulo
$\epsilon$. Consider $F(X,Y)=X+Y+\epsilon P(X,Y)$, where $P$ is symmetric and
vanishes on each axis. Exactly $3^{26}$ such laws are associative. The strict
changes $X\mapsto X+\epsilon g(X)$, with $g$ supported in degrees two through
$27$, partition these laws into $27$ classes of $3^{23}$ laws each.
Three coefficients, in degrees $3,9,27$, distinguish the classes.

In degree $n$, the coefficient $b_a$ of $X^aY^{n-a}$ satisfies $b_a=b_{n-a}$.
The square-zero identity turns associativity into
$P(X,Y)+P(X+Y,Z)=P(Y,Z)+P(X,Y+Z)$. At $X^aY^bZ^c$, with $a,b,c>0$ and $a+b+c=n$,
this is $\binom{a+b}{a}b_{a+b}=\binom{b+c}{b}b_a$. These equations have exactly
one free scalar in each degree. A generator is obtained from
$(X+Y)^n-X^n-Y^n$ by dividing in the integers by the gcd of its mixed coefficients
and then reducing modulo three. A coordinate change adds a multiple of the
unscaled polynomial, which vanishes exactly in degrees $3,9,27$ in the stated
range. Division by three is never performed in the residue field.

Source: posed as an exercise in V. Stojanoska, [Problems about formal groups and cohomology theories](https://swc-math.github.io/aws/2019/2019StojanoskaProblems.pdf#page=2),
Problem 6(c), p. 2, with the axioms on p. 1. The exercise supplies the square-zero
coordinate change. The finite classification and the coefficient ranks are derived here.
-/
public theorem symmetric_additive_cocycle_classes_through_degree_twenty_seven :
    let n (t : Fin 26) := t.val + 2
    let slot (k a : ℕ) : Fin 13 := ⟨(min a (k - a) - 1) % 13, by omega⟩
    let coc (t : Fin 26) (x : Fin 13 → ZMod 3) : Prop :=
      (∀ i : Fin 13, n t / 2 ≤ i.val → x i = 0) ∧
        ∀ a b : Fin 28,
          0 < a.val →
            0 < b.val →
              a.val + b.val < n t →
                (Nat.choose (a.val + b.val) a.val : ZMod 3) *
                    x (slot (n t) (a.val + b.val)) =
                  (Nat.choose (n t - a.val) b.val : ZMod 3) * x (slot (n t) a.val)
    let L := { x : Fin 26 → Fin 13 → ZMod 3 // ∀ t, coc t (x t) }
    let raw (t : Fin 26) (i : Fin 13) : ZMod 3 :=
      if i.val < n t / 2 then (Nat.choose (n t) (i.val + 1) : ZMod 3) else 0
    ∃ p : Fin 26 → Fin 13,
      ∃ base : Fin 26 → Fin 13 → ZMod 3,
        ∃ d : Fin 26 → ℕ,
          ∃ e : L ≃ ((Fin 3 → ZMod 3) × (Fin 23 → ZMod 3)),
            (∀ t, d t = ((range (n t - 1)).gcd fun i => Nat.choose (n t) (i + 1))) ∧
              (∀ t i,
                  let c (j : Fin 13) : ZMod 3 :=
                    if j.val < n t / 2 then
                      ((Nat.choose (n t) (j.val + 1) / d t : ℕ) : ZMod 3)
                    else 0
                  base t i * c (p t) = c i ∧ c (p t) ≠ 0) ∧
                (∀ t, base t (p t) = 1) ∧
                  (∀ t x, coc t x ↔ ∀ i, x i = x (p t) * base t i) ∧
                    (∀ a : L,
                        ∀ j : Fin 3,
                          (e a).1 j = a.val (![1, 7, 25] j) (p (![1, 7, 25] j))) ∧
                      (∀ a b : L,
                          (∃ g : Fin 26 → ZMod 3,
                              ∀ t i, b.val t i = a.val t i + g t * raw t i) ↔
                            (e a).1 = (e b).1) ∧
                        Nat.card L = 3 ^ 26 ∧
                          (∀ a : Fin 3 → ZMod 3,
                              Nat.card { x : L // (e x).1 = a } = 3 ^ 23) ∧
                            Nat.card (Fin 3 → ZMod 3) = 27 := by
  intro n slot coc L raw
  exact
    ⟨pivot, v, gcdB, separate, splitData.2.2.2.2.2,
      (by decide +kernel :
        ∀ t i, v t i * canon t (pivot t) = canon t i ∧ canon t (pivot t) ≠ 0),
      fun t => (tickets.1 t).2, law, fun _ _ => rfl, classes, total⟩


end TernaryFirstOrderLaws
