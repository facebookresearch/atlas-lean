/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Lines and tritangent planes on diagonal cubic twists in characteristic seven
-/
namespace DiagonalCubicFrobenius
open Finset
private abbrev I :=
  Fin 27

private abbrev Q :=
  ZMod 7

private abbrev V :=
  Fin 4 → Q

private abbrev Tr :=
  I × I × I

private def ind (p i j : ℕ) : I :=
  ⟨(9 * p + 3 * i + j) % 27, by omega⟩

private def ab (i : I) : Fin 3 → ℕ :=
  ![i.val / 9, i.val / 3 % 3, i.val % 3]

private def ex (t : I) : Fin 4 → ℕ :=
  ![0, t.val / 9, t.val / 3 % 3, t.val % 3]

private def axes (k : ℕ) : Fin 4 → Fin 4 :=
  if k = 0 then ![0, 1, 2, 3] else if k = 1 then ![0, 2, 1, 3] else ![0, 3, 1, 2]

private def basis (l : I) : V × V :=
  let o := axes (ab l 0)
  (fun j => if j = o 0 then -(2 : Q) ^ (ab l 1) else if j = o 1 then 1 else 0, fun j =>
    if j = o 2 then -(2 : Q) ^ (ab l 2) else if j = o 3 then 1 else 0)

private def minor (l : I) (i j : Fin 4) : Q :=
  let p := basis l
  p.1 i * p.2 j - p.1 j * p.2 i

private def wedge (x y : I) : Q :=
  let a := minor x
  let b := minor y
  a 0 1 * b 2 3 - a 0 2 * b 1 3 + a 0 3 * b 1 2 + a 1 2 * b 0 3 - a 1 3 * b 0 2 +
    a 2 3 * b 0 1

private def step (t x : I) : I :=
  let l := ab x
  let o := axes (l 0)
  let d := ex t
  ind (l 0) ((l 1 + d (o 1) + 3 - d (o 0)) % 3) ((l 2 + d (o 3) + 3 - d (o 2)) % 3)

private def fixed (f : I → I) (x : Tr) : Bool :=
  let a := x.1
  let b := x.2.1
  let c := x.2.2
  let mem (z : I) := decide (z = a ∨ z = b ∨ z = c)
  mem (f a) && mem (f b) && mem (f c)

private lemma surface {K : Type*} [Field K] (a b c d h k x y : K) (e : a * h ^ 3 = -b)
    (f : c * k ^ 3 = -d) :
    a * (h * x) ^ 3 + b * x ^ 3 + c * (k * y) ^ 3 + d * y ^ 3 = 0 := by
  linear_combination x ^ 3 * e + y ^ 3 * f

private lemma galois {K : Type*} [Field K] (a b x : K) (h : a * x ^ 3 = -b) :
    a ^ 2 * x ^ 7 = x * b ^ 2 := by linear_combination x * (a * x ^ 3 - b) * h

private lemma invol {K : Type*} [Field K] (a b c d : K) :
    (a * d) ^ 2 = (c * b) ^ 2 ↔ a * d = c * b ∨ a * d = -(c * b) :=
  sq_eq_sq_iff_eq_or_eq_neg

private def tri (i : Fin 45) : Tr :=
  ![(0, 1, 2), (0, 3, 6), (0, 9, 18), (0, 13, 22), (0, 17, 26), (1, 4, 7), (1, 10, 21),
      (1, 14, 25), (1, 15, 20), (2, 5, 8), (2, 11, 24), (2, 12, 19), (2, 16, 23),
      (3, 4, 5), (3, 11, 20), (3, 12, 21), (3, 16, 25), (4, 9, 23), (4, 13, 24),
      (4, 17, 19), (5, 10, 26), (5, 14, 18), (5, 15, 22), (6, 7, 8), (6, 10, 19),
      (6, 14, 23), (6, 15, 24), (7, 11, 22), (7, 12, 26), (7, 16, 18), (8, 9, 25),
      (8, 13, 20), (8, 17, 21), (9, 10, 11), (9, 12, 15), (10, 13, 16), (11, 14, 17),
      (12, 13, 14), (15, 16, 17), (18, 19, 20), (18, 21, 24), (19, 22, 25), (20, 23, 26),
      (21, 22, 23), (24, 25, 26)]
    i

private def adj (i : I) : ℕ :=
  ![71705166, 36750485, 25762083, 36771953, 25830058, 71615772, 25740681, 71637330,
      36840164, 42245393, 69806690, 22169228, 69788300, 22107409, 42350690, 22221410,
      42378380, 69847313, 20529825, 39195732, 76327178, 29758730, 44607649, 74531412,
      103065684, 88687370, 59905185]
    i

private lemma incidence : ∀ i j : I, i ≠ j → (wedge i j = 0 ↔ (adj i).testBit j) := by
  decide +kernel

private lemma complete :
    ∀ a b c : I,
      a < b →
        b < c →
          ((adj a).testBit b ∧ (adj a).testBit c ∧ (adj b).testBit c ↔
            ∃ u : Fin 45, tri u = (a, b, c)) :=
  by intro a; fin_cases a <;> decide +kernel

private lemma distinct : ∀ a b : Fin 45, tri a = tri b → a = b := by decide +kernel

private def lc (t : I) : ℕ :=
  ((univ : Finset I).filter fun l => step t l = l).card

private def tc (t : I) : ℕ :=
  ((univ : Finset (Fin 45)).filter fun u => fixed (step t) (tri u)).card

private def num (l h : ℕ) : ℕ :=
  ((univ : Finset I).filter fun t => lc t = l ∧ tc t = h).card

private lemma stats :
    (∀ t l, step t (step t (step t l)) = l) ∧
      num 0 3 = 12 ∧ num 0 9 = 8 ∧ num 9 6 = 6 ∧ num 27 45 = 1 :=
  by decide +kernel

private lemma weights :
    ∀ t x : I,
      ∀ j : Fin 2,
        let o := axes (ab x 0)
        let a := ex t (o (if j = 0 then 0 else 2))
        let b := ex t (o (if j = 0 then 1 else 3))
        let k : Fin 3 := if j = 0 then 1 else 2
        (2 : Q) ^ (ab (step t x) k) * 3 ^ (2 * a) = (2 : Q) ^ (ab x k) * 3 ^ (2 * b) :=
  by decide +kernel

private lemma model :
    ∀ i : Fin 45,
      let (a, b, c) := tri i
      a < b ∧ b < c ∧ wedge a b = 0 ∧ wedge a c = 0 ∧ wedge b c = 0 :=
  by decide +kernel

private lemma triples (a b c : I) (ab : a < b) (bc : b < c) :
    wedge a b = 0 ∧ wedge a c = 0 ∧ wedge b c = 0 ↔ ∃ u : Fin 45, tri u = (a, b, c) := by
  rw [incidence a b ab.ne, incidence a c (ab.trans bc).ne, incidence b c bc.ne]
  exact complete a b c ab bc

/-- **Rational tritangent planes on diagonal cubic twists over seven.**
For $a,b,c\in\{0,1,2\}$ take the smooth cubic surface
$$X_0^3+3^aX_1^3+3^bX_2^3+3^cX_3^3=0\qquad\text{over }\mathbf F_7.$$
Count all 27 coefficient choices, not surfaces up to isomorphism. Twelve have no
rational line and three rational tritangent planes. Eight have no rational line
and nine such planes. Six have nine rational lines and six such planes. The
untwisted cubic has all 27 lines and all 45 tritangent planes rational. Every
other line or tritangent plane has residue degree three.

Write $e=(0,a,b,c)$. For each pairing of the coordinates, the lines are
$X_i=\alpha X_j$, $X_k=\beta X_l$, where $\alpha^3=-3^{e_j-e_i}$ and
$\beta^3=-3^{e_l-e_k}$. Rescale $Y_i=\theta^{e_i}X_i$ with $\theta^3=3$ to
obtain the Fermat lines. In these coordinates their slopes are $-2^h$ with
$h\in\mathbf Z/3$. For a twist, the seventh power advances the two exponents by
$e_j-e_i$ and $e_l-e_k$. The tangent plane along any one line depends on
$[S^2:T^2]$ in its two free coordinates $[S:T]$. The involution changes the sign
of one coordinate and has two rational fixed points over the line field, so each
line is hyperbolic there.

Two lines meet exactly when their Plücker vectors have zero exterior product.
Three distinct pairwise incident lines are coplanar: at a common point all lie in
the tangent plane. A plane section has degree three, so these triples give the
tritangent planes without duplication. Frobenius need only preserve a triple as
a set for the plane to be rational; it need not fix its three lines individually.

Source: K. Wickelgren, [Arizona Winter School: A¹-enumerative geometry](https://swc-math.github.io/aws/2019/2019WickelgrenNotes.pdf#page=2),
Example 2, pp. 2–3, Remark 5 and Definition 10, pp. 6–7. The Fermat lines and
Segre involution are inputs; the twist census and tritangent counts are derived here. -/
public theorem frobenius_line_types_of_diagonal_cubic_twists_over_seven :
    (∀ (K : Type) [Field K] (a b c d h k x y : K),
        a * h ^ 3 = -b →
          c * k ^ 3 = -d →
            a * (h * x) ^ 3 + b * x ^ 3 + c * (k * y) ^ 3 + d * y ^ 3 = 0) ∧
      (∀ (K : Type) [Field K] (a b x : K), a * x ^ 3 = -b → a ^ 2 * x ^ 7 = x * b ^ 2) ∧
        (∀ (K : Type) [Field K] (a b c d : K),
            (a * d) ^ 2 = (c * b) ^ 2 ↔ a * d = c * b ∨ a * d = -(c * b)) ∧
          let axes (k : ℕ) : Fin 4 → Fin 4 :=
            if k = 0 then ![0, 1, 2, 3]
            else if k = 1 then ![0, 2, 1, 3] else ![0, 3, 1, 2]
          let idx (l : Fin 27) : Fin 3 → ℕ := ![l.val / 9, l.val / 3 % 3, l.val % 3]
          let exp (t : Fin 27) : Fin 4 → ℕ := ![0, t.val / 9, t.val / 3 % 3, t.val % 3]
          let bas (l : Fin 27) : (Fin 4 → ZMod 7) × (Fin 4 → ZMod 7) :=
            let o := axes (idx l 0)
            (fun j => if j = o 0 then -2 ^ (idx l 1) else if j = o 1 then 1 else 0,
              fun j => if j = o 2 then -2 ^ (idx l 2) else if j = o 3 then 1 else 0)
          let m (l : Fin 27) (i j : Fin 4) :=
            let p := bas l
            p.1 i * p.2 j - p.1 j * p.2 i
          let h (i j : Fin 27) :=
            let a := m i
            let b := m j
            a 0 1 * b 2 3 - a 0 2 * b 1 3 + a 0 3 * b 1 2 + a 1 2 * b 0 3 -
                a 1 3 * b 0 2 +
              a 2 3 * b 0 1
          ∃ tri : Fin 45 → Fin 27 × Fin 27 × Fin 27,
            ∃ f : Fin 27 → Fin 27 → Fin 27,
              (∀ i j : Fin 45, tri i = tri j → i = j) ∧
                (∀ i : Fin 45,
                    let (a, b, c) := tri i
                    a < b ∧ b < c ∧ h a b = 0 ∧ h a c = 0 ∧ h b c = 0) ∧
                  (∀ a b c : Fin 27,
                      a < b →
                        b < c →
                          (h a b = 0 ∧ h a c = 0 ∧ h b c = 0 ↔ ∃ i, tri i = (a, b, c))) ∧
                    (∀ t l, f t (f t (f t l)) = l ∧ idx (f t l) 0 = idx l 0) ∧
                      (∀ t l,
                          ∀ j : Fin 2,
                            let o := axes (idx l 0)
                            let a := exp t (o (if j = 0 then 0 else 2))
                            let b := exp t (o (if j = 0 then 1 else 3))
                            let k : Fin 3 := if j = 0 then 1 else 2
                            (2 : ZMod 7) ^ (idx (f t l) k) * 3 ^ (2 * a) =
                              2 ^ (idx l k) * 3 ^ (2 * b)) ∧
                        let lines (t : Fin 27) :=
                          ((univ : Finset (Fin 27)).filter fun l => f t l = l).card
                        let planes (t : Fin 27) :=
                          ((univ : Finset (Fin 45)).filter fun i =>
                              let (a, b, c) := tri i
                              let mem (z : Fin 27) := decide (z = a ∨ z = b ∨ z = c)
                              mem (f t a) && mem (f t b) && mem (f t c)).card
                        let n (a b : ℕ) :=
                          ((univ : Finset (Fin 27)).filter fun t =>
                              lines t = a ∧ planes t = b).card
                        n 0 3 = 12 ∧
                          n 0 9 = 8 ∧
                            n 9 6 = 6 ∧ n 27 45 = 1 ∧ lines 0 = 27 ∧ planes 0 = 45 := by
  refine ⟨fun K _ => @surface K _, fun K _ => @galois K _, fun K _ => @invol K _, ?_⟩
  intro axes idx exp bas m h
  refine
    ⟨tri, step, distinct, model, triples, fun t l =>
      ⟨stats.1 t l, (by decide +kernel : ∀ t l, ab (step t l) 0 = ab l 0) t l⟩, weights,
      ?_⟩
  exact
    ⟨stats.2.1, stats.2.2.1, stats.2.2.2.1, stats.2.2.2.2, by decide +kernel, by
      decide +kernel⟩


end DiagonalCubicFrobenius
