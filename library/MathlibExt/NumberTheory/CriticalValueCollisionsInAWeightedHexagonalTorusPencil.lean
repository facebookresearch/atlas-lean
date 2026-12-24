/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

/-!
# Singular fibers of a hexagonal Laurent pencil
-/
namespace HexagonalTorusCollisions
open Matrix Finset Polynomial
variable {R : Type*} [Field R]
private def f (x y : R) : R :=
  x + x⁻¹ + 2 * (y + y⁻¹) + 3 * (x * y + (x * y)⁻¹)

private def dx (x y : R) : R :=
  x - x⁻¹ + 3 * (x * y - (x * y)⁻¹)

private def dy (x y : R) : R :=
  2 * (y - y⁻¹) + 3 * (x * y - (x * y)⁻¹)

private def hes (x y : R) : R :=
  let a := x + x⁻¹
  let b := 2 * (y + y⁻¹)
  let c := 3 * (x * y + (x * y)⁻¹)
  (a + c) * (b + c) - c ^ 2

private def crit (x y : R) : Prop :=
  dx x y = 0 ∧ dy x y = 0

private def eqA (x y : R) : R :=
  2 * x * (y ^ 2 - 1) - (x ^ 2 - 1) * y

private def eqB (x y : R) : R :=
  (x ^ 2 - 1) * ((2 + 3 * x) * y + 6)

private def q (x : R) : R :=
  6 * x ^ 2 - 23 * x + 6

private lemma logSystem (x y : R) (hx : x ≠ 0) (hy : y ≠ 0) (h2 : (2 : R) ≠ 0) :
    crit x y ↔ eqA x y = 0 ∧ eqB x y = 0 := by
  have a : dx x y * (x * y) = (x ^ 2 - 1) * y + 3 * ((x * y) ^ 2 - 1) := by
    unfold dx
    field_simp
  have b : dy x y * (x * y) = 2 * x * (y ^ 2 - 1) + 3 * ((x * y) ^ 2 - 1) := by
    unfold dy
    field_simp
  have p : dy x y * (x * y) - dx x y * (x * y) = eqA x y := by rw [a, b]; unfold eqA; ring
  have u : 2 * (dx x y * (x * y)) - 3 * x * eqA x y = eqB x y := by
    rw [a]
    unfold eqA eqB; ring
  constructor
  · rintro ⟨hd, he⟩; have t : eqA x y = 0 := by rw [← p, hd, he]; ring
    refine ⟨t, ?_⟩; rw [← u, t, hd]; ring
  · rintro ⟨hd, he⟩; rw [hd, he, mul_zero, sub_zero, mul_eq_zero] at u
    have t : dx x y = 0 :=
      (mul_eq_zero.mp (u.resolve_left h2)).resolve_right (mul_ne_zero hx hy)
    refine ⟨t, ?_⟩; rw [hd, t, zero_mul, sub_zero] at p
    exact (mul_eq_zero.mp p).resolve_right (mul_ne_zero hx hy)

private lemma eliminantId (x y : R) :
    (2 + 3 * x) ^ 2 * eqA x y + 2 * q x =
      ((2 + 3 * x) * y + 6) *
        (2 * x * ((2 + 3 * x) * y - 6) - (x ^ 2 - 1) * (2 + 3 * x)) :=
  by unfold eqA q; ring

private lemma classify (x y : R) (hx : x ≠ 0) (hy : y ≠ 0) (h2 : (2 : R) ≠ 0)
    (h3 : (3 : R) ≠ 0) :
    crit x y ↔
      (x ^ 2 = 1 ∧ y ^ 2 = 1) ∨
        ∃ s : R, s ^ 2 = 385 ∧ 12 * x = 23 + s ∧ 24 * y = -31 + s := by
  rw [logSystem x y hx hy h2]
  have h6 : (6 : R) ≠ 0 := by
    rw [show (6 : R) = 2 * 3 by norm_num]
    exact mul_ne_zero h2 h3
  have h24 : (24 : R) ≠ 0 := by
    rw [show (24 : R) = 2 * 2 * 2 * 3 by norm_num]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) h3
  have h := eliminantId x y; constructor
  · rintro ⟨a, b⟩; by_cases h1 : x ^ 2 = 1
    · left; refine ⟨h1, ?_⟩; unfold eqA at a
      rw [h1, sub_self, zero_mul, sub_zero, mul_eq_zero] at a
      exact sub_eq_zero.mp (a.resolve_left (mul_ne_zero h2 hx))
    · have e : (2 + 3 * x) * y + 6 = 0 :=
        (mul_eq_zero.mp b).resolve_left (sub_ne_zero.mpr h1)
      rw [e, a, zero_mul, mul_zero, zero_add, mul_eq_zero] at h
      have q0 : q x = 0 := h.resolve_left h2; unfold q at q0
      right; refine ⟨12 * x - 23, by linear_combination 24 * q0, by ring, ?_⟩
      have ac : 2 + 3 * x ≠ 0 := by intro z; rw [z, zero_mul, zero_add] at e; exact h6 e
      apply mul_left_cancel₀ ac; linear_combination 24 * e - 6 * q0
  · rintro (⟨a, b⟩ | ⟨s, hs, ha, hb⟩)
    · simp [eqA, eqB, a, b]
    · have g : q x = 0 := by
        unfold q; apply mul_left_cancel₀ h24
        linear_combination (12 * x + s - 23) * ha + hs
      have e : (2 + 3 * x) * y + 6 = 0 := by
        apply mul_left_cancel₀ h24; unfold q at g
        linear_combination (2 + 3 * x) * (hb - ha) + 6 * g
      have ac : 2 + 3 * x ≠ 0 := by intro w; rw [w, zero_mul, zero_add] at e; exact h6 e
      rw [g, e, mul_zero, add_zero, zero_mul] at h
      exact
        ⟨(mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ac), by
          unfold eqB
          rw [e, mul_zero]⟩

private lemma signInfo (x y : R) (a : x ^ 2 = 1) (b : y ^ 2 = 1) :
    f x y = 2 * x + 4 * y + 6 * (x * y) ∧ hes x y = 8 * x * y + 12 * y + 24 * x := by
  have ax : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using a)
  have by' : y⁻¹ = y := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using b)
  simp only [f, hes, _root_.mul_inv_rev, ax, by']; constructor
  · ring
  · linear_combination (12 * y) * a + 24 * x * b

private lemma otherInfo (x y s : R) (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0)
    (hs : s ^ 2 = 385) (hx : 12 * x = 23 + s) (hy : 24 * y = -31 + s) :
    6 * f x y = -49 ∧ 36 * hes x y = -385 := by
  have h6 : (6 : R) ≠ 0 := by
    rw [show (6 : R) = 2 * 3 by norm_num]
    exact mul_ne_zero h2 h3
  have dx : (12 : R) ≠ 0 := by
    rw [show (12 : R) = 2 * 6 by norm_num]
    exact mul_ne_zero h2 h6
  have dy : (24 : R) ≠ 0 := by
    rw [show (24 : R) = 2 * 12 by norm_num]
    exact mul_ne_zero h2 dx
  have dc : (36 : R) ≠ 0 := by
    rw [show (36 : R) = 6 * 6 by norm_num]
    exact mul_ne_zero h6 h6
  have ax : x = (23 + s) / 12 := (eq_div_iff dx).mpr (by rwa [mul_comm])
  have ay : y = (-31 + s) / 24 := (eq_div_iff dy).mpr (by rwa [mul_comm]); rw [ax, ay]
  let X : R := (23 + s) / 12; let Y : R := (-31 + s) / 24
  have ix : X⁻¹ = (23 - s) / 12 :=
    inv_eq_of_mul_eq_one_right (by dsimp [X]; field_simp; linear_combination -hs)
  have iy : Y⁻¹ = (-31 - s) / 24 :=
    inv_eq_of_mul_eq_one_right (by dsimp [Y]; field_simp; linear_combination -hs)
  have xy : X * Y = (-41 - s) / 36 := by
    dsimp [X, Y]; field_simp
    linear_combination 36 * hs
  have ixy : (X * Y)⁻¹ = (-41 + s) / 36 :=
    inv_eq_of_mul_eq_one_right (by rw [xy]; field_simp; linear_combination -hs)
  change 6 * f X Y = -49 ∧ 36 * hes X Y = -385; simp only [f, hes, ix, iy, ixy]
  simp only [xy]; dsimp [X, Y]; constructor <;> field_simp <;> ring

private abbrev P :=
  Fin 13

private def p (i : P) : ℕ :=
  ![4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 46] i + 1

private abbrev K (i : P) :=
  ZMod (p i)

private instance instHexPrime (i : P) : Fact (p i).Prime :=
  ⟨by fin_cases i <;> decide⟩

private def roots (i : P) : Finset (K i × K i) :=
  univ.filter fun z => z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ dx z.1 z.2 = 0 ∧ dy z.1 z.2 = 0

private def expected (i : P) : ℕ :=
  if p i ∈ ([19, 41, 43, 47] : List ℕ) then 6 else 4

private def singular (i : P) : ℕ :=
  if p i ∈ ([5, 7, 11] : List ℕ) then 1 else 0

private def countOK (i : P) : Prop :=
  (roots i).card = expected i ∧
    ((roots i).filter (fun z => hes z.1 z.2 = 0)).card = singular i

private instance instHexCount (i : P) : Decidable (countOK i) := by
  unfold countOK
  infer_instance

private lemma counted : ∀ i : P, countOK i := by decide +kernel

private def signed (b : Bool) (R : Type*) [Ring R] : R :=
  if b then -1 else 1

private lemma collision :
    ∀ i : P,
      ∀ a b c d : Bool,
        (a ≠ c ∨ b ≠ d) →
          (f (signed a (K i)) (signed b (K i)) = f (signed c (K i)) (signed d (K i)) ↔
            p i = 5 ∧ a = false ∧ c = false) :=
  by decide +kernel

private lemma single :
    ∀ i : P,
      ((roots i).filter (fun z => hes z.1 z.2 = 0)) =
        (if p i = 5 then {(-1, 1)}
        else if p i = 7 then {(-1, -1)} else if p i = 11 then {(1, 1)} else ∅) :=
  by decide +kernel

private lemma syl {R : Type*} [CommRing R] (x : R) :
    (let a := x ^ 2 - 1
      let u := a * (2 + 3 * x)
      let v := 6 * a
      (!![2 * x, -a, -2 * x; u, v, 0; 0, u, v] : Matrix (Fin 3) (Fin 3) R).det) =
      -2 * (x ^ 2 - 1) ^ 2 * (6 * x ^ 2 - 23 * x + 6) :=
  by dsimp only; rw [det_fin_three]; simp; ring

private lemma charConstants (c : ℕ) (R : Type*) [Field R] [CharP R c]
    (h : c = 0 ∨ ∃ i : P, c = p i) : (2 : R) ≠ 0 ∧ (3 : R) ≠ 0 := by
  have d : ¬c ∣ 2 ∧ ¬c ∣ 3 := by
    rcases h with rfl | ⟨i, rfl⟩
    · decide
    · fin_cases i <;> decide
  exact
    ⟨fun z => d.1 ((CharP.cast_eq_zero_iff R c 2).mp z), fun z =>
      d.2 ((CharP.cast_eq_zero_iff R c 3).mp z)⟩

/-- **Critical values of a weighted hexagonal torus pencil.**
In characteristic zero or at a prime $5\le p<50$, let $xy\ne0$ and put
$$F=x+x^{-1}+2(y+y^{-1})+3(xy+(xy)^{-1}).$$
The logarithmic critical equations are $xF_x=yF_y=0$. With $a=x^2-1$,
they reduce to $2xy^2-ay-2x=0$ and $a((2+3x)y+6)=0$. Put
$u=a(2+3x)$ and $v=6a$. The eliminant in $x$ is
$$\det\begin{pmatrix}2x&-a&-2x\\u&v&0\\0&u&v\end{pmatrix}
=-2(x^2-1)^2(6x^2-23x+6).$$
The sign points have values $12,-8,-4,0$ in order of signs
$++,+-,-+,--$. All other solutions have $12x=23+s$, $24y=-31+s$,
$s^2=385$, and $6F=-49$. At five, seven and eleven the quadratic solutions
coalesce at the only critical point with singular logarithmic Hessian.
At five two distinct sign points also have the same value. Away from these
three primes within the range, the extra points are rational exactly at
$19,41,43,47$.

Source: Victor V. Batyrev,
[Cohomology, periods and the Hodge structure of toric hypersurfaces](https://swc-math.github.io/aws/2004/04BatyrevNotes.pdf#page=4),
lecture notes, Arizona Winter School 2004, §2, Theorem 2.5, printed p. 4. The logarithmic
critical equations are the input. The eliminant, Hessians and prime-field collisions are derived
here. -/
public theorem critical_value_collisions_in_a_weighted_hexagonal_torus_pencil :
    let p (i : Fin 13) : ℕ :=
      (![4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 46] : Fin 13 → ℕ) i + 1
    let F (R : Type) [Field R] (x y : R) : R :=
      x + x⁻¹ + 2 * (y + y⁻¹) + 3 * (x * y + (x * y)⁻¹)
    let C (R : Type) [Field R] (x y : R) : Prop :=
      x - x⁻¹ + 3 * (x * y - (x * y)⁻¹) = 0 ∧ 2 * (y - y⁻¹) + 3 * (x * y - (x * y)⁻¹) = 0
    let H (R : Type) [Field R] (x y : R) : R :=
      let a := x + x⁻¹
      let b := 2 * (y + y⁻¹)
      let c := 3 * (x * y + (x * y)⁻¹)
      (a + c) * (b + c) - c ^ 2
    (∀ (c : ℕ) (R : Type) [Field R] [CharP R c],
        (c = 0 ∨ ∃ i, c = p i) →
          ∀ x y : R,
            x ≠ 0 →
              y ≠ 0 →
                (C R x y ↔
                    (x ^ 2 = 1 ∧ y ^ 2 = 1) ∨
                      ∃ s : R, s ^ 2 = 385 ∧ 12 * x = 23 + s ∧ 24 * y = -31 + s) ∧
                  (let a := x ^ 2 - 1
                    let u := a * (2 + 3 * x)
                    let v := 6 * a
                    (!![2 * x, -a, -2 * x; u, v, 0; 0, u, v] :
                          Matrix (Fin 3) (Fin 3) R).det =
                      -2 * a ^ 2 * (6 * x ^ 2 - 23 * x + 6)) ∧
                    (x ^ 2 = 1 →
                        y ^ 2 = 1 →
                          F R x y = 2 * x + 4 * y + 6 * (x * y) ∧
                            H R x y = 8 * x * y + 12 * y + 24 * x) ∧
                      (∀ s : R,
                        s ^ 2 = 385 →
                          12 * x = 23 + s →
                            24 * y = -31 + s → 6 * F R x y = -49 ∧ 36 * H R x y = -385)) ∧
      ∀ i : Fin 13,
        letI : Fact (p i).Prime := ⟨by fin_cases i <;> decide⟩
        let K := ZMod (p i)
        let D := univ.filter (fun v : K × K => v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ C K v.1 v.2)
        let sign (b : Bool) : K := if b then -1 else 1
        D.card = (if p i ∈ ([19, 41, 43, 47] : List ℕ) then 6 else 4) ∧
          D.filter (fun z => H K z.1 z.2 = 0) =
              (if p i = 5 then {(-1, 1)}
              else if p i = 7 then {(-1, -1)} else if p i = 11 then {(1, 1)} else ∅) ∧
            ∀ a b c d : Bool,
              (a ≠ c ∨ b ≠ d) →
                (F K (sign a) (sign b) = F K (sign c) (sign d) ↔
                  p i = 5 ∧ a = false ∧ c = false) := by
  intro p F C H; constructor
  · intro c R _ _ h x y hx hy; have z := charConstants c R h
    exact
      ⟨classify x y hx hy z.1 z.2, syl x, signInfo x y, fun s => otherInfo x y s z.1 z.2⟩
  · intro i; exact ⟨(counted i).1, single i, collision i⟩


end HexagonalTorusCollisions
