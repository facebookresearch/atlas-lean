/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Tactic

/-! # The integral stabilizer of a nonprincipal quadratic cusp -/

namespace MetaMathlibExt
open Matrix
private abbrev O :=
  Zsqrtd (-5)

private abbrev s : O :=
  ⟨0, 1⟩

private abbrev Mat :=
  Matrix (Fin 2) (Fin 2) O

private abbrev N : Mat :=
  !![-1 - s, 2; 2 - s, 1 + s]

private def U (c : O) : Mat :=
  1 + c • N

private def sg (b : Bool) : O :=
  if b then -1 else 1

private def F (p : Bool × O) : Mat :=
  sg p.1 • U p.2

private abbrev v : Fin 2 → O :=
  ![2, 1 + s]

private abbrev fixes (M : Mat) :=
  (1 + s) * (M *ᵥ v) 0 = 2 * (M *ᵥ v) 1

private lemma e (z : O) : U z = !![1 + z * (-1 - s), 2 * z; z * (2 - s), 1 + z * (1 + s)] :=
  by
  apply Matrix.ext; intro i j;
  fin_cases i <;> fin_cases j <;> simp [U]; ring

private lemma sq : s * s = -5 := by decide

private lemma can2 {a b : O} (h : 2 * a = 2 * b) : a = b := by
  apply Zsqrtd.ext <;>
    first
    | have T := congrArg Zsqrtd.re h; simp at T; omega
    | have T := congrArg Zsqrtd.im h; simp at T; omega

private lemma unitpm (x y : O) (h : x * y = 1) : x = 1 ∨ x = -1 := by
  have H := congrArg Zsqrtd.norm h; rw [Zsqrtd.norm_mul] at H; change x.norm * y.norm = 1 at H
  have X := Zsqrtd.norm_nonneg (by decide : (-5 : ℤ) ≤ 0) x;
  have Y := Zsqrtd.norm_nonneg (by decide : (-5 : ℤ) ≤ 0) y
  have D : x.norm ∣ 1 := ⟨y.norm, H.symm⟩;
  have B := Int.le_of_dvd (by decide : (0 : ℤ) < 1) D;
  have Z : x.norm ≠ 0 := by intro Z; rw [Z, zero_mul] at H; contradiction
  have E : x.re * x.re + 5 * x.im * x.im = 1 := by
    have : x.norm = 1 := by omega
    change x.re * x.re - (-5) * x.im * x.im = 1 at this; linarith
  have I : x.im = 0 := by by_contra h; nlinarith [sq_pos_of_ne_zero h, sq_nonneg x.re]
  rw [I] at E;
  have A : x.re = 1 ∨ x.re = -1 := by
    have : (x.re - 1) * (x.re + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with K | K <;> omega
  rcases A with A | A <;>
    first
    | left; exact Zsqrtd.ext A I
    | right; exact Zsqrtd.ext A I

private lemma mulU (a b : O) : U a * U b = U (a + b) := by
  rw [e, e, e]; apply Matrix.ext;
  intro i j;
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
      norm_num [show s ^ 2 = (-5 : O) by decide] <;>
    ring

private lemma stabilizes (p : Bool × O) : (F p).det = 1 ∧ fixes (F p) := by
  obtain ⟨b, c⟩ := p; rw [F, e];
  cases b <;> constructor <;>
          simp [fixes, sg, Matrix.det_fin_two, Matrix.mulVec, Fin.sum_univ_two,
            dotProduct] <;>
        ring_nf <;>
      norm_num [show s ^ 2 = (-5 : O) by decide] <;>
    ring

private lemma full (M : Mat) (D : M.det = 1) (H : fixes M) : ∃ p, F p = M := by
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  have Det : a * d - b * c = 1 := by simpa only [Matrix.det_fin_two] using D
  have C : (1 + s) * (2 * a + b * (1 + s)) = 2 * (2 * c + d * (1 + s)) := by
    simpa [fixes, Matrix.mulVec, Fin.sum_univ_two, dotProduct, a, b, c, d, mul_comm] using H
  have Z : b.re % 2 = b.im % 2 := by
    have B := congrArg Zsqrtd.re C; have J := congrArg Zsqrtd.im C
    simp [s] at B J; omega
  let l : O := a + ⟨(b.re - 5 * b.im) / 2, (b.re + b.im) / 2⟩
  have L : 2 * l = 2 * a + b * (1 + s) := by apply Zsqrtd.ext <;> simp [l, s] <;> omega
  have V : l * (1 + s) = 2 * c + d * (1 + s) := by
    apply can2;
    linear_combination C + (1 + s) * L
  have product : l * (a + d - l) = 1 := by
    apply can2;
    linear_combination (d - l) * L - b * V + 2 * Det
  obtain ⟨g, G⟩ : ∃ g : Bool, l = sg g := by
    rcases unitpm l _ product with T | T;
    · exact ⟨false, T⟩
    · exact ⟨true, T⟩
  have signSq : l * l = 1 := by rw [G]; cases g <;> decide
  have tr : a + d = 2 * l := by
    have T : l * (l * (a + d - l)) = l * 1 := congrArg (l * ·) product;
    rw [← mul_assoc, signSq, one_mul, mul_one] at T; linear_combination T
  have Bc : 2 * c = b * (2 - s) := by
    apply can2;
    linear_combination -(1 + s) * L - 2 * V - 2 * (1 + s) * tr - b * sq
  let k := c - (a - l) - b
  have P : 2 * k = b := by dsimp [k]; linear_combination Bc + L
  have A : a = l + k * (-1 - s) := by apply can2; linear_combination (1 + s) * P - L
  have B : d = l + k * (1 + s) := by linear_combination tr - A
  have E : c = k * (2 - s) := by apply can2; linear_combination Bc - (2 - s) * P
  use (g, l * k); rw [F, e]; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j
  · change sg g * (1 + (l * k) * (-1 - s)) = a; rw [← G, A];
    linear_combination k * (-1 - s) * signSq
  · change sg g * (2 * (l * k)) = b; rw [← G, ← P]; linear_combination 2 * k * signSq
  · change sg g * (l * k * (2 - s)) = c; rw [← G, E]; linear_combination k * (2 - s) * signSq
  · change sg g * (1 + l * k * (1 + s)) = d; rw [← G, B];
    linear_combination k * (1 + s) * signSq

private lemma injF : Function.Injective F := by
  rintro ⟨g, c⟩ ⟨h, d⟩ H
  have T := congrArg (fun M : Mat ↦ M 0 0 + M 1 1) H;
  have W := congrArg (fun M : Mat ↦ M 0 1) H
  change sg g * (U c 0 0) + sg g * (U c 1 1) = sg h * (U d 0 0) + sg h * (U d 1 1) at T
  change sg g * (U c 0 1) = sg h * (U d 0 1) at W; rw [e, e] at T W
  change
    sg g * (1 + c * (-1 - s)) + sg g * (1 + c * (1 + s)) =
      sg h * (1 + d * (-1 - s)) + sg h * (1 + d * (1 + s)) at T
  change sg g * (2 * c) = sg h * (2 * d) at W
  have G : sg g = sg h := by apply can2; linear_combination T
  have GH : g = h := by
    clear T W H;
    cases g <;> cases h <;>
      first
      | rfl
      | exact False.elim ((by decide : sg false ≠ sg true) G)
      | exact False.elim ((by decide : sg true ≠ sg false) G)
  subst h; congr 1; apply can2; cases g <;> simpa [sg] using W

private lemma congruence (J : Ideal O) (c : O) : (∀ i j, (U c - 1) i j ∈ J) ↔ c ∈ J := by
  simp only [U, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]; constructor
  · intro H; have A := H 0 0; have B := H 0 1; have C := H 1 0;
    have V := J.sub_mem (J.sub_mem C A) B
    convert V using 1; change c = c * (2 - s) - c * (-1 - s) - c * 2; ring
  · intro h i j; exact J.mul_mem_right _ h

/-- **The stabilizer of the nonprincipal cusp over the square root of minus five.**

Put $s=\sqrt{-5}$ and let $N$ have rows $(-1-s,2)$ and $(2-s,1+s)$. The determinant-one
integral matrices fixing $[2:1+s]$ are precisely the matrices $\pm(I+cN)$, with unique sign
and integral parameter $c$. Composition multiplies signs and adds parameters. Two
matrices $I+aN$ and $I+bN$ of this family have the same reduction modulo an ideal precisely when $a$
and $b$ agree there.

Source: Keith Conrad, [*Ideal Classes and SL₂*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/SL2classno.pdf#page=5),
Examples 4.3–4.4, pp. 5–6 (the cusp and its orbit). Its stabilizer is derived here. -/
public theorem nonprincipal_minus_five_cusp_stabilizer :
    let s : Zsqrtd (-5) := ⟨0, 1⟩;
    let v : Fin 2 → Zsqrtd (-5) := ![2, 1 + s]
    let N : Matrix (Fin 2) (Fin 2) (Zsqrtd (-5)) := !![-1 - s, 2; 2 - s, 1 + s]
    let U (c : Zsqrtd (-5)) := 1 + c • N
    let F (p : Bool × Zsqrtd (-5)) := (if p.1 then (-1 : Zsqrtd (-5)) else 1) • U p.2
    (∀ M, Matrix.det M = 1 ∧ (1 + s) * (M *ᵥ v) 0 = 2 * (M *ᵥ v) 1 ↔ ∃! p, F p = M) ∧
      (∀ p q, F p * F q = F (xor p.1 q.1, p.2 + q.2)) ∧
        ∀ (J : Ideal (Zsqrtd (-5))) (a b : Zsqrtd (-5)),
          (∀ i j, Ideal.Quotient.mk J (U a i j) = Ideal.Quotient.mk J (U b i j)) ↔
            Ideal.Quotient.mk J a = Ideal.Quotient.mk J b := by
  refine ⟨?_, ?_, ?_⟩
  · intro M; change Matrix.det M = 1 ∧ fixes M ↔ ∃! p, F p = M; constructor
    · exact fun ⟨D, H⟩ ↦ injF.existsUnique_of_mem_range (full M D H)
    · rintro ⟨p, rfl, _⟩; exact stabilizes p
  · rintro ⟨g, a⟩ ⟨h, b⟩; change (sg g • U a) * (sg h • U b) = sg (xor g h) • U (a + b);
    rw [Matrix.smul_mul, Matrix.mul_smul, mulU, smul_smul]; cases g <;> cases h <;> simp [sg]
  · intro J a b;
    change (∀ i j, Ideal.Quotient.mk J (U a i j) = Ideal.Quotient.mk J (U b i j)) ↔ _
    simp only [Ideal.Quotient.eq]; rw [← congruence J (a - b)]; apply forall_congr'; intro i;
    apply forall_congr'; intro j
    have V : U a - U b = U (a - b) - 1 := by simp [U, sub_smul]
    rw [← V]; rfl

/-- **The width lattice in the determinant-one frame at the nonprincipal cusp.**

Let $K$ be a field of characteristic zero, $\iota:\mathbb Z[\sqrt{-5}]\to K$ a ring homomorphism and
$s=\iota(\sqrt{-5})$, so $s^2=-5$. Use first column $(2,1+s)$ and second column
$((1+s)/2,(s-1)/2)$. In this frame the upper unipotent translations that come from matrices over
$\mathbb Z[\sqrt{-5}]$ in the original basis have parameters exactly $\iota(c)/2$ with
$c\in\mathbb Z[\sqrt{-5}]$. The frame normalization matters. -/
public theorem nonprincipal_minus_five_cusp_translation_lattice {K : Type*} [Field K]
    [CharZero K] (ι : Zsqrtd (-5) →+* K) :
    let s := ι ⟨0, 1⟩;
    let B : Matrix (Fin 2) (Fin 2) K := !![2, (1 + s) / 2; 1 + s, (s - 1) / 2]
    B.det = 1 ∧
      ∀ x : K,
        (∃ M : Matrix (Fin 2) (Fin 2) (Zsqrtd (-5)), M.map ι * B = B * !![1, x; 0, 1]) ↔
          ∃ c : Zsqrtd (-5), x = ι c / 2 := by
  intro s B;
  have S : s * s = -5 := by change ι _ * ι _ = _; rw [← map_mul, sq, map_neg, map_ofNat]
  have D : B.det = 1 := by
    rw [Matrix.det_fin_two];
    change 2 * ((s - 1) / 2) - ((1 + s) / 2) * (1 + s) = 1; linear_combination -S / 2
  refine ⟨D, ?_⟩; intro x
  have mat (c : K) :
    (!![1 + c * (-1 - s), 2 * c; c * (2 - s), 1 + c * (1 + s)] : Matrix (Fin 2) (Fin 2) K) *
        B =
      B * !![1, c / 2; 0, 1] :=
    by
    apply Matrix.ext; intro i j;
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two] <;>
          ring_nf <;>
        rw [show s ^ 2 = -5 by simpa [pow_two] using S] <;>
      ring
  constructor
  · rintro ⟨M, H⟩;
    have E :
      M.map ι =
        !![1 + (2 * x) * (-1 - s), 2 * (2 * x); 2 * x * (2 - s), 1 + 2 * x * (1 + s)] := by
      let _ := (B.isUnit_iff_isUnit_det.mpr (D ▸ isUnit_one)).invertible
      apply (Matrix.mul_left_inj_of_invertible B).mp; rw [H, mat];
      rw [show 2 * x / 2 = x by ring]
    use M 1 0 - (M 0 0 - 1) - M 0 1; have A := congrFun (congrFun E 0) 0;
    have B₁ := congrFun (congrFun E 0) 1; have C := congrFun (congrFun E 1) 0
    change ι (M 0 0) = 1 + 2 * x * (-1 - s) at A; change ι (M 0 1) = 2 * (2 * x) at B₁;
    change ι (M 1 0) = 2 * x * (2 - s) at C;
    rw [map_sub, map_sub, map_sub, map_one, A, B₁, C]; ring
  · rintro ⟨c, rfl⟩; use U c; rw [e]; convert mat (ι c) using 2; apply Matrix.ext; intro i j;
    fin_cases i <;> fin_cases j <;>
        simp [s, Matrix.map_apply, show ι (2 : Zsqrtd (-5)) = 2 from map_ofNat _ _]

end MetaMathlibExt
