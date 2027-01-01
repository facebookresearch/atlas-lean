/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TriangularRepresentationWindow
public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import MathlibExt.Combinatorics.Enumerative.Partition.FiveCoreAnalogsComplete
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsF1MulF3TwoDissection
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence
import MathlibExt.NumberTheory.RamanujanFiveDissection
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.ComputeDegree

/-!
# The eta-quotient for the Rogers–Ramanujan theta coefficient

Compare the five-dissections of `ψ(q) E₁` and `E₂²` at the five rotations of the nome.
After scaling, the two noncentral terms of the dissection of `ψ` satisfy two polynomial
relations. These reduce the fifth-degree expression to the desired six terms.
-/

namespace MetaMathlibExt
namespace RogersRamanujanTheta

open PowerSeries
open one_div_f1_pow_four_eight_twelve_two_dissection
open one_div_f1_cube_f5_two_dissection (U U_minus U_plus E E_ne dual_level_five represents_sub)
open FiveCoreAnalogsComplete (represents_expand represents_ramanujanThetaPow psi_eval)
open f1_mul_f3_two_dissection (norm_pow_lt_one)

private noncomputable abbrev psi (q : ℂ) := ramanujanThetaRaw q (q ^ 3)
private noncomputable abbrev leftPiece (q : ℂ) := ramanujanThetaRaw (q ^ 2) (q ^ 3)
private noncomputable abbrev rightPiece (q : ℂ) := ramanujanThetaRaw q (q ^ 4)

private lemma psi_rep : Represents (ramanujanThetaPow 1 3) psi := by
  simpa only [psi, PNat.val_ofNat, pow_one] using represents_ramanujanThetaPow 1 3

private lemma triangular_rep : Represents triangularThetaSeries psi := by
  have hg : ramanujanThetaPow 1 3 * qEulerProduct 1 = qEulerProduct 2 ^ 2 := by
    refine (psi_rep.mul (represents_euler 1 one_ne_zero)).eq_of_eval
      ((represents_euler 2 two_ne_zero).pow 2) fun q hq h ↦ ?_
    exact (eq_div_iff (E_ne h 1)).mp (psi_eval hq h)
  rw [qEulerProduct_one, qEulerProduct_eq_expand 2 two_ne_zero] at hg
  have hn : pentagonalSeries ℤ ≠ 0 := by
    rw [← qEulerProduct_one]
    intro he
    simpa [he] using constantCoeff_qEulerProduct (by decide : 1 ≤ 1)
  rw [mul_right_cancel₀ hn (triangularThetaSeries_mul_pentagonal.trans hg.symm)]
  exact psi_rep

private lemma psi_split {q : ℂ} (hq : q ≠ 0) (h : ‖q‖ < 1) :
    psi q = leftPiece (q ^ 5) + q * rightPiece (q ^ 5) + q ^ 3 * psi (q ^ 25) := by
  have hX : Represents X (fun q ↦ q) := represents_X
  have he := Represents.eval_eq psi_rep (((represents_ramanujanThetaPow 10 15).add
    (hX.mul (represents_ramanujanThetaPow 5 20))).add
    ((hX.pow 3).mul (represents_expand 25 (by decide) psi_rep))) theta_five_dissections.2 hq h
  simpa only [leftPiece, rightPiece, ← pow_mul, Nat.reduceMul, PNat.val_ofNat] using he

private lemma psi_sq {q : ℂ} (hq : q ≠ 0) (h : ‖q‖ < 1) :
    psi q ^ 2 - q * psi (q ^ 5) ^ 2 = leftPiece q * rightPiece q := by
  have hX : Represents X (fun q ↦ q) := represents_X
  have he := Represents.eval_eq (represents_sub (psi_rep.pow 2)
    (hX.mul ((represents_expand 5 (by decide) psi_rep).pow 2)))
    ((represents_ramanujanThetaPow 1 4).mul (represents_ramanujanThetaPow 2 3))
    theta_level_five_identities.2.2.2.2.1 hq h
  rw [mul_comm (leftPiece q)]
  simpa only [leftPiece, rightPiece, PNat.val_ofNat, pow_one] using he

private noncomputable def ratio (q : ℂ) :=
  ramanujanThetaRaw (-(q ^ 2)) (-(q ^ 3)) / ramanujanThetaRaw (-q) (-(q ^ 4))

private lemma ratio_ne {q : ℂ} (hq : q ≠ 0) (h : ‖q‖ < 1) : ratio q ≠ 0 := by
  have hu : U (-1) q ≠ 0 := (U_minus hq h).symm ▸ mul_ne_zero (E_ne h 1) (E_ne h 5)
  simp only [U, neg_one_mul, pow_one] at hu
  exact div_ne_zero (right_ne_zero_of_mul hu) (left_ne_zero_of_mul hu)

private lemma euler_split {q : ℂ} (h : ‖q‖ < 1) :
    E q 1 = E q 25 * (ratio (q ^ 5) - q - q ^ 2 / ratio (q ^ 5)) := by
  have hp {z : ℂ} (hz : ‖z‖ < 1) : eulerFunction z = QPochhammer.qPochhammerInfRaw z z := by
    rw [eulerFunction_eq_tprod hz, QPochhammer.qPochhammerInfRaw]
    congr 1; ext n; rw [pow_succ']
  rw [E, pow_one, E, hp h, hp (norm_pow_lt_one h (n := 25) (by decide))]
  simpa only [ratio, div_eq_mul_inv, inv_mul_eq_iff_eq_mul, mul_inv_rev, inv_inv] using
    qPochhammerInf_five_dissection q h

-- The difference of the two products has degree at most three modulo `Z⁵ - x⁵`.
-- It vanishes at all five roots, so in particular its last three coefficients vanish.
private lemma constraints {x b c d : ℂ} (hx : x ≠ 0) (hb : b ≠ 0)
    (he : ∀ w : ℂ, w ^ 5 = 1 →
      (1 - w * x - (w * x) ^ 2) * (c + w * x * d + (w * x) ^ 3) =
        (b - (w * x) ^ 2 - (w * x) ^ 4 / b) ^ 2) :
    c * d + d ^ 2 = 2 * c ∧ d ^ 2 - c ^ 2 = 4 * x ^ 5 := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (↑(5 : ℕ) : ℂ))
  have hz : IsPrimitiveRoot ζ 5 := Complex.isPrimitiveRoot_exp 5 (by decide)
  let f (i : Fin 5) := ζ ^ i.val * x
  have hinj : Function.Injective f := fun i j h ↦
    Fin.ext (hz.pow_inj i.isLt j.isLt (mul_right_cancel₀ hx h))
  let p : Polynomial ℂ := Polynomial.C (c - x ^ 5 - b ^ 2) +
    Polynomial.C (d - c - 2 * x ^ 5 / b) * Polynomial.X ^ 1 +
    Polynomial.C (2 * b - d - c) * Polynomial.X ^ 2 +
    Polynomial.C (1 - d - x ^ 5 / b ^ 2) * Polynomial.X ^ 3
  have hp : p = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hinj (fun i ↦ ?_) ?_
    · have hw : (ζ ^ i.val) ^ 5 = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
      have hf : f i ^ 5 = x ^ 5 := by simp only [f, mul_pow, hw, one_mul]
      have hi := he (ζ ^ i.val) hw
      change (1 - f i - f i ^ 2) * (c + f i * d + f i ^ 3) = (b - f i ^ 2 - f i ^ 4 / b) ^ 2 at hi
      simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, ← hf]
      linear_combination (norm := (field_simp; ring)) hi
    · rw [Fintype.card_fin]
      unfold p
      compute_degree!
  have h1 := congrArg (fun r : Polynomial ℂ ↦ r.coeff 1) hp
  have h2 := congrArg (fun r : Polynomial ℂ ↦ r.coeff 2) hp
  have h3 := congrArg (fun r : Polynomial ℂ ↦ r.coeff 3) hp
  norm_num only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
    Polynomial.coeff_zero, zero_add, add_zero] at h1 h2 h3
  field_simp at h1 h3
  clear he hp hinj
  grind only

private lemma normalized (x c d : ℂ) (h : c * d + d ^ 2 = 2 * c) (h' : d ^ 2 - c ^ 2 = 4 * x ^ 5) :
    let p := c + x * d + x ^ 3
    let a := p - 5 * x ^ 3
    let u := c * d + x ^ 5
    let r := p ^ 2 - 5 * x * u
    let y := 1 - x - x ^ 2
    16 * p ^ 5 - a * (a ^ 4 + 5 * a ^ 2 * r + 5 * r ^ 2) =
      5 * (u * (u - 5 * x ^ 5) ^ 2 + (c * d) ^ 2 *
        (20 * x * y ^ 4 + 110 * x ^ 2 * y ^ 3 + 350 * x ^ 3 * y ^ 2 + 600 * x ^ 4 * y +
          625 * x ^ 5)) := by
  dsimp only
  grind only

-- For a rotation `z` of `q`, the two ratios and the theta pieces depend only on `z⁵`.
private lemma rotated {z : ℂ} (hz : z ≠ 0) (h : ‖z‖ < 1) :
    let A := ratio (z ^ 5)
    let B := ratio ((z ^ 5) ^ 2)
    (A - z - z ^ 2 / A) * (leftPiece (z ^ 5) + z * rightPiece (z ^ 5) +
      z ^ 3 * psi (z ^ 25)) = psi (z ^ 25) * (B - z ^ 2 - z ^ 4 / B) ^ 2 := by
  have hg : psi z * E z 1 = E z 2 ^ 2 := (eq_div_iff (E_ne h 1)).mp (psi_eval hz h)
  have h25 := norm_pow_lt_one h (n := 25) (by decide)
  have hg25 : psi (z ^ 25) * E z 25 = E z 50 ^ 2 := by
    simpa only [psi, E, ← pow_mul, Nat.reduceMul, pow_one] using
      (eq_div_iff (E_ne h25 1)).mp (psi_eval (pow_ne_zero _ hz) h25)
  have he2 : E z 2 = E z 50 * (ratio ((z ^ 5) ^ 2) - z ^ 2 - z ^ 4 / ratio ((z ^ 5) ^ 2)) := by
    simpa only [psi, E, ← pow_mul, Nat.reduceMul, pow_one] using
      euler_split (norm_pow_lt_one h two_ne_zero)
  rw [psi_split hz h, euler_split h, he2, mul_pow, ← hg25] at hg
  apply mul_left_cancel₀ (E_ne h 25)
  linear_combination hg

private lemma psi_ne {q : ℂ} (hq : q ≠ 0) (h : ‖q‖ < 1) : psi q ≠ 0 := by
  rw [psi, psi_eval hq h]
  exact div_ne_zero (pow_ne_zero 2 (E_ne h 2)) (E_ne h 1)

private lemma scaled_constraints {q : ℂ} (hq : q ≠ 0) (h : ‖q‖ < 1) :
    let A := ratio (q ^ 5)
    let Q := psi (q ^ 25)
    let c := leftPiece (q ^ 5) / (A ^ 3 * Q)
    let d := rightPiece (q ^ 5) / (A ^ 2 * Q)
    c * d + d ^ 2 = 2 * c ∧ d ^ 2 - c ^ 2 = 4 * (q / A) ^ 5 := by
  let A := ratio (q ^ 5)
  let B := ratio ((q ^ 5) ^ 2)
  let Q := psi (q ^ 25)
  have h5 := norm_pow_lt_one h (n := 5) (by decide)
  have ha : A ≠ 0 := ratio_ne (pow_ne_zero _ hq) h5
  have hb : B ≠ 0 := ratio_ne (pow_ne_zero _ (pow_ne_zero _ hq))
    (norm_pow_lt_one h5 two_ne_zero)
  have hQ : Q ≠ 0 := psi_ne (pow_ne_zero _ hq) (norm_pow_lt_one h (n := 25) (by decide))
  refine constraints (div_ne_zero hq ha) (div_ne_zero hb (pow_ne_zero 2 ha)) ?_
  intro w hw
  have hw0 : w ≠ 0 := by intro he; simp [he] at hw
  have hw1 : ‖w‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : (5 : ℕ) ≠ 0)).mp
    rw [← norm_pow, hw, norm_one, one_pow]
  have hw5 : (w * q) ^ 5 = q ^ 5 := by rw [mul_pow, hw, one_mul]
  have hw25 : (w * q) ^ 25 = q ^ 25 := by
    rw [show (25 : ℕ) = 5 * 5 by decide, pow_mul, hw5, ← pow_mul]
  have he := rotated (mul_ne_zero hw0 hq) (by rw [norm_mul, hw1, one_mul]; exact h)
  dsimp only at he
  rw [hw5, hw25] at he
  change (A - w * q - (w * q) ^ 2 / A) * (leftPiece (q ^ 5) + w * q * rightPiece (q ^ 5) +
    (w * q) ^ 3 * Q) = Q * (B - (w * q) ^ 2 - (w * q) ^ 4 / B) ^ 2 at he
  change (1 - w * (q / A) - (w * (q / A)) ^ 2) *
    (leftPiece (q ^ 5) / (A ^ 3 * Q) + w * (q / A) * (rightPiece (q ^ 5) / (A ^ 2 * Q)) +
      (w * (q / A)) ^ 3) = (B / A ^ 2 - (w * (q / A)) ^ 2 - (w * (q / A)) ^ 4 / (B / A ^ 2)) ^ 2
  linear_combination (norm := (field_simp; ring)) he / (A ^ 4 * Q)

-- At level five, the product of the two theta pieces and its dual account for
-- the two different Euler monomials in the answer.
private lemma products {q : ℂ} (hq : q ≠ 0) (h : ‖q‖ < 1) :
    let P := psi q
    let Q := psi (q ^ 5)
    (P ^ 2 - q * Q ^ 2) ^ 2 * Q * E q 1 = P * E q 5 ^ 5 ∧
    Q * E q 1 ^ 5 = P * (P ^ 2 - 5 * q * Q ^ 2) ^ 2 * E q 5 := by
  have hQ : psi (q ^ 5) = E q 10 ^ 2 / E q 5 := by
    simpa only [psi, E, ← pow_mul, Nat.reduceMul, pow_one] using
      psi_eval (pow_ne_zero _ hq) (norm_pow_lt_one h (n := 5) (by decide))
  have hv : psi q ^ 2 - q * psi (q ^ 5) ^ 2 = E q 5 ^ 3 * E q 2 / (E q 1 * E q 10) := by
    rw [psi_sq hq h, mul_comm]
    simpa only [U, one_mul, pow_one] using U_plus hq h
  have hu : psi q ^ 2 - 5 * q * psi (q ^ 5) ^ 2 = E q 1 ^ 3 * E q 10 / (E q 5 * E q 2) := by
    rw [hQ, psi, psi_eval hq h]
    field_simp [E_ne h 1, E_ne h 2, E_ne h 5, E_ne h 10]
    linear_combination dual_level_five hq h
  dsimp only
  rw [hv, hu, hQ, psi, psi_eval hq h]
  constructor <;> field_simp [E_ne h 1, E_ne h 2, E_ne h 5, E_ne h 10]

-- Homogenize the polynomial identity before substituting the two product evaluations.
private lemma homogeneous {q A x c d S P Q Y : ℂ}
    (hx : q = A * x) (hs : S = A ^ 3 * Q * (c + x * d + x ^ 3))
    (hp : P ^ 2 = A ^ 5 * Q ^ 2 * (c * d + x ^ 5)) (hy : Y = A * (1 - x - x ^ 2))
    (h : c * d + d ^ 2 = 2 * c) (h' : d ^ 2 - c ^ 2 = 4 * x ^ 5) :
    let T := S - 5 * q ^ 3 * Q
    let R := S ^ 2 - 5 * q * P ^ 2
    (16 * S ^ 5 - T * (T ^ 4 + 5 * T ^ 2 * R + 5 * R ^ 2)) * Q =
      5 * (P ^ 2 * (P ^ 2 - 5 * q ^ 5 * Q ^ 2) ^ 2 + (P ^ 2 - q ^ 5 * Q ^ 2) ^ 2 * Q ^ 2 *
        (20 * q * Y ^ 4 + 110 * q ^ 2 * Y ^ 3 + 350 * q ^ 3 * Y ^ 2 + 600 * q ^ 4 * Y +
          625 * q ^ 5)) := by
  dsimp only
  rw [hx, hs, hp, hy]
  have hn := normalized x c d h h'
  dsimp only at hn
  linear_combination A ^ 15 * Q ^ 6 * hn

private lemma clear_products {q S P Q Y e f : ℂ} (hQ : Q ≠ 0)
    (hv : (P ^ 2 - q ^ 5 * Q ^ 2) ^ 2 * Q * e = P * f ^ 5)
    (hu : Q * e ^ 5 = P * (P ^ 2 - 5 * q ^ 5 * Q ^ 2) ^ 2 * f)
    (hn : S * Q = 5 * (P ^ 2 * (P ^ 2 - 5 * q ^ 5 * Q ^ 2) ^ 2 +
      (P ^ 2 - q ^ 5 * Q ^ 2) ^ 2 * Q ^ 2 *
        (20 * q * Y ^ 4 + 110 * q ^ 2 * Y ^ 3 + 350 * q ^ 3 * Y ^ 2 + 600 * q ^ 4 * Y +
          625 * q ^ 5))) :
    S * e * f = 5 * P * (e ^ 6 + f *
      (20 * q * (f * Y) ^ 4 * f + 110 * q ^ 2 * (f * Y) ^ 3 * f ^ 2 +
        350 * q ^ 3 * (f * Y) ^ 2 * f ^ 3 + 600 * q ^ 4 * (f * Y) * f ^ 4 +
        625 * q ^ 5 * f ^ 5)) := by
  apply mul_right_cancel₀ hQ
  linear_combination e * f * hn - 5 * P * e * hu +
    5 * Q * f * (20 * q * Y ^ 4 + 110 * q ^ 2 * Y ^ 3 + 350 * q ^ 3 * Y ^ 2 +
      600 * q ^ 4 * Y + 625 * q ^ 5) * hv

private lemma analytic {q : ℂ} (hq : q ≠ 0) (h : ‖q‖ < 1) :
    let T := psi q - 5 * q ^ 3 * psi (q ^ 25)
    let R := psi q ^ 2 - 5 * q * psi (q ^ 5) ^ 2
    (16 * psi q ^ 5 - T * (T ^ 4 + 5 * T ^ 2 * R + 5 * R ^ 2)) * E q 5 * E q 25 =
      5 * psi (q ^ 5) * (E q 5 ^ 6 + E q 25 *
        (20 * q * E q 1 ^ 4 * E q 25 + 110 * q ^ 2 * E q 1 ^ 3 * E q 25 ^ 2 +
          350 * q ^ 3 * E q 1 ^ 2 * E q 25 ^ 3 + 600 * q ^ 4 * E q 1 * E q 25 ^ 4 +
          625 * q ^ 5 * E q 25 ^ 5)) := by
  let A := ratio (q ^ 5)
  let Q := psi (q ^ 25)
  let x := q / A
  let c := leftPiece (q ^ 5) / (A ^ 3 * Q)
  let d := rightPiece (q ^ 5) / (A ^ 2 * Q)
  have h5 := norm_pow_lt_one h (n := 5) (by decide)
  have h5' := pow_ne_zero 5 hq
  have ha : A ≠ 0 := ratio_ne h5' h5
  have hQ : Q ≠ 0 := psi_ne (pow_ne_zero _ hq) (norm_pow_lt_one h (n := 25) (by decide))
  have hx : q = A * x := (mul_div_cancel₀ _ ha).symm
  have hs : psi q = A ^ 3 * Q * (c + x * d + x ^ 3) := by
    rw [psi_split hq h]
    unfold c d x Q A at *
    field_simp
  have hp : psi (q ^ 5) ^ 2 = A ^ 5 * Q ^ 2 * (c * d + x ^ 5) := by
    have hp' := psi_sq h5' h5
    simp only [← pow_mul, Nat.reduceMul] at hp'
    rw [sub_eq_iff_eq_add.mp hp']
    unfold c d x Q A at *
    field_simp
  have hy : ratio (q ^ 5) - q - q ^ 2 / ratio (q ^ 5) = A * (1 - x - x ^ 2) := by
    unfold x A at *
    field_simp
  obtain ⟨hc, hd⟩ := scaled_constraints hq h
  have hn := homogeneous hx hs hp hy hc hd
  have hf := products h5' h5
  simp only [E, ← pow_mul, Nat.reduceMul] at hf
  dsimp only
  rw [euler_split h]
  exact clear_products hQ hf.1 hf.2 hn

end RogersRamanujanTheta

open RogersRamanujanTheta PowerSeries
open one_div_f1_pow_four_eight_twelve_two_dissection
open one_div_f1_cube_f5_two_dissection (represents_sub)
open FiveCoreAnalogsComplete (represents_expand)

/-- **Eta-quotient form of the Gladun–Chaudhary theta coefficient.** In the ring of integer
power series in $q$, let $\psi(q) = \sum_{m \ge 0} q^{m(m+1)/2}$ be the triangular theta series
and $E_k = (q^k; q^k)_\infty$ the Euler products, and set $\tau(q) = \psi(q) - 5q^3\psi(q^{25})$
and $\rho(q) = \psi(q)^2 - 5q\,\psi(q^5)^2$. Then
$$
\bigl(16\psi(q)^5 - \tau(q)\bigl(\tau(q)^4 + 5\tau(q)^2\rho(q) + 5\rho(q)^2\bigr)\bigr)E_5E_{25} =
5\psi(q^5)\bigl(E_5^6 + 20q\,E_1^4E_{25}^2 + 110q^2E_1^3E_{25}^3 + 350q^3E_1^2E_{25}^4 +
600q^4E_1E_{25}^5 + 625q^5E_{25}^6\bigr).
$$

This is Theorem 2 of the source, which writes
$g(0) = \bigl(16\psi(q)^5 - \tau(q)(\tau(q)^4 + 5\tau(q)^2\rho(q) + 5\rho(q)^2)\bigr)/(5\psi(q^5))$
as $E_5^5/E_{25} + 20q\,E_1^4E_{25}/E_5 + 110q^2E_1^3E_{25}^2/E_5 + 350q^3E_1^2E_{25}^3/E_5 +
600q^4E_1E_{25}^4/E_5 + 625q^5E_{25}^5/E_5$, multiplied through by $5\psi(q^5)E_5E_{25}$.

Source: S. E. Gladun and M. P. Chaudhary, *Connecting Ramanujan's Theta Functions, the
Rogers-Ramanujan Continued Fraction, and the Golden Ratio*, INTEGERS 25 (2025), Article A43,
Theorem 2 (`integers-2025-A43-thm-2`). -/
public theorem rogersRamanujan_theta_coeff_eta_quotient :
    let ψ : ℤ⟦X⟧ := triangularThetaSeries
    let τ : ℤ⟦X⟧ := ψ - 5 * X ^ 3 * expand 25 (by norm_num) ψ
    let ρ : ℤ⟦X⟧ := ψ ^ 2 - 5 * X * expand 5 (by norm_num) ψ ^ 2
    (16 * ψ ^ 5 - τ * (τ ^ 4 + 5 * τ ^ 2 * ρ + 5 * ρ ^ 2)) * qEulerProduct 5 * qEulerProduct 25 =
      5 * expand 5 (by norm_num) ψ *
        (qEulerProduct 5 ^ 6 + qEulerProduct 25 *
          (20 * X * qEulerProduct 1 ^ 4 * qEulerProduct 25 +
            110 * X ^ 2 * qEulerProduct 1 ^ 3 * qEulerProduct 25 ^ 2 +
            350 * X ^ 3 * qEulerProduct 1 ^ 2 * qEulerProduct 25 ^ 3 +
            600 * X ^ 4 * qEulerProduct 1 * qEulerProduct 25 ^ 4 +
            625 * X ^ 5 * qEulerProduct 25 ^ 5)) := by
  dsimp only
  have hX : Represents X (fun q ↦ q) := represents_X
  have h5 : Represents 5 (fun _ ↦ 5) := by simpa using represents_const 5
  have h16 : Represents 16 (fun _ ↦ 16) := by simpa using represents_const 16
  have h20 : Represents 20 (fun _ ↦ 20) := by simpa using represents_const 20
  have h110 : Represents 110 (fun _ ↦ 110) := by simpa using represents_const 110
  have h350 : Represents 350 (fun _ ↦ 350) := by simpa using represents_const 350
  have h600 : Represents 600 (fun _ ↦ 600) := by simpa using represents_const 600
  have h625 : Represents 625 (fun _ ↦ 625) := by simpa using represents_const 625
  have hψ := triangular_rep
  have hP := represents_expand 5 (by decide) hψ
  have hQ := represents_expand 25 (by decide) hψ
  have hT := represents_sub hψ ((h5.mul (hX.pow 3)).mul hQ)
  have hR := represents_sub (hψ.pow 2) ((h5.mul hX).mul (hP.pow 2))
  have hN := represents_sub (h16.mul (hψ.pow 5)) (hT.mul (((hT.pow 4).add
    ((h5.mul (hT.pow 2)).mul hR)).add (h5.mul (hR.pow 2))))
  have a := represents_euler 1 one_ne_zero
  have b := represents_euler 5 (by decide)
  have f := represents_euler 25 (by decide)
  have t₁ := ((h20.mul hX).mul (a.pow 4)).mul f
  have t₂ := ((h110.mul (hX.pow 2)).mul (a.pow 3)).mul (f.pow 2)
  have t₃ := ((h350.mul (hX.pow 3)).mul (a.pow 2)).mul (f.pow 3)
  have t₄ := ((h600.mul (hX.pow 4)).mul a).mul (f.pow 4)
  have t₅ := (h625.mul (hX.pow 5)).mul (f.pow 5)
  have hE := (b.pow 6).add (f.mul ((((t₁.add t₂).add t₃).add t₄).add t₅))
  exact ((hN.mul b).mul f).eq_of_eval ((h5.mul hP).mul hE) fun _ hq h ↦ analytic hq h

end MetaMathlibExt
