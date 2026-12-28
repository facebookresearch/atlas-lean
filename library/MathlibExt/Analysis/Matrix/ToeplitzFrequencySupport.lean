/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Testing the frequency support of a Toeplitz Vandermonde decomposition

For a supplied positive atomic decomposition, the three shifted diagonals of the localizing
matrix multiply each atom's weight by the same real trigonometric polynomial evaluated at its
frequency. This polynomial is nonnegative precisely on the oriented closed arc. The truncated
Vandermonde matrix still has independent columns when the number of atoms is less than the
Toeplitz matrix order, so its congruence detects the sign of every individual weight.
-/

@[expose] public section

open Finset Real
open scoped ComplexOrder ComplexConjugate

namespace Matrix
namespace ToeplitzArc

private noncomputable def phase (a : ℝ) := Complex.exp ((a : ℂ) * Complex.I)
private noncomputable def node (f : ℝ) := phase (2 * π * f)
private noncomputable def orientation (l h : ℝ) : ℝ := if l < h then 1 else if h < l then -1 else 0
private noncomputable def r₁ (l h : ℝ) : ℂ := phase (π * (l + h)) * (orientation l h : ℝ)
private noncomputable def r₀ (l h : ℝ) : ℝ := -2 * Real.cos (π * (h - l)) * orientation l h
private noncomputable def g (l h f : ℝ) :=
  2 * orientation l h * (Real.cos (2 * π * f - π * (l + h)) - Real.cos (π * (h - l)))
private def onArc (l h f : ℝ) := if l < h then l ≤ f ∧ f ≤ h else l ≤ f ∨ f ≤ h

private lemma pair (l h f : ℝ) :
    conj (r₁ l h) * node f + r₀ l h + r₁ l h * conj (node f) = (g l h f : ℂ) := by
  let a := π * (l + h)
  let b := 2 * π * f
  have hc : conj (phase a) * phase b = phase (b - a) := by
    simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add, Complex.ofReal_sub]
    congr 1; ring
  have hc' : phase a * conj (phase b) = conj (phase (b - a)) := by
    rw [← hc, map_mul, Complex.conj_conj]
  have hp : phase (b - a) + conj (phase (b - a)) = 2 * (Real.cos (b - a) : ℂ) := by
    rw [Complex.add_conj]
    simp only [phase, Complex.exp_ofReal_mul_I_re, Complex.ofReal_mul, Complex.ofReal_ofNat]
  dsimp only [r₁, r₀, g, node]
  simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_ofNat]
  change conj (phase a) * ↑(orientation l h) * phase b + _ +
    phase a * ↑(orientation l h) * conj (phase b) = _
  linear_combination (orientation l h : ℂ) * (hc + hc' + hp)

private lemma sine_sign {f x : ℝ} (hf : f ∈ Set.Ico 0 1) (hx : x ∈ Set.Ico 0 1) :
    (0 ≤ Real.sin (π * (f - x)) ↔ x ≤ f) ∧ (Real.sin (π * (f - x)) ≤ 0 ↔ f ≤ x) := by
  have lt1 : f - x < 1 := by linarith [hx.1, hf.2]
  have gt1 : -(1 : ℝ) < f - x := by linarith [hx.2, hf.1]
  rcases lt_trichotomy f x with h | rfl | h
  · have hs : Real.sin (π * (f - x)) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt
      (mul_neg_of_pos_of_neg Real.pi_pos (sub_neg.mpr h))
      (by nlinarith [mul_lt_mul_of_pos_left gt1 Real.pi_pos])
    simp [h.le, h.not_ge, hs.le, hs.not_ge]
  · simp
  · have hs : 0 < Real.sin (π * (f - x)) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos (sub_pos.mpr h)) (by nlinarith [mul_lt_mul_of_pos_left lt1 Real.pi_pos])
    simp [h.le, h.not_ge, hs.le, hs.not_ge]

private lemma g_nonneg {l h f : ℝ} (hl : l ∈ Set.Ico 0 1) (hh : h ∈ Set.Ico 0 1)
    (hf : f ∈ Set.Ico 0 1) (hne : l ≠ h) : 0 ≤ g l h f ↔ onArc l h f := by
  rw [g, Real.cos_sub_cos, show (2 * π * f - π * (l + h) + π * (h - l)) / 2 = π * (f - l) by ring,
    show (2 * π * f - π * (l + h) - π * (h - l)) / 2 = π * (f - h) by ring]
  let x := Real.sin (π * (f - l))
  let y := Real.sin (π * (f - h))
  change 0 ≤ 2 * orientation l h * (-(2 : ℝ) * x * y) ↔ _
  have hL := sine_sign hf hl
  have hH := sine_sign hf hh
  by_cases H : l < h
  · rw [onArc, orientation, ite_eq_left H, ite_eq_left H]
    have hz : 0 ≤ 2 * 1 * (-2 * x * y) ↔ x * y ≤ 0 := by
      constructor <;> intro a <;> nlinarith only [a]
    rw [hz, mul_nonpos_iff]
    change ((0 ≤ x ∧ y ≤ 0) ∨ (x ≤ 0 ∧ 0 ≤ y)) ↔ _
    dsimp only [x, y]; rw [hL.1, hH.2, hL.2, hH.1]; grind
  · have H' : h < l := lt_of_le_of_ne (le_of_not_gt H) hne.symm
    rw [onArc, orientation, ite_eq_right H, ite_eq_right H, ite_eq_left H']
    have hz : 0 ≤ 2 * (-1) * (-2 * x * y) ↔ 0 ≤ x * y := by
      constructor <;> intro a <;> nlinarith only [a]
    rw [hz, mul_nonneg_iff]; dsimp only [x, y]; rw [hL.1, hH.1, hL.2, hH.2]; grind

variable {n r : ℕ}

private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private noncomputable def localize (l h : ℝ) (T : M (n + 1)) : M n := of fun i j ↦
  r₁ l h * T i.castSucc j.succ + (r₀ l h : ℂ) * T i.castSucc j.castSucc +
    conj (r₁ l h) * T i.succ j.castSucc
private noncomputable def frame (f : Fin r → ℝ) : Matrix (Fin n) (Fin r) ℂ :=
  of fun i k ↦ node (f k) ^ i.val

private lemma factorization (l h : ℝ) (T : M (n + 1)) (p f : Fin r → ℝ)
    (hT : ∀ i j, T i j = ∑ k, (p k : ℂ) * node (f k) ^ i.val * conj (node (f k) ^ j.val)) :
    localize l h T = frame f * diagonal (fun k ↦ ((p k * g l h (f k) : ℝ) : ℂ)) * (frame f)ᴴ := by
  apply Matrix.ext; intro i j
  rw [Matrix.mul_apply]; simp only [mul_diagonal]
  simp only [localize, of_apply, hT, Fin.val_castSucc, Fin.val_succ, pow_succ, map_mul,
    Finset.mul_sum, ← sum_add_distrib, conjTranspose_apply, frame, Complex.star_def,
    Complex.ofReal_mul]
  apply sum_congr rfl; intro k _; rw [← pair]; ring

private lemma recover_diagonal (f : Fin r → ℝ) (hr : r ≤ n)
    (hz : Function.Injective fun k ↦ node (f k)) (w : Fin r → ℂ) :
    ((frame f : Matrix (Fin n) (Fin r) ℂ) * diagonal w * (frame f)ᴴ).PosSemidef ↔ ∀ k, 0 ≤ w k := by
  constructor
  · intro h
    let U : M r := (vandermonde fun k ↦ node (f k))ᵀ
    have heq : (frame f * diagonal w * (frame f)ᴴ : M n).submatrix
        (Fin.castLE hr) (Fin.castLE hr) = U * diagonal w * Uᴴ := by
      ext i j
      simp [Matrix.mul_apply, submatrix_apply, conjTranspose_apply, U, frame, vandermonde_apply]
    have hU := h.submatrix (Fin.castLE hr)
    rw [heq] at hU
    have hu : IsUnit Uᴴ := by
      rw [isUnit_iff_isUnit_det, det_conjTranspose, isUnit_iff_ne_zero]
      exact star_ne_zero.mpr (by simpa [U] using det_vandermonde_ne_zero_iff.mpr hz)
    apply posSemidef_diagonal_iff.mp
    apply (IsUnit.posSemidef_star_left_conjugate_iff hu).mp
    simpa only [star_eq_conjTranspose, conjTranspose_conjTranspose] using hU
  · intro h
    exact (posSemidef_diagonal_iff.mpr h).mul_mul_conjTranspose_same _

end ToeplitzArc

open ToeplitzArc in
/-- **Frequency support of a supplied positive Toeplitz Vandermonde decomposition.**
Let $T_{ij}=t_{j-i}=\sum_k p_k z_k^i\overline{z_k^j}$ have $r<N$ distinct nodes
$z_k=e^{2\pi i f_k}$ and positive weights. Use representatives in $[0,1)$, identifying $1$ with
$0$. For distinct endpoints $l,h$, put $\sigma=\operatorname{sgn}(h-l)$,
$r_1=e^{i\pi(l+h)}\sigma$, $r_0=-2\cos(\pi(h-l))\sigma$ and $r_{-1}=\overline{r_1}$.
Then the order-$(N-1)$ localizing matrix with entries
$r_1 t_{j-i+1}+r_0 t_{j-i}+r_{-1} t_{j-i-1}$ is positive semidefinite exactly when all
frequencies lie in the closed arc from $l$ to $h$: $[l,h]$ if $l<h$, otherwise
$[l,1)\cup[0,h]$. Here $N=n+1$, so $r\le n$ ensures the truncated Vandermonde columns remain
independent. No existence or uniqueness of the supplied decomposition is asserted.

Source: Z. Yang and L. Xie, *Frequency-selective Vandermonde decomposition of Toeplitz matrices
with applications*, Signal Processing 142 (2018), 157–167
(https://doi.org/10.1016/j.sigpro.2017.07.024),
read in arXiv:1605.02431v1, (3), p. 2; (14)–(16), Theorem 2 and (21)–(23), pp. 3–4
(https://arxiv.org/pdf/1605.02431v1#page=3). This is the support equivalence in their proof
for a supplied rank-deficient decomposition, not the full decomposition theorem. -/
theorem toeplitz_arc_localizer_posSemidef_iff {n r : ℕ} {l h : ℝ}
    (hl : l ∈ Set.Ico 0 1) (hh : h ∈ Set.Ico 0 1) (hne : l ≠ h) (hr : r ≤ n)
    (f p : Fin r → ℝ) (hf : ∀ k, f k ∈ Set.Ico 0 1)
    (hz : Function.Injective fun k ↦ Complex.exp (((2 * π * f k : ℝ) : ℂ) * Complex.I))
    (hp : ∀ k, 0 < p k) (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hT : ∀ i j, T i j = ∑ k, let z := Complex.exp (((2 * π * f k : ℝ) : ℂ) * Complex.I)
      (p k : ℂ) * z ^ i.val * conj (z ^ j.val)) :
    let σ : ℝ := if l < h then 1 else if h < l then -1 else 0
    let a := Complex.exp (((π * (l + h) : ℝ) : ℂ) * Complex.I) * (σ : ℂ)
    let b : ℝ := -2 * Real.cos (π * (h - l)) * σ
    (of fun i j : Fin n ↦ a * T i.castSucc j.succ + (b : ℂ) * T i.castSucc j.castSucc +
      conj a * T i.succ j.castSucc).PosSemidef ↔
      ∀ k, if l < h then l ≤ f k ∧ f k ≤ h else l ≤ f k ∨ f k ≤ h := by
  change (localize l h T).PosSemidef ↔ ∀ k, onArc l h (f k)
  rw [factorization l h T p f hT, recover_diagonal f hr hz]
  apply forall_congr'; intro k
  rw [Complex.zero_le_real, mul_nonneg_iff_of_pos_left (hp k), g_nonneg hl hh (hf k) hne]

end Matrix
