/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.LiminfLimsup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Chernoff lower bound

Splitting the overlap of two spectral bases with a projection and its complement bounds
classical testing overlap by four times the equal-prior quantum error. For tensor powers the
weights factor over coordinates. To bound the resulting classical overlap from below, we
smooth the minimum in log coordinates and iterate a one-letter inequality. Its slope always
lies in the open unit interval, even when the two states have different supports.

## References

* [M. Nussbaum and A. Szkoła, *The Chernoff lower bound for symmetric quantum hypothesis
  testing* (§2, Theorem 2.2, Eq. (9))][nussbaum2009chernoff]
-/

open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder
open Matrix

namespace WantedExt.QuantumInformation.QuantumChernoffLowerBoundWanted

variable {d : Type*} [Fintype d] [DecidableEq d]

private noncomputable def spectralMatrix (U : Matrix d d ℂ) (a : d → ℝ) : Matrix d d ℂ :=
  U * diagonal (fun i => (a i : ℂ)) * Uᴴ

private lemma diagonal_trace (X : Matrix d d ℂ) (a b : d → ℝ) :
    (diagonal (fun i => (a i : ℂ)) * X * diagonal (fun j => (b j : ℂ)) * Xᴴ).trace.re =
      ∑ i, ∑ j, a i * b j * Complex.normSq (X i j) := by
  simp only [trace, diag_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul, Complex.mul_re, Complex.mul_im,
    Complex.normSq_apply]
  ring

private lemma trace_spectral_mul (U V : Matrix d d ℂ) (a b : d → ℝ) :
    ((spectralMatrix U a * spectralMatrix V b).trace).re =
      ∑ i, ∑ j, a i * b j * Complex.normSq ((Uᴴ * V) i j) := by
  rw [← diagonal_trace, conjTranspose_mul, conjTranspose_conjTranspose, spectralMatrix,
    spectralMatrix, Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.trace_mul_comm U]
  simp only [Matrix.mul_assoc]

private lemma test_trace (U V T : Matrix d d ℂ) (a : d → ℝ) (hV : V * Vᴴ = 1)
    (hh : T.IsHermitian) (hp : T * T = T) :
    (T * spectralMatrix U a).trace.re =
      ∑ i, ∑ j, a i * Complex.normSq ((Uᴴ * T * V) i j) := by
  have h := diagonal_trace (Uᴴ * T * V) a (fun _ => 1)
  simp only [Complex.ofReal_one, diagonal_one, mul_one, conjTranspose_mul,
    conjTranspose_conjTranspose, hh.eq] at h
  rw [← h, spectralMatrix]
  have he : Uᴴ * T * V * (Vᴴ * (T * U)) = Uᴴ * T * U := by
    calc _ = Uᴴ * (T * (V * Vᴴ) * T) * U := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [hV, mul_one, hp, Matrix.mul_assoc]
  rw [Matrix.mul_assoc (diagonal _), he, ← Matrix.mul_assoc T, Matrix.trace_mul_cycle,
    Matrix.trace_mul_comm (diagonal _)]
  simp only [Matrix.mul_assoc]

-- Split each overlap amplitude with T + (1 - T), then sum in the two eigenbases.
private lemma projection_overlap (U V T : Matrix d d ℂ) (a b : d → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1)
    (hh : T.IsHermitian) (hp : T * T = T) :
    (∑ i, ∑ j, min (a i) (b j) * Complex.normSq ((Uᴴ * V) i j)) ≤
      2 * (T * spectralMatrix U a + (1 - T) * spectralMatrix V b).trace.re := by
  let S := 1 - T
  have hS : S.IsHermitian := Matrix.isHermitian_one.sub hh
  have hSS : S * S = S := by simp [S, sub_mul, mul_sub, hp]
  let X := Uᴴ * T * V
  let Y := Uᴴ * S * V
  have hXY : X + Y = Uᴴ * V := by
    rw [← add_mul, ← mul_add, show T + S = 1 by dsimp [S]; abel, mul_one]
  have hY : (Vᴴ * S * U) = Yᴴ := by simp [Y, hS.eq, Matrix.mul_assoc]
  rw [Matrix.trace_add, Complex.add_re, test_trace U V T a hV hh hp,
    test_trace V U S b hU hS hSS, hY, Finset.sum_comm (f := fun j i => b j * _)]
  change _ ≤ 2 * ((∑ i, ∑ j, a i * Complex.normSq (X i j)) +
    ∑ i, ∑ j, b j * Complex.normSq (Yᴴ j i))
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.normSq_conj, ← hXY,
    Matrix.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hn (x y : ℂ) : Complex.normSq (x + y) ≤ 2 * (Complex.normSq x + Complex.normSq y) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
    nlinarith [sq_nonneg (x.re - y.re), sq_nonneg (x.im - y.im)]
  have h₁ := mul_le_mul_of_nonneg_left (hn (X i j) (Y i j)) (le_min (ha i) (hb j))
  have h₂ := mul_le_mul_of_nonneg_right (min_le_left (a i) (b j)) (Complex.normSq_nonneg (X i j))
  have h₃ := mul_le_mul_of_nonneg_right (min_le_right (a i) (b j)) (Complex.normSq_nonneg (Y i j))
  linarith only [h₁, h₂, h₃]

private noncomputable def tensor (n : ℕ) (A : Matrix d d ℂ) : Matrix (Fin n → d) (Fin n → d) ℂ :=
  Matrix.of fun i j => ∏ k, A (i k) (j k)

omit [DecidableEq d] in
private lemma tensor_mul (n : ℕ) (A B : Matrix d d ℂ) :
    tensor n (A * B) = tensor n A * tensor n B := by
  ext i j
  simp only [tensor, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum _

omit [Fintype d] [DecidableEq d] in
private lemma tensor_star (n : ℕ) (A : Matrix d d ℂ) : tensor n Aᴴ = (tensor n A)ᴴ := by
  ext i j
  simp [tensor, Matrix.conjTranspose_apply]

omit [Fintype d] in
private lemma tensor_diagonal (n : ℕ) (a : d → ℂ) :
    tensor n (diagonal a) = diagonal (fun i => ∏ k, a (i k)) := by
  ext i j
  simp only [tensor, Matrix.of_apply, diagonal_apply, Finset.prod_ite_zero,
    Finset.mem_univ, true_implies, funext_iff]

private lemma tensor_unitary (n : ℕ) {U : Matrix d d ℂ} (hU : U * Uᴴ = 1) :
    tensor n U * (tensor n U)ᴴ = 1 := by
  rw [← tensor_star, ← tensor_mul, hU, ← Matrix.diagonal_one, tensor_diagonal]
  simp

private lemma tensor_spectralMatrix (n : ℕ) (U : Matrix d d ℂ) (a : d → ℝ) :
    tensor n (spectralMatrix U a) = spectralMatrix (tensor n U) (fun i => ∏ k, a (i k)) := by
  simp [spectralMatrix, tensor_mul, tensor_diagonal, tensor_star]

open Real

-- In logarithmic coordinates this lies below both arguments. Increasing R makes
-- its slope vary more slowly, at the cost of a smaller initial value.
private noncomputable def logPotential (R x y : ℝ) : ℝ :=
  (x + y - √((x - y) ^ 2 + R ^ 2)) / 2

private noncomputable def potential (R x y : ℝ) : ℝ :=
  if 0 < x ∧ 0 < y then exp (logPotential R (log x) (log y)) else 0

private lemma potential_nonneg (R x y : ℝ) : 0 ≤ potential R x y := by
  unfold potential
  split <;> positivity

private lemma potential_le_min (R : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    potential R x y ≤ min x y := by
  unfold potential
  split
  · next h =>
      have hh := abs_le.mp (abs_le_sqrt (x := log x - log y) (le_add_of_nonneg_right (sq_nonneg R)))
      apply le_min
      · rw [← exp_log h.1]; apply exp_le_exp.mpr; unfold logPotential; rw [log_exp]; linarith
      · rw [← exp_log h.2]; apply exp_le_exp.mpr; unfold logPotential; rw [log_exp]; linarith
  · exact le_min hx hy

-- A supporting parabola for the square root supplies one slope for *all* next letters.
private lemma potential_slope {R x y : ℝ} (hR : 0 < R) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∀ u v ε : ℝ, 0 ≤ ε → (u - v) ^ 2 ≤ 4 * R * ε →
      logPotential R x y + u * (1 - s) + v * s - ε ≤ logPotential R (x + u) (y + v) := by
  let z := x - y
  let L := √(z ^ 2 + R ^ 2)
  have hRL : R ≤ L := le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg z))
  have hL : 0 < L := hR.trans_le hRL
  have hz : |z| < L := by
    apply (Real.lt_sqrt (abs_nonneg _)).2
    rw [sq_abs]; linarith [sq_pos_of_pos hR]
  have hz' := abs_lt.mp hz
  have hdiv : -1 < z / L ∧ z / L < 1 := by
    constructor
    · rw [lt_div_iff₀ hL]; linarith
    · rw [div_lt_iff₀ hL]; linarith
  refine ⟨(1 + z / L) / 2, ⟨by linarith [hdiv.1], by linarith [hdiv.2]⟩, ?_⟩
  intro u v ε hε hb
  let M := √(((x + u) - (y + v)) ^ 2 + R ^ 2)
  have hM : M ^ 2 = ((x + u) - (y + v)) ^ 2 + R ^ 2 := Real.sq_sqrt (by positivity)
  have hL2 : L ^ 2 = (x - y) ^ 2 + R ^ 2 := Real.sq_sqrt (by positivity)
  change (x + y - L) / 2 + u * (1 - (1 + z / L) / 2) + v * ((1 + z / L) / 2) - ε ≤
    (x + u + (y + v) - M) / 2
  dsimp only [z]
  field_simp
  nlinarith [sq_nonneg (M - L), mul_nonneg (sub_nonneg.mpr hRL) hε]

variable {α : Type*} [Fintype α]

private lemma potential_factor {R x y : ℝ} (hR : 0 < R) (hx : 0 < x) (hy : 0 < y) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∀ a b ε : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ ε →
      (log a - log b) ^ 2 ≤ 4 * R * ε →
      potential R x y * exp (-ε) * (a ^ (1 - s) * b ^ s) ≤ potential R (x * a) (y * b) := by
  obtain ⟨s, hs, h⟩ := potential_slope (x := log x) (y := log y) hR
  refine ⟨s, hs, ?_⟩
  intro a b ε ha hb hε hsize
  rcases ha.eq_or_lt with rfl | ha
  · simpa [Real.zero_rpow (sub_pos.mpr hs.2).ne'] using potential_nonneg R 0 (y * b)
  rcases hb.eq_or_lt with rfl | hb
  · simpa [Real.zero_rpow hs.1.ne'] using potential_nonneg R (x * a) 0
  simp only [potential, hx, hy, mul_pos hx ha, mul_pos hy hb, and_self, ite_true,
    Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, ← Real.exp_add,
    Real.log_mul hx.ne' ha.ne', Real.log_mul hy.ne' hb.ne', Real.exp_le_exp]
  linarith only [h (log a) (log b) ε hε hsize]

-- One exponential lower bound, uniform in the two initial masses.
private lemma potential_step (a b w : α → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hw : ∀ i, 0 ≤ w i) {r ε : ℝ} (hε : 0 < ε)
    (hc : ∀ s ∈ Set.Ioo (0 : ℝ) 1, exp r ≤ ∑ i, w i * (a i ^ (1 - s) * b i ^ s)) :
    ∃ R : ℝ, ∀ x y : ℝ, exp (r - ε) * potential R x y ≤
      ∑ i, w i * potential R (x * a i) (y * b i) := by
  let K := ∑ i, (log (a i) - log (b i)) ^ 2
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let R := (K + 1) / ε
  have hR : 0 < R := div_pos (by linarith) hε
  have hsize (i : α) : (log (a i) - log (b i)) ^ 2 ≤ 4 * R * ε := by
    have hi : (log (a i) - log (b i)) ^ 2 ≤ K :=
      Finset.single_le_sum (fun j _ => sq_nonneg (log (a j) - log (b j))) (Finset.mem_univ i)
    have : R * ε = K + 1 := div_mul_cancel₀ _ hε.ne'
    linarith
  refine ⟨R, fun x y => ?_⟩
  by_cases hxy : 0 < x ∧ 0 < y
  · obtain ⟨s, hs, h⟩ := potential_factor hR hxy.1 hxy.2
    let c := potential R x y * exp (-ε)
    have hc0 : 0 ≤ c := mul_nonneg (potential_nonneg ..) (exp_pos _).le
    calc exp (r - ε) * potential R x y = c * exp r := by rw [sub_eq_add_neg, exp_add]; ring
         _ ≤ c * ∑ i, w i * (a i ^ (1 - s) * b i ^ s) := mul_le_mul_of_nonneg_left (hc s hs) hc0
         _ ≤ _ := by
           rw [Finset.mul_sum]
           refine Finset.sum_le_sum fun i _ => ?_
           rw [mul_left_comm]
           exact mul_le_mul_of_nonneg_left (h _ _ _ (ha i) (hb i) hε.le (hsize i)) (hw i)
  · simp only [potential, ite_eq_right hxy, mul_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (potential_nonneg ..)

-- The comparison with the minimum is delayed until the last letter, so the
-- strict-interior slope can depend on both accumulated masses at every step.
private lemma iterate_step (a b w : α → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hw : ∀ i, 0 ≤ w i) {R t : ℝ}
    (hstep : ∀ x y : ℝ, exp t * potential R x y ≤ ∑ i, w i * potential R (x * a i) (y * b i))
    (n : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    exp t ^ n * potential R x y ≤ ∑ z : Fin n → α, (∏ k, w (z k)) *
      min (x * ∏ k, a (z k)) (y * ∏ k, b (z k)) := by
  classical
  induction n generalizing x y with
  | zero => simpa using potential_le_min R hx hy
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => α)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    calc exp t ^ (n + 1) * potential R x y = exp t ^ n * (exp t * potential R x y) := by ring
         _ ≤ exp t ^ n * ∑ i, w i * potential R (x * a i) (y * b i) :=
           mul_le_mul_of_nonneg_left (hstep x y) (by positivity)
         _ ≤ _ := by
           rw [Finset.mul_sum]
           apply Finset.sum_le_sum fun i _ => ?_
           rw [mul_left_comm]
           have hi := mul_le_mul_of_nonneg_left (ih (x * a i) (y * b i)
             (mul_nonneg hx (ha i)) (mul_nonneg hy (hb i))) (hw i)
           simpa only [Finset.mul_sum, mul_assoc] using hi

private noncomputable def wordOverlap (a b w : α → ℝ) (n : ℕ) : ℝ :=
  ∑ z : Fin n → α, (∏ k, w (z k)) * min (∏ k, a (z k)) (∏ k, b (z k))

private lemma classical_lower (a b w : α → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hw : ∀ i, 0 ≤ w i) {r ε : ℝ} (hε : 0 < ε)
    (hc : ∀ s ∈ Set.Ioo (0 : ℝ) 1, exp r ≤ ∑ i, w i * (a i ^ (1 - s) * b i ^ s)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, exp (r - ε) ^ n * c ≤ wordOverlap a b w n := by
  obtain ⟨R, hR⟩ := potential_step a b w ha hb hw hε hc
  refine ⟨potential R 1 1, by simp [potential, exp_pos], fun n => ?_⟩
  simpa only [wordOverlap, one_mul] using
    iterate_step a b w ha hb hw hR n 1 1 zero_le_one zero_le_one

open Filter

-- Prefactors disappear in the normalized logarithm; working strictly between
-- two extended reals also covers disjoint supports without a separate limit.
private lemma asymptotic_lower (a b w : α → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hw : ∀ i, 0 ≤ w i) (E : ℕ → ℝ) (e : EReal)
    (he : ∀ n, wordOverlap a b w n ≤ 4 * E n)
    (hc : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      e ≤ ENNReal.log (ENNReal.ofReal (∑ i, w i * (a i ^ (1 - s) * b i ^ s)))) :
    e ≤ liminf (fun n : ℕ => ((1 / (n : ℝ) : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (E n)))
      atTop := by
  by_contra! h
  obtain ⟨l, hl, hle⟩ := EReal.exists_between_coe_real h
  obtain ⟨r, hlr, hre⟩ := EReal.exists_between_coe_real hle
  have hrl : l < r := EReal.coe_lt_coe_iff.mp hlr
  let ε := (r - l) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hrl)
  obtain ⟨c, hc0, hword⟩ := classical_lower a b w ha hb hw hε (r := r) (by
    intro s hs
    have hlog := hre.trans_le (hc s hs)
    rw [ENNReal.log_ofReal] at hlog
    split at hlog
    · exact (not_lt_bot hlog).elim
    · next hpos =>
        exact (Real.exp_le_exp.mpr (EReal.coe_lt_coe_iff.mp hlog).le).trans_eq
          (exp_log (lt_of_not_ge hpos)))
  obtain ⟨N, hN⟩ := exists_nat_gt (-log (c / 4) / ε)
  apply hl.not_ge
  apply le_liminf_of_le (h := ?_)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hn0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hbig : -log (c / 4) < (n : ℝ) * ε := (div_lt_iff₀ hε).mp (hN.trans_le (by exact_mod_cast hn))
  have hlow := (hword n).trans (he n)
  have hprod : exp (r - ε) ^ n * (c / 4) ≤ E n := by linarith
  have hpos : 0 < exp (r - ε) ^ n * (c / 4) := by positivity
  have hlog := log_le_log hpos hprod
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hlog
  rw [ENNReal.log_ofReal_of_pos (hpos.trans_le hprod), ← EReal.coe_mul, EReal.coe_le_coe_iff,
    one_div_mul_eq_div, le_div_iff₀ hnR]
  dsimp only [ε] at hlog hbig
  linarith

private lemma tensor_overlap (U V : Matrix d d ℂ) (a b : d → ℝ) (n : ℕ)
    (P : Matrix (Fin n → d) (Fin n → d) ℂ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1) (hh : P.IsHermitian) (hp : P * P = P) :
    wordOverlap (fun ij : d × d => a ij.1) (fun ij => b ij.2)
      (fun ij => Complex.normSq ((Uᴴ * V) ij.1 ij.2)) n ≤
      2 * (P * tensor n (spectralMatrix U a) +
        (1 - P) * tensor n (spectralMatrix V b)).trace.re := by
  rw [tensor_spectralMatrix, tensor_spectralMatrix]
  refine le_trans (le_of_eq ?_) (projection_overlap (tensor n U) (tensor n V) P
    (fun i => ∏ k, a (i k)) (fun j => ∏ k, b (j k))
    (fun _ => Finset.prod_nonneg fun _ _ => ha _) (fun _ => Finset.prod_nonneg fun _ _ => hb _)
    (tensor_unitary n hU) (tensor_unitary n hV) hh hp)
  rw [← tensor_star, ← tensor_mul, ← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => d) (fun _ => d))
  intro z
  change _ = min (∏ k, a (z k).1) (∏ k, b (z k).2) *
    Complex.normSq (∏ k : Fin n, (Uᴴ * V) (z k).1 (z k).2)
  rw [map_prod, mul_comm]

-- Trace normalization makes the inputs states; the homogeneous estimate does not require it.
set_option linter.unusedVariables false in
/-- **Quantum Chernoff lower bound for symmetric hypothesis testing.** Let `ρ₀` and `ρ₁` be
positive-semidefinite, trace-one complex matrices on a finite nonempty orthonormal basis `d`.
For every sequence of Hermitian idempotent test matrices `T n` on the tensor basis `Fin n → d`,
let `(ρ^{⊗n}) i j = ∏ k : Fin n, ρ (i k) (j k)` and
`Err(T n) = ½ Re Tr[T n * ρ₀^{⊗n} + (1 - T n) * ρ₁^{⊗n}]`. Then
`liminf_{n→∞} (1/n) log Err(T n) ≥ inf_{0≤s≤1} log Re Tr[ρ₀^{1-s} ρ₁^s]`.
The matrix powers use real continuous functional calculus, with scalar `0 ^ 0 = 1` at the
endpoints. Logarithms are `ENNReal.log` after `ENNReal.ofReal`, so `log 0 = ⊥`; the infimum
and liminf are in `EReal`. The empty tensor product is the one-dimensional identity, and the
rate at `n = 0` uses the totalized reciprocal `1 / 0 = 0`, which does not affect the liminf.

Source: M. Nussbaum and A. Szkoła, _The Chernoff lower bound for symmetric quantum hypothesis
testing_, Ann. Stat. 37 (2009), 1040–1057, Section 2, Eq. (9), Theorem 2.2.
https://doi.org/10.1214/08-AOS593 -/
@[nolint unusedArguments]
public theorem quantumChernoffLowerBound {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] (ρ₀ ρ₁ : Matrix d d ℂ)
    (hρ₀ : ρ₀.PosSemidef) (hρ₁ : ρ₁.PosSemidef)
    (htr₀ : ρ₀.trace = 1) (htr₁ : ρ₁.trace = 1)
    (T : (n : ℕ) → Matrix (Fin n → d) (Fin n → d) ℂ)
    (hT : ∀ n, T n * T n = T n ∧ (T n).IsHermitian) :
    let tensorPowState (ρ : Matrix d d ℂ) (n : ℕ) :
        Matrix (Fin n → d) (Fin n → d) ℂ :=
      Matrix.of fun i j => ∏ k : Fin n, ρ (i k) (j k)
    let symmTestingErr (n : ℕ) : ℝ :=
      (1 / 2 : ℝ) *
        (Matrix.trace (T n * tensorPowState ρ₀ n +
          (1 - T n) * tensorPowState ρ₁ n)).re
    let quantumChernoffCoeff (s : ℝ) : ℝ :=
      (Matrix.trace (cfc (fun x : ℝ => x ^ (1 - s)) ρ₀ *
        cfc (fun x : ℝ => x ^ s) ρ₁)).re
    let quantumChernoffExponent : EReal :=
      ⨅ s : Set.Icc (0 : ℝ) 1, ENNReal.log (ENNReal.ofReal (quantumChernoffCoeff s))
    let symmTestingRate (n : ℕ) : EReal :=
      ((1 / (n : ℝ) : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (symmTestingErr n))
    quantumChernoffExponent ≤ Filter.liminf symmTestingRate Filter.atTop := by
  intro tensorPowState symmTestingErr quantumChernoffCoeff quantumChernoffExponent symmTestingRate
  let U : Matrix d d ℂ := hρ₀.isHermitian.eigenvectorUnitary
  let V : Matrix d d ℂ := hρ₁.isHermitian.eigenvectorUnitary
  let a := hρ₀.isHermitian.eigenvalues
  let b := hρ₁.isHermitian.eigenvalues
  let w := fun ij : d × d => Complex.normSq ((Uᴴ * V) ij.1 ij.2)
  have hA : ρ₀ = spectralMatrix U a := hρ₀.isHermitian.spectral_theorem
  have hB : ρ₁ = spectralMatrix V b := hρ₁.isHermitian.spectral_theorem
  apply asymptotic_lower (fun ij : d × d => a ij.1) (fun ij => b ij.2) w
    (fun _ => hρ₀.eigenvalues_nonneg _) (fun _ => hρ₁.eigenvalues_nonneg _)
    (fun _ => Complex.normSq_nonneg _) symmTestingErr quantumChernoffExponent
  · intro n
    have hn := tensor_overlap U V a b n (T n) hρ₀.eigenvalues_nonneg hρ₁.eigenvalues_nonneg
      (Unitary.coe_mul_star_self hρ₀.isHermitian.eigenvectorUnitary)
      (Unitary.coe_mul_star_self hρ₁.isHermitian.eigenvectorUnitary) (hT n).2 (hT n).1
    rw [← hA, ← hB] at hn
    change _ ≤ 4 * (1 / 2 * (T n * tensor n ρ₀ + (1 - T n) * tensor n ρ₁).trace.re)
    linarith only [hn]
  · intro s hs
    refine (iInf_le _ (⟨s, hs.1.le, hs.2.le⟩ : Set.Icc (0 : ℝ) 1)).trans_eq ?_
    congr 2
    change (cfc _ ρ₀ * cfc _ ρ₁).trace.re = _
    rw [hρ₀.isHermitian.cfc_eq, hρ₁.isHermitian.cfc_eq]
    change (spectralMatrix U (fun i => a i ^ (1 - s)) *
      spectralMatrix V (fun j => b j ^ s)).trace.re = _
    rw [trace_spectral_mul, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

end WantedExt.QuantumInformation.QuantumChernoffLowerBoundWanted
