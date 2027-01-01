/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Sup norm of unimodular polynomials (Erdős Problem 230)

Erdős Problem 230 (Erdős and Newman): let `P(z) = ∑_{1 ≤ k ≤ n} a_k z^k` with `|a_k| = 1`. Is there
`c > 0` such that `max_{|z| = 1} |P(z)| ≥ (1 + c) √n` for all `n ≥ 2`?
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
import MathlibExt.Analysis.FlatLittlewood.RudinShapiro
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

namespace MathlibExt.Analysis.UnimodularPolynomialSupNormErdosProblem230Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #230, https://www.erdosproblems.com/230.
UnsolvedMath record UM-30006782 (`EP-230`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Coefficients are `a : ℕ → ℂ` with `|a_k| = 1` for `1 ≤ k ≤ n`; the maximum over the unit circle is a
real supremum. Compared with the formal-conjectures statement `ErdosProblems/230.lean` (equivalent;
no code imported).
-/

/-- For `n ∈ ℕ` and complex coefficients `a_1, …, a_n`, `sup_{|z| = 1} |∑_{k=1}^n a_k z^k|`. -/
noncomputable def circleSupNorm (n : ℕ) (a : ℕ → ℂ) : ℝ :=
  ⨆ z : Metric.sphere (0 : ℂ) 1, ‖∑ k ∈ Finset.Icc 1 n, a k * (z : ℂ) ^ k‖

/-- Erdős Problem 230 (Erdős and Newman): there is `c > 0` such that every polynomial
`P(z) = ∑_{k=1}^n a_k z^k` with `|a_k| = 1` and `n ≥ 2` has `max_{|z| = 1} |P(z)| ≥ (1 + c) √n`. -/
def unimodularPolynomialSupNormGap : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ a : ℕ → ℂ, (∀ k ∈ Finset.Icc 1 n, ‖a k‖ = 1) →
    (1 + c) * Real.sqrt n ≤ circleSupNorm n a

open Finset Real Complex MathlibExt.Analysis.FlatLittlewood
open scoped ComplexConjugate

/-
Only the upper bound is needed. For even `n`, the quadratic chirp has Fourier transform
of constant modulus `√n` at the `n`th roots of unity. We taper the coefficients near the
ends to obtain a bound between the roots as well.

* `exists_window` convolves a long box with three short boxes of width `m`.
* `window_bound` centres the Fourier sum at the nearest root. Replacing the remaining
  quadratic phase by one gives a single window coefficient by orthogonality. Its error
  costs two factors of the distance to that root, enough to cancel two of the four boxes.
  The other two are estimated together by `box_energy`.
* `complete_window` uses Rudin–Shapiro signs to restore modulus one on the two end strips.
  After removing a linear phase, the variation there is bounded for fixed `m / √n`.
* `choose_sizes` first makes `m / √n` large, then takes `n` large with that ratio fixed.
-/

noncomputable section

private def phase (n : ℕ) : ℂ := Complex.exp (π * I / n)
private def root (n : ℕ) : ℂ := phase n ^ 2
private def chirp (n k : ℕ) : ℂ := phase n ^ (k ^ 2)
private def box (s : ℕ) (z : ℂ) := ∑ j ∈ range s, z ^ j

private lemma phase_pow (n k : ℕ) : phase n ^ k = Complex.exp (I * ↑(π * k / n)) := by
  rw [phase, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

private lemma norm_phase (n : ℕ) : ‖phase n‖ = 1 := by
  simpa using (congrArg norm (phase_pow n 1)).trans
    (by rw [mul_comm I, Complex.norm_exp_ofReal_mul_I])

private lemma norm_chirp (n k : ℕ) : ‖chirp n k‖ = 1 := by
  simp [chirp, norm_pow, norm_phase]

private lemma norm_root (n : ℕ) : ‖root n‖ = 1 := by simp [root, norm_pow, norm_phase]

private lemma root_prim {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (root n) n := by
  rw [root, phase, ← Complex.exp_nat_mul]
  convert Complex.isPrimitiveRoot_exp n hn.ne' using 2
  push_cast
  ring

private lemma chirp_add (n i j : ℕ) :
    chirp n (i + j) = chirp n i * chirp n j * (root n ^ j) ^ i := by
  simp only [chirp, root, ← pow_mul, ← pow_add]
  congr 1
  ring

private lemma chirp_period {n : ℕ} (hn : 0 < n) (he : Even n) (k : ℕ) :
    chirp n (k + n) = chirp n k := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp : phase n ^ n = -1 := by
    rw [phase, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
    congr 1
    field_simp
  have hq : chirp n n = 1 := by
    rw [chirp, sq, pow_mul, hp, he.neg_one_pow]
  rw [chirp_add, hq, (root_prim hn).pow_eq_one, one_pow, mul_one, mul_one]

private lemma phase_dist (n k : ℕ) : ‖phase n ^ k - 1‖ ≤ 4 * k / (n : ℝ) := by
  rw [phase_pow]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  gcongr
  exact Real.pi_le_four

private lemma chirp_dist_small {n k : ℕ} (hn : 0 < n) (hk : 2 * k ≤ n) :
    ‖chirp n k - 1‖ ≤ n * ‖root n ^ k - 1‖ ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (2 : ℝ) * k ≤ n := by exact_mod_cast hk
  have hb : 2 * k / (n : ℝ) ≤ ‖root n ^ k - 1‖ := by
    rw [root, ← pow_mul, phase_pow, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
    push_cast
    have hs := Real.le_sin_mul (x := 2 * k / n) (by positivity) ((div_le_one hn').2 hk')
    rw [show π / 2 * (2 * k / n) = π * (2 * k) / n / 2 by ring] at hs
    apply le_trans _ (le_abs_self _)
    linarith [show 0 ≤ (2 : ℝ) * k / n by positivity]
  refine (phase_dist n (k ^ 2)).trans ?_
  rw [Nat.cast_pow, show 4 * (k : ℝ) ^ 2 / n = n * (2 * k / n) ^ 2 by field_simp; ring]
  gcongr

private lemma chirp_dist {n k : ℕ} (he : Even n) (hk : k < n) :
    ‖chirp n k - 1‖ ≤ n * ‖root n ^ k - 1‖ ^ 2 := by
  have hn : 0 < n := by omega
  by_cases hs : 2 * k ≤ n
  · exact chirp_dist_small hn hs
  have hpow : root n ^ (n - k) * root n ^ k = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hk.le, (root_prim hn).pow_eq_one]
  have hq : chirp n (n - k) = chirp n k := by
    have e := chirp_period hn he k
    rw [show k + n = n - k + (2 * k) by omega, chirp_add] at e
    rw [show chirp n (2 * k) = ((root n ^ k) ^ (2 * k)) by
          simp only [chirp, root, ← pow_mul]; congr 1; ring,
        ← pow_mul (root n) (2 * k) (n - k), Nat.mul_comm (2 * k) (n - k),
        pow_mul (root n) (n - k), mul_assoc (chirp n (n - k)), ← mul_pow,
        show root n ^ k * root n ^ (n - k) = 1 by rwa [mul_comm], one_pow, mul_one] at e
    exact e
  have hd : ‖root n ^ (n - k) - 1‖ = ‖root n ^ k - 1‖ := by
    rw [← one_mul ‖root n ^ (n - k) - 1‖, ← show ‖root n ^ k‖ = 1 by simp [norm_pow, norm_root],
      ← norm_mul, mul_comm, sub_mul, hpow, one_mul, norm_sub_rev]
  simpa only [hq, hd] using chirp_dist_small (k := n - k) hn (by omega)

-- Smooth a long interval with three independent short intervals. The two
-- outer strips are the only places where we must restore the modulus.
private def Window (n m : ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ j, 0 ≤ w j ∧ w j ≤ 1) ∧
  (∀ j, 3 * m ≤ j → j < n - 3 * m → w j = 1) ∧
  (∀ j < 3 * m, w j ≤ w (j + 1)) ∧
  (∀ j < 3 * m, w (n - 3 * m + (j + 1)) ≤ w (n - 3 * m + j)) ∧
  ∀ z : ℂ, (∑ j ∈ range n, (w j : ℂ) * z ^ j) =
    box (n - 3 * m) z * box m z ^ 3 / (m : ℂ) ^ 3

private lemma exists_window {n m : ℕ} (hm : 0 < m) (hl : 6 * m < n) :
    ∃ w, Window n m w := by
  let l := n - 3 * m
  let s : Fin m × Fin m × Fin m → ℕ := fun a => a.1.val + a.2.1.val + a.2.2.val
  have hs (a) : s a ≤ 3 * m := by dsimp [s]; omega
  let u (a) (j : ℕ) : ℝ := if s a ≤ j ∧ j < s a + l then 1 else 0
  let w (j : ℕ) := (∑ a, u a j) / (m : ℝ) ^ 3
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    constructor
    · exact div_nonneg (sum_nonneg fun a _ => by unfold u; split <;> norm_num) (by positivity)
    · apply (div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ 3)).2
      calc
        _ ≤ ∑ _a : Fin m × Fin m × Fin m, (1 : ℝ) := by
          exact sum_le_sum fun a _ => by unfold u; split <;> norm_num
        _ = _ := by simp; ring
  · intro j hj hj'
    have h (a) : u a j = 1 := ite_eq_left ⟨(hs a).trans hj, by unfold l; omega⟩
    unfold w
    rw [div_eq_iff (by positivity)]
    simp [h]; ring
  · intro j hj
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro a _
    unfold u l
    split_ifs <;> norm_num
    omega
  · intro j hj
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro a _
    have := hs a
    unfold u l
    split_ifs <;> norm_num
    omega
  · intro z
    have h (a) : (∑ j ∈ range n, (u a j : ℂ) * z ^ j) = z ^ s a * box l z := by
      have heq : (range n).filter (fun j => s a ≤ j ∧ j < s a + l) = Ico (s a) (s a + l) := by
        ext j
        have := hs a
        simp only [mem_filter, mem_range, mem_Ico]
        unfold l
        omega
      simp only [u, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
        ite_mul, one_mul, zero_mul, ← sum_filter, heq, sum_Ico_eq_sum_range,
        Nat.add_sub_cancel_left, pow_add, ← mul_sum, box]
    have ht : (∑ a, z ^ s a) = box m z ^ 3 := by
      simp only [s, Fintype.sum_prod_type, pow_add, ← mul_sum, ← sum_mul,
        Fin.sum_univ_eq_sum_range, box]
      ring
    simp only [w, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow,
      Complex.ofReal_natCast, div_mul_eq_mul_div, sum_mul]
    simp only [div_eq_mul_inv]
    rw [← sum_mul, sum_comm]
    simp_rw [h]
    rw [← sum_mul, ht, mul_comm (box m z ^ 3)]

-- Orthogonality and the discrete Fourier transform of the even-period chirp.
private lemma orthogonal {n i j : ℕ} (hi : i < n) (hj : j < n) :
    (∑ k ∈ range n, (root n ^ i / root n ^ j) ^ k) = if i = j then (n : ℂ) else 0 := by
  have hr := root_prim (show 0 < n by omega)
  have hr0 : root n ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_root]; norm_num)
  split_ifs with h
  · simp [h, div_self (pow_ne_zero j hr0)]
  have hne : root n ^ i / root n ^ j ≠ 1 := fun he => h (hr.pow_inj hi hj
    ((div_eq_one_iff_eq (pow_ne_zero j hr0)).mp he))
  apply (mul_eq_zero.mp (show (∑ k ∈ range n, (root n ^ i / root n ^ j) ^ k) *
      (root n ^ i / root n ^ j - 1) = 0 from ?_)).resolve_right (sub_ne_zero.mpr hne)
  rw [geom_sum_mul, div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm i n, Nat.mul_comm j n,
    pow_mul, pow_mul (root n) n j, hr.pow_eq_one, one_pow, one_pow, div_one, sub_self]

private lemma chirp_transform {n : ℕ} (hn : 0 < n) (he : Even n) (i : ℕ) :
    (∑ k ∈ range n, chirp n k * (root n ^ i) ^ k) =
      (∑ k ∈ range n, chirp n k) * (chirp n i)⁻¹ := by
  have hs : ∑ k ∈ range n, chirp n (k + i) = ∑ k ∈ range n, chirp n k := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := sum_range_sub (fun k => chirp n (k + i)) n
      rw [Nat.add_comm n i, chirp_period hn he, sum_sub_distrib, zero_add, sub_self,
        sub_eq_zero] at h
      simpa only [Nat.add_succ, Nat.succ_add] using h.trans ih
  rw [← hs, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  have hne : chirp n i ≠ 0 := norm_ne_zero_iff.mp (by simp [norm_chirp])
  rw [chirp_add]
  field_simp

private lemma gauss_norm {n : ℕ} (hn : 0 < n) (he : Even n) :
    ‖∑ k ∈ range n, chirp n k‖ = √n := by
  let g := ∑ k ∈ range n, chirp n k
  have h : g * conj g = n := by
    change g * conj (∑ k ∈ range n, chirp n k) = _
    rw [map_sum, mul_sum]
    have heq (i : ℕ) : g * conj (chirp n i) =
        ∑ k ∈ range n, chirp n k * (root n ^ i) ^ k := by
      rw [chirp_transform hn he, Complex.inv_eq_conj (norm_chirp n i)]
    simp_rw [heq]
    rw [sum_comm]
    have hr (k : ℕ) (hk : k ∈ range n) :
        (∑ i ∈ range n, chirp n k * (root n ^ i) ^ k) =
          chirp n k * (if k = 0 then (n : ℂ) else 0) := by
      rw [← mul_sum]
      congr 1
      simpa only [pow_zero, div_one, ← pow_mul, Nat.mul_comm k] using
        orthogonal (mem_range.mp hk) hn
    rw [sum_congr rfl hr]
    simp [mul_ite, hn, chirp]
  rw [Complex.mul_conj] at h
  have h' : ‖g‖ ^ 2 = (n : ℝ) := by rw [Complex.sq_norm]; exact_mod_cast h
  exact (Real.sqrt_sq (norm_nonneg g)).symm.trans (congrArg Real.sqrt h')

private lemma extract {n t : ℕ} (ht : t < n) (a : ℕ → ℂ) (y : ℂ) :
    (∑ k ∈ range n, ((root n ^ t)⁻¹) ^ k *
      (∑ j ∈ range n, a j * (y * root n ^ k) ^ j)) = n * (a t * y ^ t) := by
  simp only [mul_sum]
  rw [sum_comm]
  have h (j : ℕ) (hj : j ∈ range n) :
      (∑ k ∈ range n, ((root n ^ t)⁻¹) ^ k * (a j * (y * root n ^ k) ^ j)) =
        (if j = t then (n : ℂ) else 0) * (a j * y ^ j) := by
    rw [← orthogonal (mem_range.mp hj) ht, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_pow, div_pow, ← pow_mul, Nat.mul_comm k j, pow_mul (root n) j k, inv_pow]
    simp only [div_eq_mul_inv]; ring
  rw [sum_congr rfl h]
  simp [ite_mul, ht]

private lemma box_energy {n m : ℕ} (hmn : m ≤ n) {y : ℂ} (hy : ‖y‖ = 1) :
    ∑ k ∈ range n, ‖box m (y * root n ^ k)‖ ^ 2 = (n : ℝ) * m := by
  suffices h : ∑ k ∈ range n, box m (y * root n ^ k) * conj (box m (y * root n ^ k)) =
      (n : ℂ) * m by
    simp only [Complex.mul_conj, ← Complex.ofReal_sum] at h
    simp only [Complex.sq_norm]; exact_mod_cast h
  have h (i : ℕ) (hi : i ∈ range m) :
      (∑ k ∈ range n, (y * root n ^ k) ^ i * conj (box m (y * root n ^ k))) = n := by
    simp only [box, map_sum, mul_sum]
    rw [sum_comm]
    have e (j : ℕ) (hj : j ∈ range m) :
        (∑ k ∈ range n, (y * root n ^ k) ^ i * conj ((y * root n ^ k) ^ j)) =
          (if i = j then (n : ℂ) else 0) * (y ^ i / y ^ j) := by
      rw [← orthogonal ((mem_range.mp hi).trans_le hmn) ((mem_range.mp hj).trans_le hmn), sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [← Complex.inv_eq_conj (by simp [norm_pow, hy, norm_root]), mul_pow, mul_pow,
        div_pow, ← pow_mul (root n) k i, ← pow_mul (root n) k j, Nat.mul_comm k i,
        Nat.mul_comm k j, pow_mul, pow_mul (root n) j k]
      simp only [div_eq_mul_inv, mul_inv]; ring
    rw [sum_congr rfl e]
    have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by simp [hy])
    simp [ite_mul, hi, div_self (pow_ne_zero i hy0)]
  simp only [box, sum_mul]
  rw [sum_comm]
  change (∑ i ∈ range m, ∑ k ∈ range n, (y * root n ^ k) ^ i * conj (box m (y * root n ^ k))) = _
  rw [sum_congr rfl h]
  simp [mul_comm]

private lemma transform_weighted {n t : ℕ} (hn : 0 < n) (he : Even n) (ht : t < n)
    (a : ℕ → ℂ) (z : ℂ) :
    (∑ k ∈ range n, chirp n k * (((root n ^ t)⁻¹) ^ k *
        ∑ j ∈ range n, a j * (z / root n ^ t * root n ^ k) ^ j)) =
      ((∑ k ∈ range n, chirp n k) * (chirp n (n - t))⁻¹) *
        ∑ j ∈ range n, (chirp n j)⁻¹ * a j * z ^ j := by
  have r : root n ^ (n - t) = (root n ^ t)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, Nat.sub_add_cancel ht.le, (root_prim hn).pow_eq_one]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = (∑ k ∈ range n, chirp n k * (root n ^ (j + (n - t))) ^ k) *
          (a j * (z / root n ^ t) ^ j) := by
      rw [sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [pow_add, r, mul_pow, mul_pow, ← pow_mul (root n) k j, Nat.mul_comm k j,
        pow_mul (root n) j k]
      ring
    _ = _ := by
      rw [chirp_transform hn he, chirp_add, r, div_pow, inv_pow, mul_inv, inv_inv, mul_inv]
      have hr : root n ≠ 0 := norm_ne_zero_iff.mp (by simp [norm_root])
      field_simp

private lemma box_bound (s : ℕ) {x : ℂ} (hx : ‖x‖ = 1) : ‖box s x‖ * ‖x - 1‖ ≤ 2 := by
  rw [← norm_mul, box, geom_sum_mul]
  exact (norm_sub_le ..).trans (by simp [norm_pow, hx]; norm_num)

private lemma window_error {n m : ℕ} (he : Even n) (hm : 0 < m)
    {w : ℕ → ℝ} (hw : Window n m w) {y : ℂ} (hy : ‖y‖ = 1) {k : ℕ} (hk : k < n)
    (hmin : ‖y - 1‖ ≤ ‖y * root n ^ k - 1‖) :
    ‖chirp n k - 1‖ * ‖∑ j ∈ range n, (w j : ℂ) * (y * root n ^ k) ^ j‖ ≤
      16 * n / (m : ℝ) ^ 3 * ‖box m (y * root n ^ k)‖ ^ 2 := by
  let x := y * root n ^ k
  have hx : ‖x‖ = 1 := by simp [x, hy, norm_pow, norm_root]
  have hd : ‖root n ^ k - 1‖ ≤ 2 * ‖x - 1‖ := by
    have h := norm_sub_le (x - 1) (y - 1)
    rw [sub_sub_sub_cancel_right, show x - y = y * (root n ^ k - 1) by unfold x; ring,
      norm_mul, hy, one_mul] at h
    exact h.trans (by change ‖y - 1‖ ≤ ‖x - 1‖ at hmin; linarith)
  rw [hw.2.2.2.2, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
  calc
    _ ≤ ((n : ℝ) * (2 * ‖x - 1‖) ^ 2) *
        (‖box (n - 3 * m) x‖ * ‖box m x‖ ^ 3 / (m : ℝ) ^ 3) := by
          apply mul_le_mul_of_nonneg_right ((chirp_dist he hk).trans ?_) (by positivity)
          gcongr
    _ = (4 * n / (m : ℝ) ^ 3) * (‖box (n - 3 * m) x‖ * ‖x - 1‖) *
        (‖box m x‖ * ‖x - 1‖) * ‖box m x‖ ^ 2 := by ring
    _ ≤ (4 * n / (m : ℝ) ^ 3) * 2 * 2 * ‖box m x‖ ^ 2 := by
          gcongr <;> exact box_bound _ hx
    _ = _ := by unfold x; ring

private lemma window_bound {n m : ℕ} (he : Even n) (hm : 0 < m) (hl : 6 * m < n)
    {w : ℕ → ℝ} (hw : Window n m w) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖∑ j ∈ range n, (chirp n j)⁻¹ * (w j : ℂ) * z ^ j‖ ≤
      (1 + 16 * n / (m : ℝ) ^ 2) * √n := by
  have hn : 0 < n := by omega
  obtain ⟨t, ht, hmin⟩ := exists_min_image (range n) (fun i => ‖z / root n ^ i - 1‖)
    (nonempty_range_iff.mpr hn.ne')
  rw [mem_range] at ht
  let y := z / root n ^ t
  have hy : ‖y‖ = 1 := by simp [y, norm_pow, norm_root, hz]
  have hnear (k : ℕ) (hk : k < n) : ‖y - 1‖ ≤ ‖y * root n ^ k - 1‖ := by
    have hr : root n ≠ 0 := norm_ne_zero_iff.mp (by simp [norm_root])
    have hmod (j : ℕ) : root n ^ (j % n) = root n ^ j := by
      calc
        _ = root n ^ (j % n + n * (j / n)) := by
          rw [pow_add, pow_mul, (root_prim hn).pow_eq_one, one_pow, mul_one]
        _ = _ := by rw [Nat.mod_add_div]
    have hp : root n ^ ((t + (n - k)) % n) = root n ^ t / root n ^ k := by
      rw [hmod, pow_add, eq_div_iff (pow_ne_zero k hr),
        mul_assoc, ← pow_add, Nat.sub_add_cancel hk.le, (root_prim hn).pow_eq_one, mul_one]
    have h := hmin _ (mem_range.mpr (Nat.mod_lt (t + (n - k)) hn))
    rw [hp, div_div_eq_mul_div, mul_div_right_comm] at h
    exact h
  let f := fun k => ((root n ^ t)⁻¹) ^ k * ∑ j ∈ range n, (w j : ℂ) * (y * root n ^ k) ^ j
  have hmain : ‖∑ k ∈ range n, f k‖ ≤ n := by
    unfold f
    rw [extract ht, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, hy, one_pow,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw.1 t).1]
    exact mul_le_of_le_one_right (by positivity) (hw.1 t).2
  have herr : ‖∑ k ∈ range n, (chirp n k - 1) * f k‖ ≤ 16 * n / (m : ℝ) ^ 2 * n := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ k ∈ range n, 16 * n / (m : ℝ) ^ 3 * ‖box m (y * root n ^ k)‖ ^ 2 := by
        refine sum_le_sum fun k hk => ?_
        rw [norm_mul]
        unfold f
        rw [norm_mul, norm_pow, norm_inv, norm_pow, norm_root, one_pow, inv_one, one_pow, one_mul]
        exact window_error he hm hw hy (mem_range.mp hk) (hnear k (mem_range.mp hk))
      _ = _ := by rw [← mul_sum, box_energy (by omega) hy]; field_simp
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < n))
  have htrans := congrArg norm (transform_weighted hn he ht (fun j => (w j : ℂ)) z)
  rw [norm_mul, norm_mul, gauss_norm hn he, norm_inv, norm_chirp, inv_one, mul_one] at htrans
  rw [← htrans]
  change ‖∑ k ∈ range n, chirp n k * f k‖ ≤ _
  have hs := norm_add_le (∑ k ∈ range n, (chirp n k - 1) * f k) (∑ k ∈ range n, f k)
  simp only [sub_mul, one_mul, sum_sub_distrib, sub_add_cancel] at hs herr
  refine hs.trans ((add_le_add herr hmain).trans ?_)
  rw [mul_left_comm, ← sq, Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

-- Fill the missing modulus in the direction perpendicular to each chirp
-- coefficient. On an edge the size of this correction is monotone.
private def gap (x : ℝ) : ℝ := √(1 - x ^ 2)

private lemma gap_le (x : ℝ) : gap x ≤ 1 := by
  simpa [gap] using Real.sqrt_le_sqrt (show 1 - x ^ 2 ≤ 1 by linarith [sq_nonneg x])

private lemma gap_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : gap y ≤ gap x := by
  unfold gap
  gcongr

private lemma gap_norm {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (k : ℕ) :
    ‖(x : ℂ) + ↑(gap x) * (rsSeq k : ℂ) * I‖ = 1 := by
  have e := Real.sq_sqrt (show 0 ≤ 1 - x ^ 2 by nlinarith [hx.1, hx.2])
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.norm_add_mul_I, mul_pow]
  rcases rsSeq_pm_one k with h | h <;> simp [h, gap, e]

private lemma chirp_step (n j : ℕ) :
    ‖(chirp n (j + 1))⁻¹ - (chirp n j)⁻¹‖ ≤
      4 * ((j : ℝ) + 1) ^ 2 / n - 4 * (j : ℝ) ^ 2 / n := by
  rw [Complex.inv_eq_conj (norm_chirp ..), Complex.inv_eq_conj (norm_chirp ..),
    ← map_sub, Complex.norm_conj, chirp, chirp,
    show (j + 1) ^ 2 = j ^ 2 + (2 * j + 1) by ring, pow_add, ← mul_sub_one,
    norm_mul, norm_pow, norm_phase, one_pow, one_mul]
  refine (phase_dist n (2 * j + 1)).trans_eq ?_
  push_cast
  ring

private lemma variation (n l : ℕ) (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1)
    (hd : (∀ j < l, v j ≤ v (j + 1)) ∨ (∀ j < l, v (j + 1) ≤ v j)) :
    ∑ j ∈ range l, ‖(chirp n (j + 1))⁻¹ * ↑(v (j + 1)) - (chirp n j)⁻¹ * ↑(v j)‖ ≤
      1 + 4 * (l : ℝ) ^ 2 / n := by
  have h1 : ∑ j ∈ range l, |v (j + 1) - v j| ≤ 1 := by
    rcases hd with h | h
    · rw [sum_congr rfl (fun j hj => abs_of_nonneg (sub_nonneg.mpr (h j (mem_range.mp hj)))),
        sum_range_sub]
      exact (sub_le_self _ (hv 0).1).trans (hv l).2
    · rw [sum_congr rfl (fun j hj => abs_sub_comm _ _ |>.trans
          (abs_of_nonneg (sub_nonneg.mpr (h j (mem_range.mp hj))))), sum_range_sub']
      exact (sub_le_self _ (hv l).1).trans (hv 0).2
  let p (j : ℕ) := 4 * (j : ℝ) ^ 2 / n
  calc
    _ ≤ ∑ j ∈ range l, (|v (j + 1) - v j| + (p (j + 1) - p j)) := by
      refine sum_le_sum fun j _ => ?_
      have e := norm_add_le ((chirp n (j + 1))⁻¹ * (↑(v (j + 1)) - ↑(v j) : ℂ))
        (((chirp n (j + 1))⁻¹ - (chirp n j)⁻¹) * (v j : ℂ))
      rw [mul_sub, sub_mul, sub_add_sub_cancel] at e
      refine e.trans ?_
      rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, norm_inv, norm_chirp, inv_one,
        one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hv j).1]
      apply add_le_add le_rfl
      refine (mul_le_of_le_one_right (norm_nonneg _) (hv j).2).trans ?_
      simpa only [p, Nat.cast_add, Nat.cast_one] using chirp_step n j
    _ ≤ _ := by rw [sum_add_distrib, sum_range_sub]; simpa [p] using add_le_add_left h1 (p l)

private lemma signed_bound (n l : ℕ) (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1)
    (hd : (∀ j < l, v j ≤ v (j + 1)) ∨ (∀ j < l, v (j + 1) ≤ v j))
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖∑ j ∈ range l, ((chirp n j)⁻¹ * (v j : ℂ)) * (rsSeq j * z ^ j)‖ ≤
      5 * √l * (2 + 4 * (l : ℝ) ^ 2 / n) := by
  let f (j : ℕ) := (chirp n j)⁻¹ * (v j : ℂ)
  let s (j : ℕ) := ∑ k ∈ range j, (rsSeq k : ℂ) * z ^ k
  have hs (j : ℕ) (hj : j ≤ l) : ‖s j‖ ≤ 5 * √l := (rsSeq_partial_le j hz).trans (by gcongr)
  have hf : ‖f l‖ ≤ 1 := by
    rw [show f l = _ from rfl, norm_mul, norm_inv, norm_chirp, inv_one, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hv l).1]
    exact (hv l).2
  have heq : (∑ j ∈ range l, f j * (rsSeq j * z ^ j)) =
      f l * s l - ∑ j ∈ range l, (f (j + 1) - f j) * s (j + 1) := by
    rw [eq_sub_iff_add_eq, ← sum_add_distrib]
    have ht := sum_range_sub (fun j => f j * s j) l
    rw [show s 0 = 0 by simp [s], mul_zero, sub_zero] at ht
    rw [← ht]
    refine sum_congr rfl fun j _ => ?_
    rw [show s (j + 1) = s j + rsSeq j * z ^ j by simp [s, sum_range_succ]]
    ring
  rw [heq]
  refine (norm_sub_le ..).trans ?_
  have hb : ‖∑ j ∈ range l, (f (j + 1) - f j) * s (j + 1)‖ ≤
      (1 + 4 * (l : ℝ) ^ 2 / n) * (5 * √l) := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (variation n l v hv hd) (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hs _ (mem_range.mp hj)) (norm_nonneg _)
  rw [norm_mul]
  refine (add_le_add (mul_le_mul hf (hs _ le_rfl) (norm_nonneg _) zero_le_one) hb).trans_eq ?_
  ring

private lemma edge_bound (n l b : ℕ) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1)
    (hd : (∀ j < l, w (b + j) ≤ w (b + (j + 1))) ∨
      (∀ j < l, w (b + (j + 1)) ≤ w (b + j))) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖∑ j ∈ range l, (chirp n (b + j))⁻¹ * (↑(gap (w (b + j))) * (rsSeq j : ℂ) * I) *
      z ^ (b + j)‖ ≤ 5 * √l * (2 + 4 * (l : ℝ) ^ 2 / n) := by
  let v (j : ℕ) := gap (w (b + j))
  have hv (j : ℕ) : 0 ≤ v j ∧ v j ≤ 1 := ⟨Real.sqrt_nonneg _, gap_le _⟩
  have hd' : (∀ j < l, v j ≤ v (j + 1)) ∨ (∀ j < l, v (j + 1) ≤ v j) := by
    rcases hd with h | h
    · exact Or.inr fun j hj => gap_anti (hw _).1 (h j hj)
    · exact Or.inl fun j hj => gap_anti (hw _).1 (h j hj)
  have hz' : ‖z / root n ^ b‖ = 1 := by simp [hz, norm_pow, norm_root]
  have e : (∑ j ∈ range l, (chirp n (b + j))⁻¹ * (↑(gap (w (b + j))) * (rsSeq j : ℂ) * I) *
      z ^ (b + j)) = (chirp n b)⁻¹ * I * z ^ b *
      ∑ j ∈ range l, ((chirp n j)⁻¹ * (v j : ℂ)) * (rsSeq j * (z / root n ^ b) ^ j) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [chirp_add, pow_add, ← pow_mul (root n), Nat.mul_comm j b, pow_mul, div_pow]
    simp only [v, mul_inv, div_eq_mul_inv]
    ring
  rw [e, norm_mul, norm_mul, norm_mul, norm_inv, norm_chirp, inv_one, norm_I, norm_pow,
    hz, one_pow, one_mul, one_mul, one_mul]
  exact signed_bound n l v hv hd' hz'

private lemma complete_window {n m : ℕ} (hl : 6 * m < n)
    {w : ℕ → ℝ} (hw : Window n m w) :
    ∃ a : ℕ → ℂ, (∀ j < n, ‖a j‖ = 1) ∧ ∀ z : ℂ, ‖z‖ = 1 →
      ‖∑ j ∈ range n, a j * z ^ j‖ ≤ ‖∑ j ∈ range n, (chirp n j)⁻¹ * (w j : ℂ) * z ^ j‖ +
        10 * √(3 * m) * (2 + 4 * (3 * (m : ℝ)) ^ 2 / n) := by
  let b := n - 3 * m
  have hb : 3 * m < b := by unfold b; omega
  let idx (j : ℕ) := if j < b then j else j - b
  let v (j : ℕ) := ↑(gap (w j)) * (rsSeq (idx j) : ℂ) * I
  refine ⟨fun j => (chirp n j)⁻¹ * (↑(w j) + v j), ?_, ?_⟩
  · intro j _
    rw [norm_mul, norm_inv, norm_chirp, inv_one, one_mul]
    exact gap_norm (hw.1 j) _
  intro z hz
  let f (j : ℕ) := (chirp n j)⁻¹ * v j * z ^ j
  have hleft : ‖∑ j ∈ range (3 * m), f j‖ ≤
      5 * √(3 * m) * (2 + 4 * (3 * (m : ℝ)) ^ 2 / n) := by
    have h := edge_bound n (3 * m) 0 w hw.1 (Or.inl (by simpa only [zero_add] using hw.2.2.1)) hz
    simp only [zero_add, Nat.cast_mul, Nat.cast_ofNat] at h
    refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_))) h
    intro j hj
    have hji : j < b := (mem_range.mp hj).trans hb
    simp [f, v, idx, hji]
  have hright : ‖∑ j ∈ range (3 * m), f (b + j)‖ ≤
      5 * √(3 * m) * (2 + 4 * (3 * (m : ℝ)) ^ 2 / n) := by
    have h := edge_bound n (3 * m) b w hw.1 (Or.inr hw.2.2.2.1) hz
    simpa [f, v, idx] using h
  have hmid : ∑ j ∈ Ico (3 * m) b, f j = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [mem_Ico] at hj
    simp [f, v, gap, hw.2.1 j hj.1 hj.2]
  have hs : (∑ j ∈ range n, f j) = (∑ j ∈ range (3 * m), f j) +
      ∑ j ∈ range (3 * m), f (b + j) := by
    have e : n = b + 3 * m := by unfold b; omega
    conv_lhs => rw [e, sum_range_add, ← sum_range_add_sum_Ico f hb.le, hmid, add_zero]
  simp only [mul_add, add_mul, sum_add_distrib]
  refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
  change ‖∑ j ∈ range n, f j‖ ≤ _
  rw [hs]
  refine (norm_add_le ..).trans ((add_le_add hleft hright).trans_eq ?_)
  ring

private lemma choose_sizes {c : ℝ} (hc : 0 < c) :
    ∃ n m : ℕ, Even n ∧ 0 < m ∧ 6 * m < n ∧
      (1 + 16 * n / (m : ℝ) ^ 2) * √n + 10 * √(3 * m) * (2 + 4 * (3 * (m : ℝ)) ^ 2 / n) <
        (1 + c) * √n := by
  obtain ⟨a, ha⟩ := exists_nat_gt (32 / c)
  have ha0 : 0 < a := by exact_mod_cast (lt_trans (by positivity : (0 : ℝ) < 32 / c) ha)
  let d := 10 * √(3 * a) * (2 + 4 * (3 * (a : ℝ)) ^ 2)
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * d / c)
  let b := 2 * (k + 6 * a + 1)
  have hb : 6 * a < b := by unfold b; omega
  have hb0 : 0 < b := by omega
  have hbl : 6 * a < b ^ 2 := hb.trans_le (Nat.le_self_pow (by decide) b)
  have hbk : k ≤ b := by unfold b; omega
  have hbEven : Even (b ^ 2) := (even_two.mul_right _).pow_of_ne_zero (by decide)
  refine ⟨(b ^ 2) ^ 2, a * b ^ 2, hbEven.pow_of_ne_zero (by decide), by positivity, ?_, ?_⟩
  · rw [sq (b ^ 2), ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hbl (by positivity)
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha0
  have ha2 : 16 / (a : ℝ) ^ 2 < c / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(div_lt_iff₀ hc).1 ha, mul_le_mul_of_nonneg_left
      (show (a : ℝ) ≤ (a : ℝ) ^ 2 by nlinarith) hc.le]
  have hb2 : d < c / 2 * b := by
    have h := (div_lt_iff₀ hc).1 (hk.trans_le (by exact_mod_cast hbk : (k : ℝ) ≤ b))
    linarith
  push_cast
  rw [Real.sqrt_sq (by positivity), ← mul_assoc (3 : ℝ), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity),
    show 16 * ((b : ℝ) ^ 2) ^ 2 / (a * (b : ℝ) ^ 2) ^ 2 = 16 / (a : ℝ) ^ 2 by field_simp,
    show 4 * (3 * a * (b : ℝ) ^ 2) ^ 2 / ((b : ℝ) ^ 2) ^ 2 = 4 * (3 * (a : ℝ)) ^ 2 by
      field_simp]
  unfold d at hb2
  linarith [mul_lt_mul_of_pos_right ha2 (by positivity : 0 < (b : ℝ) ^ 2),
    mul_lt_mul_of_pos_right hb2 (by positivity : 0 < (b : ℝ))]

end

/--
Resolved false: J.-P. Kahane (1980) constructed ultraflat polynomials with unimodular coefficients
and `|P(z)| = (1 + o(1)) √n` uniformly on `|z| = 1`, so no `c > 0` works.

The Erdős problem database (teorth/erdosproblems, `data/problems.yaml` at commit
`5b5a9d2e7a22f04d66590a1a666d89fa15043d7c`, entry 230) lists the status of Erdős Problem 230 as
"disproved (Lean)": a formal proof exists externally.

Source: T. F. Bloom, Erdős Problems, Problem #230, https://www.erdosproblems.com/230; resolution:
J.-P. Kahane, Sur les polynômes à coefficients unimodulaires, Bull. London Math. Soc. 12 (1980),
no. 5, 321–342, https://doi.org/10.1112/blms/12.5.321; status:
teorth/erdosproblems, `data/problems.yaml` at commit
`5b5a9d2e7a22f04d66590a1a666d89fa15043d7c`, entry 230.
-/
public theorem unimodularPolynomialSupNormGap_refuted : ¬ unimodularPolynomialSupNormGap := by
  rintro ⟨c, hc, h⟩
  obtain ⟨n, m, he, hm, hl, hlt⟩ := choose_sizes hc
  obtain ⟨w, hw⟩ := exists_window hm hl
  obtain ⟨a, ha, hb⟩ := complete_window hl hw
  refine (not_le.mpr hlt) ((h n (by omega) (fun k => a (k - 1)) ?_).trans ?_)
  · intro k hk
    rw [mem_Icc] at hk
    exact ha _ (by omega)
  apply Real.iSup_le _ (by positivity)
  intro z
  have hz : ‖(z : ℂ)‖ = 1 := by simp
  have heq : Icc 1 n = Ico 1 (n + 1) := by ext j; simp
  rw [heq, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have hsum : (∑ j ∈ range n, a (1 + j - 1) * (z : ℂ) ^ (1 + j)) =
      (z : ℂ) * ∑ j ∈ range n, a j * (z : ℂ) ^ j := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.add_sub_cancel_left, pow_add, pow_one]
    ring
  rw [hsum, norm_mul, hz, one_mul]
  exact (hb z hz).trans (add_le_add_left (window_bound he hm hl hw hz) _)

end MathlibExt.Analysis.UnimodularPolynomialSupNormErdosProblem230Wanted
