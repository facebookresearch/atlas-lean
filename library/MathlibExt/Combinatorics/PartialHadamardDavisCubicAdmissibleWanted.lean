/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.PartialHadamard

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace MathlibExt.Combinatorics.PartialHadamardWanted

/-!
# Partial Hadamard counts above the cubic scale

`MathlibExt.Combinatorics.PartialHadamardWanted.davisCubicAdmissible_wanted` proves
that the ratio of the count to the de Launey–Levin leading term tends to one when
the row count is at least two and `t / n³` tends to infinity.

We count extensions by one row using a Fourier integral. Near the origin, row
orthogonality determines the quadratic term, and we integrate a fourth-order
error against a Gaussian. Away from the origin we bound the sum over matrices.
Induction on the row count then bounds the absolute error in the ratio by
`75 * n³ / t` for `n ≥ 1` and `t ≥ 10^6 * n³`.
-/

open MathlibExt.Combinatorics.PartialHadamard
open MeasureTheory Real Finset Filter Topology

noncomputable section

private abbrev Mat (n m : ℕ) := Fin n → Fin m → Fin 2
private abbrev Good (n m : ℕ) := {A : Mat n m // IsPartialHadamard A}

variable {n m : ℕ}

private def innerRow (a b : Fin m → Fin 2) : ℤ :=
  ∑ j, signVal (a j) * signVal (b j)

private def fits (A : Mat n m) (v : Fin m → Fin 2) : Prop :=
  ∀ i, innerRow (A i) v = 0

open scoped Classical in
private lemma count_step (n m : ℕ) :
    (partialHadamardCount (n + 1) m : ℝ) =
      ∑ A : Good n m, ∑ v : Fin m → Fin 2, if fits A.val v then (1 : ℝ) else 0 := by
  classical
  let e : ((Fin m → Fin 2) × Mat n m) ≃ Mat (n + 1) m :=
    Fin.consEquiv (fun _ => Fin m → Fin 2)
  have he (v : Fin m → Fin 2) (A : Mat n m) :
      IsPartialHadamard (e (v, A)) ↔ IsPartialHadamard A ∧ fits A v := by
    change IsPartialHadamard (Fin.cons v A) ↔ _
    constructor
    · intro h
      exact ⟨fun i k hik => by simpa using h i.succ k.succ (by simpa),
        fun i => by simpa [innerRow] using h i.succ 0 (Fin.succ_ne_zero i)⟩
    · rintro ⟨ha, hv⟩ i k hik
      cases i using Fin.cases <;> cases k using Fin.cases
      · contradiction
      · simpa [innerRow, mul_comm] using hv _
      · simpa [innerRow] using hv _
      · simpa using ha _ _ (by simpa using hik)
  rw [partialHadamardCount, Fintype.card_subtype, ← Finset.sum_boole, ← e.sum_comp]
  rw [Fintype.sum_prod_type, sum_comm]
  simp_rw [he]
  rw [← Finset.sum_subtype (univ.filter IsPartialHadamard) (by simp)
    (fun A : Mat n m => ∑ v, if fits A v then (1 : ℝ) else 0), sum_filter]
  apply sum_congr rfl
  intro A _
  by_cases h : IsPartialHadamard A <;> simp [h]

private def phase (z : ℝ) : ℂ := Complex.exp (z * Complex.I)

private lemma phase_sum {ι : Type} [Fintype ι] (f : ι → ℝ) :
    phase (∑ i, f i) = ∏ i, phase (f i) := by
  simp [phase, sum_mul, Complex.exp_sum]

private lemma sign_prod {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    (∑ v : ι → Fin 2, phase (∑ i, (signVal (v i) : ℝ) * x i)) =
      (2 : ℂ) ^ Fintype.card ι * ↑(∏ i, cos (x i)) := by
  classical
  simp_rw [phase_sum]
  rw [← Fintype.prod_sum (fun i b => phase ((signVal b : ℝ) * x i)),
    Complex.ofReal_prod, ← card_univ, ← prod_const, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp [Fin.sum_univ_two, phase, signVal, Complex.exp_mul_I, ← Complex.ofReal_cos]
  ring

private def radius (d i : Fin n) : ℝ := if i = d then π / 2 else π / 4

private def box (d : Fin n) : Set (Fin n → ℝ) :=
  Set.univ.pi fun i => Set.Icc (-(radius d i)) (radius d i)

private def vol (d : Fin n) : ℝ := ∏ i, 2 * radius d i

private lemma rad_pos (d i : Fin n) : 0 < radius d i := by
  unfold radius
  split <;> positivity

private lemma int_phase (r : ℝ) (hr : 0 < r) (a : ℤ) (ha : a ≠ 0)
    (h : ∃ k : ℤ, (a : ℝ) * r = k * π) :
    ∫ x in Set.Icc (-r) r, phase (a * x) = 0 := by
  obtain ⟨k, hk⟩ := h
  have hc : (a : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast ha) Complex.I_ne_zero
  have hw : (a : ℂ) * Complex.I * r =
      a * Complex.I * (-r : ℝ) + k * (2 * π * Complex.I) := by
    have hk' : (a : ℂ) * r = k * π := by exact_mod_cast hk
    push_cast
    linear_combination 2 * Complex.I * hk'
  simp only [phase, Complex.ofReal_mul, Complex.ofReal_intCast, mul_right_comm _ _ Complex.I]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    integral_exp_mul_complex hc, hw, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
  simp

private lemma div_two (hm : 4 ∣ m) (a b : Fin m → Fin 2) : 2 ∣ innerRow a b := by
  have h : 2 ∣ ∑ j, (signVal (a j) * signVal (b j) - 1) := by
    apply dvd_sum
    intro j _
    unfold signVal
    split_ifs <;> norm_num
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  exact (dvd_sub_left (by exact_mod_cast (show 2 ∣ m from dvd_trans (by decide : 2 ∣ 4) hm))).mp h

private lemma div_four (hm : 4 ∣ m) (a b v : Fin m → Fin 2)
    (ha : innerRow a v = 0) (hb : innerRow a b = 0) : 4 ∣ innerRow b v := by
  have h : 4 ∣ ∑ j, (signVal (b j) * signVal (v j) + signVal (a j) * signVal (v j) +
      signVal (a j) * signVal (b j) + 1) := by
    apply dvd_sum
    intro j _
    unfold signVal
    split_ifs <;> norm_num
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h
  change 4 ∣ innerRow b v + innerRow a v + innerRow a b + (m : ℤ) at h
  rw [ha, hb, add_zero, add_zero] at h
  exact (dvd_add_left (by exact_mod_cast hm : (4 : ℤ) ∣ m)).mp h

private def lin (u : Fin n → Fin 2) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (signVal (u i) : ℝ) * x i

private def kernel (A : Mat n m) (x : Fin n → ℝ) : ℝ :=
  ∏ j, cos (lin (fun i => A i j) x)

private lemma compact_box (d : Fin n) : IsCompact (box d) :=
  isCompact_univ_pi fun _ => isCompact_Icc

private lemma box_vol (d : Fin n) : volume.real (box d) = vol d := by
  simp only [box, volume_pi, Measure.real, Measure.pi_pi, ENNReal.toReal_prod, vol]
  apply prod_congr rfl
  intro i _
  rw [← Measure.real, Real.volume_real_Icc, max_eq_left (by linarith [rad_pos d i])]
  ring

open scoped Classical in
private lemma detect (d : Fin n) (A : Good n m) (v : Fin m → Fin 2) (hm : 4 ∣ m) :
    (∫ x in box d, phase (∑ i, (innerRow (A.val i) v : ℝ) * x i)) =
      ↑(vol d) * ↑(if fits A.val v then (1 : ℝ) else 0) := by
  by_cases h : fits A.val v
  · simp [h, show ∀ i, innerRow (A.val i) v = 0 from h, phase, box_vol]
  rw [ite_eq_right h, Complex.ofReal_zero, mul_zero, box, volume_pi, Measure.restrict_pi_pi]
  simp_rw [phase_sum]
  rw [integral_fintype_prod_eq_prod
    (fun i (t : ℝ) => phase ((innerRow (A.val i) v : ℝ) * t))]
  by_cases hd : innerRow (A.val d) v = 0
  · unfold fits at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hid : i ≠ d := by rintro rfl; contradiction
    apply prod_eq_zero (mem_univ i)
    apply int_phase _ (rad_pos d i) _ hi
    obtain ⟨k, hk⟩ := div_four hm (A.val d) (A.val i) v hd (A.property d i hid.symm)
    refine ⟨k, ?_⟩
    rw [hk, radius, ite_eq_right hid]
    push_cast
    ring
  · apply prod_eq_zero (mem_univ d)
    apply int_phase _ (rad_pos d d) _ hd
    obtain ⟨k, hk⟩ := div_two hm (A.val d) v
    refine ⟨k, ?_⟩
    rw [hk, radius, ite_eq_left rfl]
    push_cast
    ring

private lemma kernel_cont (A : Mat n m) : Continuous (kernel A) := by
  unfold kernel lin
  fun_prop

open scoped Classical in
private lemma fourier_row (d : Fin n) (A : Good n m) (hm : 4 ∣ m) :
    vol d * (∑ v, if fits A.val v then (1 : ℝ) else 0) =
      2 ^ m * ∫ x in box d, kernel A.val x := by
  let f (v : Fin m → Fin 2) (x : Fin n → ℝ) :=
    phase (∑ i, (innerRow (A.val i) v : ℝ) * x i)
  have hf (x : Fin n → ℝ) : ∑ v, f v x = (2 : ℂ) ^ m * ↑(kernel A.val x) := by
    have h := sign_prod (fun j => lin (fun i => A.val i j) x)
    rw [Fintype.card_fin] at h
    refine Eq.trans ?_ h
    apply sum_congr rfl
    intro v _
    unfold f lin innerRow
    push_cast
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    congr 1
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    ring
  have h := congrArg (fun g : (Fin n → ℝ) → ℂ => ∫ x in box d, g x) (funext hf)
  rw [integral_finsetSum _ (fun v _ => ContinuousOn.integrableOn_compact (compact_box d)
    (by unfold f phase; fun_prop)), integral_const_mul, integral_complex_ofReal] at h
  unfold f at h
  simp_rw [detect d A _ hm, ← mul_sum, ← Complex.ofReal_sum] at h
  exact_mod_cast h

private def total (n m : ℕ) (x : Fin n → ℝ) := ∑ A : Good n m, kernel A.val x

private lemma fourier_step (d : Fin n) (hm : 4 ∣ m) :
    vol d * (partialHadamardCount (n + 1) m : ℝ) =
      2 ^ m * ∫ x in box d, total n m x := by
  rw [count_step, mul_sum]
  simp_rw [fourier_row d _ hm, ← mul_sum]
  unfold total
  rw [integral_finsetSum _ (fun A _ =>
    (kernel_cont A.val).continuousOn.integrableOn_compact (compact_box d))]

private def energy (x : Fin n → ℝ) := ∑ i, x i ^ 2

private lemma energy_nn (x : Fin n → ℝ) : 0 ≤ energy x :=
  sum_nonneg fun _ _ => sq_nonneg _

private lemma sign_sq (b : Fin 2) : (signVal b : ℝ) ^ 2 = 1 := by
  unfold signVal
  split <;> norm_num

private lemma lin_sq (u : Fin n → Fin 2) (x : Fin n → ℝ) :
    lin u x ^ 2 ≤ n * energy x := by
  simpa [sign_sq, energy, lin] using
    sum_mul_sq_le_sq_mul_sq univ (fun i => (signVal (u i) : ℝ)) x

private def proj (A : Mat n m) (x : Fin n → ℝ) (j : Fin m) :=
  lin (fun i => A i j) x

private lemma parseval (A : Good n m) (x : Fin n → ℝ) :
    ∑ j, proj A.val x j ^ 2 = m * energy x := by
  have h (i k : Fin n) : ∑ j, (signVal (A.val i j) : ℝ) * signVal (A.val k j) =
      if k = i then (m : ℝ) else 0 := by
    by_cases he : k = i
    · simp [he, ← sq, sign_sq]
    rw [ite_eq_right he]
    exact_mod_cast A.property i k (Ne.symm he)
  calc
    _ = ∑ j, ∑ i, ∑ k, (signVal (A.val i j) : ℝ) * signVal (A.val k j) * (x i * x k) := by
      apply sum_congr rfl
      intro j _
      simp only [proj, lin, sq, sum_mul, mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [sum_comm]
      conv_lhs => arg 2; ext i; rw [sum_comm]
      simp_rw [← sum_mul, h, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
      simp [energy, mul_sum, sq]

private lemma cos_ratio {y : ℝ} (hy : y ^ 2 ≤ 1) :
    let z := cos y * exp (y ^ 2 / 2)
    0 ≤ z ∧ z ≤ 1 ∧ 1 - z ≤ y ^ 4 := by
  have h0 := Real.one_sub_sq_div_two_le_cos (x := y)
  have h1 := Real.add_one_le_exp (-(y ^ 2 / 4))
  have ht := (abs_le.mp (cos_bound (x := y)
    (by nlinarith [sq_abs y, abs_nonneg y]))).2
  rw [Even.pow_abs (by decide : Even 4)] at ht
  refine ⟨mul_nonneg (by linarith) (exp_pos _).le, ?_, ?_⟩
  · rw [← le_div_iff₀ (exp_pos _), one_div, ← Real.exp_neg,
      show -(y ^ 2 / 2) = 2 * -(y ^ 2 / 4) by ring, two_mul, Real.exp_add]
    nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ -(y ^ 2 / 4) + 1) h1]
  · have h := mul_le_mul h0 (Real.add_one_le_exp (y ^ 2 / 2))
      (by positivity) (by linarith)
    nlinarith [sq_nonneg (y ^ 2)]

private lemma prod_error {ι : Type} (s : Finset ι) (f g : ι → ℝ)
    (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1 ∧ 1 - f i ≤ g i) :
    |(∏ i ∈ s, f i) - 1| ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have hn := prod_nonneg (s := s) fun i _ => (h i).1
    have hu := prod_le_one₀ (s := s) (fun i _ => (h i).1) fun i _ => (h i).2.1
    exact abs_le.mpr (by
      obtain ⟨h₁, h₂, h₃⟩ := h a
      obtain ⟨h₄, h₅⟩ := abs_le.mp ih
      constructor <;> nlinarith)

private def gauss (m : ℕ) (x : Fin n → ℝ) := exp (-(m : ℝ) / 2 * energy x)

private def fourth (A : Mat n m) (x : Fin n → ℝ) :=
  (∑ j, proj A x j ^ 4) * gauss m x

private lemma local_error (A : Good n m) (x : Fin n → ℝ) (hx : n * energy x ≤ 1) :
    |kernel A.val x - gauss m x| ≤ fourth A.val x := by
  have hp := prod_error univ (fun j => cos (proj A.val x j) * exp (proj A.val x j ^ 2 / 2))
    (fun j => proj A.val x j ^ 4) (fun j => cos_ratio ((lin_sq _ x).trans hx))
  rw [prod_mul_distrib, ← Real.exp_sum, ← sum_div, parseval] at hp
  have he : exp (↑m * energy x / 2) * gauss m x = 1 := by
    rw [gauss, ← Real.exp_add, show (m : ℝ) * energy x / 2 + -↑m / 2 * energy x = 0 by ring,
      Real.exp_zero]
  have := mul_le_mul_of_nonneg_right hp (show 0 ≤ gauss m x from (exp_pos _).le)
  conv_lhs at this => rhs; rw [← abs_of_pos (show 0 < gauss m x from exp_pos _)]
  rw [← abs_mul, sub_mul, mul_assoc, he, mul_one, one_mul] at this
  exact this

private lemma far_gauss (A : Good n m) (x : Fin n → ℝ)
    (hm : 16 * (n : ℝ) ^ 2 ≤ m) (hn : 0 < n) (hx : 1 ≤ 4 * n * energy x) :
    gauss m x ≤ fourth A.val x := by
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin m => (1 : ℝ))
    (fun j => proj A.val x j ^ 2)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    parseval, ← pow_mul] at hc
  have h : (1 : ℝ) ≤ m * energy x ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg (energy x)),
      sq_nonneg (4 * n * energy x - 1)]
  have hm' : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  apply le_mul_of_one_le_left (exp_pos _).le
  apply le_of_mul_le_mul_left _ hm'
  nlinarith [mul_le_mul_of_nonneg_left h hm'.le]

private def mass (n m : ℕ) : ℝ := (√(π / (m / 2 : ℝ))) ^ n

private lemma mass_pos (n : ℕ) (hm : 0 < m) : 0 < mass n m := by
  unfold mass
  positivity

private lemma integral_gauss (a : Fin n → ℝ) :
    ∫ x, gauss m (x + a) = mass n m := by
  rw [integral_add_right_eq_self (gauss m) a]
  simp only [gauss, energy, mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin n => fun t : ℝ =>
    exp (-(m : ℝ) / 2 * t ^ 2))]
  simp only [neg_div, integral_gaussian, prod_const, card_univ, Fintype.card_fin, mass]

private lemma gauss_int (hm : 0 < m) (a : Fin n → ℝ) :
    Integrable (fun x => gauss m (x + a)) := by
  by_contra h
  exact (mass_pos n hm).ne' ((integral_gauss a).symm.trans (integral_undef h))

private lemma fourth_exp (x : ℝ) : x ^ 4 ≤ 24 * (exp x + exp (-x)) := by
  have h (y : ℝ) (hy : 0 ≤ y) : y ^ 4 ≤ 24 * exp y := by
    have := Real.sum_le_exp_of_nonneg hy 5
    norm_num [sum_range_succ, Nat.factorial] at this
    linarith [sq_nonneg y, pow_nonneg hy 3]
  rcases le_total 0 x with hx | hx
  · linarith [h x hx, exp_pos (-x)]
  · linarith [h (-x) (by linarith), exp_pos x]

private lemma shift_gauss (u : Fin n → Fin 2) (x : Fin n → ℝ) (s : ℝ)
    (hs : m * n * s ^ 2 = (1 : ℝ)) :
    exp (-(m : ℝ) * s * lin u x) * gauss m x ≤
      3 * gauss m (x + fun i => s * (signVal (u i) : ℝ)) := by
  have he : energy (x + fun i => s * (signVal (u i) : ℝ)) =
      energy x + 2 * s * lin u x + n * s ^ 2 := by
    unfold energy lin
    rw [mul_sum, ← sum_add_distrib,
      show (n : ℝ) * s ^ 2 = ∑ _ : Fin n, s ^ 2 by simp, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Pi.add_apply]
    linear_combination s ^ 2 * sign_sq (u i)
  rw [gauss, gauss, he, ← Real.exp_add,
    show -(m : ℝ) * s * lin u x + -↑m / 2 * energy x =
      1 / 2 + -↑m / 2 * (energy x + 2 * s * lin u x + ↑n * s ^ 2) by
        linear_combination hs / 2, Real.exp_add]
  gcongr
  exact (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) / 2 ≤ 1)).trans
    (by linarith [Real.exp_one_lt_d9])

private lemma fourth_integral (u : Fin n → Fin 2) (hm : 0 < m) (hn : 0 < n) :
    let f := fun x => lin u x ^ 4 * gauss m x
    Integrable f ∧ (∫ x, f x) ≤ 144 * (n : ℝ) ^ 2 / m ^ 2 * mass n m := by
  let s := √(1 / ((m : ℝ) * n))
  have hs : (m : ℝ) * n * s ^ 2 = 1 := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ 1 / ((m : ℝ) * n))]
    field_simp
  let a (r : ℝ) (i : Fin n) := r * (signVal (u i) : ℝ)
  let c := 72 * (n : ℝ) ^ 2 / m ^ 2
  let g (x : Fin n → ℝ) := c * (gauss m (x + a s) + gauss m (x + a (-s)))
  have hg : Integrable g :=
    ((gauss_int hm (a s)).add (gauss_int hm (a (-s)))).const_mul c
  have he (x : Fin n → ℝ) : lin u x ^ 4 * gauss m x ≤ g x := by
    have h₁ := shift_gauss u x s hs
    have h₂ := shift_gauss u x (-s) (by simpa using hs)
    rw [show -(m : ℝ) * -s * lin u x = -(-↑m * s * lin u x) by ring] at h₂
    have h₃ := mul_le_mul_of_nonneg_right (fourth_exp (-(m : ℝ) * s * lin u x))
      (show 0 ≤ gauss m x from (exp_pos _).le)
    have h₄ : (-(m : ℝ) * s * lin u x) ^ 4 * gauss m x ≤
        72 * (gauss m (x + a s) + gauss m (x + a (-s))) := by
      unfold a
      linarith
    have h₅ : (n : ℝ) ^ 2 * (-(m : ℝ) * s * lin u x) ^ 4 =
        (m : ℝ) ^ 2 * lin u x ^ 4 := by
      linear_combination (m : ℝ) ^ 2 * lin u x ^ 4 * (↑m * ↑n * s ^ 2 + 1) * hs
    unfold g c
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linear_combination (n : ℝ) ^ 2 * h₄ - gauss m x * h₅
  have hf : Integrable (fun x => lin u x ^ 4 * gauss m x) :=
    hg.mono_nonneg (by unfold lin gauss energy; fun_prop)
      (Eventually.of_forall fun x => by unfold gauss; positivity) (Eventually.of_forall he)
  refine ⟨hf, (integral_mono hf hg he).trans_eq ?_⟩
  unfold g c
  rw [integral_const_mul, integral_add (gauss_int hm _) (gauss_int hm _),
    integral_gauss, integral_gauss]
  ring

private lemma fourth_total (A : Mat n m) (hm : 0 < m) (hn : 0 < n) :
    Integrable (fourth A) ∧
      (∫ x, fourth A x) ≤ 144 * (n : ℝ) ^ 2 / m * mass n m := by
  have h (j : Fin m) := fourth_integral (fun i => A i j) hm hn
  unfold fourth proj
  simp_rw [sum_mul]
  refine ⟨integrable_finsetSum _ (fun j _ => (h j).1), ?_⟩
  rw [integral_finsetSum _ (fun j _ => (h j).1)]
  refine (sum_le_sum fun j _ => (h j).2).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private lemma entry_sq (x : Fin n → ℝ) (i : Fin n) : x i ^ 2 ≤ energy x :=
  single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

private lemma in_box (d : Fin n) (x : Fin n → ℝ) (hx : energy x ≤ 1 / 4) :
    x ∈ box d := by
  intro i _
  have hr : 1 / 2 ≤ radius d i := by
    unfold radius
    split <;> linarith [pi_gt_three]
  constructor <;> nlinarith [entry_sq x i]

private lemma cos_gap (d : Fin n) (x : Fin n → ℝ) (hx : x ∈ box d)
    (he : 1 ≤ 16 * energy x) : ∏ i, cos (2 * x i) ≤ 32 / 33 := by
  have h (i : Fin n) : |2 * x i| ≤ π ∧ (i ≠ d → 0 ≤ cos (2 * x i)) := by
    obtain ⟨hl, hu⟩ := hx i (Set.mem_univ _)
    unfold radius at hl hu
    by_cases hi : i = d
    · simp only [hi, ite_true] at *
      exact ⟨abs_le.mpr (by constructor <;> linarith), by simp⟩
    simp only [ite_eq_right hi] at hl hu
    exact ⟨abs_le.mpr (by constructor <;> linarith [pi_pos]),
      fun _ => cos_nonneg_of_mem_Icc (by constructor <;> linarith)⟩
  by_cases hd : cos (2 * x d) < 0
  · rw [← mul_prod_erase _ _ (mem_univ d)]
    exact (mul_nonpos_of_nonpos_of_nonneg hd.le
      (prod_nonneg fun i hi => (h i).2 (mem_erase.mp hi).1)).trans (by norm_num)
  calc
    _ ≤ ∏ i, exp (-(x i ^ 2) / 2) := by
      apply prod_le_prod₀
      · intro i _
        by_cases hi : i = d
        · simpa [hi] using le_of_not_gt hd
        exact (h i).2 hi
      intro i _
      have hp : 1 / 8 ≤ 2 / π ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [pi_lt_four, pi_pos]
      exact (cos_le_one_sub_mul_cos_sq (h i).1).trans
        (le_trans (by nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg (x i))])
          (Real.add_one_le_exp _))
    _ ≤ _ := by
      rw [← Real.exp_sum, ← sum_div, sum_neg_distrib, neg_div, Real.exp_neg,
        inv_le_iff_one_le_mul₀ (exp_pos _)]
      unfold energy at he
      linarith [Real.add_one_le_exp ((∑ i, x i ^ 2) / 2)]

private lemma amplify (d : Fin n) (x : Fin n → ℝ) (hx : x ∈ box d)
    (hf : 1 ≤ n * energy x) :
    ∃ k : ℕ, (k : ℝ) ^ 2 ≤ n ∧ ∏ i, cos (2 * (k * x i)) ≤ 32 / 33 := by
  classical
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Fin.pos d)
  have hex : ∃ k : ℕ, 1 ≤ 16 * (k : ℝ) ^ 2 * energy x := by
    refine ⟨n, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) n)]
  let k := Nat.find hex
  have hk : 1 ≤ 16 * (k : ℝ) ^ 2 * energy x := Nat.find_spec hex
  have hk0 : k ≠ 0 := by rintro h; norm_num [h] at hk
  have he : energy (fun i => k * x i) = (k : ℝ) ^ 2 * energy x := by
    simp [energy, mul_pow, mul_sum]
  have low : 1 ≤ 16 * energy (fun i => k * x i) := by rwa [he, ← mul_assoc]
  by_cases hk1 : k = 1
  · refine ⟨k, by simpa [hk1] using hn, cos_gap d _ ?_ low⟩
    simpa [hk1]
  have hmin : 16 * ((k - 1 : ℕ) : ℝ) ^ 2 * energy x < 1 :=
    lt_of_not_ge (Nat.find_min hex (show k - 1 < k by omega))
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hmin
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have hu : (k : ℝ) ^ 2 * energy x ≤ 1 / 4 := by
    have hle : (k : ℝ) ^ 2 ≤ 4 * (k - 1 : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hle (energy_nn x)]
  refine ⟨k, ?_, cos_gap d _ (in_box d _ (by rwa [he])) low⟩
  nlinarith [mul_le_mul_of_nonneg_left hf (sq_nonneg (k : ℝ)),
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n)]

private lemma sin_mult (k : ℕ) (y : ℝ) : |sin (k * y)| ≤ k * |sin y| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, sin_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left (abs_cos_le_one y) (abs_nonneg (sin (k * y))),
      mul_le_mul_of_nonneg_right (abs_cos_le_one (k * y)) (abs_nonneg (sin y))]

private def loss (k : ℕ) (y : ℝ) := 1 - cos (2 * (k * y))

private lemma loss_le {k : ℕ} (hk : (k : ℝ) ^ 2 ≤ n) (hn : (0 : ℝ) < n) (y : ℝ) :
    |cos y| ≤ exp (-(loss k y) / (4 * n)) := by
  have h : sin (k * y) ^ 2 ≤ n * sin y ^ 2 := by
    have ht := sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr (sin_mult k y)
    rw [sq_abs, mul_pow, sq_abs] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _))
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  unfold loss
  rw [Real.cos_two_mul', Real.sin_sq (k * y)]
  rw [Real.sin_sq y, Real.sin_sq (k * y)] at h
  have h' := mul_le_mul_of_nonneg_left (sq_nonneg (1 - |cos y|)) hn.le
  rw [sub_sq, sq_abs] at h'
  nlinarith

private def weight (k : ℕ) (y : ℝ) := 1 - loss k y / 4

private lemma weight_le (k : ℕ) (y : ℝ) : exp (-loss k y / 2) ≤ weight k y := by
  have hl : 0 ≤ loss k y := sub_nonneg.mpr (cos_le_one _)
  have hu : loss k y ≤ 2 := by unfold loss; linarith [neg_one_le_cos (2 * (k * y))]
  rw [neg_div, Real.exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  unfold weight
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (loss k y / 2))
    (by linarith : 0 ≤ 1 - loss k y / 4)]

private lemma weight_nn (k : ℕ) (y : ℝ) : 0 ≤ weight k y :=
  (exp_pos _).le.trans (weight_le k y)

private lemma weight_sum (x : Fin n → ℝ) (k : ℕ)
    (hk : ∏ i, cos (2 * (k * x i)) ≤ 32 / 33) :
    ∑ u : Fin n → Fin 2, weight k (lin u x) ≤ 2 ^ n * exp (-1 / 132) := by
  have he : ∑ u : Fin n → Fin 2, cos (2 * (k * lin u x)) =
      2 ^ n * ∏ i, cos (2 * (k * x i)) := by
    have hh := congrArg Complex.re (sign_prod (fun i => 2 * (k * x i)))
    have hphase (z : ℝ) : (phase z).re = cos z := by
      simp [phase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Fintype.card_fin, Complex.re_sum, hphase, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at hh
    refine Eq.trans ?_ hh
    apply sum_congr rfl
    intro u _
    unfold lin
    simp only [mul_sum]
    congr 1
    apply sum_congr rfl
    intros
    ring
  unfold weight loss
  rw [sum_sub_distrib, ← sum_div, sum_sub_distrib, he, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have ha : (0 : ℝ) ≤ 2 ^ n := by positivity
  linarith [mul_le_mul_of_nonneg_left hk ha,
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-1 / 132)) ha]

private def score (k : ℕ) (x : Fin n → ℝ) (A : Mat n m) :=
  ∏ j, weight k (proj A x j)

private lemma score_nn (k : ℕ) (x : Fin n → ℝ) (A : Mat n m) : 0 ≤ score k x A :=
  prod_nonneg fun _ _ => weight_nn _ _

private lemma score_total (x : Fin n → ℝ) (k : ℕ)
    (hk : ∏ i, cos (2 * (k * x i)) ≤ 32 / 33) :
    ∑ A : Good n m, score k x A.val ≤ 2 ^ (n * m) * exp (-(m : ℝ) / 132) := by
  have ht : ∑ A : Good n m, score k x A.val ≤ ∑ A : Mat n m, score k x A := by
    rw [← Finset.sum_subtype (univ.filter IsPartialHadamard) (by simp)
      (score k x : Mat n m → ℝ)]
    exact sum_le_univ_sum_of_nonneg (score_nn k x)
  refine ht.trans ?_
  let e : Mat n m ≃ Mat m n := ⟨Function.swap, Function.swap, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.sum_equiv e (score k x) (fun A => ∏ j, weight k (lin (A j) x)) (fun _ => rfl),
    ← Fintype.prod_sum (fun _ : Fin m => fun u => weight k (lin u x)), prod_const,
    card_univ, Fintype.card_fin]
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => weight_nn _ _) (weight_sum x k hk) m).trans_eq ?_
  rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
  ring_nf

private lemma kernel_far (x : Fin n → ℝ) (k : ℕ) (hk : (k : ℝ) ^ 2 ≤ n)
    (hn : (0 : ℝ) < n) (A : Mat n m) :
    |kernel A x| ≤ exp (-(m : ℝ) / (1024 * n)) + exp ((m : ℝ) / 512) * score k x A := by
  let S := ∑ j, loss k (proj A x j)
  rcases le_total (m / 256 : ℝ) S with h | h
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (exp_pos _).le (score_nn _ _ _))
    change |∏ j, cos (proj A x j)| ≤ _
    rw [abs_prod]
    refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => loss_le hk hn _)).trans ?_
    rw [← Real.exp_sum, ← sum_div, sum_neg_distrib, Real.exp_le_exp, div_le_div_iff₀
      (by positivity) (by positivity)]
    change -S * _ ≤ _
    nlinarith
  · have hu : |kernel A x| ≤ 1 := by
      rw [kernel, abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_cos_le_one _)
    refine hu.trans (le_add_of_nonneg_of_le (exp_pos _).le ?_)
    have hprod : exp (-S / 2) ≤ score k x A := by
      unfold S score
      rw [← sum_neg_distrib, sum_div, Real.exp_sum]
      exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun _ _ => weight_le _ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hprod (exp_pos _).le)
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith

private def count (n m : ℕ) : ℝ := partialHadamardCount n m

private def tail (n m : ℕ) : ℝ :=
  count n m * exp (-(m : ℝ) / (1024 * n)) + 2 ^ (n * m) * exp (-(m : ℝ) / 256)

private lemma total_far (d : Fin n) (x : Fin n → ℝ) (hx : x ∈ box d)
    (hf : 1 ≤ n * energy x) : |total n m x| ≤ tail n m := by
  obtain ⟨k, hk, hp⟩ := amplify d x hx hf
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos d
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun A _ =>
    kernel_far x k hk hn A.val).trans ?_)
  rw [sum_add_distrib, sum_const, ← mul_sum, card_univ, nsmul_eq_mul]
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_left (score_total x k hp) (exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma count_nn (n m : ℕ) : 0 ≤ count n m := Nat.cast_nonneg _

private def remainder (n m : ℕ) (x : Fin n → ℝ) :=
  ∑ A : Good n m, fourth A.val x

private lemma fourth_nn (A : Mat n m) (x : Fin n → ℝ) : 0 ≤ fourth A x :=
  mul_nonneg (sum_nonneg fun _ _ => by positivity) (exp_pos _).le

private lemma global_error (d : Fin n) (hm : 16 * (n : ℝ) ^ 2 ≤ m) (x : Fin n → ℝ) :
    |(box d).indicator (total n m) x - count n m * gauss m x| ≤
      remainder n m x + (box d).indicator (fun _ => tail n m) x := by
  have hn := Fin.pos d
  have he : count n m * gauss m x = ∑ _ : Good n m, gauss m x := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    rfl
  have hf (h : 1 ≤ 4 * n * energy x) : |count n m * gauss m x| ≤ remainder n m x := by
    rw [abs_of_nonneg (mul_nonneg (count_nn n m)
      (show 0 ≤ gauss m x from (exp_pos _).le)), he]
    exact sum_le_sum fun A _ => far_gauss A x hm hn h
  by_cases hx : x ∈ box d
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    rcases le_total (n * energy x) 1 with h | h
    · apply le_add_of_le_of_nonneg _ (by unfold tail; have := count_nn n m; positivity)
      rw [total, he, ← sum_sub_distrib]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun A _ => local_error A x h)
    · rw [add_comm]
      exact (abs_sub _ _).trans (add_le_add (total_far d x hx h) (hf (by linarith)))
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, add_zero, zero_sub, abs_neg]
    apply hf
    have ha := lt_of_not_ge (mt (in_box d x) hx)
    have hb : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

private lemma step_error (d : Fin n) (h4 : 4 ∣ m) (hm : 16 * (n : ℝ) ^ 2 ≤ m) :
    |vol d * count (n + 1) m / 2 ^ m - count n m * mass n m| ≤
      count n m * (144 * (n : ℝ) ^ 2 / m * mass n m) + vol d * tail n m := by
  have hn := Fin.pos d
  have hm' : 0 < m := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : (0 : ℝ) < 16 * (n : ℝ) ^ 2) hm)
  have hb := (compact_box d).measurableSet
  have hi : Integrable ((box d).indicator (total n m)) :=
    (ContinuousOn.integrableOn_compact (compact_box d)
      (show ContinuousOn (total n m) (box d) from
        (continuous_finsetSum _ fun A _ => kernel_cont A.val).continuousOn)).integrable_indicator hb
  have hg : Integrable (gauss (n := n) m) := by simpa using gauss_int (n := n) hm' 0
  have hv : ∫ x : Fin n → ℝ, gauss m x = mass n m := by
    simpa using integral_gauss (m := m) (0 : Fin n → ℝ)
  have hr : Integrable (remainder n m) :=
    integrable_finsetSum _ fun A _ => (fourth_total A.val hm' hn).1
  have ht : Integrable ((box d).indicator (fun _ => tail n m)) :=
    (integrableOn_const (compact_box d).measure_lt_top.ne).integrable_indicator hb
  have hi' := hi.sub (hg.const_mul (count n m))
  have h := (abs_integral_le_integral_abs (μ := volume)
    (f := fun x => (box d).indicator (total n m) x - count n m * gauss m x)).trans
    (integral_mono hi'.abs (hr.add ht) (global_error d hm))
  simp only [Pi.add_apply] at h
  rw [integral_sub hi (hg.const_mul _), integral_const_mul, hv, integral_indicator hb,
    integral_add hr ht, integral_indicator hb, setIntegral_const, box_vol, smul_eq_mul] at h
  have hstep : vol d * count (n + 1) m / 2 ^ m = ∫ x in box d, total n m x := by
    rw [count, fourier_step d h4, mul_div_cancel_left₀ _ (by positivity)]
  rw [hstep]
  refine h.trans (add_le_add_left ?_ _)
  unfold remainder
  rw [integral_finsetSum _ fun A _ => (fourth_total A.val hm' hn).1]
  refine (sum_le_sum fun A _ => (fourth_total A.val hm' hn).2).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  rfl

variable {t : ℕ}

private def base (t : ℕ) : ℝ := 8 * π * t

private lemma base_ge (t : ℕ) : (t : ℝ) ≤ base t := by
  unfold base
  nlinarith [pi_gt_three, Nat.cast_nonneg (α := ℝ) t]

private lemma base_one (ht : 0 < t) : 1 ≤ base t :=
  le_trans (by exact_mod_cast ht) (base_ge t)

private lemma base_pos (ht : 0 < t) : 0 < base t := lt_of_lt_of_le zero_lt_one (base_one ht)

private lemma vol_eq (d : Fin n) : vol d = 2 * (π / 2) ^ n := by
  have he (i : Fin n) : 2 * radius d i = (if i = d then 2 else 1) * (π / 2) := by
    unfold radius
    split <;> ring
  simp only [vol, he, prod_mul_distrib]
  simp [div_pow]

private lemma mass_eq (ht : 0 < t) :
    mass n (4 * t) = (2 * π * base t ^ (-(1 / 2) : ℝ)) ^ n := by
  unfold mass
  congr 1
  rw [Real.rpow_neg (base_pos ht).le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  have hp := base_pos ht
  have h : 0 < (t : ℝ) := by positivity
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt hp.le]
  unfold base
  push_cast
  field_simp
  ring

private lemma leading_eq (n t : ℕ) :
    leadingTerm n t = 2 ^ (n * (4 * t)) * 2 ^ ((n - 1) ^ 2) *
      base t ^ (-((n * (n - 1) : ℝ) / 4)) := by
  rw [leadingTerm, pow_add, show 4 * n * t = n * (4 * t) by ring]
  rfl

private lemma leading_step (d : Fin n) (ht : 0 < t) :
    vol d * leadingTerm (n + 1) t =
      2 ^ (4 * t) * (leadingTerm n t * mass n (4 * t)) := by
  have hn := Fin.pos d
  have he : ((n - 1) ^ 2 + 2 * n) = n ^ 2 + 1 := by
    cases n with
    | zero => omega
    | succ k => rw [Nat.add_sub_cancel]; ring
  have ht2 : (2 : ℝ) ^ ((n - 1) ^ 2) * 4 ^ n = 2 ^ n ^ 2 * 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, he, pow_succ]
  have hb := base_pos ht
  have hr : base t ^ (-(((↑(n + 1) * (↑(n + 1) - 1) : ℝ) / 4))) =
      base t ^ (-((n * (n - 1) : ℝ) / 4)) * (base t ^ (-(1 / 2) : ℝ)) ^ n := by
    rw [← Real.rpow_mul_natCast hb.le, ← Real.rpow_add hb]
    congr 1
    push_cast
    ring
  rw [vol_eq, leading_eq, leading_eq, mass_eq ht, Nat.add_sub_cancel, hr, add_mul,
    one_mul, pow_add, mul_pow, show 2 * π = 4 * (π / 2) by ring, mul_pow]
  linear_combination -((π / 2) ^ n * 2 ^ (n * (4 * t)) * 2 ^ (4 * t) *
    base t ^ (-((n * (n - 1) : ℝ) / 4)) * (base t ^ (-(1 / 2) : ℝ)) ^ n) * ht2

private lemma vol_le (d : Fin n) (ht : 0 < t) :
    vol d ≤ mass n (4 * t) * base t ^ (2 * n) := by
  have hb := base_pos ht
  have hu : 1 ≤ base t ^ (-(1 / 2) : ℝ) * base t ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add hb]
    exact Real.one_le_rpow (base_one ht) (by norm_num)
  have hn := Fin.pos d
  rw [vol_eq, mass_eq ht, pow_mul, ← mul_pow, mul_assoc (2 * π)]
  calc
    _ ≤ 2 ^ n * (π / 2) ^ n := by gcongr; exact le_self_pow₀ (by norm_num) hn.ne'
    _ ≤ _ := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [pi_pos]

private lemma count_scale_le (n : ℕ) (ht : 0 < t) :
    (2 : ℝ) ^ (n * (4 * t)) ≤ leadingTerm n t * base t ^ (n ^ 2) := by
  rw [leading_eq, mul_assoc, mul_assoc]
  apply le_mul_of_one_le_right (by positivity)
  apply one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
  rw [← Real.rpow_natCast, ← Real.rpow_add (base_pos ht)]
  apply Real.one_le_rpow (base_one ht)
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma log_scale (ht : 0 < t) (hs : 1000000 * (n : ℝ) ^ 3 ≤ t) :
    1024 * (n : ℝ) ^ 2 * log (base t) ≤ t := by
  have hl := Real.log_nonneg (base_one ht)
  have hh := Real.sum_le_exp_of_nonneg hl 4
  rw [Real.exp_log (base_pos ht)] at hh
  norm_num [sum_range_succ, Nat.factorial] at hh
  have h : log (base t) ^ 3 ≤ 192 * t := by
    have hb : base t ≤ 32 * t := by
      unfold base
      nlinarith [pi_lt_four, Nat.cast_nonneg (α := ℝ) t]
    linarith [sq_nonneg (log (base t))]
  have hsq := pow_le_pow_left₀ (by positivity) hs 2
  have hc : (1024 * (n : ℝ) ^ 2 * log (base t)) ^ 3 ≤ (t : ℝ) ^ 3 := by
    have ht' := Nat.cast_nonneg (α := ℝ) t
    have h₁ := mul_le_mul_of_nonneg_left h (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 6)
    nlinarith only [mul_le_mul_of_nonneg_right hsq ht', h₁, pow_nonneg ht' 3]
  exact le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity) hc

private lemma suppress {a : ℝ} (k : ℕ) (ht : 0 < t)
    (ha : ((k : ℝ) + 1) * log (base t) ≤ a) :
    base t ^ k * exp (-a) ≤ 1 / t := by
  rw [le_div_iff₀ (by positivity), mul_right_comm]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (base_ge t) (pow_nonneg (base_pos ht).le _)) (exp_pos _).le).trans ?_
  rw [← pow_succ, ← Real.exp_log (pow_pos (base_pos ht) (k + 1)), Real.log_pow,
    ← Real.exp_add, Real.exp_le_one_iff]
  push_cast
  linarith

private lemma tails_le (d : Fin n) (ht : 0 < t) (hs : 1000000 * (n : ℝ) ^ 3 ≤ t) :
    vol d * tail n (4 * t) ≤
      (count n (4 * t) + leadingTerm n t) * mass n (4 * t) / t := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Fin.pos d
  have hl := log_scale ht hs
  have hp := Real.log_nonneg (base_one ht)
  have hx := suppress (2 * n) ht (a := (4 * t : ℕ) / (1024 * (n : ℝ))) (by
    push_cast
    rw [le_div_iff₀ (by linarith : 0 < 1024 * (n : ℝ))]
    have h : (2 * (n : ℝ) + 1) * n ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h hp])
  have hy := suppress (2 * n + n ^ 2) ht (a := (4 * t : ℕ) / (256 : ℝ)) (by
    push_cast
    have h : 2 * (n : ℝ) + n ^ 2 + 1 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h hp])
  have hc := count_nn n (4 * t)
  have ha := leadingTerm_pos (n := n) ht
  have hm := mass_pos n (show 0 < 4 * t by omega)
  have hb := base_pos ht
  have hv := vol_le d ht
  unfold tail
  rw [mul_add, add_mul, add_div]
  apply add_le_add
  · rw [neg_div]
    calc
      _ ≤ mass n (4 * t) * base t ^ (2 * n) *
          (count n (4 * t) * exp (-((4 * t : ℕ) / (1024 * (n : ℝ))))) :=
        mul_le_mul_of_nonneg_right hv (by positivity)
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left hx (mul_nonneg hc hm.le) using 1 <;> ring
  · rw [neg_div]
    calc
      _ ≤ mass n (4 * t) * base t ^ (2 * n) *
          (leadingTerm n t * base t ^ (n ^ 2) * exp (-((4 * t : ℕ) / (256 : ℝ)))) := by
        gcongr
        exact count_scale_le n ht
      _ ≤ _ := by
        rw [pow_add] at hy
        convert mul_le_mul_of_nonneg_left hy (mul_nonneg ha.le hm.le) using 1 <;> ring

private def ratio (n t : ℕ) : ℝ := count n (4 * t) / leadingTerm n t

private lemma normalize_step (d : Fin n) (ht : 0 < t) :
    (ratio (n + 1) t - ratio n t) * (leadingTerm n t * mass n (4 * t)) =
      vol d * count (n + 1) (4 * t) / 2 ^ (4 * t) - count n (4 * t) * mass n (4 * t) := by
  have hp := leadingTerm_pos (n := n) ht
  have hp' := leadingTerm_pos (n := n + 1) ht
  have h := leading_step d ht
  unfold ratio
  rw [sub_mul]
  congr 1
  · rw [(eq_div_iff (by positivity : (2 : ℝ) ^ (4 * t) ≠ 0)).mpr
      (by rw [mul_comm, ← h] : leadingTerm n t * mass n (4 * t) * 2 ^ (4 * t) =
        vol d * leadingTerm (n + 1) t)]
    field_simp
  · field_simp

private lemma ratio_step (d : Fin n) (ht : 0 < t) (hs : 1000000 * (n : ℝ) ^ 3 ≤ t)
    (hu : ratio n t ≤ 2) :
    |ratio (n + 1) t - ratio n t| ≤ 75 * (n : ℝ) ^ 2 / t := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Fin.pos d
  have ht' : (0 : ℝ) < t := by positivity
  have hm : 16 * (n : ℝ) ^ 2 ≤ (↑(4 * t) : ℝ) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg (n : ℝ))]
  have hp := leadingTerm_pos (n := n) ht
  have hv := mass_pos n (show 0 < 4 * t by omega)
  rw [ratio, div_le_iff₀ hp] at hu
  apply le_of_mul_le_mul_right _ (mul_pos hp hv)
  rw [← abs_of_pos (mul_pos hp hv), ← abs_mul, normalize_step d ht,
    abs_of_pos (mul_pos hp hv)]
  refine (step_error d (dvd_mul_right 4 t) hm).trans ?_
  refine (add_le_add le_rfl (tails_le d ht hs)).trans ?_
  calc
    _ ≤ 2 * leadingTerm n t * (144 * (n : ℝ) ^ 2 / (↑(4 * t) : ℝ) * mass n (4 * t)) +
        (2 * leadingTerm n t + leadingTerm n t) * mass n (4 * t) / t := by gcongr
    _ = (72 * (n : ℝ) ^ 2 + 3) / t * (leadingTerm n t * mass n (4 * t)) := by
      push_cast
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (mul_pos hp hv).le
      apply div_le_div_of_nonneg_right _ ht'.le
      nlinarith

private lemma ratio_one (t : ℕ) : ratio 1 t = 1 := by
  have h (A : Mat 1 (4 * t)) : IsPartialHadamard A :=
    fun i k hik => False.elim (hik (Subsingleton.elim _ _))
  have hc : partialHadamardCount 1 (4 * t) = 2 ^ (4 * t) := by
    rw [partialHadamardCount, Fintype.card_subtype]
    simp [h]
  rw [ratio, count, hc]
  simp [leadingTerm]

private lemma uniform_error (hn : 0 < n) (ht : 0 < t) (hs : 1000000 * (n : ℝ) ^ 3 ≤ t) :
    |ratio n t - 1| ≤ 75 * (n : ℝ) ^ 3 / t := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [ratio_one, sub_self, abs_zero]
    positivity
  | succ n hn ih =>
    have hs' : 1000000 * (n : ℝ) ^ 3 ≤ t := by
      refine le_trans ?_ hs
      gcongr
      omega
    have hi := ih hs'
    have hu : ratio n t ≤ 2 := by
      have h : 75 * (n : ℝ) ^ 3 / t ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3]
      linarith [(abs_le.mp hi).2]
    refine (abs_sub_le _ (ratio n t) _).trans
      ((add_le_add (ratio_step ⟨0, hn⟩ ht hs' hu) hi).trans ?_)
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

end

/-- **Partial Hadamard counts follow the leading term above the cubic scale.** The exponent $3$ is
admissible for the partial Hadamard leading term. That is, let $N_{n,m}$ be the number of
$n \times m$ partial Hadamard matrices and let
$A_{n,4t} = 2^{4nt + (n-1)^2} (8\pi t)^{-n(n-1)/4}$ be the de Launey–Levin leading term. Then for
all sequences $(n_k)$ and $(t_k)$ of natural numbers with $n_k \ge 2$ for every $k$ and
$t_k / n_k^3 \to \infty$ as $k \to \infty$, the ratio $N_{n_k, 4t_k} / A_{n_k, 4t_k}$ tends to $1$.

Source: Davis, *Counting partial Hadamard matrices in the cubic
regime*, arXiv:2603.30013 (2026): the leading term is asymptotic in
the regime `t / n³ → ∞`. Known literature result (preprint); its
proof is not supplied here. -/
public theorem davisCubicAdmissible_wanted :
    IsLeadingAdmissible 3
    := by
  intro n t hn h
  simp only [Real.rpow_ofNat] at h
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.eventually (eventually_gt_atTop (max 1000000 (75 / ε)))] with k hk
  have hn' : 0 < n k := lt_of_lt_of_le (by decide : 0 < 2) (hn k)
  have hp : 0 < (n k : ℝ) ^ 3 := by positivity
  obtain ⟨hs, he⟩ := max_lt_iff.mp hk
  have hs' := (lt_div_iff₀ hp).mp hs
  have ht : (0 : ℝ) < t k := lt_trans (by positivity) hs'
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (uniform_error hn' (by exact_mod_cast ht) hs'.le) ?_
  rw [div_lt_iff₀ ht, mul_comm ε]
  rw [div_lt_div_iff₀ hε hp] at he
  exact he

end MathlibExt.Combinatorics.PartialHadamardWanted
