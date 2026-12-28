/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WignerSubexponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Tests for Wigner matrices with subexponential entry tails

Random sign matrices of both symmetry classes are Wigner families: entries `±1 / √N` in the real
symmetric class, and in the complex Hermitian class real diagonal entries `±1 / √N` and real and
imaginary parts `±1 / √(2N)` off the diagonal, all signs independent fair coins. The real family
is not of the complex class, the zero family is in no class, and in every Wigner family the
diagonal is real and the entries are integrable, so that centring is no empty condition.
-/

namespace MathlibExt.Probability.WignerSubexponentialTest

open MeasureTheory ProbabilityTheory

/-! ### Coins, signs and the tail bound -/

/-- A fair coin. -/
noncomputable abbrev coin : Measure Bool :=
  bernoulliMeasure true false ⟨2⁻¹, by norm_num, by norm_num⟩

/-- The sign of a coin flip. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by
  cases b <;> norm_num [sgn]

/-- A function of a coin flip that changes sign with the flip has mean zero. -/
lemma integral_coin_eq_zero (g : Bool → ℝ) (hg : g false = -g true) : ∫ b, g b ∂coin = 0 := by
  rw [integral_bernoulliMeasure, hg]
  norm_num

/-- The upper-triangular index of a pair of indices. -/
def upper {N : ℕ} (i j : Fin N) : {p : Fin N × Fin N // p.1 ≤ p.2} :=
  ⟨(min i j, max i j), min_le_max⟩

lemma upper_comm {N : ℕ} (i j : Fin N) : upper i j = upper j i := by
  simp [upper, min_comm, max_comm]

lemma upper_val {N : ℕ} (p : {p : Fin N × Fin N // p.1 ≤ p.2}) : upper p.1.1 p.1.2 = p := by
  simp [upper, min_eq_left p.2, max_eq_right p.2]

/-- An entry of squared modulus `1 / N` has rescaled modulus `1`. -/
lemma sqrt_mul_norm_eq_one {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : ‖z‖ ^ 2 = (N : ℝ)⁻¹) :
    √(N : ℝ) * ‖z‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg z), hz, ← Real.sqrt_mul (Nat.cast_nonneg N),
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), Real.sqrt_one]

/-- A random variable equal to `1` satisfies the tail bound with `c = 1 / 4`. -/
lemma tail_le_of_eq_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : ∀ ω, f ω = 1) {x : ℝ} (hx : 0 < x) :
    μ.real {ω | x < f ω} ≤ (1 / 4 : ℝ)⁻¹ * Real.exp (-(x ^ (1 / 4 : ℝ))) := by
  simp only [hf]
  by_cases h : x < 1
  · have hpow : x ^ (1 / 4 : ℝ) < 1 := Real.rpow_lt_one hx.le h (by norm_num)
    have he : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
    have hexp : Real.exp (-1) ≤ Real.exp (-(x ^ (1 / 4 : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    have hmul : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add]
      norm_num
    have hlow : 1 ≤ 4 * Real.exp (-1) := by nlinarith [Real.exp_pos (-1)]
    calc μ.real {ω | x < 1} ≤ 1 := measureReal_le_one
      _ ≤ 4 * Real.exp (-(x ^ (1 / 4 : ℝ))) := by linarith
      _ = (1 / 4 : ℝ)⁻¹ * Real.exp (-(x ^ (1 / 4 : ℝ))) := by norm_num
  · have hempty : {ω : Ω | x < 1} = ∅ := by
      ext ω
      simp [h]
    rw [hempty, measureReal_empty]
    positivity

/-! ### A real symmetric random sign matrix -/

/-- One coin for each upper-triangular entry. -/
abbrev Ω₁ (N : ℕ) := {p : Fin N × Fin N // p.1 ≤ p.2} → Bool

/-- Independent fair coins. -/
noncomputable abbrev P₁ (N : ℕ) : Measure (Ω₁ N) := Measure.infinitePi fun _ ↦ coin

/-- The symmetric matrix with entries `±1 / √N`. -/
noncomputable def H₁ (N : ℕ) (ω : Ω₁ N) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j ↦ ((sgn (ω (upper i j)) / √(N : ℝ) : ℝ) : ℂ)

lemma integral_comp_eval₁ (N : ℕ) (u : {p : Fin N × Fin N // p.1 ≤ p.2}) (g : Bool → ℝ) :
    ∫ ω, g (ω u) ∂P₁ N = ∫ b, g b ∂coin := by
  calc ∫ ω, g (ω u) ∂P₁ N = ∫ b, g b ∂((P₁ N).map fun ω ↦ ω u) :=
        (integral_map (measurable_pi_apply u).aemeasurable
          (measurable_of_countable g).aestronglyMeasurable).symm
    _ = ∫ b, g b ∂coin := by rw [Measure.infinitePi_map_eval]

lemma norm_sq_H₁ (N : ℕ) (ω : Ω₁ N) (i j : Fin N) : ‖H₁ N ω i j‖ ^ 2 = (N : ℝ)⁻¹ := by
  rw [H₁, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, sgn_sq,
    Real.sq_sqrt (Nat.cast_nonneg N), one_div]

theorem isSubexponentialWignerFamily_H₁ : IsSubexponentialWignerFamily 1 P₁ H₁ where
  beta_eq_one_or_two := Or.inl rfl
  isProbabilityMeasure _ := inferInstance
  measurable _ _ _ := measurable_of_countable _
  isHermitian N ω := by
    ext i j
    simp [H₁, Matrix.conjTranspose_apply, upper_comm i j]
  im_eq_zero_of_beta_eq_one _ _ _ _ _ := Complex.ofReal_im _
  iIndepFun_upper N := by
    have e : (fun p : {p : Fin N × Fin N // p.1 ≤ p.2} ↦ fun ω : Ω₁ N ↦ H₁ N ω p.1.1 p.1.2) =
        fun p ω ↦ ((sgn (ω p) / √(N : ℝ) : ℝ) : ℂ) := by
      funext p ω
      simp only [H₁, upper_val]
    rw [e]
    exact iIndepFun_infinitePi (X := fun _ b ↦ ((sgn b / √(N : ℝ) : ℝ) : ℂ))
      fun _ ↦ measurable_of_countable _
  integral_eq_zero_of_le N i j _ := by
    simp only [H₁, integral_complex_ofReal]
    rw [integral_comp_eval₁ N (upper i j) fun b ↦ sgn b / √(N : ℝ),
      integral_coin_eq_zero _ (by simp [sgn, neg_div]), Complex.ofReal_zero]
  integral_norm_sq_of_ne N i j _ := by
    simp [norm_sq_H₁]
  exists_integral_norm_sq_diag := ⟨1, one_pos, fun N i ↦ by simp [norm_sq_H₁]⟩
  iIndepFun_re_im h := by norm_num at h
  variance_re_of_ne h := by norm_num at h
  variance_im_of_ne h := by norm_num at h
  exists_tail_le := ⟨1 / 4, by norm_num, fun N i j x hx ↦
    tail_le_of_eq_one _ _ (fun ω ↦ sqrt_mul_norm_eq_one i.pos (norm_sq_H₁ N ω i j)) hx⟩

/-! ### A complex Hermitian random sign matrix -/

/-- Two coins for each upper-triangular entry: `false` for its real part and `true` for its
imaginary part. -/
abbrev Ω₂ (N : ℕ) := {p : Fin N × Fin N // p.1 ≤ p.2} → Bool → Bool

/-- Independent fair coins. -/
noncomputable abbrev P₂ (N : ℕ) : Measure (Ω₂ N) :=
  Measure.infinitePi fun _ ↦ Measure.infinitePi fun _ ↦ coin

/-- The real part of an entry: `±1 / √N` on the diagonal and `±1 / √(2N)` off it. -/
noncomputable def re₂ (N : ℕ) (i j : Fin N) (b : Bool) : ℝ :=
  if i = j then sgn b / √(N : ℝ) else sgn b / √(2 * N : ℝ)

/-- The imaginary part of an entry: `0` on the diagonal, `±1 / √(2N)` above it, and the
opposite of the entry above it below it. -/
noncomputable def im₂ (N : ℕ) (i j : Fin N) (b : Bool) : ℝ :=
  if i = j then 0 else if i < j then sgn b / √(2 * N : ℝ) else -(sgn b / √(2 * N : ℝ))

/-- The Hermitian matrix of these entries. -/
noncomputable def H₂ (N : ℕ) (ω : Ω₂ N) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j ↦ ⟨re₂ N i j (ω (upper i j) false), im₂ N i j (ω (upper i j) true)⟩

lemma map_eval₂ (N : ℕ) (u : {p : Fin N × Fin N // p.1 ≤ p.2}) (b : Bool) :
    (P₂ N).map (fun ω ↦ ω u b) = coin := by
  have e : (fun ω : Ω₂ N ↦ ω u b) = (fun v : Bool → Bool ↦ v b) ∘ fun ω : Ω₂ N ↦ ω u := rfl
  rw [e, ← Measure.map_map (measurable_pi_apply b) (measurable_pi_apply u),
    Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

lemma integral_comp_eval₂ (N : ℕ) (u : {p : Fin N × Fin N // p.1 ≤ p.2}) (b : Bool)
    (g : Bool → ℝ) : ∫ ω, g (ω u b) ∂P₂ N = ∫ x, g x ∂coin := by
  have hm : Measurable fun ω : Ω₂ N ↦ ω u b :=
    (measurable_pi_apply b).comp (measurable_pi_apply u)
  rw [← map_eval₂ N u b, integral_map hm.aemeasurable
    (measurable_of_countable g).aestronglyMeasurable]

lemma re₂_sq (N : ℕ) {i j : Fin N} (h : i ≠ j) (b : Bool) : re₂ N i j b ^ 2 = (2 * N : ℝ)⁻¹ := by
  simp only [re₂, h, ↓reduceIte]
  rw [div_pow, sgn_sq, Real.sq_sqrt (by positivity), one_div]

lemma im₂_sq (N : ℕ) {i j : Fin N} (h : i ≠ j) (b : Bool) : im₂ N i j b ^ 2 = (2 * N : ℝ)⁻¹ := by
  have hre := re₂_sq N h b
  simp only [re₂, h, ↓reduceIte] at hre
  by_cases hlt : i < j
  · simp only [im₂, h, hlt, ↓reduceIte]
    exact hre
  · simp only [im₂, h, hlt, ↓reduceIte, neg_sq]
    exact hre

lemma norm_sq_H₂ (N : ℕ) (ω : Ω₂ N) (i j : Fin N) : ‖H₂ N ω i j‖ ^ 2 = (N : ℝ)⁻¹ := by
  rw [Complex.sq_norm, H₂, Complex.normSq_mk, ← sq, ← sq]
  by_cases h : i = j
  · simp only [re₂, im₂, h, ↓reduceIte]
    rw [div_pow, sgn_sq, Real.sq_sqrt (Nat.cast_nonneg N)]
    ring
  · rw [re₂_sq N h, im₂_sq N h]
    ring

lemma integral_re₂ (N : ℕ) (i j : Fin N) :
    ∫ ω, re₂ N i j (ω (upper i j) false) ∂P₂ N = 0 := by
  rw [integral_comp_eval₂ N (upper i j) false (re₂ N i j)]
  exact integral_coin_eq_zero _ (by by_cases h : i = j <;> simp [re₂, sgn, h, neg_div])

lemma integral_im₂ (N : ℕ) (i j : Fin N) :
    ∫ ω, im₂ N i j (ω (upper i j) true) ∂P₂ N = 0 := by
  rw [integral_comp_eval₂ N (upper i j) true (im₂ N i j)]
  exact integral_coin_eq_zero _ (by
    by_cases h : i = j <;> by_cases hlt : i < j <;> simp [im₂, sgn, h, hlt, neg_div])

theorem isSubexponentialWignerFamily_H₂ : IsSubexponentialWignerFamily 2 P₂ H₂ where
  beta_eq_one_or_two := Or.inr rfl
  isProbabilityMeasure _ := inferInstance
  measurable _ _ _ := measurable_of_countable _
  isHermitian N ω := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    apply Complex.ext
    · simp [H₂, re₂, upper_comm i j, eq_comm]
    · rcases lt_trichotomy i j with h | rfl | h
      · simp [H₂, im₂, upper_comm i j, h.ne, h.ne', h, not_lt_of_gt h]
      · simp [H₂, im₂]
      · simp [H₂, im₂, upper_comm i j, h.ne, h.ne', h, not_lt_of_gt h]
  im_eq_zero_of_beta_eq_one h := by norm_num at h
  iIndepFun_upper N := by
    have e : (fun p : {p : Fin N × Fin N // p.1 ≤ p.2} ↦ fun ω : Ω₂ N ↦ H₂ N ω p.1.1 p.1.2) =
        fun p ω ↦ (⟨re₂ N p.1.1 p.1.2 (ω p false), im₂ N p.1.1 p.1.2 (ω p true)⟩ : ℂ) := by
      funext p ω
      simp only [H₂, upper_val]
    rw [e]
    exact iIndepFun_infinitePi
      (X := fun (p : {p : Fin N × Fin N // p.1 ≤ p.2}) (v : Bool → Bool) ↦
        (⟨re₂ N p.1.1 p.1.2 (v false), im₂ N p.1.1 p.1.2 (v true)⟩ : ℂ))
      fun _ ↦ measurable_of_countable _
  integral_eq_zero_of_le N i j _ := by
    have hint : Integrable (fun ω ↦ H₂ N ω i j) (P₂ N) := .of_finite
    apply Complex.ext
    · rw [Complex.zero_re, ← RCLike.re_to_complex, ← integral_re hint]
      exact integral_re₂ N i j
    · rw [Complex.zero_im, ← RCLike.im_to_complex, ← integral_im hint]
      exact integral_im₂ N i j
  integral_norm_sq_of_ne N i j _ := by
    simp [norm_sq_H₂]
  exists_integral_norm_sq_diag := ⟨1, one_pos, fun N i ↦ by simp [norm_sq_H₂]⟩
  iIndepFun_re_im _ N := by
    let g : {p : Fin N × Fin N // p.1 ≤ p.2} ⊕ {p : Fin N × Fin N // p.1 ≤ p.2} →
        {p : Fin N × Fin N // p.1 ≤ p.2} × Bool := Sum.elim (·, false) (·, true)
    have hg : g.Injective := by
      rintro (p | p) (q | q) h <;> simp_all [g]
    let X : {p : Fin N × Fin N // p.1 ≤ p.2} → Bool → Bool → ℝ :=
      fun p b x ↦ if b then im₂ N p.1.1 p.1.2 x else re₂ N p.1.1 p.1.2 x
    have h := (iIndepFun_uncurry_infinitePi' (fun _ _ ↦ coin) (X := X)
      fun _ _ ↦ measurable_of_countable _).precomp hg
    convert h using 1
    funext q ω
    rcases q with p | p <;> simp [g, X, H₂, upper_val]
  variance_re_of_ne _ N i j h := by
    change Var[fun ω ↦ re₂ N i j (ω (upper i j) false); P₂ N] = _
    rw [variance_of_integral_eq_zero (measurable_of_countable _).aemeasurable
      (integral_re₂ N i j)]
    simp [re₂_sq N h]
  variance_im_of_ne _ N i j h := by
    change Var[fun ω ↦ im₂ N i j (ω (upper i j) true); P₂ N] = _
    rw [variance_of_integral_eq_zero (measurable_of_countable _).aemeasurable
      (integral_im₂ N i j)]
    simp [im₂_sq N h]
  exists_tail_le := ⟨1 / 4, by norm_num, fun N i j x hx ↦
    tail_le_of_eq_one _ _ (fun ω ↦ sqrt_mul_norm_eq_one i.pos (norm_sq_H₂ N ω i j)) hx⟩

/-! ### The conditions that separate the classes and exclude degenerate families -/

/-- The real random sign matrices are not of the complex Hermitian class: their imaginary parts
have variance `0`. -/
example : ¬ IsSubexponentialWignerFamily 2 P₁ H₁ := by
  intro h
  have hv := h.variance_im_of_ne rfl 2 0 1 (by decide)
  simp only [H₁, Complex.ofReal_im] at hv
  rw [show (fun _ : Ω₁ 2 ↦ (0 : ℝ)) = 0 from rfl, variance_zero] at hv
  norm_num at hv

/-- The zero matrices are in no class: their off-diagonal entries have second moment `0`. -/
example (β : ℝ) :
    ¬ IsSubexponentialWignerFamily β (fun _ ↦ Measure.dirac ())
      (fun N (_ : Unit) ↦ (0 : Matrix (Fin N) (Fin N) ℂ)) := by
  intro h
  have hv := h.integral_norm_sq_of_ne 2 0 1 (by decide)
  norm_num at hv

/-- In every Wigner family the diagonal entries are real. -/
example {β : ℝ} {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} (hH : IsSubexponentialWignerFamily β P H)
    (N : ℕ) (ω : Ω N) (i : Fin N) : (H N ω i i).im = 0 :=
  Complex.conj_eq_iff_im.mp ((hH.isHermitian N ω).apply i i)

/-- In every Wigner family the entries are integrable, so the centring condition is a real
constraint rather than the convention that a non-integrable function has integral `0`. -/
example {β : ℝ} {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} (hH : IsSubexponentialWignerFamily β P H)
    (N : ℕ) (i j : Fin N) : Integrable (fun ω ↦ H N ω i j) (P N) := by
  have := hH.isProbabilityMeasure N
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr i.pos
  have hne : ∫ ω, ‖H N ω i j‖ ^ 2 ∂P N ≠ 0 := by
    by_cases hij : i = j
    · subst hij
      obtain ⟨C, hC, hdiag⟩ := hH.exists_integral_norm_sq_diag
      rw [hdiag N i]
      positivity
    · rw [hH.integral_norm_sq_of_ne N i j hij]
      positivity
  have hsq : Integrable (fun ω ↦ ‖H N ω i j‖ ^ 2) (P N) := by
    by_contra hni
    exact hne (integral_undef hni)
  exact ((memLp_two_iff_integrable_sq_norm (hH.measurable N i j).aestronglyMeasurable).mpr
    hsq).integrable one_le_two

end MathlibExt.Probability.WignerSubexponentialTest
