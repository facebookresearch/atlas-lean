/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import MathlibExt.NumberTheory.PrimeCounting.Uniform.UniformRegion

/-!
# The exceptional zero of the Dirichlet L-functions of a fixed modulus

There is an absolute constant `c > 0` such that, for every modulus `q ≥ 1`, the Dirichlet
L-functions modulo `q` have together at most one zero `ρ ≠ 1` in the region
`Re ρ > 1 - c / log (q * (2 + |Im ρ|))`. Such a zero is real and simple, and its character is
nonprincipal and quadratic.
-/

open Complex Metric

namespace DirichletCharacter

-- A disk bound for a function with zeros at `ρ` and `τ`, a double zero if `τ = ρ`, bounds the
-- negative logarithmic derivative to the right of all its zeros.
private lemma neg_re_logDeriv_le_of_dslope {f : ℂ → ℂ} {w ρ τ s : ℂ} {M : ℝ}
    (h : DiskBound f w M) (hs : s ∈ closedBall w (1 / 12))
    (hz : ∀ z ∈ closedBall w (1 / 6), f z = 0 → z.re < s.re)
    (hρ : ρ ∈ closedBall w (1 / 6)) (hf : f ρ = 0)
    (hτ : τ ∈ closedBall w (1 / 6)) (hg : dslope f ρ τ = 0) :
    -(logDeriv f s).re ≤ 144 * (M + 1) - ((s - ρ)⁻¹).re - ((s - τ)⁻¹).re := by
  have he (z : ℂ) : f z = (z - ρ) * dslope f ρ z := by
    simpa [hf] using (sub_smul_dslope f ρ z).symm
  have hd : Differentiable ℂ (dslope f ρ) := by
    rw [← differentiableOn_univ, differentiableOn_dslope Filter.univ_mem]
    exact h.entire.differentiableOn
  have hb : DiskBound (dslope f ρ) w M := by
    refine ⟨hd, fun e ↦ h.center (by rw [he, e, mul_zero]), fun z hzw ↦ ?_⟩
    have hle := h.bound z hzw
    rw [he z, he w, norm_mul, norm_mul] at hle
    rw [mem_sphere, dist_eq] at hzw
    rw [mem_closedBall, dist_eq] at hρ
    have h₁ := norm_sub_norm_le (z - w) (ρ - w)
    rw [sub_sub_sub_cancel_right] at h₁
    have hz₀ := norm_nonneg (dslope f ρ z)
    have hw₀ := mul_nonneg (Real.exp_pos M).le (norm_nonneg (dslope f ρ w))
    rw [norm_sub_rev w ρ] at hle
    nlinarith [mul_le_mul_of_nonneg_right hρ hw₀]
  have hne : f s ≠ 0 := fun e ↦ lt_irrefl _
    (hz s (closedBall_subset_closedBall (by norm_num) hs) e)
  have hl : logDeriv f s = (s - ρ)⁻¹ + logDeriv (dslope f ρ) s := by
    have h₁ : s - ρ ≠ 0 := fun e ↦ hne (by rw [he, e, zero_mul])
    have h₂ : dslope f ρ s ≠ 0 := fun e ↦ hne (by rw [he, e, mul_zero])
    conv_lhs => rw [show f = (fun z ↦ z - ρ) * dslope f ρ from funext he,
      logDeriv_mul (f := fun z ↦ z - ρ) s h₁ h₂ (by fun_prop) (hd s)]
    simp [logDeriv_apply]
  rw [hl, add_re]
  linarith [hb.neg_re_logDeriv_le_of_zero hs
    (fun z hz' e ↦ hz z hz' (by rw [he, e, mul_zero])) hτ hg]

private lemma ofReal_mem {x r : ℝ} (h : |x - 17 / 16| ≤ r) :
    (x : ℂ) ∈ closedBall (17 / 16 : ℂ) r := by
  rwa [mem_closedBall, dist_eq, show (x : ℂ) - 17 / 16 = ((x - 17 / 16 : ℝ) : ℂ) by push_cast; rfl,
    norm_real]

section RealPoint

variable {q r : ℕ} [NeZero q] [NeZero r] {χ : DirichletCharacter ℂ q} {M d : ℝ}

private lemma point_mem (hd : 0 < d) (hu : d ≤ 1 / 100) :
    ((1 + d : ℝ) : ℂ) ∈ closedBall (17 / 16 : ℂ) (1 / 12) :=
  ofReal_mem (by rw [abs_le]; constructor <;> linarith)

private lemma lt_point (χ : DirichletCharacter ℂ q) (hd : 0 < d) (z : ℂ)
    (_ : z ∈ closedBall (17 / 16 : ℂ) (1 / 6)) (hz : χ.regularL z = 0) :
    z.re < ((1 + d : ℝ) : ℂ).re := by
  have h : z.re < 1 := lt_of_not_ge fun h ↦ χ.regularL_ne_zero_of_one_le_re h hz
  rw [ofReal_re]
  linarith

-- The estimate for every character, the principal one included.
private lemma neg_re_logDeriv_le (h : DiskBound χ.regularL (17 / 16) M) (hd : 0 < d)
    (hu : d ≤ 1 / 100) :
    -(logDeriv χ.LFunction (1 + d : ℝ)).re ≤ 144 * (M + 1) + 1 / d := by
  have hb := h.neg_re_logDeriv_le (point_mem hd hu) (lt_point χ hd)
  by_cases hχ : χ = 1
  · subst hχ
    have hn : ((1 + d : ℝ) : ℂ) ≠ 1 := by
      rw [← ofReal_one, Ne, ofReal_inj]
      linarith
    rw [regularL_one, logDeriv_regularL_one hn
      (LFunction_ne_zero_of_one_le_re _ (.inr hn) (by rw [ofReal_re]; linarith)), add_re,
      show ((1 + d : ℝ) : ℂ) - 1 = d by push_cast; ring, ← ofReal_inv, ofReal_re, ← one_div,
      LFunctionTrivChar] at hb
    linarith
  · rw [regularL_of_ne_one hχ] at hb
    exact hb.trans (le_add_of_nonneg_right (by positivity))

private lemma inv_point_sub {β : ℝ} (hd : 0 < d) (hl : 1 - d / 100 ≤ β) (hβ : β < 1) :
    100 / 101 / d ≤ ((((1 + d : ℝ) : ℂ) - β)⁻¹).re := by
  rw [← ofReal_sub, ← ofReal_inv, ofReal_re, ← one_div, div_le_div_iff₀ hd (by linarith)]
  linarith

private lemma lt_one_of_zero (hχ : χ ≠ 1) {β : ℝ} (hβ : χ.LFunction β = 0) : β < 1 :=
  lt_of_not_ge fun h ↦ χ.LFunction_ne_zero_of_one_le_re (.inl hχ) (by simpa using h) hβ

private lemma zero_mem {β : ℝ} (hu : d ≤ 1 / 100) (hl : 1 - d / 100 ≤ β) (hβ : β < 1) :
    (β : ℂ) ∈ closedBall (17 / 16 : ℂ) (1 / 6) :=
  ofReal_mem (by rw [abs_le]; constructor <;> linarith)

-- The estimate with one real zero.
private lemma neg_re_logDeriv_le_of_zero (h : DiskBound χ.regularL (17 / 16) M) (hd : 0 < d)
    (hu : d ≤ 1 / 100) (hχ : χ ≠ 1) {β : ℝ} (hl : 1 - d / 100 ≤ β) (hβ : χ.LFunction β = 0) :
    -(logDeriv χ.LFunction (1 + d : ℝ)).re ≤ 144 * (M + 1) - 100 / 101 / d := by
  have hβ' := lt_one_of_zero hχ hβ
  have hb := h.neg_re_logDeriv_le_of_zero (point_mem hd hu) (lt_point χ hd)
    (zero_mem hu hl hβ') (by rwa [regularL_of_ne_one hχ])
  rw [regularL_of_ne_one hχ] at hb
  linarith [inv_point_sub hd hl hβ']

-- The estimate with two real zeros, or with a double one.
private lemma neg_re_logDeriv_le_of_two_zeros (h : DiskBound χ.regularL (17 / 16) M) (hd : 0 < d)
    (hu : d ≤ 1 / 100) (hχ : χ ≠ 1) {β τ : ℝ} (hl : 1 - d / 100 ≤ β) (hβ : χ.LFunction β = 0)
    (hl' : 1 - d / 100 ≤ τ) (hτ : χ.LFunction τ = 0) (hs : dslope χ.LFunction β τ = 0) :
    -(logDeriv χ.LFunction (1 + d : ℝ)).re ≤ 144 * (M + 1) - 200 / 101 / d := by
  have hβ' := lt_one_of_zero hχ hβ
  have hτ' := lt_one_of_zero hχ hτ
  have hz := lt_point χ hd
  rw [regularL_of_ne_one hχ] at h hz
  have hb := neg_re_logDeriv_le_of_dslope h (point_mem hd hu) hz (zero_mem hu hl hβ') hβ
    (zero_mem hu hl' hτ') hs
  have h₁ := inv_point_sub hd hl hβ'
  have h₂ := inv_point_sub hd hl' hτ'
  rw [show 200 / 101 / d = 100 / 101 / d + 100 / 101 / d by ring]
  linarith

-- The sum of four negative logarithmic derivatives is nonnegative.
private lemma four_nonneg [NeZero (q.lcm r)] {ψ : DirichletCharacter ℂ r} (hχ : χ ^ 2 = 1)
    (hψ : ψ ^ 2 = 1) {x : ℝ} (hx : 1 < x) :
    0 ≤ -(logDeriv (1 : DirichletCharacter ℂ 1).LFunction x).re + -(logDeriv χ.LFunction x).re +
      -(logDeriv ψ.LFunction x).re + -(logDeriv (χ.mul ψ).LFunction x).re := by
  have hs : 1 < (x : ℂ).re := hx
  have hx' : (x : ℂ) ≠ 1 := by rintro h; rw [h, one_re] at hs; exact lt_irrefl _ hs
  have hn {n : ℕ} [NeZero n] (θ : DirichletCharacter ℂ n) : θ.LFunction x ≠ 0 :=
    θ.LFunction_ne_zero_of_one_le_re (.inr hx') hs.le
  have hd {n : ℕ} [NeZero n] (θ : DirichletCharacter ℂ n) :
      DifferentiableAt ℂ θ.LFunction x := θ.differentiableAt_LFunction x (.inl hx')
  have h := (Complex.nonneg_iff.mp (fourProduct_alternating hχ hψ hx 1)).1
  let ζ := (1 : DirichletCharacter ℂ 1).LFunction
  have h₁ : logDeriv (ζ * χ.LFunction) x = logDeriv ζ x + logDeriv χ.LFunction x :=
    logDeriv_mul _ (hn 1) (hn χ) (hd 1) (hd χ)
  have h₂ : logDeriv (ζ * χ.LFunction * ψ.LFunction) x = _ :=
    logDeriv_mul _ (mul_ne_zero (hn 1) (hn χ)) (hn ψ) ((hd 1).mul (hd χ)) (hd ψ)
  have h₃ : logDeriv (ζ * χ.LFunction * ψ.LFunction * (χ.mul ψ).LFunction) x = _ :=
    logDeriv_mul _ (mul_ne_zero (mul_ne_zero (hn 1) (hn χ)) (hn ψ)) (hn (χ.mul ψ))
      (((hd 1).mul (hd χ)).mul (hd ψ)) (hd (χ.mul ψ))
  rw [pow_one, iteratedDeriv_one, neg_one_mul, neg_div, ← logDeriv_apply, fourProduct,
    ← LFunction_modOne_eq (χ := 1), h₃, h₂, h₁, neg_re, add_re, add_re, add_re] at h
  linarith

end RealPoint

private lemma eq_of_mul_eq_one {q : ℕ} [NeZero q] {χ ψ : DirichletCharacter ℂ q}
    (hχ : χ ^ 2 = 1) (h : χ.mul ψ = 1) : χ = ψ := by
  have : NeZero (q.lcm q) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (NeZero.ne q)⟩
  refine changeLevel_injective (Nat.dvd_lcm_left q q) ?_
  have hsq : (changeLevel (Nat.dvd_lcm_left q q) χ) ^ 2 = 1 := by rw [← map_pow, hχ, map_one]
  rw [sq] at hsq
  exact mul_left_cancel (hsq.trans h.symm)

-- Two real zeros very close to one, of quadratic characters of one modulus, belong to the same
-- character and coincide, and this zero is simple.
private lemma exists_zeros_eq : ∃ k : ℝ, 0 < k ∧ ∀ {y : ℝ}, 1 ≤ y → ∀ {n : ℕ} [NeZero n],
    (n : ℝ) ≤ Real.exp y → ∀ {χ ψ : DirichletCharacter ℂ n}, χ ≠ 1 → χ ^ 2 = 1 → ψ ≠ 1 →
      ψ ^ 2 = 1 → ∀ {β τ : ℝ}, 1 - k / y ≤ β → 1 - k / y ≤ τ → χ.LFunction β = 0 →
        ψ.LFunction τ = 0 → χ = ψ ∧ dslope χ.LFunction β τ ≠ 0 := by
  obtain ⟨A, hA, hD⟩ := exists_diskBound_regularL
  let a := min (1 / 100) (1 / (1152 * (A + 1)))
  have ha : 0 < a := by unfold a; positivity
  have ha₁ : a ≤ 1 / 100 := min_le_left _ _
  have ha₂ : a * (1152 * (A + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨a / 100, by positivity, fun {y} hy n _ hn χ ψ hχ hχ₂ hψ hψ₂ β τ hl hl' hβ hτ ↦ ?_⟩
  have hy' : 0 < y := by linarith
  have hd : 0 < a / y := by positivity
  have hu : a / y ≤ 1 / 100 := (div_le_iff₀ hy').mpr (by linarith)
  rw [show a / 100 / y = a / y / 100 by ring] at hl hl'
  have hb {m : ℕ} [NeZero m] (hm : (m : ℝ) ≤ Real.exp y) (θ : DirichletCharacter ℂ m) :
      DiskBound θ.regularL (17 / 16) (A * y) := by
    simpa using hD hy hm θ 0 (by rw [abs_zero]; positivity)
  -- the error terms are small compared with the terms from the zeros
  have hsmall : 8 * (144 * (A * y + 1)) ≤ 1 / (a / y) := by
    rw [le_div_iff₀ hd, ← mul_div_assoc, div_le_iff₀ hy']
    nlinarith [mul_le_mul_of_nonneg_right ha₂ hy'.le, mul_le_mul_of_nonneg_left hy ha.le]
  have : NeZero (n.lcm n) := ⟨Nat.lcm_ne_zero (NeZero.ne n) (NeZero.ne n)⟩
  have hn' : ((n.lcm n : ℕ) : ℝ) ≤ Real.exp y := by rwa [Nat.lcm_self]
  have hpos := one_div_pos.mpr hd
  have hζ := neg_re_logDeriv_le (hb (m := 1) (by simpa using Real.one_le_exp hy'.le) 1) hd hu
  have hx : 1 < 1 + a / y := by linarith
  have h₁ : 100 / 101 / (a / y) = 100 / 101 * (1 / (a / y)) := by ring
  have h₂ : 200 / 101 / (a / y) = 200 / 101 * (1 / (a / y)) := by ring
  have heq : χ = ψ := by
    by_contra hne
    have hm : χ.mul ψ ≠ 1 := fun h ↦ hne (eq_of_mul_eq_one hχ₂ h)
    have hc := (hb hn' (χ.mul ψ)).neg_re_logDeriv_le (point_mem hd hu) (lt_point _ hd)
    rw [regularL_of_ne_one hm] at hc
    linarith [four_nonneg hχ₂ hψ₂ hx, neg_re_logDeriv_le_of_zero (hb hn χ) hd hu hχ hl hβ,
      neg_re_logDeriv_le_of_zero (hb hn ψ) hd hu hψ hl' hτ]
  subst heq
  refine ⟨rfl, fun hs ↦ ?_⟩
  linarith [four_nonneg hχ₂ hχ₂ hx, neg_re_logDeriv_le (hb hn' (χ.mul χ)) hd hu,
    neg_re_logDeriv_le_of_two_zeros (hb hn χ) hd hu hχ hl hβ hl' hτ hs]

private lemma regularL_eq_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {ρ : ℂ}
    (hρ : ρ ≠ 1) (h : χ.LFunction ρ = 0) : χ.regularL ρ = 0 := by
  by_cases hχ : χ = 1
  · subst hχ
    rw [regularL_one, LFunctionTrivChar₁, Function.update_of_ne hρ, LFunctionTrivChar, h, mul_zero]
  · rwa [regularL_of_ne_one hχ]

/-- **Classical zero-free region for the Dirichlet L-functions of a fixed modulus, with its
exceptional zero.** There is an absolute constant `c > 0` such that the following holds for every
modulus `q ≥ 1`. Let `χ` be a Dirichlet character modulo `q`, and let `ρ ≠ 1` be a zero of
`L(s, χ)` with `1 - c / log (q * (2 + |Im ρ|)) < Re ρ`. Then `χ` is nonprincipal with `χ ^ 2 = 1`,
`ρ` is real, and `ρ` is a simple zero of `L(s, χ)`. Moreover `(χ, ρ)` is the only such pair for the
modulus `q`: if `χ'` is a Dirichlet character modulo `q` and `ρ' ≠ 1` is a zero of `L(s, χ')` with
`1 - c / log (q * (2 + |Im ρ'|)) < Re ρ'`, then `χ' = χ` and `ρ' = ρ`.

Source: [T. Tao, *254A, Notes 7: Linnik's theorem on primes in arithmetic progressions*
(Proposition 6)][tao2015linnik]; for the uniqueness of the character, E. Landau, *Über die
Klassenzahl imaginär-quadratischer Zahlkörper*, Göttinger Nachrichten (1918), 285–295, and
A. Page, *On the number of primes in an arithmetic progression*, Proc. London Math. Soc. (2) 39
(1935), 116–141. -/
public theorem exists_exceptional_zero_unique :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ), ρ ≠ 1 →
      1 - c / Real.log (q * (2 + |ρ.im|)) < ρ.re → χ.LFunction ρ = 0 →
        χ ≠ 1 ∧ χ ^ 2 = 1 ∧ ρ.im = 0 ∧ analyticOrderAt χ.LFunction ρ = 1 ∧
          ∀ (χ' : DirichletCharacter ℂ q) (ρ' : ℂ), ρ' ≠ 1 →
            1 - c / Real.log (q * (2 + |ρ'.im|)) < ρ'.re → χ'.LFunction ρ' = 0 →
              χ' = χ ∧ ρ' = ρ := by
  obtain ⟨a, ha, -, hreg⟩ := exists_uniform_zero_free_region
  obtain ⟨k, hk, hrep⟩ := exists_zeros_eq
  refine ⟨min a k / 2, by positivity, fun q _ ↦ ?_⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  -- the parameter `y = 2 log (q (2 + |t|))` for the height `t`
  have key (t : ℝ) : 1 ≤ 2 * Real.log (q * (2 + |t|)) ∧
      (q : ℝ) ≤ Real.exp (2 * Real.log (q * (2 + |t|))) ∧
        |t| ≤ 2 * Real.exp (2 * Real.log (q * (2 + |t|))) := by
    have ht := abs_nonneg t
    have hX : 2 ≤ (q : ℝ) * (2 + |t|) := by nlinarith
    have he : Real.exp (2 * Real.log (q * (2 + |t|))) = (q * (2 + |t|)) ^ 2 := by
      rw [two_mul, Real.exp_add, Real.exp_log (by linarith), sq]
    have hl := Real.log_le_log (by norm_num) hX
    refine ⟨by linarith [Real.log_two_gt_d9], ?_, ?_⟩ <;> rw [he] <;> nlinarith
  have small {b t : ℝ} (hb : min a k ≤ b) {x : ℝ}
      (hx : 1 - min a k / 2 / Real.log (q * (2 + |t|)) < x) :
      1 - b / (2 * Real.log (q * (2 + |t|))) ≤ x := by
    have hy := (key t).1
    have := div_le_div_of_nonneg_right hb (by linarith : 0 ≤ 2 * Real.log (q * (2 + |t|)))
    rw [div_div] at hx
    linarith
  have real {χ : DirichletCharacter ℂ q} {ρ : ℂ} (hρ : ρ ≠ 1)
      (hr : 1 - min a k / 2 / Real.log (q * (2 + |ρ.im|)) < ρ.re) (hz : χ.LFunction ρ = 0) :
      χ ≠ 1 ∧ χ ^ 2 = 1 ∧ ρ.im = 0 ∧ 1 - k / (2 * Real.log (q * (2 + |(0 : ℝ)|))) ≤ ρ.re ∧
        χ.LFunction (ρ.re : ℂ) = 0 := by
    obtain ⟨h₁, h₂, h₃⟩ := hreg (key ρ.im).1 (key ρ.im).2.1 χ ρ (key ρ.im).2.2
      (small (min_le_left _ _) hr) (regularL_eq_zero hρ hz)
    refine ⟨h₁, h₂, h₃, ?_, ?_⟩
    · rw [h₃] at hr
      exact small (min_le_right _ _) hr
    · rwa [show (ρ.re : ℂ) = ρ from Complex.ext rfl (by simp [h₃])]
  intro χ ρ hρ hr hz
  obtain ⟨hχ, hχ₂, him, hr₀, hz₀⟩ := real hρ hr hz
  have hρ' : (ρ.re : ℂ) = ρ := Complex.ext rfl (by simp [him])
  refine ⟨hχ, hχ₂, him, ?_, fun χ' ρ' hρ₁ hr₁ hz₁ ↦ ?_⟩
  · have h := (hrep (key 0).1 (key 0).2.1 hχ hχ₂ hχ hχ₂ hr₀ hr₀ hz₀ hz₀).2
    rw [dslope_same, hρ'] at h
    exact ((χ.differentiable_LFunction hχ).analyticAt
      ρ).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz h
  · obtain ⟨hχ', hχ₂', him', hr₀', hz₀'⟩ := real hρ₁ hr₁ hz₁
    obtain ⟨rfl, h⟩ := hrep (key 0).1 (key 0).2.1 hχ' hχ₂' hχ hχ₂ hr₀' hr₀ hz₀' hz₀
    refine ⟨rfl, ?_⟩
    by_contra hne
    refine h ?_
    rw [dslope_of_ne _ (by
      rw [Ne, ofReal_inj]
      exact fun e ↦ hne (Complex.ext e.symm (by rw [him, him']))), slope_def_field, hz₀, hz₀',
      sub_zero, zero_div]

end DirichletCharacter
