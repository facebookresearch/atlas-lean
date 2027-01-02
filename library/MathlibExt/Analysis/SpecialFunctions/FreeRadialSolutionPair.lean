/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# An entire solution pair for the free radial equation

For an integer `ℓ ≥ 0`, the spherical Bessel and Neumann functions
`j_ℓ(w) = (-w)^ℓ D_w^ℓ (sin w / w)` and `y_ℓ(w) = -(-w)^ℓ D_w^ℓ (cos w / w)`, with
`D_w = w⁻¹ d/dw`, give the solutions `F_ℓ(z, r) = k^(-ℓ) r j_ℓ(k r)` and
`G_ℓ(z, r) = k^(ℓ + 1) r y_ℓ(k r)` (`k² = z`) of the free reduced radial equation
`-u'' + ℓ(ℓ + 1) u / r² = z u` on `r > 0`. They are entire functions of the energy `z`, and for
every `z` the solutions of the equation are exactly their linear combinations.

## Main results

* `MathlibExt.Analysis.SpecialFunctions.FreeRadialSolutionPair.free_radial_entire_solution_pair`:
  the statement above.

## Implementation notes

The entire functions `S(t) = ∑ (-1)ⁿ tⁿ / (2n + 1)!` and `C(t) = ∑ (-1)ⁿ tⁿ / (2n)!` satisfy
`S(w²) = sin w / w` for `w ≠ 0` and `C(w²) = cos w`. Since `D_w` acts on functions of `w²` as
`2 d/dt`, `D_w^ℓ (sin w / w) = 2^ℓ S^(ℓ)(w²)` and `D_w^ℓ (cos w / w) = H_ℓ(w²) / w^(2ℓ + 1)` with
`H_0 = C` and `H_(m + 1)(t) = -(2m + 1) H_m(t) + 2t H_m'(t)`. Hence
`F_ℓ(z, r) = (-2)^ℓ r^(ℓ + 1) S^(ℓ)(z r²)` and `G_ℓ(z, r) = -(-1)^ℓ r^(-ℓ) H_ℓ(z r²)`, which do not
depend on the choice of `k` and are entire in `z`. The functions `r^p φ(z r²)` with
`p (p - 1) = ℓ (ℓ + 1)` solve the radial equation when `4t φ'' + 2(2p + 1) φ' + φ = 0`, which holds
for `S^(ℓ)` (`p = ℓ + 1`) and `H_ℓ` (`p = -ℓ`). Their Wronskian at `r = 1` is a nonzero multiple of
`-(2ℓ + 1) S^(ℓ)(0) H_ℓ(0)`, so the uniqueness theorem for the first-order system of `(u, u')` on
compact intervals of `(0, ∞)` (`ODE_solution_unique_of_mem_Icc`) gives the converse.
-/

@[expose] public section

namespace MathlibExt.Analysis.SpecialFunctions.FreeRadialSolutionPair

open Filter Topology Set FormalMultilinearSeries

private noncomputable def sinCoeff (n : ℕ) : ℂ := (-1) ^ n / ((2 * n + 1).factorial : ℂ)

private noncomputable def cosCoeff (n : ℕ) : ℂ := (-1) ^ n / ((2 * n).factorial : ℂ)

private noncomputable def S : ℂ → ℂ := ofScalarsSum sinCoeff

private noncomputable def C : ℂ → ℂ := ofScalarsSum cosCoeff

private theorem radius_eq_top (c : ℕ → ℂ) (m : ℕ → ℕ)
    (hc : ∀ n, c n = (-1) ^ n / ((m n).factorial : ℂ)) (hm : ∀ n, m (n + 1) = m n + 2)
    (hmn : ∀ n, n ≤ m n) : (ofScalars ℂ c).radius = ⊤ := by
  refine ofScalars_radius_eq_top_of_tendsto ℂ c (Eventually.of_forall fun n => ?_) ?_
  · rw [hc]
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast (Nat.factorial_pos _).ne')
  · have key : ∀ n, ‖c n.succ‖ / ‖c n‖ = 1 / (((m n : ℝ) + 1) * ((m n : ℝ) + 2)) := by
      intro n
      have hf : ((m n + 2).factorial : ℝ) = ((m n : ℝ) + 2) * (((m n : ℝ) + 1) *
          (m n).factorial) := by
        rw [show m n + 2 = m n + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      rw [hc, hc, Nat.succ_eq_add_one, hm, norm_div, norm_div, norm_pow, norm_pow, norm_neg,
        norm_one, Complex.norm_natCast, Complex.norm_natCast, hf]
      simp only [one_pow]
      have h0 : ((m n).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      field_simp
    simp_rw [key]
    refine squeeze_zero (fun n => by positivity) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have : (n : ℝ) ≤ m n := by exact_mod_cast hmn n
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

private theorem differentiable_ofScalarsSum (c : ℕ → ℂ) (h : (ofScalars ℂ c).radius = ⊤) :
    Differentiable ℂ (ofScalarsSum c : ℂ → ℂ) := by
  have hp := (ofScalars ℂ c).hasFPowerSeriesOnBall (by rw [h]; exact ENNReal.zero_lt_top)
  rw [h] at hp
  intro x
  exact (hp.analyticAt_of_mem (by simp)).differentiableAt

private theorem differentiable_S : Differentiable ℂ S :=
  differentiable_ofScalarsSum _ (radius_eq_top sinCoeff (fun n => 2 * n + 1) (fun _ => rfl)
    (fun n => by ring) (fun n => by omega))

private theorem differentiable_C : Differentiable ℂ C :=
  differentiable_ofScalarsSum _ (radius_eq_top cosCoeff (fun n => 2 * n) (fun _ => rfl)
    (fun n => by ring) (fun n => by omega))

private theorem C_sq (w : ℂ) : C (w ^ 2) = Complex.cos w := by
  rw [C, ofScalars_sum_eq, ← (Complex.hasSum_cos w).tsum_eq]
  congr 1
  funext n
  rw [cosCoeff, smul_eq_mul, ← pow_mul]
  ring

private theorem S_sq {w : ℂ} (hw : w ≠ 0) : S (w ^ 2) = Complex.sin w / w := by
  have h := (Complex.hasSum_sin w).mul_left w⁻¹
  rw [S, ofScalars_sum_eq, div_eq_inv_mul, ← h.tsum_eq]
  congr 1
  funext n
  rw [sinCoeff, smul_eq_mul, ← pow_mul, pow_succ]
  field_simp

private theorem S_zero : S 0 = 1 := by
  rw [S, ofScalars_sum_eq, tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
  simp [sinCoeff]

private theorem C_zero : C 0 = 1 := by
  rw [C, ofScalars_sum_eq, tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
  simp [cosCoeff]

private theorem C_ode (t : ℂ) : 4 * t * deriv (deriv C) t + 2 * deriv C t + C t = 0 := by
  have hsq : ∀ w : ℂ, HasDerivAt (fun w => w ^ 2) (2 * w) w := fun w => by
    simpa using hasDerivAt_pow 2 w
  have hC := differentiable_C
  have hC1 : Differentiable ℂ (deriv C) := hC.deriv
  have hcos : (fun w => C (w ^ 2)) = Complex.cos := funext C_sq
  have h1 : ∀ w, deriv C (w ^ 2) * (2 * w) = -Complex.sin w := by
    intro w
    have h : HasDerivAt (fun w => C (w ^ 2)) _ w := (hC (w ^ 2)).hasDerivAt.comp w (hsq w)
    rw [hcos] at h
    exact h.unique (Complex.hasDerivAt_cos w)
  have h2 : ∀ w, 2 * deriv C (w ^ 2) + 4 * w ^ 2 * deriv (deriv C) (w ^ 2) = -C (w ^ 2) := by
    intro w
    have hd := ((hC1 (w ^ 2)).hasDerivAt.comp w (hsq w)).mul ((hasDerivAt_id' w).const_mul (2 : ℂ))
    have hd' : HasDerivAt (fun w => -Complex.sin w) (deriv (deriv C) (w ^ 2) * (2 * w) *
        (2 * w) + deriv C (w ^ 2) * (2 * 1)) w :=
      hd.congr_of_eventuallyEq (Eventually.of_forall fun v => (h1 v).symm)
    have := hd'.unique (Complex.hasDerivAt_sin w).neg
    rw [C_sq]
    linear_combination this
  obtain ⟨w, rfl⟩ : ∃ w : ℂ, w ^ 2 = t :=
    ⟨t ^ (2⁻¹ : ℂ), by exact_mod_cast Complex.cpow_nat_inv_pow t two_ne_zero⟩
  linear_combination h2 w

private theorem S_ode (t : ℂ) : 4 * t * deriv (deriv S) t + 6 * deriv S t + S t = 0 := by
  have hsq : ∀ w : ℂ, HasDerivAt (fun w => w ^ 2) (2 * w) w := fun w => by
    simpa using hasDerivAt_pow 2 w
  have hS := differentiable_S
  have hS1 : Differentiable ℂ (deriv S) := hS.deriv
  have hS2 : Differentiable ℂ (deriv (deriv S)) := hS1.deriv
  have hsin : ∀ w, w * S (w ^ 2) = Complex.sin w := by
    intro w
    by_cases hw : w = 0
    · simp [hw]
    · rw [S_sq hw]
      field_simp
  have h1 : ∀ w, S (w ^ 2) + w * (deriv S (w ^ 2) * (2 * w)) = Complex.cos w := by
    intro w
    have hd := (hasDerivAt_id' w).mul ((hS (w ^ 2)).hasDerivAt.comp w (hsq w))
    have hd' : HasDerivAt Complex.sin (1 * S (w ^ 2) + w * (deriv S (w ^ 2) * (2 * w))) w :=
      hd.congr_of_eventuallyEq (Eventually.of_forall fun v => (hsin v).symm)
    have := hd'.unique (Complex.hasDerivAt_sin w)
    linear_combination this
  have h2 : ∀ w, w * (6 * deriv S (w ^ 2) + 4 * w ^ 2 * deriv (deriv S) (w ^ 2) + S (w ^ 2))
      = 0 := by
    intro w
    have hd := ((hS (w ^ 2)).hasDerivAt.comp w (hsq w)).add ((hasDerivAt_id' w).mul
      (((hS1 (w ^ 2)).hasDerivAt.comp w (hsq w)).mul ((hasDerivAt_id' w).const_mul (2 : ℂ))))
    have hd' : HasDerivAt Complex.cos (deriv S (w ^ 2) * (2 * w) + (1 * (deriv S (w ^ 2) *
        (2 * w)) + w * (deriv (deriv S) (w ^ 2) * (2 * w) * (2 * w) + deriv S (w ^ 2) *
        (2 * 1)))) w :=
      hd.congr_of_eventuallyEq (Eventually.of_forall fun v => (h1 v).symm)
    have := hd'.unique (Complex.hasDerivAt_cos w)
    linear_combination this + hsin w
  have hcont : Continuous fun t => 4 * t * deriv (deriv S) t + 6 * deriv S t + S t :=
    (((continuous_const.mul continuous_id).mul hS2.continuous).add
      (continuous_const.mul hS1.continuous)).add hS.continuous
  refine congrFun (hcont.ext_on (dense_compl_singleton 0) continuous_const fun t ht => ?_) t
  obtain ⟨w, rfl⟩ : ∃ w : ℂ, w ^ 2 = t :=
    ⟨t ^ (2⁻¹ : ℂ), by exact_mod_cast Complex.cpow_nat_inv_pow t two_ne_zero⟩
  have hw : w ≠ 0 := by
    rintro rfl
    exact ht (by simp)
  have := h2 w
  simp only [mul_eq_zero, hw, false_or] at this
  simp only
  linear_combination this

private noncomputable abbrev P (m : ℕ) : ℂ → ℂ := iteratedDeriv m S

private noncomputable def H : ℕ → ℂ → ℂ
  | 0 => C
  | m + 1 => fun t => -(2 * m + 1) * H m t + 2 * t * deriv (H m) t

private theorem differentiable_P (m : ℕ) : Differentiable ℂ (P m) := by
  induction m with
  | zero => simpa [P] using differentiable_S
  | succ m ih => rw [P, iteratedDeriv_succ]; exact ih.deriv

private theorem differentiable_H (m : ℕ) : Differentiable ℂ (H m) := by
  induction m with
  | zero => exact differentiable_C
  | succ m ih =>
    have h1 : Differentiable ℂ (deriv (H m)) := ih.deriv
    change Differentiable ℂ fun t => -(2 * m + 1) * H m t + 2 * t * deriv (H m) t
    fun_prop

/- Differentiating an identity `E t = 0` that holds for every `t`. -/
private theorem deriv_eq_zero_of_forall {E : ℂ → ℂ} {E' : ℂ} {t : ℂ} (hE : ∀ s, E s = 0)
    (hd : HasDerivAt E E' t) : E' = 0 := by
  have : E = fun _ => 0 := funext hE
  rw [this] at hd
  exact hd.unique (hasDerivAt_const t 0)

private theorem P_ode (m : ℕ) (t : ℂ) :
    4 * t * P (m + 2) t + (4 * m + 6) * P (m + 1) t + P m t = 0 := by
  induction m generalizing t with
  | zero =>
    have h := S_ode t
    simp only [P, iteratedDeriv_succ, iteratedDeriv_zero] at h ⊢
    push_cast
    linear_combination h
  | succ m ih =>
    have hd := (((hasDerivAt_id' t).const_mul (4 : ℂ)).mul
      ((differentiable_P (m + 2)) t).hasDerivAt).add
      (((differentiable_P (m + 1)) t).hasDerivAt.const_mul ((4 * m + 6 : ℂ))) |>.add
      ((differentiable_P m) t).hasDerivAt
    have := deriv_eq_zero_of_forall ih hd
    simp only [← iteratedDeriv_succ] at this
    push_cast
    linear_combination this

private theorem H_ode (m : ℕ) (t : ℂ) :
    4 * t * deriv (deriv (H m)) t + (2 - 4 * m) * deriv (H m) t + H m t = 0 := by
  induction m generalizing t with
  | zero =>
    have h := C_ode t
    simp only [H, CharP.cast_eq_zero, mul_zero, sub_zero]
    linear_combination h
  | succ m ih =>
    have hg := differentiable_H m
    have hg1 : Differentiable ℂ (deriv (H m)) := hg.deriv
    have hg2 : Differentiable ℂ (deriv (deriv (H m))) := hg1.deriv
    have hg3 : Differentiable ℂ (deriv (deriv (deriv (H m)))) := hg2.deriv
    -- the derivative of the identity for `H m`
    have hd := (((hasDerivAt_id' t).const_mul (4 : ℂ)).mul (hg2 t).hasDerivAt).add
      ((hg1 t).hasDerivAt.const_mul ((2 - 4 * m : ℂ))) |>.add (hg t).hasDerivAt
    have E1 := deriv_eq_zero_of_forall ih hd
    have E0 := ih t
    -- the derivatives of `H (m + 1)`
    have h1 : ∀ s, HasDerivAt (H (m + 1)) ((1 - 2 * m) * deriv (H m) s +
        2 * s * deriv (deriv (H m)) s) s := by
      intro s
      have := ((hg s).hasDerivAt.const_mul (-(2 * m + 1) : ℂ)).add
        (((hasDerivAt_id' s).const_mul (2 : ℂ)).mul (hg1 s).hasDerivAt)
      exact (this.congr_of_eventuallyEq (Eventually.of_forall fun v => rfl)).congr_deriv
        (by ring)
    have hD1 : deriv (H (m + 1)) = fun s => (1 - 2 * m) * deriv (H m) s +
        2 * s * deriv (deriv (H m)) s := funext fun s => (h1 s).deriv
    have h2 : HasDerivAt (deriv (H (m + 1))) ((3 - 2 * m) * deriv (deriv (H m)) t +
        2 * t * deriv (deriv (deriv (H m))) t) t := by
      rw [hD1]
      have := ((hg1 t).hasDerivAt.const_mul ((1 - 2 * m : ℂ))).add
        (((hasDerivAt_id' t).const_mul (2 : ℂ)).mul (hg2 t).hasDerivAt)
      exact (this.congr_of_eventuallyEq (Eventually.of_forall fun v => rfl)).congr_deriv
        (by ring)
    rw [h2.deriv, hD1]
    change 4 * t * _ + _ * _ + (-(2 * (m : ℂ) + 1) * H m t + 2 * t * deriv (H m) t) = 0
    push_cast
    linear_combination (-(2 * (m : ℂ) + 1)) * E0 + 2 * t * E1

private theorem P_zero_ne (m : ℕ) : P m 0 ≠ 0 := by
  induction m with
  | zero => simp [P, S_zero]
  | succ m ih =>
    intro h
    have := P_ode m 0
    rw [h] at this
    apply ih
    linear_combination this

private theorem H_zero_ne (m : ℕ) : H m 0 ≠ 0 := by
  induction m with
  | zero => simp [H, C_zero]
  | succ m ih =>
    change -(2 * (m : ℂ) + 1) * H m 0 + 2 * 0 * deriv (H m) 0 ≠ 0
    rw [mul_zero, zero_mul, add_zero]
    refine mul_ne_zero (neg_ne_zero.2 ?_) ih
    exact_mod_cast (show (2 * m + 1 : ℕ) ≠ 0 by omega)

private theorem D_iterate_sin (m : ℕ) {w : ℂ} (hw : w ≠ 0) :
    (fun f : ℂ → ℂ => fun w => w⁻¹ * deriv f w)^[m] (fun w => Complex.sin w / w) w =
      2 ^ m * P m (w ^ 2) := by
  have hsq : ∀ w : ℂ, HasDerivAt (fun w => w ^ 2) (2 * w) w := fun w => by
    simpa using hasDerivAt_pow 2 w
  induction m generalizing w with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, one_mul, P, iteratedDeriv_zero]
    exact (S_sq hw).symm
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hev : (fun f : ℂ → ℂ => fun w => w⁻¹ * deriv f w)^[m] (fun w => Complex.sin w / w)
        =ᶠ[𝓝 w] fun v => 2 ^ m * P m (v ^ 2) :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hw) fun v hv => ih hv
    change w⁻¹ * deriv _ w = _
    have hd : HasDerivAt (fun v => 2 ^ m * P m (v ^ 2)) (2 ^ m * (deriv (P m) (w ^ 2) *
        (2 * w))) w := (((differentiable_P m) (w ^ 2)).hasDerivAt.comp w (hsq w)).const_mul _
    rw [hev.deriv_eq, hd.deriv, ← iteratedDeriv_succ]
    field_simp
    ring

private theorem D_iterate_cos (m : ℕ) {w : ℂ} (hw : w ≠ 0) :
    (fun f : ℂ → ℂ => fun w => w⁻¹ * deriv f w)^[m] (fun w => Complex.cos w / w) w =
      H m (w ^ 2) / w ^ (2 * m + 1) := by
  have hsq : ∀ w : ℂ, HasDerivAt (fun w => w ^ 2) (2 * w) w := fun w => by
    simpa using hasDerivAt_pow 2 w
  induction m generalizing w with
  | zero =>
    simp only [Function.iterate_zero_apply, H, mul_zero, zero_add, pow_one]
    rw [C_sq]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hev : (fun f : ℂ → ℂ => fun w => w⁻¹ * deriv f w)^[m] (fun w => Complex.cos w / w)
        =ᶠ[𝓝 w] fun v => H m (v ^ 2) / v ^ (2 * m + 1) :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hw) fun v hv => ih hv
    change w⁻¹ * deriv _ w = _
    have hd : HasDerivAt (fun v => H m (v ^ 2) / v ^ (2 * m + 1)) ((deriv (H m) (w ^ 2) *
        (2 * w) * w ^ (2 * m + 1) - H m (w ^ 2) * (((2 * m + 1 : ℕ) : ℂ) * w ^ (2 * m + 1 - 1))) /
        (w ^ (2 * m + 1)) ^ 2) w :=
      (((differentiable_H m) (w ^ 2)).hasDerivAt.comp w (hsq w)).div (hasDerivAt_pow _ w)
        (pow_ne_zero _ hw)
    rw [hev.deriv_eq, hd.deriv]
    change _ = (-(2 * (m : ℂ) + 1) * H m (w ^ 2) + 2 * w ^ 2 * deriv (H m) (w ^ 2)) / _
    simp only [Nat.add_sub_cancel]
    field_simp
    push_cast
    ring

private theorem hasDerivAt_rad (q : ℤ) {ψ : ℂ → ℂ} (hψ : Differentiable ℂ ψ) (z : ℂ) {r : ℝ}
    (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => (s : ℂ) ^ q * ψ (z * (s : ℂ) ^ 2))
      ((r : ℂ) ^ (q - 1) * (q * ψ (z * (r : ℂ) ^ 2) +
        2 * (z * (r : ℂ) ^ 2) * deriv ψ (z * (r : ℂ) ^ 2))) r := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ q) (q * (r : ℂ) ^ (q - 1)) r :=
    (hasDerivAt_zpow q (r : ℂ) (Or.inl hr')).comp_ofReal
  have h2 : HasDerivAt (fun s : ℝ => z * (s : ℂ) ^ 2) (z * (2 * r)) r := by
    simpa using ((hasDerivAt_pow 2 (r : ℂ)).comp_ofReal).const_mul z
  have h3 : HasDerivAt (fun s : ℝ => ψ (z * (s : ℂ) ^ 2))
      (deriv ψ (z * (r : ℂ) ^ 2) * (z * (2 * r))) r :=
    (hψ _).hasDerivAt.comp r h2
  have hq : (r : ℂ) ^ q = (r : ℂ) ^ (q - 1) * r := by
    rw [← zpow_add_one₀ hr', sub_add_cancel]
  refine (h1.mul h3).congr_deriv ?_
  rw [hq]
  ring

private theorem rad_ode (ℓ : ℕ) (q : ℤ) (hq : (q : ℂ) * (q - 1) = ℓ * (ℓ + 1)) {ψ : ℂ → ℂ}
    (hψ : Differentiable ℂ ψ)
    (hode : ∀ t, 4 * t * deriv (deriv ψ) t + 2 * (2 * q + 1) * deriv ψ t + ψ t = 0) (z : ℂ)
    {r : ℝ} (hr : r ≠ 0) :
    ∃ V2 : ℂ, HasDerivAt (fun s : ℝ => (s : ℂ) ^ (q - 1) * (q * ψ (z * (s : ℂ) ^ 2) +
        2 * (z * (s : ℂ) ^ 2) * deriv ψ (z * (s : ℂ) ^ 2))) V2 r ∧
      -V2 + (ℓ * (ℓ + 1) / (r : ℂ) ^ 2) * ((r : ℂ) ^ q * ψ (z * (r : ℂ) ^ 2)) =
        z * ((r : ℂ) ^ q * ψ (z * (r : ℂ) ^ 2)) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hψ1 : Differentiable ℂ (deriv ψ) := hψ.deriv
  have hψ2 : Differentiable ℂ (deriv (deriv ψ)) := hψ1.deriv
  set ψ1 : ℂ → ℂ := fun t => q * ψ t + 2 * t * deriv ψ t with hψ1def
  have hd1 : Differentiable ℂ ψ1 := by
    intro t
    exact (((hψ t).const_mul _).add (((differentiable_id t).const_mul _).mul (hψ1 t)))
  have hdψ1 : ∀ t, deriv ψ1 t = q * deriv ψ t + 2 * deriv ψ t + 2 * t * deriv (deriv ψ) t := by
    intro t
    have := ((hψ t).hasDerivAt.const_mul (q : ℂ)).add
      (((hasDerivAt_id' t).const_mul (2 : ℂ)).mul (hψ1 t).hasDerivAt)
    have h : HasDerivAt ψ1 _ t := this.congr_of_eventuallyEq (Eventually.of_forall fun v => rfl)
    rw [h.deriv]
    ring
  refine ⟨(r : ℂ) ^ (q - 1 - 1) * ((q - 1 : ℤ) * ψ1 (z * (r : ℂ) ^ 2) +
      2 * (z * (r : ℂ) ^ 2) * deriv ψ1 (z * (r : ℂ) ^ 2)), hasDerivAt_rad (q - 1) hd1 z hr, ?_⟩
  have hA : (r : ℂ) ^ q = (r : ℂ) ^ (q - 1 - 1) * r ^ 2 := by
    rw [sq, ← mul_assoc, ← zpow_add_one₀ hr', ← zpow_add_one₀ hr']
    ring_nf
  rw [hdψ1, hA]
  simp only [hψ1def]
  have E := hode (z * (r : ℂ) ^ 2)
  push_cast
  generalize (r : ℂ) ^ (q - 1 - 1) = A
  have hdiv : (ℓ * (ℓ + 1) / (r : ℂ) ^ 2) * (A * (r : ℂ) ^ 2 * ψ (z * (r : ℂ) ^ 2)) =
      ℓ * (ℓ + 1) * (A * ψ (z * (r : ℂ) ^ 2)) := by
    field_simp
  rw [hdiv]
  linear_combination (-A * (z * (r : ℂ) ^ 2)) * E - (A * ψ (z * (r : ℂ) ^ 2)) * hq

private theorem sol_of_eq (ℓ : ℕ) (z : ℂ) {V V1 : ℝ → ℂ}
    (hV : ∀ s : ℝ, 0 < s → HasDerivAt V (V1 s) s)
    (hV1 : ∀ s : ℝ, 0 < s → ∃ V2, HasDerivAt V1 V2 s ∧
      -V2 + (ℓ * (ℓ + 1) / (s : ℂ) ^ 2) * V s = z * V s)
    {u : ℝ → ℂ} (hu : ∀ s : ℝ, 0 < s → u s = V s) :
    ∀ r : ℝ, 0 < r → DifferentiableAt ℝ u r ∧ DifferentiableAt ℝ (deriv u) r ∧
      -deriv (deriv u) r + (ℓ * (ℓ + 1) / (r : ℂ) ^ 2) * u r = z * u r := by
  intro r hr
  have hev : u =ᶠ[𝓝 r] V :=
    Filter.eventually_of_mem (Ioi_mem_nhds hr) fun s hs => hu s (mem_Ioi.mp hs)
  have hdev : deriv u =ᶠ[𝓝 r] V1 := Filter.eventually_of_mem (Ioi_mem_nhds hr) fun s hs =>
    ((hV s (mem_Ioi.mp hs)).congr_of_eventuallyEq (Filter.eventually_of_mem
      (Ioi_mem_nhds (mem_Ioi.mp hs)) fun x hx => hu x (mem_Ioi.mp hx))).deriv
  obtain ⟨V2, hV2, hode⟩ := hV1 r hr
  have h2 : HasDerivAt (deriv u) V2 r := hV2.congr_of_eventuallyEq hdev
  refine ⟨(hV r hr).differentiableAt.congr_of_eventuallyEq hev, h2.differentiableAt, ?_⟩
  rw [h2.deriv, hu r hr]
  exact hode

private theorem eqOn_of_sol (ℓ : ℕ) (z : ℂ) {u w : ℝ → ℂ}
    (hu : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ u r ∧ DifferentiableAt ℝ (deriv u) r ∧
      -deriv (deriv u) r + (ℓ * (ℓ + 1) / (r : ℂ) ^ 2) * u r = z * u r)
    (hw : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ w r ∧ DifferentiableAt ℝ (deriv w) r ∧
      -deriv (deriv w) r + (ℓ * (ℓ + 1) / (r : ℂ) ^ 2) * w r = z * w r)
    (h0 : u 1 = w 1) (h1 : deriv u 1 = deriv w 1) : ∀ r : ℝ, 0 < r → u r = w r := by
  intro r hr
  set a : ℝ := min r 1 / 2 with ha
  set b : ℝ := max r 1 + 1 with hb
  have ha0 : 0 < a := by positivity
  have har : a < r := by
    have := min_le_left r 1
    linarith
  have ha1 : a < 1 := by
    have := min_le_right r 1
    linarith
  have hrb : r < b := by
    have := le_max_left r 1
    linarith
  have h1b : 1 < b := by
    have := le_max_right r 1
    linarith
  let V : ℝ → ℂ × ℂ → ℂ × ℂ := fun t y => (y.2, (ℓ * (ℓ + 1) / (t : ℂ) ^ 2 - z) * y.1)
  have hlip : ∀ t ∈ Ioo a b, LipschitzOnWith (Real.toNNReal (1 + ℓ * (ℓ + 1) / a ^ 2 + ‖z‖))
      (V t) univ := by
    intro t ht
    have ht0 : 0 < t := ha0.trans ht.1
    have hc : ‖(ℓ * (ℓ + 1) / (t : ℂ) ^ 2 - z)‖ ≤ ℓ * (ℓ + 1) / a ^ 2 + ‖z‖ := by
      have : ‖(ℓ * (ℓ + 1) / (t : ℂ) ^ 2)‖ = ℓ * (ℓ + 1) / t ^ 2 := by
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
        norm_cast
      have h2 : (ℓ * (ℓ + 1) / t ^ 2 : ℝ) ≤ ℓ * (ℓ + 1) / a ^ 2 := by
        gcongr
        exact ht.1.le
      have h3 := norm_sub_le (ℓ * (ℓ + 1) / (t : ℂ) ^ 2) z
      rw [this] at h3
      linarith
    refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y => ?_)
    rw [Real.coe_toNNReal _ (by positivity)]
    rw [Prod.dist_eq, Prod.dist_eq]
    simp only [V, dist_eq_norm]
    refine max_le ?_ ?_
    · calc ‖x.2 - y.2‖ ≤ max ‖x.1 - y.1‖ ‖x.2 - y.2‖ := le_max_right _ _
        _ ≤ (1 + ℓ * (ℓ + 1) / a ^ 2 + ‖z‖) * max ‖x.1 - y.1‖ ‖x.2 - y.2‖ := by
          have : 0 ≤ max ‖x.1 - y.1‖ ‖x.2 - y.2‖ := le_max_of_le_left (norm_nonneg _)
          nlinarith [norm_nonneg z, show (0 : ℝ) ≤ ℓ * (ℓ + 1) / a ^ 2 by positivity]
    · rw [← mul_sub, norm_mul]
      calc ‖(ℓ * (ℓ + 1) / (t : ℂ) ^ 2 - z)‖ * ‖x.1 - y.1‖
          ≤ (ℓ * (ℓ + 1) / a ^ 2 + ‖z‖) * max ‖x.1 - y.1‖ ‖x.2 - y.2‖ :=
            mul_le_mul hc (le_max_left _ _) (norm_nonneg _) (by positivity)
        _ ≤ (1 + ℓ * (ℓ + 1) / a ^ 2 + ‖z‖) * max ‖x.1 - y.1‖ ‖x.2 - y.2‖ := by
          have : 0 ≤ max ‖x.1 - y.1‖ ‖x.2 - y.2‖ := le_max_of_le_left (norm_nonneg _)
          nlinarith
  have hsol : ∀ {f : ℝ → ℂ}, (∀ r : ℝ, 0 < r → DifferentiableAt ℝ f r ∧
      DifferentiableAt ℝ (deriv f) r ∧
      -deriv (deriv f) r + (ℓ * (ℓ + 1) / (r : ℂ) ^ 2) * f r = z * f r) →
      ContinuousOn (fun t => (f t, deriv f t)) (Icc a b) ∧
      ∀ t ∈ Ioo a b, HasDerivAt (fun t => (f t, deriv f t)) (V t (f t, deriv f t)) t := by
    intro f hf
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have ht0 : 0 < t := ha0.trans_le ht.1
      exact ((hf t ht0).1.continuousAt.prodMk (hf t ht0).2.1.continuousAt).continuousWithinAt
    · have ht0 : 0 < t := ha0.trans ht.1
      obtain ⟨h1, h2, h3⟩ := hf t ht0
      have hdd : deriv (deriv f) t = (ℓ * (ℓ + 1) / (t : ℂ) ^ 2 - z) * f t := by
        linear_combination -h3
      have := h1.hasDerivAt.prodMk h2.hasDerivAt
      rw [hdd] at this
      exact this
  obtain ⟨hcu, hdu⟩ := hsol hu
  obtain ⟨hcw, hdw⟩ := hsol hw
  have := ODE_solution_unique_of_mem_Icc (s := fun _ => univ) hlip ⟨ha1, h1b⟩ hcu hdu
    (fun _ _ => mem_univ _) hcw hdw (fun _ _ => mem_univ _) (by simp [h0, h1])
  exact congrArg Prod.fst (this ⟨har.le, hrb.le⟩)

private theorem omega_const (ℓ : ℕ) (t : ℂ) :
    -(2 * ℓ + 1) * P ℓ t * H ℓ t + 2 * t * (P ℓ t * deriv (H ℓ) t - P (ℓ + 1) t * H ℓ t) =
      -(2 * ℓ + 1) * P ℓ 0 * H ℓ 0 := by
  have hP := differentiable_P ℓ
  have hP1 := differentiable_P (ℓ + 1)
  have hH := differentiable_H ℓ
  have hH1 : Differentiable ℂ (deriv (H ℓ)) := hH.deriv
  set ω : ℂ → ℂ := fun t => -(2 * ℓ + 1) * P ℓ t * H ℓ t +
    2 * t * (P ℓ t * deriv (H ℓ) t - P (ℓ + 1) t * H ℓ t) with hω
  have hd : ∀ t, HasDerivAt ω (-(2 * ℓ + 1) * deriv (P ℓ) t * H ℓ t +
      -(2 * ℓ + 1) * P ℓ t * deriv (H ℓ) t + (2 * 1 * (P ℓ t * deriv (H ℓ) t -
      P (ℓ + 1) t * H ℓ t) + 2 * t * (deriv (P ℓ) t * deriv (H ℓ) t +
      P ℓ t * deriv (deriv (H ℓ)) t - (deriv (P (ℓ + 1)) t * H ℓ t +
      P (ℓ + 1) t * deriv (H ℓ) t)))) t := by
    intro t
    have h := (((hP t).hasDerivAt.const_mul (-(2 * ℓ + 1) : ℂ)).mul (hH t).hasDerivAt).add
      (((hasDerivAt_id' t).const_mul (2 : ℂ)).mul (((hP t).hasDerivAt.mul
        (hH1 t).hasDerivAt).sub ((hP1 t).hasDerivAt.mul (hH t).hasDerivAt)))
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun v => rfl)
  have h0 : ∀ t, deriv ω t = 0 := by
    intro t
    rw [(hd t).deriv, ← iteratedDeriv_succ, ← iteratedDeriv_succ]
    linear_combination (1 / 2 * P ℓ t) * H_ode ℓ t - (1 / 2 * H ℓ t) * P_ode ℓ t
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) h0 t 0
  simp only [hω] at this
  rw [this]
  ring

private theorem solve2 {F0 F1 G0 G1 u0 u1 : ℂ} (hW : F0 * G1 - F1 * G0 ≠ 0) :
    (u0 * G1 - u1 * G0) / (F0 * G1 - F1 * G0) * F0 +
        (F0 * u1 - F1 * u0) / (F0 * G1 - F1 * G0) * G0 = u0 ∧
      (u0 * G1 - u1 * G0) / (F0 * G1 - F1 * G0) * F1 +
        (F0 * u1 - F1 * u0) / (F0 * G1 - F1 * G0) * G1 = u1 := by
  constructor <;>
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hW]
    ring

/-- **An entire solution pair for the free radial equation.** Fix an integer $\ell \ge 0$. For
$w \ne 0$ write $D_w = w^{-1} \frac{d}{dw}$ and let
$$j_\ell(w) = (-w)^\ell D_w^\ell \frac{\sin w}{w}, \qquad
y_\ell(w) = -(-w)^\ell D_w^\ell \frac{\cos w}{w}$$
be the spherical Bessel and Neumann functions. For $r > 0$ and $k^2 = z \ne 0$ put
$$F_\ell(z, r) = k^{-\ell} r j_\ell(k r), \qquad G_\ell(z, r) = k^{\ell + 1} r y_\ell(k r).$$
For each fixed $r > 0$ these expressions are single-valued entire functions of $z$ after
extension at zero: there are functions $F_\ell(\cdot, r)$ and $G_\ell(\cdot, r)$, complex
differentiable on all of $\mathbb{C}$, that agree with the displayed expressions at every
$z \ne 0$ for every choice of $k$ with $k^2 = z$; by continuity their values at $z = 0$ are the
limits of these expressions. For every complex energy $z$, the solutions on $r > 0$ of
$$-u''(r) + \frac{\ell(\ell + 1)}{r^2} u(r) = z u(r),$$
that is, the functions $u$ twice differentiable at every $r > 0$ that satisfy the equation there,
are precisely the linear combinations of $F_\ell(z, \cdot)$ and $G_\ell(z, \cdot)$ on $r > 0$. No
boundary condition at infinity or square integrability is imposed.

Sources:
- [G. Teschl, *Mathematical Methods in Quantum Mechanics* (2nd ed., AMS Graduate Studies in
  Mathematics 157, 2014, §10.4, (10.54)–(10.56) and the note after (10.56),
  p. 267) (not read; unverified)][teschl2014mathematical] gives the solution pair and its entire
  dependence on $z$. Both arguments of the Wronskian include the factor $r$ from (10.55). For
  the Wronskian convention and initial-value uniqueness see (9.5)–(9.6) and Theorem 9.1, p. 218
  (not read; unverified); for the powers at zero energy see the proof of Theorem 10.9, p. 266
  (not read; unverified).
- Mathlib supplies the
  [complex cosine and sine series](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Series.lean#L70-L79)
  used in the proof, not the radial solution-pair theorem. -/
theorem free_radial_entire_solution_pair (ℓ : ℕ) :
    let D : (ℂ → ℂ) → ℂ → ℂ := fun f w => w⁻¹ * deriv f w
    let j : ℂ → ℂ := fun w => (-w) ^ ℓ * D^[ℓ] (fun w => Complex.sin w / w) w
    let y : ℂ → ℂ := fun w => -((-w) ^ ℓ * D^[ℓ] (fun w => Complex.cos w / w) w)
    ∃ F G : ℂ → ℝ → ℂ,
      (∀ r : ℝ, 0 < r → Differentiable ℂ (fun z => F z r) ∧ Differentiable ℂ (fun z => G z r)) ∧
      (∀ z : ℂ, z ≠ 0 → ∀ k : ℂ, k ^ 2 = z → ∀ r : ℝ, 0 < r →
        F z r = k ^ (-(ℓ : ℤ)) * r * j (k * r) ∧ G z r = k ^ (ℓ + 1) * r * y (k * r)) ∧
      ∀ (z : ℂ) (u : ℝ → ℂ),
        (∀ r : ℝ, 0 < r → DifferentiableAt ℝ u r ∧ DifferentiableAt ℝ (deriv u) r ∧
          -deriv (deriv u) r + (ℓ * (ℓ + 1) / (r : ℂ) ^ 2) * u r = z * u r) ↔
        ∃ a b : ℂ, ∀ r : ℝ, 0 < r → u r = a * F z r + b * G z r := by
  intro D j y
  refine ⟨fun z r => (-2) ^ ℓ * ((r : ℂ) ^ ((ℓ : ℤ) + 1) * P ℓ (z * (r : ℂ) ^ 2)),
    fun z r => -(-1) ^ ℓ * ((r : ℂ) ^ (-(ℓ : ℤ)) * H ℓ (z * (r : ℂ) ^ 2)), ?_, ?_, ?_⟩
  · intro r _
    exact ⟨(((differentiable_P ℓ).comp (differentiable_id.mul_const _)).const_mul _).const_mul _,
      (((differentiable_H ℓ).comp (differentiable_id.mul_const _)).const_mul _).const_mul _⟩
  · intro z hz k hk r hr
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hz (by simpa using hk.symm)
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hkr : k * r ≠ 0 := mul_ne_zero hk0 hr0
    have hsq : (k * r) ^ 2 = z * (r : ℂ) ^ 2 := by rw [mul_pow, hk]
    simp only [j, y, D]
    refine ⟨?_, ?_⟩
    · rw [D_iterate_sin ℓ hkr, hsq, zpow_neg, zpow_natCast,
        show ((ℓ : ℤ) + 1) = ((ℓ + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        show ((-2 : ℂ)) ^ ℓ = (-1) ^ ℓ * 2 ^ ℓ by rw [← mul_pow]; norm_num, neg_pow (k * r)]
      field_simp
      ring
    · rw [D_iterate_cos ℓ hkr, hsq, zpow_neg, zpow_natCast, neg_pow (k * r)]
      field_simp
      ring
  · intro z u
    have hPq : ((((ℓ : ℤ) + 1 : ℤ) : ℂ)) * ((((ℓ : ℤ) + 1 : ℤ) : ℂ) - 1) = ℓ * (ℓ + 1) := by
      push_cast
      ring
    have hHq : (((-(ℓ : ℤ) : ℤ) : ℂ)) * (((-(ℓ : ℤ) : ℤ) : ℂ) - 1) = ℓ * (ℓ + 1) := by
      push_cast
      ring
    have hPode : ∀ t, 4 * t * deriv (deriv (P ℓ)) t +
        2 * (2 * (((ℓ : ℤ) + 1 : ℤ) : ℂ) + 1) * deriv (P ℓ) t + P ℓ t = 0 := by
      intro t
      rw [← iteratedDeriv_succ, ← iteratedDeriv_succ]
      push_cast
      linear_combination P_ode ℓ t
    have hHode : ∀ t, 4 * t * deriv (deriv (H ℓ)) t +
        2 * (2 * ((-(ℓ : ℤ) : ℤ) : ℂ) + 1) * deriv (H ℓ) t + H ℓ t = 0 := by
      intro t
      push_cast
      linear_combination H_ode ℓ t
    -- the first derivatives of the two solutions
    set U1 : ℝ → ℂ := fun s => (s : ℂ) ^ ((ℓ : ℤ) + 1 - 1) * ((((ℓ : ℤ) + 1 : ℤ) : ℂ) *
      P ℓ (z * (s : ℂ) ^ 2) + 2 * (z * (s : ℂ) ^ 2) * deriv (P ℓ) (z * (s : ℂ) ^ 2)) with hU1
    set W1 : ℝ → ℂ := fun s => (s : ℂ) ^ (-(ℓ : ℤ) - 1) * (((-(ℓ : ℤ) : ℤ) : ℂ) *
      H ℓ (z * (s : ℂ) ^ 2) + 2 * (z * (s : ℂ) ^ 2) * deriv (H ℓ) (z * (s : ℂ) ^ 2)) with hW1
    have hcomb : ∀ a b : ℂ,
        (∀ s : ℝ, 0 < s → HasDerivAt (fun s : ℝ => a * ((-2) ^ ℓ * ((s : ℂ) ^ ((ℓ : ℤ) + 1) *
          P ℓ (z * (s : ℂ) ^ 2))) + b * (-(-1) ^ ℓ * ((s : ℂ) ^ (-(ℓ : ℤ)) *
          H ℓ (z * (s : ℂ) ^ 2)))) (a * ((-2) ^ ℓ * U1 s) + b * (-(-1) ^ ℓ * W1 s)) s) ∧
        ∀ s : ℝ, 0 < s → ∃ V2, HasDerivAt (fun s => a * ((-2) ^ ℓ * U1 s) +
          b * (-(-1) ^ ℓ * W1 s)) V2 s ∧ -V2 + (ℓ * (ℓ + 1) / (s : ℂ) ^ 2) *
          (a * ((-2) ^ ℓ * ((s : ℂ) ^ ((ℓ : ℤ) + 1) * P ℓ (z * (s : ℂ) ^ 2))) +
            b * (-(-1) ^ ℓ * ((s : ℂ) ^ (-(ℓ : ℤ)) * H ℓ (z * (s : ℂ) ^ 2)))) =
          z * (a * ((-2) ^ ℓ * ((s : ℂ) ^ ((ℓ : ℤ) + 1) * P ℓ (z * (s : ℂ) ^ 2))) +
            b * (-(-1) ^ ℓ * ((s : ℂ) ^ (-(ℓ : ℤ)) * H ℓ (z * (s : ℂ) ^ 2)))) := by
      intro a b
      refine ⟨fun s hs => ?_, fun s hs => ?_⟩
      · exact (((hasDerivAt_rad ((ℓ : ℤ) + 1) (differentiable_P ℓ) z hs.ne').const_mul
          _).const_mul a).add (((hasDerivAt_rad (-(ℓ : ℤ)) (differentiable_H ℓ) z
          hs.ne').const_mul _).const_mul b)
      · obtain ⟨U2, hU2, hUo⟩ := rad_ode ℓ ((ℓ : ℤ) + 1) hPq (differentiable_P ℓ) hPode z hs.ne'
        obtain ⟨W2, hW2, hWo⟩ := rad_ode ℓ (-(ℓ : ℤ)) hHq (differentiable_H ℓ) hHode z hs.ne'
        refine ⟨a * ((-2) ^ ℓ * U2) + b * (-(-1) ^ ℓ * W2),
          ((hU2.const_mul _).const_mul a).add ((hW2.const_mul _).const_mul b), ?_⟩
        linear_combination (a * (-2) ^ ℓ) * hUo + (b * -(-1) ^ ℓ) * hWo
    constructor
    · intro hu
      -- the Wronskian at `r = 1`
      have hω := omega_const ℓ z
      have hW : (-2) ^ ℓ * P ℓ z * (-(-1) ^ ℓ * W1 1) - (-2) ^ ℓ * U1 1 * (-(-1) ^ ℓ * H ℓ z)
          ≠ 0 := by
        have hne : -(2 * (ℓ : ℂ) + 1) * P ℓ 0 * H ℓ 0 ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero (neg_ne_zero.2 ?_) (P_zero_ne ℓ)) (H_zero_ne ℓ)
          exact_mod_cast (show (2 * ℓ + 1 : ℕ) ≠ 0 by omega)
        have h2 : (-2 : ℂ) ^ ℓ ≠ 0 := pow_ne_zero _ (by norm_num)
        have h1 : (-1 : ℂ) ^ ℓ ≠ 0 := pow_ne_zero _ (by norm_num)
        simp only [hU1, hW1, Complex.ofReal_one, one_zpow, one_pow, mul_one, one_mul,
          ← iteratedDeriv_succ]
        intro h
        apply hne
        rw [← hω]
        have : (-2 : ℂ) ^ ℓ * -(-1) ^ ℓ * (-(2 * ℓ + 1) * P ℓ z * H ℓ z +
            2 * z * (P ℓ z * deriv (H ℓ) z - P (ℓ + 1) z * H ℓ z)) = 0 := by
          push_cast at h
          linear_combination h
        rcases mul_eq_zero.1 this with h3 | h3
        · exact absurd h3 (mul_ne_zero h2 (neg_ne_zero.2 h1))
        · exact h3
      obtain ⟨hs0, hs1⟩ := solve2 (u0 := u 1) (u1 := deriv u 1) hW
      obtain ⟨a, ha⟩ : ∃ a : ℂ, a = (u 1 * (-(-1) ^ ℓ * W1 1) - deriv u 1 * (-(-1) ^ ℓ * H ℓ z)) /
          ((-2) ^ ℓ * P ℓ z * (-(-1) ^ ℓ * W1 1) - (-2) ^ ℓ * U1 1 * (-(-1) ^ ℓ * H ℓ z)) :=
        ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b : ℂ, b = ((-2) ^ ℓ * P ℓ z * deriv u 1 - (-2) ^ ℓ * U1 1 * u 1) /
          ((-2) ^ ℓ * P ℓ z * (-(-1) ^ ℓ * W1 1) - (-2) ^ ℓ * U1 1 * (-(-1) ^ ℓ * H ℓ z)) :=
        ⟨_, rfl⟩
      obtain ⟨hV, hV1⟩ := hcomb a b
      have hw := sol_of_eq ℓ z hV hV1 (u := fun s : ℝ => a * ((-2) ^ ℓ * ((s : ℂ) ^
        ((ℓ : ℤ) + 1) * P ℓ (z * (s : ℂ) ^ 2))) + b * (-(-1) ^ ℓ * ((s : ℂ) ^ (-(ℓ : ℤ)) *
        H ℓ (z * (s : ℂ) ^ 2)))) fun _ _ => rfl
      refine ⟨a, b, eqOn_of_sol ℓ z hu hw ?_ ?_⟩
      · simp only [Complex.ofReal_one, one_zpow, one_pow, mul_one, one_mul]
        rw [ha, hb]
        exact hs0.symm
      · rw [(hV 1 one_pos).deriv, ha, hb]
        exact hs1.symm
    · rintro ⟨a, b, hab⟩
      obtain ⟨hV, hV1⟩ := hcomb a b
      exact sol_of_eq ℓ z hV hV1 hab

end MathlibExt.Analysis.SpecialFunctions.FreeRadialSolutionPair
