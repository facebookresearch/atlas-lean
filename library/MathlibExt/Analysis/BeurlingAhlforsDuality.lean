/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.BeurlingAhlforsConformalBound

/-!
# Duality for the Beurling–Ahlfors transform

The Beurling–Ahlfors transform `B` on `ℂ` has the multiplier `conj ξ / ξ`, which is even, so
`B` is its own transpose: `∫ Bf · conj g = ∫ f · B(conj g)` for `f, g ∈ C_c^∞(ℂ, ℂ)`. With
Hölder's inequality and complex `L^p`–`L^q` duality against `C_c^∞` this transfers an admissible
`L^q` bound to the conjugate exponent `p` with the same constant. In particular every bound for
`p ≥ 2` is also a bound for `p / (p - 1)`, which is how the range `1 < p < 2` is handled.

## Main results

* `fourier_conj`: `𝓕 (conj ∘ u) w = conj (𝓕 u (-w))`.
* `integral_beurlingTransform_mul_conj_eq`: `∫ Bf · conj g = ∫ f · B(conj g)` on `C_c^∞`.
* `isBound_of_isBound_holderConjugate`: `IsBound q C → IsBound p C` for conjugate `p, q > 1`.
* `isBound_pstar_of_ge_two`: a family of bounds `IsBound r (c * (r - 1))` for `r ≥ 2` gives
  `IsBound p (c * (p* - 1))` for every `p > 1`.
* `isBound_sqrt_two_mul_pstar`: `IsBound p √(2p*(p*-1))` for every `p > 1` (unconditional).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.BeurlingAhlforsDuality

open MeasureTheory Filter Topology Set Complex
open scoped FourierTransform ComplexConjugate ENNReal

open MathlibExt.Analysis.BeurlingAhlfors MathlibExt.Analysis.BeurlingAhlforsMartingaleBound
open MathlibExt.Analysis.BeurlingAhlforsConformalBound

/-! ### The transpose identity -/

/- **Fourier transform of a conjugate.** `𝓕 (conj ∘ u) w = conj (𝓕 u (-w))` on `ℂ`. -/
theorem fourier_conj (u : ℂ → ℂ) (w : ℂ) :
    𝓕 (fun v => conj (u v)) w = conj (𝓕 u (-w)) := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  congr 1
  funext v
  rw [smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, inner_neg_right]
  push_cast
  ring

lemma contDiff_conj_comp {g : ℂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => conj (g z)) :=
  Complex.conjCLE.contDiff.comp hg

lemma hasCompactSupport_conj_comp {g : ℂ → ℂ} (hg : HasCompactSupport g) :
    HasCompactSupport (fun z => conj (g z)) :=
  hg.comp_left (g := fun w : ℂ => conj w) (map_zero _)

/- **`B` is its own transpose.** For `f, g ∈ C_c^∞(ℂ, ℂ)`,
`∫ Bf · conj g = ∫ f · B(conj g)` (the multiplier `conj ξ / ξ` is even). -/
theorem integral_beurlingTransform_mul_conj_eq {f g : ℂ → ℂ}
    (hf_supp : HasCompactSupport f) (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg_supp : HasCompactSupport g) (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g) :
    (∫ z, beurlingTransform f z * conj (g z)) =
      ∫ z, f z * beurlingTransform (fun w => conj (g w)) z := by
  have hcg_supp := hasCompactSupport_conj_comp hg_supp
  have hcg_smooth := contDiff_conj_comp hg_smooth
  have hcf_supp := hasCompactSupport_conj_comp hf_supp
  have hcf_smooth := contDiff_conj_comp hf_smooth
  rw [integral_beurlingTransform_mul_conj hf_smooth.continuous
    (hf_smooth.continuous.integrable_of_hasCompactSupport hf_supp)
    (integrable_fourier_of_smooth hf_supp hf_smooth)
    (hg_smooth.continuous.integrable_of_hasCompactSupport hg_supp)]
  have h2 := integral_beurlingTransform_mul_conj hcg_smooth.continuous
    (hcg_smooth.continuous.integrable_of_hasCompactSupport hcg_supp)
    (integrable_fourier_of_smooth hcg_supp hcg_smooth)
    (hcf_smooth.continuous.integrable_of_hasCompactSupport hcf_supp)
  simp only [Complex.conj_conj] at h2
  have hcomm : (∫ z, f z * beurlingTransform (fun w => conj (g w)) z) =
      ∫ z, beurlingTransform (fun w => conj (g w)) z * f z := by
    congr 1; funext z; ring
  rw [hcomm, h2, ← integral_neg_eq_self]
  congr 1
  funext ξ
  rw [fourier_conj, fourier_conj, Complex.conj_conj, map_neg, neg_div_neg_eq]
  ring

/-! ### Transfer of bounds to the conjugate exponent -/

/- **Duality transfer.** Let `1 < p`, `q` the conjugate exponent and `C > 0`. If `C` is an
admissible `L^q` bound constant for the Beurling–Ahlfors transform, then it is also an
admissible `L^p` bound constant. -/
theorem isBound_of_isBound_holderConjugate {p q C : ℝ} (hp : 1 < p)
    (hpq : p.HolderConjugate q) (hC : 0 < C) (hq : IsBound q C) : IsBound p C := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hpq.symm.pos
  refine isBound_of_smooth_bound hp hC fun f hf_supp hf_smooth => ?_
  set F : ℝ := (∫ w, ‖f w‖ ^ p) ^ (1 / p)
  have hF : 0 ≤ F := Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  have hA : 0 ≤ C * F := mul_nonneg hC.le hF
  have hf_mem : MemLp f (ENNReal.ofReal p) volume :=
    hf_smooth.continuous.memLp_of_hasCompactSupport hf_supp
  have key : ∀ g : ℂ → ℂ, HasCompactSupport g → ContDiff ℝ (⊤ : ℕ∞) g →
      ‖∫ z : ℂ, beurlingTransform f z * conj (g z)‖ ≤
        C * F * (∫ z : ℂ, ‖g z‖ ^ q) ^ (1 / q) := by
    intro g hg_supp hg_smooth
    have hcg_supp := hasCompactSupport_conj_comp hg_supp
    have hcg_smooth := contDiff_conj_comp hg_smooth
    set h := beurlingTransform (fun w => conj (g w))
    set G : ℝ := (∫ z : ℂ, ‖g z‖ ^ q) ^ (1 / q)
    have hG : 0 ≤ G := Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
    -- the `L^q` bound for `h = B(conj g)`
    have hb := hq (fun w => conj (g w)) hcg_smooth.continuous.aestronglyMeasurable
    have hcg_norm : eLpNorm (fun w => conj (g w)) (ENNReal.ofReal q) volume =
        eLpNorm g (ENNReal.ofReal q) volume :=
      eLpNorm_congr_norm_ae hcg_smooth.continuous.aestronglyMeasurable
        hg_smooth.continuous.aestronglyMeasurable
        (Eventually.of_forall fun z => Complex.norm_conj _)
    rw [hcg_norm, eLpNorm_eq_ofReal_integral hq0 hg_supp hg_smooth.continuous,
      ← ENNReal.ofReal_mul hC.le] at hb
    have hh_mem : MemLp h (ENNReal.ofReal q) volume :=
      lt_of_le_of_lt hb ENNReal.ofReal_lt_top
    have hhG : (∫ z : ℂ, ‖h z‖ ^ q) ^ (1 / q) ≤ C * G := by
      rw [hh_mem.eLpNorm_eq_integral_rpow_norm (by simp [hq0]) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hq0.le,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le hG)] at hb
      rwa [one_div]
    rw [integral_beurlingTransform_mul_conj_eq hf_supp hf_smooth hg_supp hg_smooth]
    calc ‖∫ z, f z * h z‖ ≤ ∫ z, ‖f z‖ * ‖h z‖ := by
          refine (norm_integral_le_integral_norm _).trans_eq ?_
          congr 1; funext z; exact norm_mul _ _
      _ ≤ F * (∫ z : ℂ, ‖h z‖ ^ q) ^ (1 / q) :=
          integral_mul_norm_le_Lp_mul_Lq hpq hf_mem hh_mem
      _ ≤ F * (C * G) := mul_le_mul_of_nonneg_left hhG hF
      _ = C * F * G := by ring
  have H := eLpNorm_le_of_forall_norm_integral_mul_conj_le hp hpq hA
    (continuous_beurlingTransform_of_smooth hf_supp hf_smooth) key
  rw [eLpNorm_eq_ofReal_integral hp0 hf_supp hf_smooth.continuous,
    ← ENNReal.ofReal_mul hC.le]
  exact H

lemma pstar_of_two_le {p : ℝ} (hp : 2 ≤ p) : pstar p = p := by
  unfold pstar
  refine max_eq_left ?_
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  rw [div_le_iff₀ hp1]
  nlinarith

lemma pstar_of_lt_two {p : ℝ} (hp : 1 < p) (hp2 : p < 2) : pstar p = p / (p - 1) := by
  unfold pstar
  refine max_eq_right ?_
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  rw [le_div_iff₀ hp1]
  nlinarith

/-- **Duality transfer of linear $L^p$ bounds for the Beurling–Ahlfors transform.** Let
$c > 0$. If $c(r - 1)$ is an admissible $L^r$ bound constant for the Beurling–Ahlfors
principal-value transform $B$ for every $r \ge 2$, then $c(p^* - 1)$ is an admissible $L^p$
bound constant for $B$ for every real $p > 1$, where $p^* = \max(p, p/(p - 1))$.

Source: [Bañuelos and Janakiraman (2008), Section 4, p. 3611][banuelos2008beurling]
(conjugate $L^p$–$L^q$ duality for the Beurling–Ahlfors transform). -/
theorem isBound_pstar_of_ge_two {c : ℝ} (hc : 0 < c)
    (h : ∀ r : ℝ, 2 ≤ r → IsBound r (c * (r - 1))) :
    ∀ p : ℝ, 1 < p → IsBound p (c * (pstar p - 1)) := by
  intro p hp
  by_cases hp2 : 2 ≤ p
  · rw [pstar_of_two_le hp2]; exact h p hp2
  · push Not at hp2
    rw [pstar_of_lt_two hp hp2]
    have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
    have hq2 : 2 ≤ p / (p - 1) := by
      have hp1 : (0 : ℝ) < p - 1 := by linarith
      rw [le_div_iff₀ hp1]; linarith
    refine isBound_of_isBound_holderConjugate hp hpq (mul_pos hc (by linarith)) ?_
    exact h _ hq2

/-- **Conformal-martingale bound for the Beurling–Ahlfors transform for all $p > 1$.** For
every real $p > 1$, setting $p^* = \max(p, p/(p - 1))$, the constant
$\sqrt{2 p^* (p^* - 1)}$ is an admissible $L^p$ bound constant for the Beurling–Ahlfors
principal-value transform $B$ on $\mathbb{C}$:
$\|Bf\|_{L^p} \le \sqrt{2 p^* (p^* - 1)}\,\|f\|_{L^p}$ in $[0, \infty]$ for every almost
everywhere strongly measurable $f : \mathbb{C} \to \mathbb{C}$.

Source: derived here (combining
[Bañuelos and Janakiraman (2008), Theorem 1.1, p. 3604][banuelos2008beurling] for $p \ge 2$
with conjugate $L^p$–$L^q$ duality for $1 < p < 2$). -/
theorem isBound_sqrt_two_mul_pstar {p : ℝ} (hp : 1 < p) :
    IsBound p (Real.sqrt (2 * pstar p * (pstar p - 1))) := by
  by_cases hp2 : 2 ≤ p
  · rw [pstar_of_two_le hp2]; exact isBound_sqrt_two_mul_mul_sub_one hp2
  · push Not at hp2
    have hq := pstar_of_lt_two hp hp2
    have hq2 : 2 ≤ pstar p := two_le_pstar hp
    refine isBound_of_isBound_holderConjugate hp ?_ (Real.sqrt_pos.mpr (by nlinarith))
      (isBound_sqrt_two_mul_mul_sub_one hq2)
    rw [hq]; exact Real.HolderConjugate.conjExponent hp

end MathlibExt.Analysis.BeurlingAhlforsDuality
