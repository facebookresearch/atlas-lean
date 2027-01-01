/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterlePartialEulerHolomorphic
public import MathlibExt.Analysis.Complex.IndentedPathShift
public import MathlibExt.NumberTheory.ImaginaryQuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Oesterlé's bound for the remainder `J₁(U)`

Let `d ≥ 1` and `M > 0`, let `α_p, β_p, α'_p, β'_p` satisfy Oesterlé's condition (C2), let
`0 < η ≤ 1/4` and `η' > 0`, and let `Ψ` be complex differentiable on a set `V` containing the
half-plane `Re s ≥ 1` and the indented path `Δ` with apex `1`
(`RectilinearRectangle.indentedPathIntegral`), with `γΨ` of rapid decay in the vertical strips of
`Re s ≥ 1` (`γ(s) = M^s Γ(s)²`). With
`J₁(U) = ∫_Δ d^{s-1} γ(s) Ψ(s) G(U, s) (s - 1)^{-3} ds / 2πi` and
`c₃ = ∫_Δ |γ(s) Ψ(s) (s - 1)^{-3}| |ds| / 2π`, Oesterlé's (3.2.2) is `|J₁(U)| ≤ c₃ sup_Δ |G(U, s)|`
(`MetaMathlibExt.OesterleFundamentalIdentity.norm_residueRemainder_le`, for every bound of
`|G(U, s)|` on `Δ`, and with the supremum and the convergence of all five pieces of `c₃` in
`MetaMathlibExt.OesterleFundamentalIdentity.norm_residueRemainder_le_sSup`). The bound uses
`d ≥ 1`: on `Δ`, `Re s ≤ 1`, so `|d^{s-1}| ≤ 1`.
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

open Complex Set MeasureTheory intervalIntegral
open scoped Interval

variable {α β α' β' : ℕ → ℂ}

/-- The integrand `d^{s-1} γ(s) Ψ(s) H(s) (s - 1)^{-3}` of Oesterlé's §3, with `γ(s) = M^s Γ(s)²`,
as a function on the plane. At `s = 1` the factor `((s - 1)^3)⁻¹` is `0`, so the integrand is `0`
there. -/
noncomputable def residueIntegrand (d M : ℝ) (Ψ' H : ℂ → ℂ) (s : ℂ) : ℂ :=
  (d : ℂ) ^ (s - 1) * ((M : ℂ) ^ s * Gamma s ^ 2) * Ψ' s * H s * ((s - 1) ^ 3)⁻¹

/-- The points of the indented path `Δ` with apex `1`: the half-lines `{1 + it : |t| ≥ η'}` and
the segments `[1 - η, 1] ± iη'` and `1 - η + i[-η', η']`. This is the path of Oesterlé's §3.2 for
`η, η' > 0`; for other values the sets are still defined, and a segment with reversed endpoints is
empty. -/
def indentedPath (η η' : ℝ) : Set ℂ :=
  {s | s.re = 1 ∧ η' ≤ |s.im|} ∪ (Icc (1 - η) 1 ×ℂ {-η', η'}) ∪ ({1 - η} ×ℂ Icc (-η') η')

/-- `(2πi)⁻¹` times the integral of `d^{s-1} γ(s) Ψ(s) H(s) (s - 1)^{-3}` over the indented path
(`RectilinearRectangle.indentedPathIntegral`). For `η, η' > 0` and `H = G(U, ·)` this is Oesterlé's
`J₁(U) = ∫_Δ d^{s-1} γ(s) Ψ(s) G(U, s) (s - 1)^{-3} ds / 2πi`. A half-line piece whose integrand is
not integrable contributes `0`, by the convention of the Bochner integral. -/
noncomputable def residueRemainder (d M : ℝ) (Ψ' H : ℂ → ℂ) (η η' : ℝ) : ℂ :=
  (2 * Real.pi * I)⁻¹ *
    RectilinearRectangle.indentedPathIntegral (residueIntegrand d M Ψ' H) 1 η η'

/-- `(2π)⁻¹` times the sum of five integrals of `|γ(s) Ψ(s) (s - 1)^{-3}|`, with `γ(s) = M^s Γ(s)²`:
over `t ≤ -η'` and `t ≥ η'` at `s = 1 + it`, over `x` from `1 - η` to `1` at `s = x ∓ iη'`, and
over `y` from `-η'` to `η'` at `s = 1 - η + iy`. The three segment terms are interval integrals,
signed by the order of their endpoints. For `η, η' > 0` every term is nonnegative and the sum is
Oesterlé's `c₃ = ∫_Δ |γ(s) Ψ(s) (s - 1)^{-3}| |ds| / 2π`; otherwise it need not be. A half-line
integral of a non-integrable function is `0`, by the convention of the Bochner integral. -/
noncomputable def residueRemainderConst (M : ℝ) (Ψ' : ℂ → ℂ) (η η' : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ((∫ t in Iic (-η'), ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s * ((s - 1) ^ 3)⁻¹)
        (((1 : ℝ) : ℂ) + t * I)‖) +
      (∫ t in Ici η', ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s * ((s - 1) ^ 3)⁻¹)
        (((1 : ℝ) : ℂ) + t * I)‖) +
      (∫ x in (1 - η)..1, ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s * ((s - 1) ^ 3)⁻¹)
        (x + ((-η' : ℝ) : ℂ) * I)‖) +
      (∫ y in (-η')..η', ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s * ((s - 1) ^ 3)⁻¹)
        (((1 - η : ℝ) : ℂ) + y * I)‖) +
      ∫ x in (1 - η)..1, ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s * ((s - 1) ^ 3)⁻¹)
        (x + η' * I)‖)

private lemma mem_indentedPath_tail {η η' t : ℝ} (ht : η' ≤ |t|) :
    ((1 : ℝ) : ℂ) + t * I ∈ indentedPath η η' :=
  Or.inl (Or.inl ⟨by simp, by simpa using ht⟩)

private lemma mapsTo_indentedPath_horizontal {η η' y : ℝ} (hy : y ∈ ({-η', η'} : Set ℝ)) :
    MapsTo (fun x : ℝ => (x : ℂ) + y * I) (Icc (1 - η) 1) (indentedPath η η') := by
  intro x hx
  left; right
  rw [Complex.mem_reProdIm]
  exact ⟨by simpa using hx, by simpa using hy⟩

private lemma mapsTo_indentedPath_vertical {η η' : ℝ} :
    MapsTo (fun y : ℝ => ((1 - η : ℝ) : ℂ) + y * I) (Icc (-η') η') (indentedPath η η') := by
  intro y hy
  right
  rw [Complex.mem_reProdIm]
  simpa using hy

private lemma intervalIntegrable_segment {η η' a b : ℝ} {g : ℂ → ℂ} {p : ℝ → ℂ}
    (hg : ContinuousOn g (indentedPath η η')) (hab : a ≤ b)
    (hp : MapsTo p (Icc a b) (indentedPath η η')) (hc : Continuous p) :
    IntervalIntegrable (fun x => ‖g (p x)‖) volume a b :=
  (hg.comp hc.continuousOn hp).norm.intervalIntegrable_of_Icc hab

-- A half-line integral bounded through a pointwise bound by `‖v‖ B`.
private lemma norm_setIntegral_le_mul {u v : ℝ → ℂ} {S : Set ℝ} {B : ℝ} (hS : MeasurableSet S)
    (hv : IntegrableOn (fun t => ‖v t‖) S) (hb : ∀ t ∈ S, ‖u t‖ ≤ ‖v t‖ * B) :
    ‖∫ t in S, u t‖ ≤ (∫ t in S, ‖v t‖) * B := by
  rw [← MeasureTheory.integral_mul_const]
  exact MeasureTheory.norm_integral_le_of_norm_le (hv.mul_const B)
    ((ae_restrict_iff' hS).2 (ae_of_all _ hb))

-- The points of `Δ` are not `1` and have real part in `[1 - η, 1]`.
private lemma indentedPath_facts {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η') :
    ∀ s ∈ indentedPath η η', s ≠ 1 ∧ 1 - η ≤ s.re ∧ s.re ≤ 1 := by
  rintro s ((⟨hre, him⟩ | hs) | hs)
  · refine ⟨fun h => ?_, by linarith, hre.le⟩
    rw [h] at him; simp at him; linarith
  · rw [Complex.mem_reProdIm] at hs
    obtain ⟨⟨h1, h2⟩, h3⟩ := hs
    refine ⟨fun h => ?_, h1, h2⟩
    rw [h, one_im, mem_insert_iff, mem_singleton_iff] at h3
    rcases h3 with h3 | h3 <;> linarith
  · rw [Complex.mem_reProdIm] at hs
    obtain ⟨h1, -⟩ := hs
    rw [mem_singleton_iff] at h1
    refine ⟨fun h => ?_, h1.ge, by linarith⟩
    rw [h] at h1; simp at h1; linarith

-- The kernel `γ(s) Ψ(s) (s - 1)^{-3}` of `c₃` is continuous on `Δ`.
private lemma continuousOn_residueKernel {M : ℝ} (hM : 0 < M) {η η' : ℝ} (hη : 0 < η)
    (hη4 : η ≤ 1 / 4) (hη' : 0 < η') {V : Set ℂ} {Ψ' : ℂ → ℂ} (hΔ : indentedPath η η' ⊆ V)
    (hΨ' : DifferentiableOn ℂ Ψ' V) :
    ContinuousOn (fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s * ((s - 1) ^ 3)⁻¹)
      (indentedPath η η') := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hΔpt := indentedPath_facts hη hη'
  refine (((continuous_id.const_cpow (Or.inl hM0)).continuousOn.mul
    (fun s hs => ((hasDerivAt_Gamma_of_re_pos
      (by linarith [(hΔpt s hs).2.1])).continuousAt.pow 2).continuousWithinAt)).mul
    (hΨ'.continuousOn.mono hΔ)).mul ?_
  exact ((continuous_id.sub continuous_const).pow 3).continuousOn.inv₀ fun s hs =>
    pow_ne_zero 3 (sub_ne_zero.2 (hΔpt s hs).1)

/-- **Oesterlé's bound for `J₁(U)`.** Let `d ≥ 1` and `M > 0`, let `α_p, β_p, α'_p, β'_p` be complex
numbers with `|α_p|, |β_p|, |α'_p|, |β'_p| ≤ √p` for every prime `p` (Oesterlé's condition (C2)),
let `G_p(s) = (1 + α_p p^{-s})(1 + β_p p^{-s}) / ((1 + α'_p p^{-s})(1 + β'_p p^{-s}))` and, for a
real number `U`, `G(U, s) = ∏_{p<U} G_p(s)`. Let `0 < η ≤ 1/4` and `η' > 0`, and let `Ψ` be complex
differentiable on a set `V` containing the half-plane `Re s ≥ 1` and the indented path `Δ` with
apex `1`, with `γΨ` of rapid decay in the vertical strips of `Re s ≥ 1` (`γ(s) = M^s Γ(s)²`). Then
the integrand `|γ(s) Ψ(s) (s - 1)^{-3}|` of `c₃ = ∫_Δ |γ(s) Ψ(s) (s - 1)^{-3}| |ds| / 2π` is
integrable on the two half-lines of `Δ`, and (3.2.2) `|J₁(U)| ≤ c₃ B` holds for every bound `B` of
`|G(U, s)|` on `Δ`, where `J₁(U) = ∫_Δ d^{s-1} γ(s) Ψ(s) G(U, s) (s - 1)^{-3} ds / 2πi`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.2, p. 315 (`c₃` and (3.2.2)). -/
theorem norm_residueRemainder_le
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    (U : ℝ) {d M : ℝ} (hd : 1 ≤ d) (hM : 0 < M) {η η' : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hη' : 0 < η') {V : Set ℂ} {Ψ' : ℂ → ℂ} (hsub : {s : ℂ | 1 ≤ s.re} ⊆ V)
    (hΔ : indentedPath η η' ⊆ V) (hΨ' : DifferentiableOn ℂ Ψ' V)
    (hdec : RapidDecayInStrips (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s) (Ici 1)) :
    IntegrableOn (fun t : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s * ((s - 1) ^ 3)⁻¹)
        (((1 : ℝ) : ℂ) + t * I)‖) (Iic (-η')) ∧
      IntegrableOn (fun t : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s *
        ((s - 1) ^ 3)⁻¹) (((1 : ℝ) : ℂ) + t * I)‖) (Ici η') ∧
      ∀ B : ℝ, (∀ s ∈ indentedPath η η', ‖partialEuler α β α' β' U s‖ ≤ B) →
        ‖residueRemainder d M Ψ' (partialEuler α β α' β' U) η η'‖ ≤
          residueRemainderConst M Ψ' η η' * B := by
  set g : ℂ → ℂ := fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s * ((s - 1) ^ 3)⁻¹ with hg
  set G := partialEuler α β α' β' U
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hgc : ContinuousOn g (indentedPath η η') :=
    continuousOn_residueKernel hM hη hη4 hη' hΔ hΨ'
  -- integrability of `‖g‖` on the half-lines
  have hline : Continuous fun t : ℝ => (M : ℂ) ^ (((1 : ℝ) : ℂ) + t * I) *
      Gamma (((1 : ℝ) : ℂ) + t * I) ^ 2 * Ψ' (((1 : ℝ) : ℂ) + t * I) := by
    refine ((continuous_line 1).const_cpow (Or.inl hM0)).mul ?_ |>.mul ?_
    · exact continuous_iff_continuousAt.2 fun t =>
        ((hasDerivAt_Gamma_of_re_pos (by simp)).continuousAt.comp
          (continuous_line 1).continuousAt).pow 2
    · exact hΨ'.continuousOn.comp_continuous (continuous_line 1) fun t => hsub (by simp)
  obtain ⟨C, T, hCT⟩ := hdec 2 1 1 (by simp)
  have hint := integrable_of_decay hline fun t ht => hCT 1 ⟨le_rfl, le_rfl⟩ t ht
  have hhalf : ∀ S : Set ℝ, MeasurableSet S → (∀ t ∈ S, η' ≤ |t|) →
      IntegrableOn (fun t : ℝ => ‖g (((1 : ℝ) : ℂ) + t * I)‖) S := by
    intro S hS hSt
    refine (hint.norm.const_mul (η' ^ 3)⁻¹).integrableOn.mono' ?_
      ((ae_restrict_iff' hS).2 (ae_of_all _ fun t ht => ?_))
    · refine ContinuousOn.aestronglyMeasurable ?_ hS
      exact (hgc.comp (continuous_line 1).continuousOn fun t ht =>
        mem_indentedPath_tail (hSt t ht)).norm
    · simp only [norm_norm, hg, norm_mul, norm_inv, norm_pow]
      have hn : ‖((1 : ℝ) : ℂ) + t * I - 1‖ = |t| := by simp
      rw [hn, mul_comm ((η' ^ 3)⁻¹)]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity) (pow_le_pow_left₀ hη'.le (hSt t ht) 3)) (by positivity)
  have hlo : ∀ t ∈ Iic (-η'), η' ≤ |t| := fun t ht => by
    linarith [mem_Iic.mp ht, neg_le_abs t]
  have hhi : ∀ t ∈ Ici η', η' ≤ |t| := fun t ht => (mem_Ici.mp ht).trans (le_abs_self t)
  have hIic := hhalf _ measurableSet_Iic hlo
  have hIci := hhalf _ measurableSet_Ici hhi
  refine ⟨hIic, hIci, fun B hB => ?_⟩
  -- Factor out the kernel for both continuity and the pointwise bound.
  have hΔpt := indentedPath_facts hη hη'
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have hfactor (s : ℂ) : residueIntegrand d M Ψ' G s = g s * ((d : ℂ) ^ (s - 1) * G s) := by
    simp only [residueIntegrand, hg]; ring
  have hfc : ContinuousOn (residueIntegrand d M Ψ' G) (indentedPath η η') := by
    rw [funext hfactor]
    refine hgc.mul (ContinuousOn.mul ?_ ?_)
    · exact ((continuous_id.sub continuous_const).const_cpow
        (Or.inl (by exact_mod_cast hd0.ne'))).continuousOn
    · exact (partialEuler_holomorphic hC2 U).1.continuousOn.mono fun s hs => by
        change 1 / 2 < s.re
        linarith [(hΔpt s hs).2.1]
  have hp (s : ℂ) (hs : s ∈ indentedPath η η') : ‖residueIntegrand d M Ψ' G s‖ ≤ ‖g s‖ * B := by
    have hdpow : ‖(d : ℂ) ^ (s - 1)‖ ≤ 1 := by
      rw [norm_cpow_eq_rpow_re_of_pos hd0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hd (by simp; linarith [(hΔpt s hs).2.2])
    rw [hfactor, norm_mul, norm_mul ((d : ℂ) ^ (s - 1))]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (norm_nonneg _) hdpow).trans (hB s hs)) (norm_nonneg _)
  have htail {S : Set ℝ} (hS : MeasurableSet S) (ht : ∀ t ∈ S, η' ≤ |t|) :
      ‖∫ t in S, residueIntegrand d M Ψ' G (((1 : ℝ) : ℂ) + t * I)‖ ≤
        (∫ t in S, ‖g (((1 : ℝ) : ℂ) + t * I)‖) * B :=
    norm_setIntegral_le_mul hS (hhalf S hS ht) fun t h => hp _ (mem_indentedPath_tail (ht t h))
  have hseg {a b : ℝ} {p : ℝ → ℂ} (hab : a ≤ b) (hm : MapsTo p (Icc a b) (indentedPath η η'))
      (hc : Continuous p) :
      ‖∫ x in a..b, residueIntegrand d M Ψ' G (p x)‖ ≤ (∫ x in a..b, ‖g (p x)‖) * B := by
    rw [← intervalIntegral.integral_mul_const]
    exact (intervalIntegral.norm_integral_le_integral_norm hab).trans
      (integral_mono_on hab (intervalIntegrable_segment hfc hab hm hc)
        ((intervalIntegrable_segment hgc hab hm hc).mul_const B) fun x hx => hp _ (hm hx))
  simp only [residueRemainder, residueRemainderConst, RectilinearRectangle.indentedPathIntegral]
  rw [norm_mul, norm_inv, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Complex.norm_two]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
  -- Group the two half-lines and the three segments as in the path integral.
  simp only [add_mul]
  rw [add_assoc (_ + _) _ _, add_assoc (_ + _) _ _]
  refine add_le_add ?_ ?_
  · rw [norm_mul, norm_I, one_mul]
    exact (norm_add_le _ _).trans (add_le_add (htail measurableSet_Iic hlo)
      (htail measurableSet_Ici hhi))
  · rw [← add_assoc]
    refine (norm_add₃_le ..).trans ?_
    rw [norm_neg, norm_mul, norm_I, one_mul]
    exact add_le_add (add_le_add
      (hseg (sub_le_self _ hη.le) (mapsTo_indentedPath_horizontal (by simp)) (by fun_prop))
      (hseg (neg_le_self hη'.le) mapsTo_indentedPath_vertical (by fun_prop)))
      (hseg (sub_le_self _ hη.le) (mapsTo_indentedPath_horizontal (by simp)) (by fun_prop))

/-- **Oesterlé's bound for `J₁(U)`, supremum form.** Let `d ≥ 1` and `M > 0`, let
`α_p, β_p, α'_p, β'_p` be complex numbers with `|α_p|, |β_p|, |α'_p|, |β'_p| ≤ √p` for every prime
`p` (Oesterlé's condition (C2)), let
`G_p(s) = (1 + α_p p^{-s})(1 + β_p p^{-s}) / ((1 + α'_p p^{-s})(1 + β'_p p^{-s}))` and, for a
real number `U`, `G(U, s) = ∏_{p<U} G_p(s)`. Let `0 < η ≤ 1/4` and `η' > 0`, and let `Ψ` be complex
differentiable on a set `V` containing the half-plane `Re s ≥ 1` and the indented path `Δ` with
apex `1`, with `γΨ` of rapid decay in the vertical strips of `Re s ≥ 1` (`γ(s) = M^s Γ(s)²`). Then
each of the five integrals defining `c₃ = ∫_Δ |γ(s) Ψ(s) (s - 1)^{-3}| |ds| / 2π` converges (on the
two half-lines and the three segments of `Δ`), `|G(U, ·)|` is bounded on `Δ`, and (3.2.2)
$$|J_1(U)| \le c_3 \sup_{s \in \Delta} |G(U, s)|,$$
where `J₁(U) = ∫_Δ d^{s-1} γ(s) Ψ(s) G(U, s) (s - 1)^{-3} ds / 2πi`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.2, p. 315 (`c₃` and (3.2.2)). -/
theorem norm_residueRemainder_le_sSup
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    (U : ℝ) {d M : ℝ} (hd : 1 ≤ d) (hM : 0 < M) {η η' : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hη' : 0 < η') {V : Set ℂ} {Ψ' : ℂ → ℂ} (hsub : {s : ℂ | 1 ≤ s.re} ⊆ V)
    (hΔ : indentedPath η η' ⊆ V) (hΨ' : DifferentiableOn ℂ Ψ' V)
    (hdec : RapidDecayInStrips (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s) (Ici 1)) :
    IntegrableOn (fun t : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s * ((s - 1) ^ 3)⁻¹)
        (((1 : ℝ) : ℂ) + t * I)‖) (Iic (-η')) ∧
      IntegrableOn (fun t : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s *
        ((s - 1) ^ 3)⁻¹) (((1 : ℝ) : ℂ) + t * I)‖) (Ici η') ∧
      IntervalIntegrable (fun x : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s *
        ((s - 1) ^ 3)⁻¹) (x + ((-η' : ℝ) : ℂ) * I)‖) volume (1 - η) 1 ∧
      IntervalIntegrable (fun y : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s *
        ((s - 1) ^ 3)⁻¹) (((1 - η : ℝ) : ℂ) + y * I)‖) volume (-η') η' ∧
      IntervalIntegrable (fun x : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s *
        ((s - 1) ^ 3)⁻¹) (x + η' * I)‖) volume (1 - η) 1 ∧
      BddAbove ((fun s => ‖partialEuler α β α' β' U s‖) '' indentedPath η η') ∧
      ‖residueRemainder d M Ψ' (partialEuler α β α' β' U) η η'‖ ≤
        residueRemainderConst M Ψ' η η' *
          sSup ((fun s => ‖partialEuler α β α' β' U s‖) '' indentedPath η η') := by
  obtain ⟨hIic, hIci, hle⟩ := norm_residueRemainder_le hC2 U hd hM hη hη4 hη' hsub hΔ hΨ' hdec
  have hΔpt := indentedPath_facts hη hη'
  have hgc := continuousOn_residueKernel hM hη hη4 hη' hΔ hΨ'
  obtain ⟨B, hB⟩ := (partialEuler_holomorphic hC2 U).2.2 (3 / 4) (by norm_num)
  have hbdd : BddAbove ((fun s => ‖partialEuler α β α' β' U s‖) '' indentedPath η η') := by
    refine ⟨B, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hB s (by linarith [(hΔpt s hs).2.1])
  refine ⟨hIic, hIci,
    intervalIntegrable_segment hgc (sub_le_self _ hη.le)
      (mapsTo_indentedPath_horizontal (by simp)) (by fun_prop),
    intervalIntegrable_segment hgc (neg_le_self hη'.le) mapsTo_indentedPath_vertical (by fun_prop),
    intervalIntegrable_segment hgc (sub_le_self _ hη.le)
      (mapsTo_indentedPath_horizontal (by simp)) (by fun_prop),
    hbdd, hle _ fun s hs => le_csSup hbdd ⟨s, hs, rfl⟩⟩

/-- **The bound for `J₁(U)`.** Let `-d` be a fundamental discriminant with `d > 4`, let `M > 0`,
`γ(s) = M^s Γ(s)²`, let `α_p, β_p, α'_p, β'_p` satisfy Oesterlé's condition (C2),
`|α_p|, |β_p|, |α'_p|, |β'_p| ≤ √p`, and for real `U` let `G(U, s) = ∏_{p<U} G_p(s)`. Let
`0 < η ≤ 1/4` and `η' > 0`, let `Δ` be the indented path with apex `1`, oriented upwards, made of
the
half-lines `{1 + it : t ≤ -η'}` and `{1 + it : t ≥ η'}` and the segments
`[1 - iη', 1 - η - iη']`, `[1 - η - iη', 1 - η + iη']` and `[1 - η + iη', 1 + iη']`, and let `Ψ` be
holomorphic on a set `V` containing the half-plane `Re s ≥ 1` and `Δ`, with `γΨ` of rapid decay in
the vertical strips of `Re s ≥ 1` (Oesterlé's condition (C4)). Put
`J₁(U) = ∫_Δ d^{s-1} γ(s) Ψ(s) G(U, s) (s - 1)^{-3} ds / 2πi` and
`c₃ = ∫_Δ |γ(s) Ψ(s) (s - 1)^{-3}| |ds| / 2π`. Then the integral defining `c₃` is finite (each of
its
five integrals, on the two half-lines and the three segments, converges), and for every real
`U ≥ 1` (Oesterlé's (3.2.2)) `|J₁(U)| ≤ c₃ sup_{s ∈ Δ} |G(U, s)|`.

This is `norm_residueRemainder_le_sSup` at a fundamental discriminant and `U ≥ 1`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.2, p. 315 (`c₃` and (3.2.2)). -/
theorem norm_residueRemainder_le_sSup_of_fundamental (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧
    ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    {d : ℤ}
    (hd : 4 < d)
    {M : ℝ} (hM : 0 < M) {η η' : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hη' : 0 < η') {V : Set ℂ} {Ψ' : ℂ → ℂ} (hsub : {s : ℂ | 1 ≤ s.re} ⊆ V)
    (hΔ : indentedPath η η' ⊆ V) (hΨ' : DifferentiableOn ℂ Ψ' V)
    (hdec : RapidDecayInStrips (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s) (Ici 1)) :
    IntegrableOn (fun t : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s * ((s - 1) ^ 3)⁻¹)
        (((1 : ℝ) : ℂ) + t * I)‖) (Iic (-η')) ∧
      IntegrableOn (fun t : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s *
        ((s - 1) ^ 3)⁻¹) (((1 : ℝ) : ℂ) + t * I)‖) (Ici η') ∧
      IntervalIntegrable (fun x : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s *
        ((s - 1) ^ 3)⁻¹) (x + ((-η' : ℝ) : ℂ) * I)‖) volume (1 - η) 1 ∧
      IntervalIntegrable (fun y : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s *
        ((s - 1) ^ 3)⁻¹) (((1 - η : ℝ) : ℂ) + y * I)‖) volume (-η') η' ∧
      IntervalIntegrable (fun x : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s *
        ((s - 1) ^ 3)⁻¹) (x + η' * I)‖) volume (1 - η) 1 ∧
      ∀ U : ℝ, 1 ≤ U →
        ‖residueRemainder (d : ℝ) M Ψ' (partialEuler α β α' β' U) η η'‖ ≤
        residueRemainderConst M Ψ' η η' *
          sSup ((fun s => ‖partialEuler α β α' β' U s‖) '' indentedPath η η') := by
  have hd1 : (1 : ℝ) ≤ d := by
    have : (4 : ℝ) < d := by exact_mod_cast hd
    linarith
  obtain ⟨h1, h2, h3, h4, h5, -⟩ :=
    norm_residueRemainder_le_sSup hC2 1 hd1 hM hη hη4 hη' hsub hΔ hΨ' hdec
  exact ⟨h1, h2, h3, h4, h5, fun U _ =>
    (norm_residueRemainder_le_sSup hC2 U hd1 hM hη hη4 hη' hsub hΔ hΨ' hdec).2.2.2.2.2.2⟩

end OesterleFundamentalIdentity
end MetaMathlibExt
