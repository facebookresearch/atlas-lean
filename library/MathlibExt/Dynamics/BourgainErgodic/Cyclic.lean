/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
import MathlibExt.Analysis.Fourier.FiniteAbelianDFT
import MathlibExt.Dynamics.Ergodic.KingmanSigned.Basic

/-! # Cyclic multipliers and transference for forward averages -/

@[expose] public noncomputable section

open Filter Finset MeasureTheory
open scoped BigOperators ENNReal ComplexConjugate Topology

namespace PolynomialAverages

abbrev Kernel := ℕ →₀ ℝ
abbrev Signal (L : ℕ) := ZMod L → ℂ

def phase (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

def gap (x : ℝ) : ℝ := |x - round x|

def symbol (w : Kernel) (θ : ℝ) : ℂ := w.sum fun j c => c * phase (j * θ)

def orbit {X : Type*} (w : Kernel) (T : X → X) (f : X → ℝ) (x : X) : ℝ :=
  w.sum fun j c => c * f (T^[j] x)

def avg (a : ℕ → ℕ) (n : ℕ) : Kernel :=
  (n : ℝ)⁻¹ • ∑ j ∈ range n, Finsupp.single (a j) 1

def scale (m i : ℕ) : ℕ := ⌊(2 : ℝ) ^ ((i : ℝ) / (m + 1 : ℝ))⌋₊

theorem scale_mono (m : ℕ) : Monotone (scale m) := by
  intro i j hij
  apply Nat.floor_mono
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity))

def ratio (m : ℕ) : ℝ := (2 : ℝ) ^ (1 / (m + 1 : ℝ))

theorem ratio_gt (m : ℕ) : 1 < ratio m :=
  Real.one_lt_rpow (by norm_num) (by positivity)

theorem scale_eq (m i : ℕ) : scale m i = ⌊ratio m ^ i⌋₊ := by
  simp only [scale, ratio, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  congr 2
  ring

theorem scale_pos (m i : ℕ) : 0 < scale m i := by
  rw [scale_eq, Nat.floor_pos]
  exact one_le_pow₀ (ratio_gt m).le

theorem scale_growth (m : ℕ) {i j : ℕ} (hij : i ≤ j) :
    (scale m i : ℝ) ≤ 2 * (ratio m)⁻¹ ^ (j - i) * scale m j := by
  have hr : 0 < ratio m := zero_lt_one.trans (ratio_gt m)
  have h : ratio m ^ j ≤ 2 * (scale m j : ℝ) := by
    have h₀ : 1 ≤ (scale m j : ℝ) := by exact_mod_cast scale_pos m j
    rw [scale_eq] at h₀ ⊢
    linarith [Nat.lt_floor_add_one (ratio m ^ j)]
  rw [inv_pow, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  apply le_trans (b := ratio m ^ i * ratio m ^ (j - i))
  · rw [scale_eq]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
  rw [← pow_add, Nat.add_sub_of_le hij]
  exact h

def block (d t : ℕ) := Ico (t ^ d) ((2 * t) ^ d)

def increments {E : Type*} [AddCommGroup E] [Module ℝ E] (I : Finset (ℕ × ℕ))
    (σ : ℕ × ℕ → ℝ) (v : ℕ → E) : E := ∑ j ∈ I, σ j • (v j.2 - v j.1)

def Admissible (s : Finset ℕ) (I : Finset (ℕ × ℕ)) (σ : ℕ × ℕ → ℝ) : Prop :=
  (∀ j ∈ I, j.1 ∈ s ∧ j.2 ∈ s ∧ j.1 < j.2 ∧ |σ j| ≤ 1) ∧
  (I : Set (ℕ × ℕ)).Pairwise (fun j l => j.2 ≤ l.1 ∨ l.2 ≤ j.1)

variable {L : ℕ} [NeZero L]

def freq (b : ZMod L) : ℝ := (b.val : ℝ) / L

def applyKernel (w : Kernel) (f : Signal L) (x : ZMod L) : ℂ :=
  w.sum fun j c => c * f (x + j)

def multiplier (b f : Signal L) : Signal L :=
  ZMod.dft.symm fun j => b j * ZMod.dft f j

def moment {ι : Type*} [Fintype ι] (p : ℝ) (f : ι → ℂ) := 𝔼 x, ‖f x‖ ^ p

def Strong (p C : ℝ) (S : Signal L → Signal L) :=
  ∀ f, moment p (S f) ≤ C * moment p f

theorem orbit_avg {X : Type*} (a : ℕ → ℕ) (T : X → X) (f : X → ℝ) (n : ℕ) (x : X) :
    orbit (avg a n) T f x = (n : ℝ)⁻¹ * ∑ j ∈ range n, f (T^[a j] x) := by
  change Finsupp.linearCombination ℝ (fun i => f (T^[i] x)) (avg a n) = _
  simp [avg, map_sum, Finsupp.linearCombination_single]

theorem phase_freq (b : ZMod L) (j : ℕ) :
    phase (j * freq b) = ZMod.stdAddChar ((j : ZMod L) * b) := by
  have h : (j : ZMod L) * b = ((↑j * ↑b.val : ℤ) : ZMod L) := by simp
  rw [h, ZMod.stdAddChar_coe, phase, freq]
  push_cast
  congr 1
  ring

open MathlibExt.Analysis.Fourier.FiniteAbelianDFTWanted in
/-- For positive `L`, translating a complex signal on `ZMod L` by `x ↦ x + y` multiplies
its `ZMod.dft` at `b` by `ZMod.stdAddChar (y * b)`. This is `dftFun_translate` with
frequency character `AddChar.zmodAddEquiv (-b)`. -/
theorem dft_shift (f : Signal L) (b y : ZMod L) :
    ZMod.dft (fun x => f (x + y)) b = ZMod.stdAddChar (y * b) * ZMod.dft f b := by
  have hc (a x : ZMod L) : AddChar.zmodAddEquiv a x = ZMod.stdAddChar (a * x) := rfl
  simpa only [dftFun, hc, sub_neg_eq_add, neg_mul, mul_neg, neg_neg, mul_comm b,
    ZMod.dft_apply, smul_eq_mul] using dftFun_translate f (-y) (AddChar.zmodAddEquiv (-b))

theorem multiplier_symbol (w : Kernel) :
    multiplier (symbol w ∘ (freq (L := L))) = applyKernel w := by
  funext f
  apply ZMod.dft.injective
  unfold multiplier
  rw [LinearEquiv.apply_symm_apply]
  have hw : applyKernel w f = ∑ j ∈ w.support, (w j : ℂ) • (fun x => f (x + j)) := by
    ext x
    simp [applyKernel, Finsupp.sum]
  rw [hw, map_sum]
  funext b
  rw [Finset.sum_apply]
  simp only [Function.comp_apply, symbol, Finsupp.sum, phase_freq, sum_mul, map_smul,
    Pi.smul_apply, smul_eq_mul, dft_shift, mul_assoc]

open MathlibExt.Analysis.Fourier.FiniteAbelianDFTWanted in
/-- For positive `L` and complex signals `f, g` on `ZMod L`, the sum of `f x * conj (g x)`
equals `1 / L` times the sum of `ZMod.dft f j * conj (ZMod.dft g j)` over all frequencies.
This is `dft_plancherel` in cyclic coordinates. -/
theorem scalar_product (f g : Signal L) :
    ∑ x, f x * conj (g x) = (L : ℂ)⁻¹ * ∑ j, ZMod.dft f j * conj (ZMod.dft g j) := by
  have h := dft_plancherel g f
  let e : ZMod L ≃ AddChar (ZMod L) ℂ := (Equiv.neg _).trans AddChar.zmodAddEquiv.toEquiv
  have hc (a x : ZMod L) : e a x = ZMod.stdAddChar (-(x * a)) := by
    rw [mul_comm x, ← neg_mul]; rfl
  rw [← e.sum_comp (fun ψ => star (dftFun g ψ) * dftFun f ψ), ZMod.card] at h
  simpa only [dftFun, hc, ZMod.dft_apply, smul_eq_mul, starRingEnd_apply, mul_comm (star _)]
    using h

private theorem sum_sq (f : Signal L) :
    ∑ x, ‖f x‖ ^ 2 = (L : ℝ)⁻¹ * ∑ j, ‖ZMod.dft f j‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow] using
    scalar_product f f

theorem plancherel_bound {b : Signal L} {C : ℝ} (hb : ∀ j, ‖b j‖ ≤ C) :
    Strong 2 (C ^ 2) (multiplier b) := by
  intro f
  simp only [moment, Real.rpow_two, expect_eq_sum_div_card, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sum_sq, sum_sq f, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [multiplier, LinearEquiv.apply_symm_apply, mul_sum, norm_mul, mul_pow]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hb j) _) (sq_nonneg _)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {T : X → X} {p : ℝ≥0∞} {f : X → ℝ}

theorem orbit_integrable (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) (w : Kernel) :
    Integrable (orbit w T f) μ := by
  unfold orbit Finsupp.sum
  exact integrable_finsetSum _ fun j _ =>
    ((hT.iterate j).integrable_comp_of_integrable hf).const_mul _

theorem maximum_integrable (hT : MeasurePreserving T μ μ) (hf : Integrable f μ)
    {s : Finset ℕ} (hs : s.Nonempty) (w : ℕ → Kernel) :
    Integrable (fun x => s.sup' hs (fun i => |orbit (w i) T f x|)) μ := by
  have hd : (fun x => s.sup' hs (fun i => |orbit (w i) T f x|)) =
      s.sup' hs (fun i x => |orbit (w i) T f x|) := by
    funext x
    rw [Finset.sup'_apply]
  rw [hd]
  exact sup'_induction (p := fun g => Integrable g μ) _ _
    (fun _ hg _ hh => hg.sup hh) (fun i _ => (orbit_integrable hT hf (w i)).abs)

omit [MeasurableSpace X] in
private theorem orbit_cyclic (w : Kernel) (x : X) (b : ℕ) (hb : b < L)
    (hw : ∀ i ∈ w.support, i + b < L) :
    (orbit w T f (T^[b] x) : ℂ) =
      applyKernel w (fun j : ZMod L => (f (T^[j.val] x) : ℂ)) b := by
  simp only [orbit, applyKernel, Finsupp.sum, Complex.ofReal_sum, Complex.ofReal_mul]
  refine sum_congr rfl fun i hi => ?_
  have hv : ((b : ZMod L) + (i : ZMod L)).val = i + b := by
    rw [ZMod.val_add, ZMod.val_natCast_of_lt hb,
      ZMod.val_natCast_of_lt (show i < L by have := hw i hi; omega), add_comm,
      Nat.mod_eq_of_lt (hw i hi)]
  rw [hv, Function.iterate_add_apply]

theorem transfer [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (hp : 1 < p) (hpt : p ≠ ∞)
    (hf : MemLp f p μ) {s : Finset ℕ} (hs : s.Nonempty) (w : ℕ → Kernel) {C : ℝ}
    (h : ∃ᶠ l : ℕ in atTop, ∃ _ : NeZero l, ∀ g : Signal l,
      (𝔼 x, s.sup' hs (fun i => ‖applyKernel (w i) g x‖)) ≤ C * (1 + moment p.toReal g)) :
    (∫ x, s.sup' hs (fun i => |orbit (w i) T f x|) ∂μ) ≤
      2 * C * (1 + ∫ x, ‖f x‖ ^ p.toReal ∂μ) := by
  let M := s.sup fun i => (w i).support.sup id
  obtain ⟨l, ⟨hl, hcyc⟩, hl'⟩ := (h.and_eventually (eventually_gt_atTop (2 * M))).exists
  let r := (l + 1) / 2
  have hr : r ≤ l := by dsimp [r]; omega
  have hl₀ : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  let F (x : X) := s.sup' hs (fun i => |orbit (w i) T f x|)
  let G (x : X) := ‖f x‖ ^ p.toReal
  have hF : Integrable F μ := maximum_integrable hT (hf.integrable hp.le) hs w
  have hG : Integrable G μ := hf.integrable_norm_rpow (zero_lt_one.trans hp).ne' hpt
  have hF₀ (x : X) : 0 ≤ F x := by
    obtain ⟨i, hi⟩ := hs
    exact le_sup'_of_le _ hi (abs_nonneg _)
  have hptwise (x : X) :
      (∑ b ∈ range r, F (T^[b] x)) ≤ C * (l + ∑ y : ZMod l, G (T^[y.val] x)) := by
    let g : Signal l := fun y => f (T^[y.val] x)
    let H (y : ZMod l) := s.sup' hs (fun i => ‖applyKernel (w i) g y‖)
    have hH : (𝔼 y, H y) ≤ C * (1 + moment p.toReal g) := hcyc g
    simp only [moment, expect_eq_sum_div_card, card_univ, ZMod.card, g, Complex.norm_real] at hH
    rw [div_le_iff₀ hl₀, mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ hl₀.ne'] at hH
    refine le_trans ?_ hH
    have hinj : Set.InjOn (fun b : ℕ => (b : ZMod l)) ↑(range r) := by
      intro b hb c hc hbc
      have he := congrArg ZMod.val hbc
      simpa [ZMod.val_natCast_of_lt ((mem_range.mp hb).trans_le hr),
        ZMod.val_natCast_of_lt ((mem_range.mp hc).trans_le hr)] using he
    calc
      _ ≤ ∑ b ∈ range r, H b := by
        refine sum_le_sum fun b hb => sup'_le _ _ fun i hi => ?_
        have hb' := mem_range.mp hb
        refine le_sup'_of_le _ hi ?_
        have hshift (j : ℕ) (hj : j ∈ (w i).support) : j + b < l := by
          have hj' : j ≤ M := (le_sup (f := id) hj).trans
            (le_sup (f := fun k => (w k).support.sup id) hi)
          dsimp [r] at hb'
          omega
        rw [← orbit_cyclic (T := T) (f := f) (w i) x b (hb'.trans_le hr) hshift,
          Complex.norm_real, Real.norm_eq_abs]
      _ = ∑ y ∈ (range r).image (fun b : ℕ => (b : ZMod l)), H y := (sum_image hinj).symm
      _ ≤ ∑ y, H y := sum_le_univ_sum_of_nonneg fun y => by
        obtain ⟨i, hi⟩ := hs
        exact le_sup'_of_le _ hi (norm_nonneg _)
  have hFi (b : ℕ) : Integrable (fun x => F (T^[b] x)) μ :=
    (hT.iterate b).integrable_comp_of_integrable hF
  have hGi (y : ZMod l) : Integrable (fun x => G (T^[y.val] x)) μ :=
    (hT.iterate y.val).integrable_comp_of_integrable hG
  have hGsum := integrable_finsetSum univ (fun y _ => hGi y)
  have hint := integral_mono (integrable_finsetSum (range r) (fun b _ => hFi b))
    (((integrable_const (l : ℝ)).add hGsum).const_mul C) hptwise
  simp only [Pi.add_apply, integral_finsetSum _ (fun b _ => hFi b), integral_const_mul,
    integral_add (integrable_const (l : ℝ)) hGsum, integral_finsetSum _ (fun y _ => hGi y),
    StatMech.Kingman.integral_comp_iterate T hT F hF.aestronglyMeasurable,
    StatMech.Kingman.integral_comp_iterate T hT G hG.aestronglyMeasurable,
    sum_const, card_range, nsmul_eq_mul, card_univ, ZMod.card, integral_const,
    probReal_univ, smul_eq_mul, one_mul] at hint
  have hr' : (l : ℝ) ≤ 2 * r := by exact_mod_cast (show l ≤ 2 * r by dsimp [r]; omega)
  change (∫ x, F x ∂μ) ≤ 2 * C * (1 + ∫ x, G x ∂μ)
  apply le_of_mul_le_mul_left _ hl₀
  nlinarith only [mul_le_mul_of_nonneg_right hr' (integral_nonneg hF₀ : 0 ≤ ∫ x, F x ∂μ), hint]

end PolynomialAverages
