/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Directional sparsity in time for box-constrained controls

Functions on a product `β × α` are read as functions of a time `t : β` and a space point
`x : α`, with a finite measure `ν` on times and a finite measure `μ` on space. The time-directional
sparsity functional is `g_T(u) = ∫ ‖u(t, ·)‖_{L²(μ)} dν(t)`, the norm of
`L¹(ν; L²(μ))`.

For a box `C = {v : lo ≤ v ≤ hi}` with `lo < 0 < hi`, a datum `d ∈ L²`, a weight `b₀ > 0` and a
sparsity parameter `κ ≥ 0`, a control `u ∈ C` that solves the variational inequality
`∫ (d + κ λ + b₀ u)(v - u) ≥ 0` for all `v ∈ C` with some `λ ∈ ∂g_T(u)` (subdifferential in
`L²(ν ⊗ μ)`) vanishes at almost every time `t` where `‖d(t, ·)‖_{L²(μ)} ≤ κ` and at almost no
other time.

## Main results

* `IsTimeL1L2Subgradient.ae_sliceNorm_le_one_and_integral_mul_eq`: the time slices of a
  subgradient have norm at most `1` and pair with the slices of `u` to `‖u(t, ·)‖`.
* `IsTimeL1L2Subgradient.ae_eq_div_sliceNorm`: where `u(t, ·) ≠ 0`, the slice of a subgradient
  is `u(t, ·) / ‖u(t, ·)‖`.
* `ae_sliceNorm_eq_zero_iff`: the directional sparsity equivalence.

## References

* P. Colli, A. Signori, J. Sprekels, *Optimal control problems with sparsity for phase field
  tumor growth models involving variational inequalities*, arXiv:2104.09814 (2021), Section 6:
  the functional (6.1), its subdifferential (6.2) and Lemma 6.2; published as *Optimal Control
  Problems with Sparsity for Tumor Growth Models Involving Variational Inequalities*, J. Optim.
  Theory Appl. 194 (2022), 25–58.
* R. Herzog, G. Stadler, G. Wachsmuth, *Directional sparsity in optimal control of partial
  differential equations*, SIAM J. Control Optim. 50 (2012), 943–963.
-/

@[expose] public section

namespace MathlibExt.Analysis.Optimization.DirectionalSparsity

open MeasureTheory Set Filter

variable {β α : Type*} [MeasurableSpace β] [MeasurableSpace α] {ν : Measure β} {μ : Measure α}

/-- **Time-slice norm.** For `f : β × α → ℝ`, a measure `μ` on `α` and a time `t : β`,
`sliceNorm μ f t = √(∫ f(t, x)² dμ(x))`, the norm of the time slice `f(t, ·)` in `L²(μ)`. When
`x ↦ f(t, x)²` is not integrable the Bochner integral is `0`, so the value is `0`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), equation (6.1) (the slice norm
`‖u(·, t)‖_{L²(Ω)}`). -/
noncomputable def sliceNorm (μ : Measure α) (f : β × α → ℝ) (t : β) : ℝ :=
  √(∫ x, f (t, x) ^ 2 ∂μ)

/-- **Time-directional sparsity functional.** For measures `ν` on times `β` and `μ` on space
`α`, `timeL1L2Norm ν μ f = ∫ ‖f(t, ·)‖_{L²(μ)} dν(t)`, the functional `g_T` of
P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814, equation (6.1), with `sliceNorm` for the
slice norm. The outer Bochner integral is `0` when `sliceNorm μ f` is not `ν`-integrable.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), equation (6.1). -/
noncomputable def timeL1L2Norm (ν : Measure β) (μ : Measure α) (f : β × α → ℝ) : ℝ :=
  ∫ t, sliceNorm μ f t ∂ν

/-- **Subgradient of the time-directional sparsity functional.** `l` is a subgradient of
`g_T = timeL1L2Norm ν μ` at `u` in `L²(ν ⊗ μ)` when `l ∈ L²(ν ⊗ μ)` and
`g_T(u) + ∫ l (v - u) d(ν ⊗ μ) ≤ g_T(v)` for every `v ∈ L²(ν ⊗ μ)`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), Section 4, condition (C3)
(the subdifferential in `L²(Q)`), and Section 6, equation (6.1). -/
def IsTimeL1L2Subgradient (ν : Measure β) (μ : Measure α) (u l : β × α → ℝ) : Prop :=
  MemLp l 2 (ν.prod μ) ∧ ∀ v : β × α → ℝ, MemLp v 2 (ν.prod μ) →
    timeL1L2Norm ν μ u + ∫ z, l z * (v z - u z) ∂(ν.prod μ) ≤ timeL1L2Norm ν μ v

private theorem integrable_mul_of_memLp_two {γ : Type*} {m : MeasurableSpace γ} {ρ : Measure γ}
    {f g : γ → ℝ} (hf : MemLp f 2 ρ) (hg : MemLp g 2 ρ) :
    Integrable (fun z => f z * g z) ρ := by
  refine ((hf.integrable_sq.add hg.integrable_sq).div_const 2).mono'
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|f z| - |g z|), sq_abs (f z), sq_abs (g z)]

private theorem abs_integral_mul_le {f g : α → ℝ} (hf : Integrable (fun x => f x ^ 2) μ)
    (hg : Integrable (fun x => g x ^ 2) μ) (hfg : Integrable (fun x => f x * g x) μ) :
    |∫ x, f x * g x ∂μ| ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have key : ∀ s : ℝ, 0 ≤ (∫ x, f x ^ 2 ∂μ) * (s * s) + (2 * ∫ x, f x * g x ∂μ) * s +
      ∫ x, g x ^ 2 ∂μ := by
    intro s
    have e : (fun x => (s * f x + g x) ^ 2) =
        fun x => (s * s) * f x ^ 2 + ((2 * s) * (f x * g x) + g x ^ 2) := by
      funext x; ring
    have h1 : ∫ x, (s * f x + g x) ^ 2 ∂μ = (∫ x, f x ^ 2 ∂μ) * (s * s) +
        (2 * ∫ x, f x * g x ∂μ) * s + ∫ x, g x ^ 2 ∂μ := by
      rw [e, integral_add (hf.const_mul _) ((hfg.const_mul _).fun_add hg),
        integral_add (hfg.const_mul _) hg, integral_const_mul, integral_const_mul]
      ring
    rw [← h1]
    exact integral_nonneg fun x => sq_nonneg _
  have hd := discrim_le_zero key
  unfold discrim at hd
  have hA : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hC : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  rw [← Real.sqrt_mul hA, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith)

omit [MeasurableSpace β] in
/-- **Slice norms are nonnegative.** For every measure `μ` on `α`, every `f : β × α → ℝ` and every
time `t`, `0 ≤ sliceNorm μ f t`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), equation (6.1). -/
theorem sliceNorm_nonneg (μ : Measure α) (f : β × α → ℝ) (t : β) : 0 ≤ sliceNorm μ f t :=
  Real.sqrt_nonneg _

omit [MeasurableSpace β] in
private theorem sliceNorm_sq (μ : Measure α) (f : β × α → ℝ) (t : β) :
    sliceNorm μ f t ^ 2 = ∫ x, f (t, x) ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

private theorem integrable_sliceNorm [IsFiniteMeasure ν] [SFinite μ] {f : β × α → ℝ}
    (hf : MemLp f 2 (ν.prod μ)) : Integrable (sliceNorm μ f) ν := by
  have h2 : Integrable (fun t => ∫ x, f (t, x) ^ 2 ∂μ) ν := hf.integrable_sq.integral_prod_left
  refine Integrable.mono' (h2.fun_add (integrable_const 1))
    (Real.continuous_sqrt.comp_aestronglyMeasurable h2.aestronglyMeasurable)
    (Eventually.of_forall fun t => ?_)
  have h0 : 0 ≤ ∫ x, f (t, x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  rw [sliceNorm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg (∫ x, f (t, x) ^ 2 ∂μ)]

omit [MeasurableSpace β] in
private theorem sliceNorm_add_le {f g : β × α → ℝ} {t : β}
    (hf : Integrable (fun x => f (t, x) ^ 2) μ) (hg : Integrable (fun x => g (t, x) ^ 2) μ)
    (hfg : Integrable (fun x => f (t, x) * g (t, x)) μ) :
    sliceNorm μ (f + g) t ≤ sliceNorm μ f t + sliceNorm μ g t := by
  have hcs := abs_integral_mul_le hf hg hfg
  have e : ∫ x, (f + g) (t, x) ^ 2 ∂μ = ∫ x, f (t, x) ^ 2 ∂μ +
      2 * ∫ x, f (t, x) * g (t, x) ∂μ + ∫ x, g (t, x) ^ 2 ∂μ := by
    have : (fun x => (f + g) (t, x) ^ 2) =
        fun x => f (t, x) ^ 2 + (2 * (f (t, x) * g (t, x)) + g (t, x) ^ 2) := by
      funext x; simp only [Pi.add_apply]; ring
    rw [this, integral_add hf ((hfg.const_mul 2).fun_add hg), integral_add (hfg.const_mul 2) hg,
      integral_const_mul]
    ring
  have hA : 0 ≤ ∫ x, f (t, x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hC : 0 ≤ ∫ x, g (t, x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  unfold sliceNorm
  rw [e]
  calc √(∫ x, f (t, x) ^ 2 ∂μ + 2 * ∫ x, f (t, x) * g (t, x) ∂μ + ∫ x, g (t, x) ^ 2 ∂μ)
      ≤ √((√(∫ x, f (t, x) ^ 2 ∂μ) + √(∫ x, g (t, x) ^ 2 ∂μ)) ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hC, le_abs_self (∫ x, f (t, x) * g (t, x) ∂μ)]
    _ = √(∫ x, f (t, x) ^ 2 ∂μ) + √(∫ x, g (t, x) ^ 2 ∂μ) :=
        Real.sqrt_sq (by positivity)

private theorem ae_slice_le [IsFiniteMeasure ν] [IsFiniteMeasure μ] {u l w : β × α → ℝ}
    (hu : MemLp u 2 (ν.prod μ)) (hl : IsTimeL1L2Subgradient ν μ u l)
    (hw : MemLp w 2 (ν.prod μ)) :
    ∀ᵐ t ∂ν, ∫ x, l (t, x) * w (t, x) ∂μ ≤ sliceNorm μ (u + w) t - sliceNorm μ u t := by
  refine ae_le_of_forall_setIntegral_le (integrable_mul_of_memLp_two hl.1 hw).integral_prod_left
    ((integrable_sliceNorm (hu.add hw)).sub (integrable_sliceNorm hu)) fun B hB _ => ?_
  have hB' : MeasurableSet (Prod.fst ⁻¹' B : Set (β × α)) := measurable_fst hB
  set v : β × α → ℝ := u + (Prod.fst ⁻¹' B).indicator w with hv_def
  have hv : MemLp v 2 (ν.prod μ) := hu.add (hw.indicator hB'.nullMeasurableSet)
  have h := hl.2 v hv
  have hint : Integrable (fun z => l z * (v z - u z)) (ν.prod μ) :=
    integrable_mul_of_memLp_two hl.1 (hv.sub hu)
  have e1 : ∫ z, l z * (v z - u z) ∂(ν.prod μ) = ∫ t in B, ∫ x, l (t, x) * w (t, x) ∂μ ∂ν := by
    rw [integral_prod _ hint, ← integral_indicator hB]
    congr 1
    funext t
    by_cases ht : t ∈ B <;> simp [v, ht]
  have e2 : timeL1L2Norm ν μ v - timeL1L2Norm ν μ u =
      ∫ t in B, (sliceNorm μ (u + w) t - sliceNorm μ u t) ∂ν := by
    unfold timeL1L2Norm
    rw [← integral_sub (integrable_sliceNorm hv) (integrable_sliceNorm hu),
      ← integral_indicator hB]
    congr 1
    funext t
    by_cases ht : t ∈ B <;> simp [v, ht, sliceNorm]
  linarith

/-- **Slices of a subgradient of the time-directional sparsity functional.** Let `ν` and `μ` be
finite measures on times `β` and space `α`, let `u ∈ L²(ν ⊗ μ)`, and let `l` be a subgradient of
`g_T(u) = ∫ ‖u(t, ·)‖_{L²(μ)} dν(t)` at `u` in `L²(ν ⊗ μ)`. Then for `ν`-almost every `t`,
`‖l(t, ·)‖_{L²(μ)} ≤ 1` and `∫ l(t, x) u(t, x) dμ(x) = ‖u(t, ·)‖_{L²(μ)}`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), Section 6, equation (6.2). -/
theorem IsTimeL1L2Subgradient.ae_sliceNorm_le_one_and_integral_mul_eq [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] {u l : β × α → ℝ} (hu : MemLp u 2 (ν.prod μ))
    (hl : IsTimeL1L2Subgradient ν μ u l) :
    ∀ᵐ t ∂ν, sliceNorm μ l t ≤ 1 ∧ ∫ x, l (t, x) * u (t, x) ∂μ = sliceNorm μ u t := by
  filter_upwards [ae_slice_le hu hl hu, ae_slice_le hu hl hu.neg, ae_slice_le hu hl hl.1,
    hu.integrable_sq.prod_right_ae, hl.1.integrable_sq.prod_right_ae,
    (integrable_mul_of_memLp_two hu hl.1).prod_right_ae] with t h1 h2 h3 hu2 hl2 hul
  have e1 : sliceNorm μ (u + u) t = 2 * sliceNorm μ u t := by
    unfold sliceNorm
    have : (fun x => (u + u) (t, x) ^ 2) = fun x => 4 * u (t, x) ^ 2 := by
      funext x; simp only [Pi.add_apply]; ring
    rw [this, integral_const_mul, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e2 : sliceNorm μ (u + -u) t = 0 := by simp [sliceNorm]
  have hneg : ∫ x, l (t, x) * (-u) (t, x) ∂μ = -∫ x, l (t, x) * u (t, x) ∂μ := by
    simp [integral_neg]
  have hll : ∫ x, l (t, x) * l (t, x) ∂μ = sliceNorm μ l t ^ 2 := by
    rw [sliceNorm_sq]; congr 1; funext x; ring
  have htri := sliceNorm_add_le hu2 hl2 hul
  have hn := sliceNorm_nonneg μ l t
  rw [e1] at h1
  rw [e2, hneg] at h2
  rw [hll] at h3
  refine ⟨?_, by linarith⟩
  nlinarith

/-- **Explicit slices of a subgradient of the time-directional sparsity functional.** Let `ν`
and `μ` be finite measures on times `β` and space `α`, let `u ∈ L²(ν ⊗ μ)`, and let `l` be a
subgradient of `g_T(u) = ∫ ‖u(t, ·)‖_{L²(μ)} dν(t)` at `u` in `L²(ν ⊗ μ)`. Then for `ν`-almost
every `t` with `‖u(t, ·)‖_{L²(μ)} ≠ 0`, `l(t, x) = u(t, x) / ‖u(t, ·)‖_{L²(μ)}` for `μ`-almost
every `x`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), Section 6, equation (6.2)
and Lemma 6.2, equation (6.10). -/
theorem IsTimeL1L2Subgradient.ae_eq_div_sliceNorm [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {u l : β × α → ℝ} (hu : MemLp u 2 (ν.prod μ)) (hl : IsTimeL1L2Subgradient ν μ u l) :
    ∀ᵐ t ∂ν, sliceNorm μ u t ≠ 0 → ∀ᵐ x ∂μ, l (t, x) = u (t, x) / sliceNorm μ u t := by
  filter_upwards [hl.ae_sliceNorm_le_one_and_integral_mul_eq hu, hu.integrable_sq.prod_right_ae,
    hl.1.integrable_sq.prod_right_ae, (integrable_mul_of_memLp_two hl.1 hu).prod_right_ae]
    with t hlu hu2 hl2 hlu' hs
  obtain ⟨hle, heq⟩ := hlu
  set s := sliceNorm μ u t with hs_def
  have hs0 : 0 < s := lt_of_le_of_ne (sliceNorm_nonneg _ _ _) (Ne.symm hs)
  have e : (fun x => (l (t, x) - u (t, x) / s) ^ 2) =
      fun x => l (t, x) ^ 2 + ((-2 / s) * (l (t, x) * u (t, x)) + u (t, x) ^ 2 / s ^ 2) := by
    funext x; field_simp; ring
  have hI : Integrable (fun x => (l (t, x) - u (t, x) / s) ^ 2) μ := by
    rw [e]; exact hl2.fun_add ((hlu'.const_mul _).fun_add (hu2.div_const _))
  have hval : ∫ x, (l (t, x) - u (t, x) / s) ^ 2 ∂μ = sliceNorm μ l t ^ 2 - 1 := by
    rw [e, integral_add hl2 ((hlu'.const_mul _).fun_add (hu2.div_const _)),
      integral_add (hlu'.const_mul _) (hu2.div_const _), integral_const_mul, integral_div,
      heq, ← sliceNorm_sq, ← sliceNorm_sq]
    field_simp
    ring
  have hz : ∫ x, (l (t, x) - u (t, x) / s) ^ 2 ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun x => sq_nonneg _)
    rw [hval]
    nlinarith [sliceNorm_nonneg μ l t]
  have := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _) hI).1 hz
  filter_upwards [this] with x hx
  have h0 : l (t, x) - u (t, x) / s = 0 := pow_eq_zero_iff two_ne_zero |>.1 hx
  linarith

/-- **Directional sparsity in time for a box-constrained variational inequality.** Let `ν` and
`μ` be finite measures on times `β` and space `α`, let `lo < 0 < hi`, `b₀ > 0` and `κ ≥ 0`, and
let `d ∈ L²(ν ⊗ μ)`. Let `u` be `ν ⊗ μ`-a.e. strongly measurable with `lo ≤ u ≤ hi` almost
everywhere, let `l` be a subgradient of `g_T(u) = ∫ ‖u(t, ·)‖_{L²(μ)} dν(t)` at `u` in
`L²(ν ⊗ μ)`, and suppose `∫ (d + κ l + b₀ u)(v - u) d(ν ⊗ μ) ≥ 0` for every a.e. strongly
measurable `v` with `lo ≤ v ≤ hi` almost everywhere. Then for `ν`-almost every `t`,
`‖u(t, ·)‖_{L²(μ)} = 0` if and only if `‖d(t, ·)‖_{L²(μ)} ≤ κ`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), Lemma 6.2, equations
(6.7)–(6.9). -/
theorem ae_sliceNorm_eq_zero_iff [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {lo hi b₀ κ : ℝ} (hlo : lo < 0) (hhi : 0 < hi) (hb₀ : 0 < b₀) (hκ : 0 ≤ κ)
    {d u l : β × α → ℝ} (hd : MemLp d 2 (ν.prod μ)) (hu : AEStronglyMeasurable u (ν.prod μ))
    (hbox : ∀ᵐ z ∂(ν.prod μ), u z ∈ Icc lo hi) (hl : IsTimeL1L2Subgradient ν μ u l)
    (hvi : ∀ v : β × α → ℝ, AEStronglyMeasurable v (ν.prod μ) →
      (∀ᵐ z ∂(ν.prod μ), v z ∈ Icc lo hi) →
      0 ≤ ∫ z, (d z + κ * l z + b₀ * u z) * (v z - u z) ∂(ν.prod μ)) :
    ∀ᵐ t ∂ν, sliceNorm μ u t = 0 ↔ sliceNorm μ d t ≤ κ := by
  have hu2 : MemLp u 2 (ν.prod μ) := MemLp.of_bound hu (max |lo| |hi|) (hbox.mono fun z hz => by
    rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs hz.1 hz.2)
  have hA := hl.ae_sliceNorm_le_one_and_integral_mul_eq hu2
  have hc2 : MemLp (fun z => d z + κ * l z + b₀ * u z) 2 (ν.prod μ) :=
    (hd.add (hl.1.const_mul κ)).add (hu2.const_mul b₀)
  -- the times where `‖d(t, ·)‖ ≤ κ`: there `u(t, ·)` vanishes
  have hback : ∀ᵐ t ∂ν, sliceNorm μ d t ≤ κ → sliceNorm μ u t = 0 := by
    obtain ⟨N, hNsm, hNeq⟩ := (integrable_sliceNorm hd).aestronglyMeasurable
    have hNm : Measurable N := hNsm.measurable
    set S : Set β := {t | N t ≤ κ} with hS_def
    have hS : MeasurableSet S := measurableSet_le hNm measurable_const
    have hS' : MeasurableSet (Prod.fst ⁻¹' S : Set (β × α)) := measurable_fst hS
    set v : β × α → ℝ := u - (Prod.fst ⁻¹' S).indicator u with hv_def
    have hvm : AEStronglyMeasurable v (ν.prod μ) := hu.sub (hu.indicator hS')
    have hvbox : ∀ᵐ z ∂(ν.prod μ), v z ∈ Icc lo hi := hbox.mono fun z hz => by
      by_cases h : z.1 ∈ S
      · have : v z = 0 := by simp [v, h]
        rw [this]; exact ⟨hlo.le, hhi.le⟩
      · have : v z = u z := by simp [v, h]
        rw [this]; exact hz
    have hv := hvi v hvm hvbox
    set G : β × α → ℝ := fun z => (d z + κ * l z + b₀ * u z) * u z with hG_def
    have hGi : Integrable G (ν.prod μ) := integrable_mul_of_memLp_two hc2 hu2
    have e : ∫ z, (d z + κ * l z + b₀ * u z) * (v z - u z) ∂(ν.prod μ) =
        -∫ t in S, ∫ x, G (t, x) ∂μ ∂ν := by
      have : (fun z => (d z + κ * l z + b₀ * u z) * (v z - u z)) =
          fun z => -((Prod.fst ⁻¹' S).indicator G z) := by
        funext z; by_cases h : z.1 ∈ S <;> simp [v, G, h]
      rw [this, integral_neg, integral_prod _ (hGi.indicator hS'), ← integral_indicator hS]
      congr 2
      funext t
      by_cases h : t ∈ S <;> simp [h]
    have hFi : Integrable (fun t => ∫ x, G (t, x) ∂μ) ν := hGi.integral_prod_left
    have hQi : Integrable (fun t => b₀ * sliceNorm μ u t ^ 2) ν := by
      have : (fun t => b₀ * sliceNorm μ u t ^ 2) = fun t => b₀ * ∫ x, u (t, x) ^ 2 ∂μ := by
        funext t; rw [sliceNorm_sq]
      rw [this]; exact hu2.integrable_sq.integral_prod_left.const_mul _
    have hlow : ∀ᵐ t ∂ν, t ∈ S → b₀ * sliceNorm μ u t ^ 2 ≤ ∫ x, G (t, x) ∂μ := by
      filter_upwards [hNeq, hA, hd.integrable_sq.prod_right_ae,
        hu2.integrable_sq.prod_right_ae, (integrable_mul_of_memLp_two hd hu2).prod_right_ae,
        (integrable_mul_of_memLp_two hl.1 hu2).prod_right_ae] with t hNt hAt hd2 hu2' hdu hlu ht
      obtain ⟨-, hlu_eq⟩ := hAt
      have eF : ∫ x, G (t, x) ∂μ = ∫ x, d (t, x) * u (t, x) ∂μ +
          κ * ∫ x, l (t, x) * u (t, x) ∂μ + b₀ * ∫ x, u (t, x) ^ 2 ∂μ := by
        have : (fun x => G (t, x)) = fun x => d (t, x) * u (t, x) +
            (κ * (l (t, x) * u (t, x)) + b₀ * u (t, x) ^ 2) := by
          funext x; simp only [G]; ring
        rw [this, integral_add hdu ((hlu.const_mul κ).fun_add (hu2'.const_mul b₀)),
          integral_add (hlu.const_mul κ) (hu2'.const_mul b₀), integral_const_mul,
          integral_const_mul]
        ring
      have hcs := abs_integral_mul_le hd2 hu2' hdu
      have hdk : sliceNorm μ d t ≤ κ := by rw [hNt]; exact ht
      rw [eF, hlu_eq, ← sliceNorm_sq]
      have hcs' : |∫ x, d (t, x) * u (t, x) ∂μ| ≤ sliceNorm μ d t * sliceNorm μ u t := hcs
      nlinarith [neg_abs_le (∫ x, d (t, x) * u (t, x) ∂μ), sliceNorm_nonneg μ u t,
        mul_le_mul_of_nonneg_right hdk (sliceNorm_nonneg μ u t)]
    have hle : ∫ t in S, b₀ * sliceNorm μ u t ^ 2 ∂ν ≤ 0 :=
      (setIntegral_mono_ae_restrict hQi.integrableOn hFi.integrableOn
        ((ae_restrict_iff' hS).2 hlow)).trans (by linarith)
    have hnn : 0 ≤ᵐ[ν.restrict S] fun t => b₀ * sliceNorm μ u t ^ 2 :=
      Eventually.of_forall fun t => by positivity
    have hzero := (setIntegral_eq_zero_iff_of_nonneg_ae hnn hQi.integrableOn).1
      (le_antisymm hle (integral_nonneg_of_ae hnn))
    filter_upwards [(ae_restrict_iff' hS).1 hzero, hNeq] with t hz hNt hdk
    have ht : t ∈ S := by simp only [S, mem_ofPred_eq]; rw [← hNt]; exact hdk
    have h0 : b₀ * sliceNorm μ u t ^ 2 = 0 := hz ht
    have : sliceNorm μ u t ^ 2 = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h hb₀.ne'
      · exact h
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  -- the times where `u(t, ·)` vanishes: there `‖d(t, ·)‖ ≤ κ`
  have hfwd : ∀ᵐ t ∂ν, sliceNorm μ u t = 0 → sliceNorm μ d t ≤ κ := by
    obtain ⟨N, hNsm, hNeq⟩ := (integrable_sliceNorm hu2).aestronglyMeasurable
    have hNm : Measurable N := hNsm.measurable
    set A : Set β := {t | N t = 0} with hA_def
    have hAm : MeasurableSet A := measurableSet_eq_fun hNm measurable_const
    have hA' : MeasurableSet (Prod.fst ⁻¹' A : Set (β × α)) := measurable_fst hAm
    set ε : ℝ := min (-lo) hi with hε_def
    have hε : 0 < ε := lt_min (by linarith) hhi
    set f : β × α → ℝ := fun z => d z + κ * l z with hf_def
    have hf2 : MemLp f 2 (ν.prod μ) := hd.add (hl.1.const_mul κ)
    set g : β × α → ℝ := fun z => f z / (1 + |f z|) with hg_def
    have hgm : AEStronglyMeasurable g (ν.prod μ) :=
      (continuous_id.div (continuous_const.add continuous_abs)
        (fun y => (by positivity : (0 : ℝ) < 1 + |y|).ne')).comp_aestronglyMeasurable
        hf2.aestronglyMeasurable
    have hgb : ∀ z, |g z| ≤ 1 := fun z => by
      simp only [g, abs_div]
      rw [abs_of_pos (by positivity : (0 : ℝ) < 1 + |f z|), div_le_one (by positivity)]
      linarith
    have hg2 : MemLp g 2 (ν.prod μ) :=
      MemLp.of_bound hgm 1 (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hgb z)
    have hfg0 : ∀ z, 0 ≤ f z * g z := fun z => by
      simp only [g]
      rw [mul_div_assoc']
      exact div_nonneg (mul_self_nonneg _) (by positivity)
    set v : β × α → ℝ := u - (Prod.fst ⁻¹' A).indicator (fun z => u z + ε * g z) with hv_def
    have hvm : AEStronglyMeasurable v (ν.prod μ) :=
      hu.sub ((hu.add (hgm.const_mul ε)).indicator hA')
    have hvbox : ∀ᵐ z ∂(ν.prod μ), v z ∈ Icc lo hi := hbox.mono fun z hz => by
      by_cases h : z.1 ∈ A
      · have : v z = -(ε * g z) := by simp [v, h]
        rw [this]
        have h1 := hgb z
        have h2 : |ε * g z| ≤ ε := by
          rw [abs_mul, abs_of_pos hε]; nlinarith [abs_nonneg (g z)]
        have h3 : ε ≤ -lo := min_le_left _ _
        have h4 : ε ≤ hi := min_le_right _ _
        constructor <;> nlinarith [neg_abs_le (ε * g z), le_abs_self (ε * g z)]
      · have : v z = u z := by simp [v, h]
        rw [this]; exact hz
    have hv := hvi v hvm hvbox
    set H : β × α → ℝ := fun z => (d z + κ * l z + b₀ * u z) * (u z + ε * g z) with hH_def
    have hHi : Integrable H (ν.prod μ) :=
      integrable_mul_of_memLp_two hc2 (hu2.add (hg2.const_mul ε))
    have e : ∫ z, (d z + κ * l z + b₀ * u z) * (v z - u z) ∂(ν.prod μ) =
        -∫ t in A, ∫ x, H (t, x) ∂μ ∂ν := by
      have : (fun z => (d z + κ * l z + b₀ * u z) * (v z - u z)) =
          fun z => -((Prod.fst ⁻¹' A).indicator H z) := by
        funext z
        by_cases h : z.1 ∈ A
        · simp [v, H, h]; ring
        · simp [v, H, h]
      rw [this, integral_neg, integral_prod _ (hHi.indicator hA'), ← integral_indicator hAm]
      congr 2
      funext t
      by_cases h : t ∈ A <;> simp [h]
    have hfgi : Integrable (fun z => f z * g z) (ν.prod μ) := integrable_mul_of_memLp_two hf2 hg2
    have hΦi : Integrable (fun t => ε * ∫ x, f (t, x) * g (t, x) ∂μ) ν :=
      hfgi.integral_prod_left.const_mul ε
    have hHA : ∀ᵐ t ∂ν, t ∈ A → ∫ x, H (t, x) ∂μ = ε * ∫ x, f (t, x) * g (t, x) ∂μ := by
      filter_upwards [hNeq, hu2.integrable_sq.prod_right_ae] with t hN hu2' ht
      have hs0 : sliceNorm μ u t = 0 := hN.trans ht
      have h0 : ∫ x, u (t, x) ^ 2 ∂μ = 0 := by rw [← sliceNorm_sq, hs0]; ring
      have hz := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
        hu2').1 h0
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hz] with x hx
      have hux : u (t, x) = 0 := pow_eq_zero_iff two_ne_zero |>.1 hx
      simp only [H, f, hux]
      ring
    have hle : ∫ t in A, ε * ∫ x, f (t, x) * g (t, x) ∂μ ∂ν ≤ 0 := by
      have := setIntegral_congr_ae hAm hHA
      linarith
    have hnn : 0 ≤ᵐ[ν.restrict A] fun t => ε * ∫ x, f (t, x) * g (t, x) ∂μ :=
      Eventually.of_forall fun t => mul_nonneg hε.le (integral_nonneg fun x => hfg0 _)
    have hzero := (setIntegral_eq_zero_iff_of_nonneg_ae hnn hΦi.integrableOn).1
      (le_antisymm hle (integral_nonneg_of_ae hnn))
    filter_upwards [(ae_restrict_iff' hAm).1 hzero, hNeq, hA,
      hfgi.prod_right_ae, hd.integrable_sq.prod_right_ae, hl.1.integrable_sq.prod_right_ae]
      with t hz hN hAt hfg hd2 hl2 hs
    have ht : t ∈ A := by simp only [A, mem_ofPred_eq]; rw [← hN]; exact hs
    have h1 : ε * ∫ x, f (t, x) * g (t, x) ∂μ = 0 := hz ht
    have h2 : ∫ x, f (t, x) * g (t, x) ∂μ = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h hε.ne'
      · exact h
    have h3 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => hfg0 (t, x))
      hfg).1 h2
    have hdl : (fun x => d (t, x) ^ 2) =ᵐ[μ] fun x => κ ^ 2 * l (t, x) ^ 2 := by
      filter_upwards [h3] with x hx
      have hx' : f (t, x) * g (t, x) = 0 := hx
      have hpos : (0 : ℝ) < 1 + |f (t, x)| := by positivity
      have hfx : f (t, x) = 0 := by
        simp only [g] at hx'
        rw [mul_div_assoc', div_eq_zero_iff] at hx'
        rcases hx' with h | h
        · exact mul_self_eq_zero.1 h
        · exact absurd h hpos.ne'
      have : d (t, x) = -(κ * l (t, x)) := by simp only [f] at hfx; linarith
      rw [this]; ring
    have hdn : sliceNorm μ d t = κ * sliceNorm μ l t := by
      unfold sliceNorm
      rw [integral_congr_ae hdl, integral_const_mul, Real.sqrt_mul (sq_nonneg κ),
        Real.sqrt_sq hκ]
    rw [hdn]
    nlinarith [hAt.1]
  filter_upwards [hback, hfwd] with t h1 h2
  exact ⟨h2, h1⟩

end MathlibExt.Analysis.Optimization.DirectionalSparsity

end
