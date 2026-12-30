/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.Weight
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Decay of the Fourier transforms of the functions $h_t$

For real $t$ let $h_t(u) = w(u)^2 u^{it}$, where $w$ is the smooth weight on $[1, 2]$, and
let $\hat h_t(\xi) = \int_{\mathbb{R}} e^{-2\pi i u \xi} h_t(u)\, du$. This file proves the
non-stationary phase estimates of
[Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 4.3)][guth2024largevalues]:
for every $j \ge 0$,
$|\hat h_t(\xi)| \ll_j (1 + |t|)^j |\xi|^{-j}$ and $|\hat h_t(\xi)| \ll_j (1 + |\xi|)^j |t|^{-j}$,
together with the trivial bound $|\hat h_t(\xi)| \le 1$, the symmetry
$\hat h_{-t}(\xi) = \overline{\hat h_t(-\xi)}$ and the value $\hat h_0(0) = \int w^2$.

Both decay estimates come from one bound: if $g$ is smooth with compact support inside an open
set on which a real phase $\varphi$ is smooth, then the $j$-th derivative of
$u \mapsto g(u) e^{i s \varphi(u)}$ is $O_j((1 + |s|)^j)$ uniformly in $s$ and $u$. For the
first estimate it is applied with $\varphi = \log$ and $s = t$ and combined with
$(2\pi i \xi)^j \hat f(\xi) = \widehat{f^{(j)}}(\xi)$; for the second it is applied after the
substitution $u = e^v$, which turns $\hat h_t(\xi)$ into the Fourier transform at
$-t/(2\pi)$ of $v \mapsto e^v w(e^v)^2 e^{-2\pi i \xi e^v}$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory Filter Topology
open scoped ContDiff FourierTransform Real

/-! ### Smooth compactly supported functions -/

-- A function vanishing outside `[a, b]` has closed support in `[a, b]`.
private theorem tsupport_subset_Icc {E : Type*} [Zero E] {f : ℝ → E} {a b : ℝ}
    (hf : ∀ u ∉ Set.Icc a b, f u = 0) : tsupport f ⊆ Set.Icc a b :=
  closure_minimal (fun _ hx => by_contra fun h => hx (hf _ h)) isClosed_Icc

-- A function on `ℝ` that vanishes outside `[a, b]` has compact support.
private theorem hasCompactSupport_of_Icc {E : Type*} [Zero E] {f : ℝ → E} {a b : ℝ}
    (hf : ∀ u ∉ Set.Icc a b, f u = 0) : HasCompactSupport f :=
  HasCompactSupport.intro isCompact_Icc hf

/-- **Derivatives vanish off the closed support.** For a complex function $f$ on
$\mathbb{R}$ and a point $x$ outside the closed support of $f$, every derivative $f^{(n)}(x)$
vanishes. -/
public theorem iteratedDeriv_eq_zero_of_notMem_tsupport {f : ℝ → ℂ} {x : ℝ}
    (hx : x ∉ tsupport f) (n : ℕ) : iteratedDeriv n f x = 0 := by
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have : x ∉ Function.support (iteratedFDeriv ℝ n f) := fun h =>
    hx (support_iteratedFDeriv_subset n h)
  rw [Function.notMem_support.mp this]
  rfl

-- The product of a smooth function with closed support in an open set `U` and a function
-- smooth on `U` is smooth.
private theorem contDiff_mul_of_contDiffOn {U : Set ℝ} (hU : IsOpen U) {a g : ℝ → ℂ}
    (ha : ContDiffOn ℝ ∞ a U) (hg : ContDiff ℝ ∞ g) (hgU : tsupport g ⊆ U) :
    ContDiff ℝ ∞ (fun u => g u * a u) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hg.contDiffAt.mul (ha.contDiffAt (hU.mem_nhds hx))
  · have h0 : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hx (hgU h)
    have : (fun u => g u * a u) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [h0] with u hu
      simp [hu]
    exact contDiffAt_const.congr_of_eventuallyEq this

/-! ### Derivatives of modulated functions -/

-- The modulation `u ↦ exp(i s φ(u))`.
private theorem contDiffOn_phase {U : Set ℝ} {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) (s : ℝ) :
    ContDiffOn ℝ ∞ (fun u => cexp (((s * φ u : ℝ) : ℂ) * I)) U :=
  contDiff_exp.comp_contDiffOn
    ((ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul hφ)).mul contDiffOn_const)

-- Derivatives of `g(u) exp(i s φ(u))` of order `j` are `O((1 + |s|)^j)` uniformly in `s`.
private theorem exists_bound_iteratedDeriv_mul_phase {U : Set ℝ} (hU : IsOpen U) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) (j : ℕ) :
    ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      ∃ C : ℝ, ∀ s u : ℝ,
        ‖iteratedDeriv j (fun u => g u * cexp (((s * φ u : ℝ) : ℂ) * I)) u‖ ≤
          C * (1 + |s|) ^ j := by
  induction j with
  | zero =>
    intro g hg hgc _
    obtain ⟨C, hC⟩ := hg.continuous.bounded_above_of_compact_support hgc
    refine ⟨C, fun s u => ?_⟩
    rw [iteratedDeriv_zero, norm_mul, norm_exp_ofReal_mul_I, mul_one, pow_zero, mul_one]
    exact hC u
  | succ j ih =>
    intro g hg hgc hgU
    set g₂ : ℝ → ℂ := fun u => ((deriv φ u : ℝ) : ℂ) * g u with hg₂
    have hdφ : ContDiffOn ℝ ∞ (fun u => ((deriv φ u : ℝ) : ℂ)) U :=
      ofRealCLM.contDiff.comp_contDiffOn (hφ.deriv_of_isOpen hU (by simp))
    have hg₂d : ContDiff ℝ ∞ g₂ := by
      have := contDiff_mul_of_contDiffOn hU hdφ hg hgU
      simpa only [hg₂, mul_comm] using this
    have hg₂c : HasCompactSupport g₂ := hgc.mul_left
    have hg₂U : tsupport g₂ ⊆ U := tsupport_mul_subset_right.trans hgU
    have hdg : ContDiff ℝ ∞ (deriv g) := by simpa using hg.iterate_deriv 1
    obtain ⟨C₁, hC₁⟩ := ih (deriv g) hdg hgc.deriv (tsupport_deriv_subset.trans hgU)
    obtain ⟨C₂, hC₂⟩ := ih g₂ hg₂d hg₂c hg₂U
    have hC₁0 : 0 ≤ C₁ := by
      have h := hC₁ 0 0
      rw [abs_zero, add_zero, one_pow, mul_one] at h
      exact (norm_nonneg _).trans h
    have hC₂0 : 0 ≤ C₂ := by
      have h := hC₂ 0 0
      rw [abs_zero, add_zero, one_pow, mul_one] at h
      exact (norm_nonneg _).trans h
    refine ⟨C₁ + C₂, fun s x => ?_⟩
    set E : ℝ → ℂ := fun u => cexp (((s * φ u : ℝ) : ℂ) * I) with hE
    have hEd : ContDiffOn ℝ ∞ E U := contDiffOn_phase hφ s
    have hderiv : deriv (fun u => g u * E u) =
        (fun u => deriv g u * E u) + fun u => ((s : ℂ) * I) * (g₂ u * E u) := by
      funext y
      by_cases hy : y ∈ U
      · have hφy : HasDerivAt φ (deriv φ y) y :=
          ((hφ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasDerivAt
        have hEy : HasDerivAt E (E y * (((s * deriv φ y : ℝ) : ℂ) * I)) y :=
          ((hφy.const_mul s).ofReal_comp.mul_const I).cexp
        have hd : HasDerivAt (fun u => g u * E u)
            (deriv g y * E y + g y * (E y * (((s * deriv φ y : ℝ) : ℂ) * I))) y :=
          (hg.differentiable (by simp) y).hasDerivAt.mul hEy
        rw [hd.deriv]
        simp only [Pi.add_apply, hg₂]
        push_cast
        ring
      · have h0 : g =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hy (hgU h)
        have hF : (fun u => g u * E u) =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [h0] with u hu
          simp [hu]
        have hdg0 : deriv g y = 0 := by rw [h0.deriv_eq]; simp
        rw [hF.deriv_eq]
        simp [hdg0, hg₂, h0.eq_of_nhds]
    have hF₁ : ContDiff ℝ ∞ (fun u => deriv g u * E u) :=
      contDiff_mul_of_contDiffOn hU hEd hdg (tsupport_deriv_subset.trans hgU)
    have hF₂ : ContDiff ℝ ∞ (fun u => g₂ u * E u) :=
      contDiff_mul_of_contDiffOn hU hEd hg₂d hg₂U
    have hF₁j : ContDiffAt ℝ j (fun u => deriv g u * E u) x := hF₁.contDiffAt.of_le (by simp)
    have hF₂j : ContDiffAt ℝ j (fun u => g₂ u * E u) x := hF₂.contDiffAt.of_le (by simp)
    have h₂ : ContDiffAt ℝ j (fun u => ((s : ℂ) * I) * (g₂ u * E u)) x :=
      contDiffAt_const.mul hF₂j
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_add hF₁j h₂, iteratedDeriv_const_mul _ hF₂j]
    have hs : ‖(s : ℂ) * I‖ = |s| := by simp
    have hP : 0 ≤ (1 + |s|) ^ j := by positivity
    calc _ ≤ ‖iteratedDeriv j (fun u => deriv g u * E u) x‖ +
          ‖(s : ℂ) * I‖ * ‖iteratedDeriv j (fun u => g₂ u * E u) x‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ C₁ * (1 + |s|) ^ j + |s| * (C₂ * (1 + |s|) ^ j) := by
          rw [hs]
          exact add_le_add (hC₁ s x) (mul_le_mul_of_nonneg_left (hC₂ s x) (abs_nonneg s))
      _ ≤ (C₁ + C₂) * (1 + |s|) ^ (j + 1) := by
          rw [pow_succ]
          nlinarith [mul_nonneg (mul_nonneg hC₁0 (abs_nonneg s)) hP, mul_nonneg hC₂0 hP]

/-! ### Fourier transforms of functions supported in an interval -/

/-- **Fourier transforms of functions supported in an interval.** If $a \le b$ and a complex
function $F$ on $\mathbb{R}$ is bounded by $M$ and vanishes outside $[a, b]$, then
$|\hat F(\xi)| \le M (b - a)$ for every real $\xi$. -/
public theorem norm_fourier_le_of_vanish {F : ℝ → ℂ} {a b M : ℝ} (hab : a ≤ b)
    (hF : ∀ u ∉ Set.Icc a b, F u = 0) (hM : ∀ u, ‖F u‖ ≤ M) (ξ : ℝ) :
    ‖𝓕 F ξ‖ ≤ M * (b - a) := by
  rw [Real.fourier_real_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Set.Icc a b) fun u hu => by rw [hF u hu, smul_zero]]
  refine (norm_setIntegral_le_of_norm_le_const (C := M) (by simp [Real.volume_Icc])
    fun u _ => ?_).trans ?_
  · rw [Circle.norm_smul]
    exact hM u
  · rw [Real.volume_real_Icc_of_le hab]

/-- **Decay of the Fourier transform from a bounded derivative.** Let $a \le b$ and let $f$ be
a smooth complex function on $\mathbb{R}$ with closed support in $[a, b]$ whose $j$-th
derivative is bounded by $M$. Then $(2\pi|\xi|)^j |\hat f(\xi)| \le M (b - a)$ for every real
$\xi$. -/
public theorem pow_mul_norm_fourier_le {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) {a b M : ℝ}
    (hab : a ≤ b) (hsupp : tsupport f ⊆ Set.Icc a b) (j : ℕ)
    (hM : ∀ u, ‖iteratedDeriv j f u‖ ≤ M) (ξ : ℝ) :
    (2 * π * |ξ|) ^ j * ‖𝓕 f ξ‖ ≤ M * (b - a) := by
  have hvan : ∀ n : ℕ, ∀ u ∉ Set.Icc a b, iteratedDeriv n f u = 0 := fun n u hu =>
    iteratedDeriv_eq_zero_of_notMem_tsupport (fun h => hu (hsupp h)) n
  have hint : ∀ n : ℕ, (n : ℕ∞) ≤ (j : ℕ∞) → Integrable (iteratedDeriv n f) := fun n _ =>
    (hf.continuous_iteratedDeriv n (by simp)).integrable_of_hasCompactSupport
      (hasCompactSupport_of_Icc (hvan n))
  have key : (2 * π * |ξ|) ^ j * ‖𝓕 f ξ‖ = ‖𝓕 (iteratedDeriv j f) ξ‖ := by
    rw [Real.fourier_iteratedDeriv (hf.of_le (by simp)) hint le_rfl, norm_smul, norm_pow]
    simp [abs_of_nonneg Real.pi_nonneg]
  rw [key]
  exact norm_fourier_le_of_vanish hab (hvan j) hM ξ

/-! ### The functions $h_t$ -/

private theorem hFun_eq_mul_exp (t u : ℝ) :
    hFun t u = ((weight u ^ 2 : ℝ) : ℂ) * cexp (((t * Real.log u : ℝ) : ℂ) * I) := by
  unfold hFun
  rcases le_or_gt u 0 with hu | hu
  · rw [weight_eq_zero_of_notMem fun h => by linarith [h.1]]
    simp
  · rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hu.ne'), ← ofReal_log hu.le]
    congr 2
    push_cast
    ring

/-- **Support of $h_t$.** For real $t$, $h_t(u) = 0$ whenever $u \notin [1, 2]$. -/
public theorem hFun_eq_zero_of_notMem (t : ℝ) {u : ℝ} (hu : u ∉ Set.Icc 1 2) :
    hFun t u = 0 := by
  simp [hFun, weight_eq_zero_of_notMem hu]

/-- **Trivial bound for $h_t$.** For all real $t$ and $u$, $|h_t(u)| \le 1$. -/
public theorem norm_hFun_le (t u : ℝ) : ‖hFun t u‖ ≤ 1 := by
  rw [hFun_eq_mul_exp, norm_mul, norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_of_nonneg (by positivity)]
  exact pow_le_one₀ (weight_nonneg u) (weight_le_one u)

-- The complexified square of the weight.
private theorem contDiff_weight_sq : ContDiff ℝ ∞ fun u => ((weight u ^ 2 : ℝ) : ℂ) :=
  ofRealCLM.contDiff.comp (contDiff_weight.pow 2)

private theorem weight_sq_eq_zero {u : ℝ} (hu : u ∉ Set.Icc 1 2) :
    ((weight u ^ 2 : ℝ) : ℂ) = 0 := by
  simp [weight_eq_zero_of_notMem hu]

private theorem contDiffOn_log : ContDiffOn ℝ ∞ Real.log (Set.Ioi 0) :=
  Real.contDiffOn_log.mono fun _ hx => ne_of_gt hx

private theorem Icc_one_two_subset : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi 0 :=
  fun _ hx => lt_of_lt_of_le one_pos hx.1

private theorem hFun_eq_fun (t : ℝ) :
    hFun t = fun u => ((weight u ^ 2 : ℝ) : ℂ) * cexp (((t * Real.log u : ℝ) : ℂ) * I) :=
  funext (hFun_eq_mul_exp t)

/-- **Smoothness of $h_t$.** For real $t$, the function $h_t(u) = w(u)^2 u^{it}$ is
infinitely differentiable on all of $\mathbb{R}$: the factor $u^{it}$ is smooth for $u > 0$,
and $w$ vanishes on $(-\infty, 1]$. -/
public theorem contDiff_hFun (t : ℝ) : ContDiff ℝ ∞ (hFun t) := by
  rw [hFun_eq_fun]
  exact contDiff_mul_of_contDiffOn isOpen_Ioi (contDiffOn_phase contDiffOn_log t)
    contDiff_weight_sq ((tsupport_subset_Icc fun _ hu => weight_sq_eq_zero hu).trans
      Icc_one_two_subset)

/-- **Closed support of $h_t$.** For real $t$, the closed support of $h_t$ is contained in
$[1, 2]$. -/
public theorem tsupport_hFun_subset (t : ℝ) : tsupport (hFun t) ⊆ Set.Icc 1 2 :=
  tsupport_subset_Icc fun _ hu => hFun_eq_zero_of_notMem t hu

-- Derivatives of `h_t` of order `j` are `O_j((1 + |t|)^j)`.
private theorem exists_bound_iteratedDeriv_hFun (j : ℕ) :
    ∃ C : ℝ, ∀ t u : ℝ, ‖iteratedDeriv j (hFun t) u‖ ≤ C * (1 + |t|) ^ j := by
  obtain ⟨C, hC⟩ := exists_bound_iteratedDeriv_mul_phase isOpen_Ioi contDiffOn_log j _
    contDiff_weight_sq (hasCompactSupport_of_Icc fun _ hu => weight_sq_eq_zero hu)
    ((tsupport_subset_Icc fun _ hu => weight_sq_eq_zero hu).trans Icc_one_two_subset)
  exact ⟨C, fun t u => by rw [hFun_eq_fun]; exact hC t u⟩

/-- **Trivial bound for $\hat h_t$.** For all real $t$ and $\xi$, $|\hat h_t(\xi)| \le 1$,
since $|h_t| \le 1$ and $h_t$ vanishes outside $[1, 2]$. -/
public theorem norm_fourier_hFun_le (t ξ : ℝ) : ‖𝓕 (hFun t) ξ‖ ≤ 1 := by
  have h := norm_fourier_le_of_vanish (by norm_num : (1 : ℝ) ≤ 2)
    (fun _ hu => hFun_eq_zero_of_notMem t hu) (norm_hFun_le t) ξ
  norm_num at h
  exact h

/-- **Non-stationary phase: decay in the frequency.** For every $j \ge 0$ there is $C$ such
that for all real $t$ and $\xi$, $|\hat h_t(\xi)|\, |\xi|^j \le C (1 + |t|)^j$. -/
public theorem fourier_hFun_decay_freq (j : ℕ) :
    ∃ C : ℝ, ∀ t ξ : ℝ, ‖𝓕 (hFun t) ξ‖ * |ξ| ^ j ≤ C * (1 + |t|) ^ j := by
  obtain ⟨C, hC⟩ := exists_bound_iteratedDeriv_hFun j
  refine ⟨C, fun t ξ => ?_⟩
  have h := pow_mul_norm_fourier_le (contDiff_hFun t) (by norm_num : (1 : ℝ) ≤ 2)
    (tsupport_hFun_subset t) j (hC t) ξ
  rw [show (2 : ℝ) - 1 = 1 by norm_num, mul_one] at h
  refine le_trans ?_ h
  rw [mul_comm]
  gcongr
  exact le_mul_of_one_le_left (abs_nonneg _) (by nlinarith [Real.two_le_pi])

/-- **Pointwise decay of $\hat h_t$ away from the origin.** If
$|\hat h_t(\xi)|\, |\xi|^k \le K (1 + |t|)^k$ for all real $t$ and $\xi$, then
$|\hat h_t(\xi)| \le K (1 + |t|)^k / |\xi|^k$ for all real $t$ and $\xi \ne 0$. -/
public theorem norm_fourier_hFun_le_div {K : ℝ} {k : ℕ}
    (hK : ∀ t ξ : ℝ, ‖𝓕 (hFun t) ξ‖ * |ξ| ^ k ≤ K * (1 + |t|) ^ k) (t : ℝ) {ξ : ℝ}
    (hξ : ξ ≠ 0) : ‖𝓕 (hFun t) ξ‖ ≤ K * (1 + |t|) ^ k / |ξ| ^ k := by
  rw [le_div_iff₀ (by positivity)]
  exact hK t ξ

/-- **Decay constants are nonnegative.** If
$|\hat h_t(\xi)|\, |\xi|^k \le K (1 + |t|)^k$ for all real $t$ and $\xi$, then $K \ge 0$. -/
public theorem nonneg_of_fourier_hFun_decay {K : ℝ} {k : ℕ}
    (hK : ∀ t ξ : ℝ, ‖𝓕 (hFun t) ξ‖ * |ξ| ^ k ≤ K * (1 + |t|) ^ k) : 0 ≤ K := by
  have h := hK 0 1
  rw [abs_zero, add_zero, one_pow, mul_one, abs_one, one_pow, mul_one] at h
  exact (norm_nonneg _).trans h

/-- **Splitting off the zero term of a series over the integers.** For a summable complex
sequence $(f_m)_{m \in \mathbb{Z}}$, $\sum_m f_m = f_0 + \sum_{m \ne 0} f_m$. -/
public theorem tsum_int_eq_add_tsum_ne_zero {f : ℤ → ℂ} (hf : Summable f) :
    ∑' m, f m = f 0 + ∑' m : {m : ℤ // m ≠ 0}, f m := by
  rw [← hf.tsum_subtype_add_tsum_subtype_compl {0}, tsum_singleton]
  rfl

/-- **Fourier transform of $h_t$ at the reflected parameter.** For all real $t$ and $\xi$,
$\hat h_{-t}(\xi) = \overline{\hat h_t(-\xi)}$. -/
public theorem fourier_hFun_neg (t ξ : ℝ) :
    𝓕 (hFun (-t)) ξ = starRingEnd ℂ (𝓕 (hFun t) (-ξ)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_conj]
  congr 1
  funext v
  rw [hFun_eq_mul_exp, hFun_eq_mul_exp, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
    ← exp_conj, ← exp_conj, conj_ofReal]
  simp only [map_mul, conj_ofReal, conj_I]
  congr 2
  · push_cast
    ring
  · congr 1
    push_cast
    ring

/-- **Value of $\hat h_0$ at the origin.** $\hat h_0(0) = \int_{\mathbb{R}} w(u)^2\, du$. -/
public theorem fourier_hFun_zero_zero : 𝓕 (hFun 0) 0 = ((∫ u, weight u ^ 2 : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq, ← integral_complex_ofReal]
  congr 1
  funext u
  simp [hFun]

/-! ### Decay in the parameter, after the substitution $u = e^v$ -/

private theorem contDiffOn_expPhase :
    ContDiffOn ℝ ∞ (fun v => -2 * π * Real.exp v) Set.univ :=
  (contDiff_const.mul Real.contDiff_exp).contDiffOn

private theorem contDiff_expAmp :
    ContDiff ℝ ∞ fun v => ((weight (Real.exp v) ^ 2 * Real.exp v : ℝ) : ℂ) :=
  ofRealCLM.contDiff.comp (((contDiff_weight.comp Real.contDiff_exp).pow 2).mul Real.contDiff_exp)

private theorem expAmp_eq_zero {v : ℝ} (hv : v ∉ Set.Icc 0 1) :
    ((weight (Real.exp v) ^ 2 * Real.exp v : ℝ) : ℂ) = 0 := by
  have : Real.exp v ∉ Set.Icc 1 2 := by
    rintro ⟨h₁, h₂⟩
    refine hv ⟨le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩
    · linarith [Real.exp_lt_exp.mpr h, Real.exp_zero]
    · linarith [Real.exp_lt_exp.mpr h, Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
  simp [weight_eq_zero_of_notMem this]

-- Substituting `u = e^v` turns `ĥ_t(ξ)` into a Fourier transform at `-t/(2π)`.
private theorem fourier_hFun_eq (t ξ : ℝ) :
    𝓕 (hFun t) ξ = 𝓕 (fun v => ((weight (Real.exp v) ^ 2 * Real.exp v : ℝ) : ℂ) *
      cexp (((ξ * (-2 * π * Real.exp v) : ℝ) : ℂ) * I)) (-t / (2 * π)) := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq]
  have hvan : ∀ u ∉ Set.Ioi (0 : ℝ), 𝐞 (-(u * ξ)) • hFun t u = 0 := fun u hu => by
    rw [hFun_eq_zero_of_notMem t fun h => hu (Icc_one_two_subset h), smul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvan, ← Real.range_exp, ← Set.image_univ,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun v _ => (Real.hasDerivAt_exp v).hasDerivWithinAt) Real.exp_injective.injOn,
    setIntegral_univ]
  congr 1
  funext v
  rw [hFun_eq_mul_exp, Real.log_exp, abs_of_pos (Real.exp_pos v)]
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have e : cexp (2 * π * -(cexp v * ξ) * I) * cexp (t * v * I) =
      cexp (2 * π * -(v * (-t / (2 * π))) * I) * cexp (ξ * (-2 * π * cexp v) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    field_simp
    ring
  linear_combination (cexp v * (weight (Real.exp v) : ℂ) ^ 2) * e

/-- **Non-stationary phase: decay in the parameter.** For every $j \ge 0$ there is $C$ such
that for all real $t$ and $\xi$, $|\hat h_t(\xi)|\, |t|^j \le C (1 + |\xi|)^j$. -/
public theorem fourier_hFun_decay_time (j : ℕ) :
    ∃ C : ℝ, ∀ t ξ : ℝ, ‖𝓕 (hFun t) ξ‖ * |t| ^ j ≤ C * (1 + |ξ|) ^ j := by
  have hamp : tsupport (fun v => ((weight (Real.exp v) ^ 2 * Real.exp v : ℝ) : ℂ)) ⊆
      Set.Icc 0 1 :=
    tsupport_subset_Icc fun _ hv => expAmp_eq_zero hv
  obtain ⟨C, hC⟩ := exists_bound_iteratedDeriv_mul_phase isOpen_univ contDiffOn_expPhase j _
    contDiff_expAmp (hasCompactSupport_of_Icc fun _ hv => expAmp_eq_zero hv) (Set.subset_univ _)
  refine ⟨C, fun t ξ => ?_⟩
  have hG := contDiff_mul_of_contDiffOn isOpen_univ (contDiffOn_phase contDiffOn_expPhase ξ)
    contDiff_expAmp (Set.subset_univ _)
  have h := pow_mul_norm_fourier_le hG zero_le_one (tsupport_mul_subset_left.trans hamp) j
    (hC ξ) (-t / (2 * π))
  have h2π : 2 * π * |-t / (2 * π)| = |t| := by
    rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    field_simp
  rw [sub_zero, mul_one, h2π] at h
  rw [fourier_hFun_eq, mul_comm]
  exact h

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
