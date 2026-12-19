/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.BinaryTheta
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-!
# The functional equation of the Epstein zeta function of a binary form

For `z` in the upper half-plane and the form `Q_z(m, n) = |m + nz|² / Im z`:

* `MetaMathlibExt.completedEpsteinZeta z hz`: the completed Mellin transform `Λ_z` of the theta
  function of `Q_z`, through Mathlib's `WeakFEPair` (`MetaMathlibExt.binaryThetaFEPair`);
* `MetaMathlibExt.epsteinZeta z hz`: `Z_z(s) = π^s Λ_z(s) / Γ(s)`, continued across `s = 0`;
* `MetaMathlibExt.hasSum_epsteinZeta`: `Z_z(s) = ∑_{(m, n) ≠ 0} Q_z(m, n)^{-s}` for `Re s > 1`;
* `MetaMathlibExt.epsteinZeta_binary_functionalEquation`: `Z_z` is analytic except for a simple pole
  at `1` of residue `π`, `Z_z(0) = -1`, `Λ_z = π^{-s} Γ(s) Z_z` has simple poles at `0` and `1` of
  residues `-1` and `1`, and `Λ_z(1 - s) = Λ_z(s)`.

## References

* C. L. Siegel, *Lectures on advanced analytic number theory*, Tata Institute of Fundamental
  Research Lectures on Mathematics 23: Chapter 1, Theorem 3 (p. 47) and the binary specialization
  (p. 48).
-/

@[expose] public section

set_option autoImplicit false

open Complex Real Filter Topology

namespace MetaMathlibExt

/-- **The completed Epstein zeta function of $Q_z$.** For $z$ in the upper half-plane,
$\Lambda_z$ is `(binaryThetaFEPair z hz).Λ`, the completed Mellin transform of the theta function
$\Theta_z$ of $Q_z(m, n) = |m + nz|^2 / \operatorname{Im} z$; for $\operatorname{Re} s > 1$ it is
$\pi^{-s} \Gamma(s) \sum_{(m, n) \neq (0, 0)} Q_z(m, n)^{-s}$ (`hasSum_completedEpsteinZeta`). -/
noncomputable def completedEpsteinZeta (z : ℂ) (hz : 0 < z.im) : ℂ → ℂ :=
  (binaryThetaFEPair z hz).Λ

/-- **The Epstein zeta function of $Q_z$.** The meromorphic continuation
$Z_z(s) = \pi^s (\Lambda_{z,0}(s) - \frac{1}{1 - s}) / \Gamma(s) - \pi^s / \Gamma(s + 1)$ of
$\sum_{(m, n) \neq (0, 0)} Q_z(m, n)^{-s}$, with $\Lambda_{z,0}$ the entire part `WeakFEPair.Λ₀` of
the
completed function; it is $\pi^s \Lambda_z(s) / \Gamma(s)$ for $s \neq 0$ (`epsteinZeta_eq`) and is
analytic
away from $s = 1$. -/
noncomputable def epsteinZeta (z : ℂ) (hz : 0 < z.im) (s : ℂ) : ℂ :=
  (π : ℂ) ^ s * ((binaryThetaFEPair z hz).Λ₀ s - 1 / (1 - s)) * (Complex.Gamma s)⁻¹ -
    (π : ℂ) ^ s * (Complex.Gamma (s + 1))⁻¹

/-- $\Lambda_z(s) = \Lambda_{z,0}(s) - 1/s - 1/(1 - s)$. -/
theorem completedEpsteinZeta_eq (z : ℂ) (hz : 0 < z.im) (s : ℂ) :
    completedEpsteinZeta z hz s = (binaryThetaFEPair z hz).Λ₀ s - 1 / s - 1 / (1 - s) := by
  simp only [completedEpsteinZeta, WeakFEPair.Λ]
  simp [binaryThetaFEPair]

/-- For $\operatorname{Im} z > 0$, $Q_z(m, n) > 0$ for $(m, n) \neq (0, 0)$. -/
theorem binaryQuadForm_pos {z : ℂ} (hz : 0 < z.im) {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    0 < binaryQuadForm z p := by
  have h1 := le_binaryQuadForm hz p
  have h2 := one_le_sq_add_sq hp
  have hc := binaryQuadFormConst_pos hz
  rw [binaryQuadFormConst] at hc
  nlinarith

/-- For $\operatorname{Im} z > 0$, $\sum_{(m, n) \neq (0, 0)} (\pi Q_z(m, n))^{-\sigma}$ converges
for $\sigma > 1$. -/
theorem summable_one_div_binaryQuadForm_rpow {z : ℂ} (hz : 0 < z.im) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun p : ℤ × ℤ =>
      (if p = (0, 0) then (0 : ℝ) else 1) / (π * binaryQuadForm z p) ^ σ := by
  set c := binaryQuadFormConst z hz
  have hc := binaryQuadFormConst_pos hz
  have hbound : ∀ p : ℤ × ℤ, (if p = (0, 0) then (0 : ℝ) else 1) / (π * binaryQuadForm z p) ^ σ ≤
      (π * c) ^ (-σ) * ‖(finTwoArrowEquiv ℤ).symm p‖ ^ (-(2 * σ)) := by
    intro p
    by_cases hp : p = (0, 0)
    · simp only [hp, ↓reduceIte, zero_div]
      positivity
    simp only [hp, ↓reduceIte]
    set x := (finTwoArrowEquiv ℤ).symm p
    have hn := EisensteinSeries.norm_eq_max_natAbs x
    have hx0 : x ≠ 0 := by
      intro h
      apply hp
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      exact Prod.ext (by simpa [x] using h0) (by simpa [x] using h1)
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hsq : ‖x‖ ^ 2 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
      rw [hn]
      rcases le_total (x 0).natAbs (x 1).natAbs with h | h
      · rw [max_eq_right h]
        have : ((x 1).natAbs : ℝ) ^ 2 = (p.2 : ℝ) ^ 2 := by
          simp [x, sq_abs]
        rw [this]
        nlinarith [sq_nonneg (p.1 : ℝ)]
      · rw [max_eq_left h]
        have : ((x 0).natAbs : ℝ) ^ 2 = (p.1 : ℝ) ^ 2 := by
          simp [x, sq_abs]
        rw [this]
        nlinarith [sq_nonneg (p.2 : ℝ)]
    have hQ : π * c * ‖x‖ ^ 2 ≤ π * binaryQuadForm z p := by
      have := le_binaryQuadForm hz p
      have h3 : c * ‖x‖ ^ 2 ≤ binaryQuadForm z p :=
        le_trans (mul_le_mul_of_nonneg_left hsq hc.le) this
      nlinarith [Real.pi_pos]
    have hpos : 0 < π * c * ‖x‖ ^ 2 := mul_pos (mul_pos Real.pi_pos hc) (pow_pos hxpos 2)
    rw [one_div, ← Real.rpow_neg (mul_nonneg Real.pi_pos.le (binaryQuadForm_nonneg hz p))]
    calc (π * binaryQuadForm z p) ^ (-σ) ≤ (π * c * ‖x‖ ^ 2) ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos hpos hQ (by linarith)
      _ = (π * c) ^ (-σ) * ‖x‖ ^ (-(2 * σ)) := by
          rw [Real.mul_rpow (mul_pos Real.pi_pos hc).le (pow_nonneg (norm_nonneg _) 2),
            ← Real.rpow_natCast,
            ← Real.rpow_mul (norm_nonneg _)]
          congr 2
          push_cast
          ring
  refine Summable.of_nonneg_of_le (fun p => ?_) hbound ?_
  · exact div_nonneg (by split_ifs <;> norm_num)
      (Real.rpow_nonneg (mul_nonneg Real.pi_pos.le (binaryQuadForm_nonneg hz p)) _)
  · exact ((EisensteinSeries.summable_one_div_norm_rpow (k := 2 * σ) (by linarith)).comp_injective
      (finTwoArrowEquiv ℤ).symm.injective).mul_left _

/-- For $\operatorname{Im} z > 0$ and $t > 0$,
$\Theta_z(t) - 1 = \sum_{(m, n) \neq (0, 0)} e^{-\pi Q_z(m, n) t}$. -/
theorem hasSum_binaryTheta_sub_one {z : ℂ} (hz : 0 < z.im) {t : ℝ} (ht : 0 < t) :
    HasSum (fun p : ℤ × ℤ => (if p = (0, 0) then (0 : ℂ) else 1) *
      (Real.exp (-(π * binaryQuadForm z p) * t) : ℂ)) (binaryTheta z t - 1) := by
  have h := (Complex.summable_ofReal.2 (summable_exp_neg_binaryQuadForm hz ht)).hasSum
  have h1 := h.sub (hasSum_ite_eq ((0, 0) : ℤ × ℤ) (1 : ℂ))
  refine h1.congr_fun fun p => ?_
  by_cases hp : p = (0, 0)
  · subst hp
    simp [binaryQuadForm]
  · simp only [hp, ↓reduceIte, sub_zero, one_mul]
    congr 2
    ring

/-- **The completed function as a Dirichlet series.** For $\operatorname{Re} s > 1$,
$\Lambda_z(s) = \sum_{(m, n) \neq (0, 0)} \Gamma(s) (\pi Q_z(m, n))^{-s}$, from Mathlib's
`hasSum_mellin`. -/
theorem hasSum_completedEpsteinZeta {z : ℂ} (hz : 0 < z.im) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : ℤ × ℤ => Complex.Gamma s * (if p = (0, 0) then (0 : ℂ) else 1) /
      ((π * binaryQuadForm z p : ℝ) : ℂ) ^ s) (completedEpsteinZeta z hz s) := by
  have hM := (binaryThetaFEPair z hz).hasMellin (s := s) (by simpa [binaryThetaFEPair] using hs)
  rw [completedEpsteinZeta, ← hM.2]
  refine hasSum_mellin (a := fun p : ℤ × ℤ => if p = (0, 0) then (0 : ℂ) else 1)
    (p := fun p => π * binaryQuadForm z p) (fun p => ?_) (by linarith)
    (fun t ht => hasSum_binaryTheta_sub_one hz ht) ?_
  · by_cases hp : p = (0, 0)
    · left; simp [hp]
    · right; exact mul_pos Real.pi_pos (binaryQuadForm_pos hz hp)
  · refine (summable_one_div_binaryQuadForm_rpow hz hs).congr fun p => ?_
    by_cases hp : p = (0, 0) <;> simp [hp]

/-- $Z_z(s) = \pi^s \Lambda_z(s) / \Gamma(s)$ for $s \neq 0$. -/
theorem epsteinZeta_eq (z : ℂ) (hz : 0 < z.im) {s : ℂ} (hs0 : s ≠ 0) :
    epsteinZeta z hz s = (π : ℂ) ^ s * completedEpsteinZeta z hz s * (Complex.Gamma s)⁻¹ := by
  rw [epsteinZeta, completedEpsteinZeta_eq, Complex.Gamma_add_one s hs0, mul_inv]
  ring

/-- **The Epstein series.** For $\operatorname{Re} s > 1$, $Z_z(s) = \sum_{(m, n) \neq (0, 0)}
Q_z(m, n)^{-s}$. -/
theorem hasSum_epsteinZeta {z : ℂ} (hz : 0 < z.im) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : {p : ℤ × ℤ // p ≠ (0, 0)} =>
      Complex.cpow ((Complex.normSq ((p.val.1 : ℂ) + (p.val.2 : ℂ) * z) / z.im : ℝ) : ℂ) (-s))
      (epsteinZeta z hz s) := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs; linarith
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hπ : (π : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; simp [Real.pi_ne_zero]
  have h := (hasSum_completedEpsteinZeta hz hs).mul_left ((π : ℂ) ^ s * (Complex.Gamma s)⁻¹)
  rw [epsteinZeta_eq z hz hs0]
  rw [show (π : ℂ) ^ s * completedEpsteinZeta z hz s * (Complex.Gamma s)⁻¹ =
    (π : ℂ) ^ s * (Complex.Gamma s)⁻¹ * completedEpsteinZeta z hz s by ring]
  refine (hasSum_subtype_iff_indicator (s := {p : ℤ × ℤ | p ≠ (0, 0)})
    (f := fun p : ℤ × ℤ => ((binaryQuadForm z p : ℝ) : ℂ) ^ (-s))).2 (h.congr_fun fun p => ?_)
  by_cases hp : p = (0, 0)
  · simp [hp]
  · have hQ := binaryQuadForm_pos hz hp
    rw [Set.indicator_of_mem (show p ∈ {p : ℤ × ℤ | p ≠ (0, 0)} from hp)]
    simp only [hp, ↓reduceIte, mul_one]
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le hQ.le, Complex.cpow_neg]
    field_simp

/-- $s \mapsto \pi^s$ is complex differentiable. -/
theorem differentiableAt_pi_cpow (s : ℂ) : DifferentiableAt ℂ (fun s : ℂ => (π : ℂ) ^ s) s :=
  (differentiableAt_id).const_cpow (Or.inl (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))

/-- $Z_z$ is complex differentiable away from $s = 1$. -/
theorem differentiableAt_epsteinZeta {z : ℂ} (hz : 0 < z.im) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (epsteinZeta z hz) s := by
  have h1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  have hΛ₀ := (binaryThetaFEPair z hz).differentiable_Λ₀ s
  have hG := Complex.differentiable_one_div_Gamma s
  have hG1 : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gamma (s + 1))⁻¹) s :=
    (Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const (1 : ℂ))) s
  have hdiv : DifferentiableAt ℂ (fun s : ℂ => 1 / (1 - s)) s :=
    (differentiableAt_const (1 : ℂ)).div
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id) h1
  unfold epsteinZeta
  apply DifferentiableAt.sub
  · apply DifferentiableAt.mul
    · exact (differentiableAt_pi_cpow s).mul (hΛ₀.sub hdiv)
    · exact hG
  · exact (differentiableAt_pi_cpow s).mul hG1

/-- $Z_z$ is analytic away from $s = 1$. -/
theorem analyticAt_epsteinZeta {z : ℂ} (hz : 0 < z.im) {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ (epsteinZeta z hz) s := by
  refine DifferentiableOn.analyticAt (s := {1}ᶜ) (fun w hw => ?_)
    (isOpen_compl_singleton.mem_nhds hs)
  exact (differentiableAt_epsteinZeta hz hw).differentiableWithinAt

/-- $Z_z(0) = -1$. -/
theorem epsteinZeta_zero (z : ℂ) (hz : 0 < z.im) : epsteinZeta z hz 0 = -1 := by
  simp [epsteinZeta, Complex.Gamma_zero]

/-- $Z_z$ has a simple pole at $s = 1$ with residue $\pi$: $(s - 1) Z_z(s) \to \pi$. -/
theorem tendsto_sub_one_mul_epsteinZeta {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun s => (s - 1) * epsteinZeta z hz s) (𝓝[≠] 1) (𝓝 (π : ℂ)) := by
  set f : ℂ → ℂ := fun s => (π : ℂ) ^ s * ((s - 1) * (binaryThetaFEPair z hz).Λ₀ s + 1) *
    (Complex.Gamma s)⁻¹ - (s - 1) * (π : ℂ) ^ s * (Complex.Gamma (s + 1))⁻¹
  have hf : Continuous f := by
    have hΛ₀ := (binaryThetaFEPair z hz).differentiable_Λ₀
    have hG := Complex.differentiable_one_div_Gamma
    have hpi : Differentiable ℂ fun s : ℂ => (π : ℂ) ^ s := fun s => differentiableAt_pi_cpow s
    have hG1 : Differentiable ℂ fun s : ℂ => (Complex.Gamma (s + 1))⁻¹ :=
      hG.comp (differentiable_id.add_const (1 : ℂ))
    have h1 : Differentiable ℂ fun s : ℂ => (π : ℂ) ^ s *
        ((s - 1) * (binaryThetaFEPair z hz).Λ₀ s + 1) * (Complex.Gamma s)⁻¹ := by
      apply Differentiable.mul
      · exact hpi.mul (((differentiable_id.sub_const (1 : ℂ)).mul hΛ₀).add_const 1)
      · exact hG
    have h2 : Differentiable ℂ fun s : ℂ => (s - 1) * (π : ℂ) ^ s *
        (Complex.Gamma (s + 1))⁻¹ := by
      apply Differentiable.mul
      · exact (differentiable_id.sub_const (1 : ℂ)).mul hpi
      · exact hG1
    exact (h1.sub h2).continuous
  have hf1 : f 1 = π := by simp [f]
  have hlim : Tendsto f (𝓝[≠] 1) (𝓝 (π : ℂ)) := by
    rw [← hf1]; exact hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  simp only [f, epsteinZeta]
  field_simp
  ring

/-- $\Lambda_z$ is analytic away from $s = 0, 1$. -/
theorem analyticAt_completedEpsteinZeta {z : ℂ} (hz : 0 < z.im) {s : ℂ} (hs0 : s ≠ 0)
    (hs1 : s ≠ 1) : AnalyticAt ℂ (completedEpsteinZeta z hz) s := by
  refine DifferentiableOn.analyticAt (s := {0, 1}ᶜ) (fun w hw => ?_) ?_
  · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
    refine ((binaryThetaFEPair z hz).differentiableAt_Λ (Or.inl hw.1)
      (Or.inl ?_)).differentiableWithinAt
    simpa [binaryThetaFEPair] using hw.2
  · refine (isOpen_compl_iff.2 ((Set.finite_singleton 1).insert 0).isClosed).mem_nhds ?_
    simp [hs0, hs1]

/-- $\Lambda_z$ has a simple pole at $s = 0$ with residue $-1$. -/
theorem tendsto_mul_completedEpsteinZeta {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun s => s * completedEpsteinZeta z hz s) (𝓝[≠] 0) (𝓝 (-1)) := by
  have := (binaryThetaFEPair z hz).Λ_residue_zero
  simpa [completedEpsteinZeta, binaryThetaFEPair] using this

/-- $\Lambda_z$ has a simple pole at $s = 1$ with residue $1$. -/
theorem tendsto_sub_one_mul_completedEpsteinZeta {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun s => (s - 1) * completedEpsteinZeta z hz s) (𝓝[≠] 1) (𝓝 1) := by
  have := (binaryThetaFEPair z hz).Λ_residue_k
  simpa [completedEpsteinZeta, binaryThetaFEPair] using this

/-- $\Lambda_z(s) = \pi^{-s} \Gamma(s) Z_z(s)$ away from the poles $s = 0, -1, -2, \dots$ of
$\Gamma$. -/
theorem completedEpsteinZeta_eq_mul {z : ℂ} (hz : 0 < z.im) {s : ℂ}
    (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    completedEpsteinZeta z hz s =
      Complex.cpow (π : ℂ) (-s) * Complex.Gamma s * epsteinZeta z hz s := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hΓ := Complex.Gamma_ne_zero hs
  have hπ : (π : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; simp [Real.pi_ne_zero]
  rw [epsteinZeta_eq z hz hs0]
  change _ = (π : ℂ) ^ (-s) * _ * _
  rw [Complex.cpow_neg]
  field_simp

/-- The functional-equation pair of $\Theta_z$ is self-dual. -/
theorem symm_binaryThetaFEPair (z : ℂ) (hz : 0 < z.im) :
    (binaryThetaFEPair z hz).symm = binaryThetaFEPair z hz := by
  simp only [WeakFEPair.symm, binaryThetaFEPair, inv_one]

/-- **The functional equation.** $\Lambda_z(1 - s) = \Lambda_z(s)$, from Mathlib's
`WeakFEPair.functional_equation`. -/
theorem completedEpsteinZeta_one_sub (z : ℂ) (hz : 0 < z.im) (s : ℂ) :
    completedEpsteinZeta z hz (1 - s) = completedEpsteinZeta z hz s := by
  have h := (binaryThetaFEPair z hz).functional_equation s
  rw [symm_binaryThetaFEPair] at h
  simpa [completedEpsteinZeta, binaryThetaFEPair] using h

/-- **Binary Epstein zeta functional equation.** For $\operatorname{Im} z > 0$, the sum of
$Q_z(m,n)^{-s}$ over all nonzero integer pairs, with $Q_z(m,n) = |m+nz|^2/\operatorname{Im} z$,
converges for $\operatorname{Re} s > 1$. Its meromorphic continuation $Z$ has only a simple pole
at $1$ of residue $\pi$, and $Z(0)=-1$.

The completed function $\Lambda$ agrees with $\pi^{-s}\Gamma(s) Z(s)$ where the factors are
regular, and continues across the negative integers. Its only poles are simple, at $0$ and $1$,
with residues $-1$ and $1$ respectively. Away from those poles, $\Lambda(s)=\Lambda(1-s)$.
The Lean functions need not take any particular value at their actual poles.

The proof takes $Z$ to be `epsteinZeta z hz` and $\Lambda$ to be `completedEpsteinZeta z hz`, the
completed Mellin transform of the theta function of $Q_z$ (`binaryThetaFEPair`).

Source: C. L. Siegel, *Lectures on advanced analytic number theory*, Tata Institute of Fundamental
Research Lectures on Mathematics 23, Chapter 1, Theorem 3 (p. 47: "If g = 0 and u is integral, then
ζ(s,u,v,Q,P) is meromorphic in the entire s-plane with the only singularity at s = n/2 where it
has a simple pole", with the functional equation (61)) and the binary specialization (p. 48: "Let
now n = 2 and Q(x₁, x₂) = y⁻¹|x₁ + x₂z|²"). -/
theorem epsteinZeta_binary_functionalEquation (z : ℂ) (hz : 0 < z.im) :
    ∃ Z Λ : ℂ → ℂ,
      (∀ s : ℂ, 1 < s.re →
        HasSum (fun p : {p : ℤ × ℤ // p ≠ (0, 0)} ↦
          Complex.cpow ((Complex.normSq ((p.val.1 : ℂ) + (p.val.2 : ℂ) * z) / z.im : ℝ) : ℂ)
            (-s)) (Z s)) ∧
      (∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ Z s) ∧
      Tendsto (fun s ↦ (s - 1) * Z s) (𝓝[≠] 1) (𝓝 (Real.pi : ℂ)) ∧
      Z 0 = -1 ∧
      (∀ s : ℂ, s ≠ 0 → s ≠ 1 → AnalyticAt ℂ Λ s) ∧
      Tendsto (fun s ↦ s * Λ s) (𝓝[≠] 0) (𝓝 (-1)) ∧
      Tendsto (fun s ↦ (s - 1) * Λ s) (𝓝[≠] 1) (𝓝 1) ∧
      (∀ s : ℂ, s ≠ 1 → (∀ n : ℕ, s ≠ -(n : ℂ)) →
        Λ s = Complex.cpow (Real.pi : ℂ) (-s) * Complex.Gamma s * Z s) ∧
      (∀ s : ℂ, s ≠ 0 → s ≠ 1 → Λ s = Λ (1 - s)) :=
  ⟨epsteinZeta z hz, completedEpsteinZeta z hz, fun _ hs => hasSum_epsteinZeta hz hs,
    fun _ hs => analyticAt_epsteinZeta hz hs, tendsto_sub_one_mul_epsteinZeta hz,
    epsteinZeta_zero z hz, fun _ h0 h1 => analyticAt_completedEpsteinZeta hz h0 h1,
    tendsto_mul_completedEpsteinZeta hz, tendsto_sub_one_mul_completedEpsteinZeta hz,
    fun _ _ hs => completedEpsteinZeta_eq_mul hz hs,
    fun s _ _ => (completedEpsteinZeta_one_sub z hz s).symm⟩

end MetaMathlibExt

end
