/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.PlanarStability
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import MathlibExt.Analysis.ODE.LinearizedStability
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FinCases

/-!
# Equilibria and linearization of actively controlled SIS dynamics

The two coordinates are prevalence and its filtered observation. Risk tolerators use the
increasing contact sigmoid, risk averters its complement. We treat the single-population
equilibrium and stability criteria, not bifurcation theory or the two-group model.

## References

* Y. Zhou, S. A. Levin and N. E. Leonard, *Active Control and Sustained Oscillations in actSIS
  Epidemic Dynamics*, arXiv:2007.01424 (2020), §3, Theorems 3.1–3.2 (not read; unverified).
-/

public section

noncomputable section

open Set MathlibExt.Analysis.ODE MathlibExt.Biology.Dynamics.PlanarStability

namespace MathlibExt.Biology.Epidemiology.ActSIS

variable {μ ν p s β δ τ : ℝ} {α : ℝ → ℝ}

/-- **Actively controlled SIS vector field.** At prevalence $p$ and filtered observation $s$,
with transmission rate $β$, recovery rate $δ$, filter time $τ$ and contact function $α$, the
rates are $β α(s)(1-p)p-δp$ and $(p-s)/τ$. The intended states lie in the unit square and
$τ>0$; the formula extends to real inputs with division by zero giving zero.

Source: Y. Zhou, S. A. Levin and N. E. Leonard, *Active Control and Sustained Oscillations in
actSIS Epidemic Dynamics*, arXiv:2007.01424 (2020), §3 (not read; unverified). -/
def actSISField (β δ τ : ℝ) (α : ℝ → ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![β * α (x 1) * (1 - x 0) * x 0 - δ * x 0, (x 0 - x 1) / τ]

/-- **Equilibria of the actively controlled SIS model.** For nonzero transmission rate $β$
and nonzero filter time $τ$, any real recovery rate $δ$ and contact function $α$, a real pair
$(p,s)$ is stationary exactly when $s=p$ and either $p=0$ or $α(p)(1-p)=δ/β$.

Source: Y. Zhou, S. A. Levin and N. E. Leonard, *Active Control and Sustained Oscillations in
actSIS Epidemic Dynamics*, arXiv:2007.01424 (2020), §3, Theorems 3.1–3.2 (not read; unverified). -/
theorem actSISField_eq_zero_iff (hβ : β ≠ 0) (hτ : τ ≠ 0) :
    actSISField β δ τ α ![p, s] = 0 ↔ s = p ∧ (p = 0 ∨ α p * (1 - p) = δ / β) := by
  constructor
  · intro h
    have hs := congrFun h 1
    change (p - s) / τ = 0 at hs
    have he := (sub_eq_zero.mp ((div_eq_zero_iff.mp hs).resolve_right hτ)).symm
    subst s
    have hp := congrFun h 0
    change β * α p * (1 - p) * p - δ * p = 0 at hp
    rw [← sub_mul, mul_eq_zero, sub_eq_zero] at hp
    exact ⟨rfl, hp.symm.imp_right fun e => (eq_div_iff hβ).2 (by linear_combination e)⟩
  · rintro ⟨rfl, h⟩
    ext i
    fin_cases i
    · change β * α s * (1 - s) * s - δ * s = 0
      rcases h with rfl | he
      · ring
      · linear_combination s * (eq_div_iff hβ).1 he
    · change (s - s) / τ = 0
      simp

/-- **Contact sigmoid for actively controlled SIS dynamics.** For real $μ,ν,p$, take
$x=p(1-μ)$ and $y=μ(1-p)$ and set $φ(p)=x^ν/(x^ν+y^ν)$ using real powers and zero for a
zero denominator. For $0<μ<1$ and $ν>0$ this gives the increasing risk-tolerator response
on the unit interval; risk averters use $1-φ(p)$.

Source: Y. Zhou, S. A. Levin and N. E. Leonard, *Active Control and Sustained Oscillations in
actSIS Epidemic Dynamics*, arXiv:2007.01424 (2020), §3 (not read; unverified). -/
def contactSigmoid (μ ν p : ℝ) : ℝ :=
  (p * (1 - μ)) ^ ν / ((p * (1 - μ)) ^ ν + (μ * (1 - p)) ^ ν)

private theorem denom_pos (hμ : μ ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1) (ν : ℝ) :
    0 < (p * (1 - μ)) ^ ν + (μ * (1 - p)) ^ ν := by
  have h := sub_pos.mpr hμ.2
  have hm := hμ.1
  have hq := sub_nonneg.mpr hp.2
  rcases hp.1.eq_or_lt with rfl | hpos
  · simp only [sub_zero, mul_one]
    positivity
  · positivity

private theorem continuousAt_sigmoid (hμ : μ ∈ Ioo (0 : ℝ) 1) (hν : 0 < ν)
    (hp : p ∈ Icc (0 : ℝ) 1) : ContinuousAt (contactSigmoid μ ν) p := by
  have ha := (continuous_id'.mul (continuous_const (y := 1 - μ))).rpow_const
    (p := ν) (fun _ => Or.inr hν.le)
  have hb := (continuous_const.mul (continuous_const.sub continuous_id') :
    Continuous (fun x : ℝ => μ * (1 - x))).rpow_const (p := ν) (fun _ => Or.inr hν.le)
  exact ha.continuousAt.div (ha.add hb).continuousAt (denom_pos hμ hp ν).ne'

private theorem sigmoid_mem (hμ : μ ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1) (ν : ℝ) :
    contactSigmoid μ ν p ∈ Ioo (0 : ℝ) 1 := by
  have hx := Real.rpow_pos_of_pos (mul_pos hp.1 (sub_pos.mpr hμ.2)) ν
  have hy := Real.rpow_pos_of_pos (mul_pos hμ.1 (sub_pos.mpr hp.2)) ν
  exact ⟨div_pos hx (add_pos hx hy), (div_lt_one (add_pos hx hy)).2 (lt_add_of_pos_right _ hy)⟩

/-- **Interior formula for the actSIS contact sigmoid.** If $0<μ,p<1$, then for any real
exponent $ν$ the response is $(1+(p(1-μ)/(μ(1-p)))^{-ν})^{-1}$, derived here. -/
theorem contactSigmoid_eq_inv (hμ : μ ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1) (ν : ℝ) :
    contactSigmoid μ ν p = (1 + (p * (1 - μ) / (μ * (1 - p))) ^ (-ν))⁻¹ := by
  have hx := mul_pos hp.1 (sub_pos.mpr hμ.2)
  have hy := mul_pos hμ.1 (sub_pos.mpr hp.2)
  rw [Real.rpow_neg (div_pos hx hy).le, Real.div_rpow hx.le hy.le, inv_div,
    one_add_div (Real.rpow_pos_of_pos hx ν).ne', inv_div]
  rfl

/-- **Derivative of the actSIS contact sigmoid.** For $0<μ,p<1$ and real $ν$, the derivative
at $p$ is $νφ(p)(1-φ(p))/(p(1-p))$, derived here. -/
theorem hasDerivAt_contactSigmoid (hμ : μ ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1) (ν : ℝ) :
    HasDerivAt (contactSigmoid μ ν)
      (ν * contactSigmoid μ ν p * (1 - contactSigmoid μ ν p) / (p * (1 - p))) p := by
  have hx := mul_pos hp.1 (sub_pos.mpr hμ.2)
  have hy := mul_pos hμ.1 (sub_pos.mpr hp.2)
  have hd := denom_pos hμ (Ioo_subset_Icc_self hp) ν
  have ha := ((hasDerivAt_id' p).mul_const (1 - μ)).rpow_const (p := ν) (Or.inl hx.ne')
  have hb := (((hasDerivAt_id' p).const_sub 1).const_mul μ).rpow_const (p := ν) (Or.inl hy.ne')
  refine (ha.fun_div (ha.fun_add hb) hd.ne').congr_deriv ?_
  simp only [contactSigmoid, Real.rpow_sub_one hx.ne', Real.rpow_sub_one hy.ne']
  have hm := hμ.1
  have hn := sub_pos.mpr hμ.2
  have ht := hp.1
  have hu := sub_pos.mpr hp.2
  field_simp
  ring

/-- **Shape and calibration of the actSIS contact sigmoid.** For $0<μ<1$ and $ν>0$ the
response is strictly increasing on $[0,1]$, with values $0,1/2,1$ at $0,μ,1$, derived here. -/
theorem contactSigmoid_calibration (hμ : μ ∈ Ioo (0 : ℝ) 1) (hν : 0 < ν) :
    StrictMonoOn (contactSigmoid μ ν) (Icc 0 1) ∧ contactSigmoid μ ν 0 = 0 ∧
      contactSigmoid μ ν μ = 1 / 2 ∧ contactSigmoid μ ν 1 = 1 := by
  refine ⟨strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ hp => (continuousAt_sigmoid hμ hν hp).continuousWithinAt) ?_, ?_, ?_, ?_⟩
  · rw [interior_Icc]
    intro x hx
    rw [(hasDerivAt_contactSigmoid hμ hx ν).deriv]
    have hs := sigmoid_mem hμ hx ν
    exact div_pos (mul_pos (mul_pos hν hs.1) (sub_pos.mpr hs.2)) (mul_pos hx.1 (sub_pos.mpr hx.2))
  · simp [contactSigmoid, Real.zero_rpow hν.ne']
  · rw [contactSigmoid_eq_inv hμ hμ, div_self (mul_pos hμ.1 (sub_pos.mpr hμ.2)).ne']
    norm_num
  · simp [contactSigmoid, Real.zero_rpow hν.ne', (Real.rpow_pos_of_pos (sub_pos.mpr hμ.2) ν).ne']

/-- **Risk-averter endemic threshold and comparison with uncontrolled SIS.** For $0<μ<1$,
$ν,β,δ>0$, the equation $(1-φ(p))(1-p)=δ/β$ has a root in $(0,1)$ exactly when $β>δ$.
Every such root lies below $1-δ/β$ and is unique among roots in $(0,1)$.

Source: Y. Zhou, S. A. Levin and N. E. Leonard, *Active Control and Sustained Oscillations in
actSIS Epidemic Dynamics*, arXiv:2007.01424 (2020), §3, Theorem 3.2 (not read; unverified). -/
theorem averter_endemic_threshold (hμ : μ ∈ Ioo (0 : ℝ) 1) (hν : 0 < ν)
    (hβ : 0 < β) (hδ : 0 < δ) :
    let f := fun x => (1 - contactSigmoid μ ν x) * (1 - x)
    ((∃ x ∈ Ioo (0 : ℝ) 1, f x = δ / β) ↔ δ < β) ∧
    ∀ x ∈ Ioo (0 : ℝ) 1, f x = δ / β → x < 1 - δ / β ∧
      ∀ y ∈ Ioo (0 : ℝ) 1, f y = δ / β → y = x := by
  intro f
  obtain ⟨hm, hz, -, ho⟩ := contactSigmoid_calibration hμ hν
  have bound : ∀ x ∈ Ioo (0 : ℝ) 1, f x < 1 - x := by
    intro x hx
    exact mul_lt_of_lt_one_left (sub_pos.mpr hx.2) (sub_lt_self _ (sigmoid_mem hμ hx ν).1)
  have ha : StrictAntiOn f (Ioo 0 1) := by
    intro x hx y hy hxy
    exact mul_lt_mul_of_pos_of_nonneg' (sub_lt_sub_left (hm (Ioo_subset_Icc_self hx)
      (Ioo_subset_Icc_self hy) hxy) 1) (sub_le_sub_left hxy.le 1) (sub_pos.mpr hy.2)
      (sub_pos.mpr (sigmoid_mem hμ hx ν).2).le
  constructor
  · constructor
    · rintro ⟨x, hx, he⟩
      exact (div_lt_one hβ).1 (he ▸ (bound x hx).trans (sub_lt_self _ hx.1))
    · intro h
      have hc : ContinuousOn (contactSigmoid μ ν) (Icc 0 1) :=
        fun _ hx => (continuousAt_sigmoid hμ hν hx).continuousWithinAt
      have hf : ContinuousOn f (Icc 0 1) :=
        (continuousOn_const.sub hc).mul (continuousOn_const.sub (continuousOn_id' _))
      refine intermediate_value_Ioo' zero_le_one hf ⟨?_, ?_⟩
      · simpa [f, ho] using div_pos hδ hβ
      · simpa [f, hz] using (div_lt_one hβ).2 h
  · intro x hx he
    exact ⟨by linarith [bound x hx], fun y hy hyx => ha.injOn hy hx (hyx.trans he.symm)⟩

private theorem tolerator_peak (hμ : μ ∈ Ioo (0 : ℝ) 1) (hν : 0 < ν) :
    let f := fun x => contactSigmoid μ ν x * (1 - x)
    ∃ q ∈ Ioo (0 : ℝ) 1, StrictMonoOn f (Icc 0 q) ∧ StrictAntiOn f (Icc q 1) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, (deriv (contactSigmoid μ ν) x * (1 - x) ^ 2 < f x ↔ q < x) ∧
        (f x < deriv (contactSigmoid μ ν) x * (1 - x) ^ 2 ↔ x < q) := by
  intro f
  let g := fun x => ν * (1 - contactSigmoid μ ν x) - x
  obtain ⟨hm, hz, -, ho⟩ := contactSigmoid_calibration hμ hν
  have hc : ContinuousOn (contactSigmoid μ ν) (Icc 0 1) :=
    fun _ hx => (continuousAt_sigmoid hμ hν hx).continuousWithinAt
  have hf : ContinuousOn f (Icc 0 1) := hc.mul (continuousOn_const.sub (continuousOn_id' _))
  have hg : ContinuousOn g (Icc 0 1) :=
    (continuousOn_const.mul (continuousOn_const.sub hc)).sub (continuousOn_id' _)
  have ha : StrictAntiOn g (Icc 0 1) := by
    intro x hx y hy hxy
    exact sub_lt_sub (mul_lt_mul_of_pos_left (sub_lt_sub_left (hm hx hy hxy) _) hν) hxy
  obtain ⟨q, hq, he⟩ := intermediate_value_Ioo' zero_le_one hg
    (show (0 : ℝ) ∈ Ioo (g 1) (g 0) by simp [g, hz, ho, hν])
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, deriv f x = contactSigmoid μ ν x / x * g x := by
    intro x hx
    rw [((hasDerivAt_contactSigmoid hμ hx ν).fun_mul ((hasDerivAt_id' x).const_sub 1)).deriv]
    dsimp [g]
    have hx₀ := hx.1
    have hx₁ := sub_pos.mpr hx.2
    field_simp
    ring
  have hqc := Ioo_subset_Icc_self hq
  refine ⟨q, hq, strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (hf.mono (Icc_subset_Icc_right hq.2.le)) ?_, strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (hf.mono (Icc_subset_Icc_left hq.1.le)) ?_, ?_⟩
  · rw [interior_Icc]
    intro x hx
    have hi : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hq.2⟩
    rw [hd x hi]
    exact mul_pos (div_pos (sigmoid_mem hμ hi ν).1 hi.1)
      (he ▸ ha (Ioo_subset_Icc_self hi) hqc hx.2)
  · rw [interior_Icc]
    intro x hx
    have hi : x ∈ Ioo (0 : ℝ) 1 := ⟨hq.1.trans hx.1, hx.2⟩
    rw [hd x hi]
    exact mul_neg_of_pos_of_neg (div_pos (sigmoid_mem hμ hi ν).1 hi.1)
      (he ▸ ha hqc (Ioo_subset_Icc_self hi) hx.1)
  · intro x hx
    rw [← ha.lt_iff_gt (Ioo_subset_Icc_self hx) hqc, ← ha.lt_iff_gt hqc (Ioo_subset_Icc_self hx),
      he, (hasDerivAt_contactSigmoid hμ hx ν).deriv]
    have hx₀ := hx.1
    have hx₁ := sub_pos.mpr hx.2
    have hs := (sigmoid_mem hμ hx ν).1
    dsimp [f, g]
    rw [sub_lt_zero, sub_pos]
    constructor <;> field_simp

/-- **Two risk-tolerator branches above a strictly raised SIS threshold.** Let $0<μ<1$,
$ν,δ>0$ and $f(x)=φ(x)(1-x)$. There is a critical prevalence $q$ in $(0,1)$ with
$β_c=δ/f(q)$ and $β_c/δ>1$. For $0<β<β_c$ there are no interior roots of $f(x)=δ/β$;
at $β_c$ only $q$ is a root. Above $β_c$ there is exactly one root on each side of $q$.
At any interior root the stability test $φ'(x)(1-x)^2<δ/β$ holds exactly above $q$ and
the reverse strict inequality holds exactly below $q$.
This is the equilibrium count and derivative test, not a dynamical bifurcation assertion.

Source: Y. Zhou, S. A. Levin and N. E. Leonard, *Active Control and Sustained Oscillations in
actSIS Epidemic Dynamics*, arXiv:2007.01424 (2020), §3, Theorem 3.1 (not read; unverified). -/
theorem tolerator_endemic_threshold (hμ : μ ∈ Ioo (0 : ℝ) 1) (hν : 0 < ν) (hδ : 0 < δ) :
    let f := fun x => contactSigmoid μ ν x * (1 - x)
    ∃ q ∈ Ioo (0 : ℝ) 1, ∃ βc : ℝ, βc = δ / f q ∧ 1 < βc / δ ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, f x = δ / βc ↔ x = q) ∧
      ∀ β : ℝ, 0 < β →
        (β < βc → ∀ x ∈ Ioo (0 : ℝ) 1, f x ≠ δ / β) ∧
        (βc < β → ∃ l ∈ Ioo 0 q, ∃ u ∈ Ioo q 1,
          ∀ x ∈ Ioo (0 : ℝ) 1, f x = δ / β ↔ x = l ∨ x = u) ∧
        ∀ x ∈ Ioo (0 : ℝ) 1, f x = δ / β →
          (deriv (contactSigmoid μ ν) x * (1 - x) ^ 2 < δ / β ↔ q < x) ∧
          (δ / β < deriv (contactSigmoid μ ν) x * (1 - x) ^ 2 ↔ x < q) := by
  intro f
  obtain ⟨q, hq, hm, ha, hd⟩ := tolerator_peak hμ hν
  have hs := sigmoid_mem hμ hq ν
  have hpos : 0 < f q := mul_pos hs.1 (sub_pos.mpr hq.2)
  have hlt : f q < 1 := (mul_lt_of_lt_one_left (sub_pos.mpr hq.2) hs.2).trans
    (sub_lt_self _ hq.1)
  have hmax : ∀ x ∈ Ioo (0 : ℝ) 1, x ≠ q → f x < f q := by
    intro x hx hne
    rcases hne.lt_or_gt with hl | hu
    · exact hm ⟨hx.1.le, hl.le⟩ ⟨hq.1.le, le_rfl⟩ hl
    · exact ha ⟨le_rfl, hq.2.le⟩ ⟨hu.le, hx.2.le⟩ hu
  have hcrit : δ / (δ / f q) = f q := by field_simp
  refine ⟨q, hq, δ / f q, rfl, (one_lt_div hδ).2 ?_, ?_, ?_⟩
  · exact (lt_div_iff₀ hpos).2 (mul_lt_of_lt_one_right hδ hlt)
  · intro x hx
    rw [hcrit]
    exact ⟨fun e => by_contra fun h => (hmax x hx h).ne e, fun e => congrArg f e⟩
  · intro β hβ
    refine ⟨?_, ?_, fun x hx he => he ▸ hd x hx⟩
    · intro h x hx he
      have hle : f x ≤ f q := le_of_not_gt fun hgt =>
        (hmax x hx (ne_of_apply_ne f hgt.ne')).not_gt hgt
      exact ((lt_div_iff₀ hβ).2 (by rw [mul_comm]; exact (lt_div_iff₀ hpos).1 h)).not_ge
        (he ▸ hle)
    · intro h
      have hy : δ / β < f q := (div_lt_iff₀ hβ).2 (by rw [mul_comm]; exact (div_lt_iff₀ hpos).1 h)
      have hc : ContinuousOn f (Icc 0 1) := by
        have hs' : ContinuousOn (contactSigmoid μ ν) (Icc 0 1) :=
          fun _ hx => (continuousAt_sigmoid hμ hν hx).continuousWithinAt
        exact hs'.mul (continuousOn_const.sub (continuousOn_id' _))
      have hz := (contactSigmoid_calibration hμ hν).2.1
      obtain ⟨l, hl, el⟩ := intermediate_value_Ioo hq.1.le (hc.mono (Icc_subset_Icc_right hq.2.le))
        (show δ / β ∈ Ioo (f 0) (f q) from ⟨by simpa [f, hz] using div_pos hδ hβ, hy⟩)
      obtain ⟨u, hu, eu⟩ := intermediate_value_Ioo' hq.2.le (hc.mono (Icc_subset_Icc_left hq.1.le))
        (show δ / β ∈ Ioo (f 1) (f q) from ⟨by simpa [f] using div_pos hδ hβ, hy⟩)
      refine ⟨l, hl, u, hu, fun x hx => ⟨fun e => ?_, ?_⟩⟩
      · rcases le_total x q with hxq | hqx
        · exact Or.inl (hm.injOn ⟨hx.1.le, hxq⟩ (Ioo_subset_Icc_self hl) (e.trans el.symm))
        · exact Or.inr (ha.injOn ⟨hqx, hx.2.le⟩ (Ioo_subset_Icc_self hu) (e.trans eu.symm))
      · rintro (rfl | rfl) <;> assumption

private theorem filter_derivative (x : Fin 2 → ℝ) (τ : ℝ) :
    HasFDerivAt (fun z : Fin 2 → ℝ => (z 0 - z 1) / τ)
      (τ⁻¹ • ((ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) -
        ContinuousLinearMap.proj 1)) x := by
  simp only [div_eq_mul_inv]
  exact ((hasFDerivAt_apply (𝕜 := ℝ) 0 x).fun_sub (hasFDerivAt_apply (𝕜 := ℝ) 1 x)).mul_const _

/-- **Disease-free stability with filtered contacts.** Let $α$ be continuous at zero, let
$τ>0$ and suppose $β α(0)<δ$. All forward solutions of the actSIS field starting sufficiently
near the origin decay exponentially to it, with a common rate and prefactor. This is conditional
on existence for all nonnegative times. For positive $δ$ the inequality is automatic for risk
tolerators, and for risk averters it reads $β<δ$. The general criterion is derived here. -/
theorem diseaseFree_stable (hc : ContinuousAt α 0) (hτ : 0 < τ) (h : β * α 0 < δ) :
    IsLocallyExponentiallyStable (actSISField β δ τ α) 0 := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![β * α 0 - δ, 0; τ⁻¹, -τ⁻¹]
  refine LinearizedStability.globalSolution_decay_of_hasFDerivAt (A := J) ?_ ?_ ?_
  · ext i
    fin_cases i <;> simp [actSISField]
  · apply hasFDerivAt_pi'.2
    intro i
    fin_cases i
    · have hx := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) (0 : Fin 2 → ℝ)
      have hy := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (0 : Fin 2 → ℝ)
      have hcont : ContinuousAt (fun z : Fin 2 → ℝ => β * α (z 1) * (1 - z 0)) 0 :=
        (continuousAt_const.mul (hc.comp (f := fun z : Fin 2 → ℝ => z 1) hy.continuousAt)).mul
          (continuousAt_const.sub hx.continuousAt)
      have ht := (Asymptotics.isLittleO_one_iff ℝ).2
        (tendsto_sub_nhds_zero_iff.mpr hcont.tendsto)
      have ho := ht.smul_isBigO hx.isBigO_sub
      rw [hasFDerivAt_iff_isLittleO]
      apply ho.congr
      · intro z
        simp [actSISField, J, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
        ring
      · intro z
        simp
    · change HasFDerivAt (fun z : Fin 2 → ℝ => (z 0 - z 1) / τ) _ _
      convert filter_derivative (0 : Fin 2 → ℝ) τ using 1
      ext v
      simp [J, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
      ring
  · rw [isHurwitz_iff_trace_neg_and_det_pos]
    simp only [J, Matrix.trace_fin_two_of, Matrix.det_fin_two_of, zero_mul, sub_zero]
    exact ⟨add_neg (sub_neg.mpr h) (neg_neg_of_pos (inv_pos.mpr hτ)),
      mul_pos_of_neg_of_neg (sub_neg.mpr h) (neg_neg_of_pos (inv_pos.mpr hτ))⟩

/-- **Disease-free stability for both actSIS responses.** For $0<μ<1$ and positive $ν,δ,τ$,
nearby forward solutions decay exponentially to the origin for every $β$ for tolerators and
for $β<δ$ for averters. Neither assertion includes forward existence.

Source: Y. Zhou, S. A. Levin and N. E. Leonard, *Active Control and Sustained Oscillations in
actSIS Epidemic Dynamics*, arXiv:2007.01424 (2020), §3, Theorems 3.1–3.2 (not read; unverified). -/
theorem sigmoid_diseaseFree_stability (hμ : μ ∈ Ioo (0 : ℝ) 1) (hν : 0 < ν)
    (hδ : 0 < δ) (hτ : 0 < τ) (β : ℝ) :
    IsLocallyExponentiallyStable (actSISField β δ τ (contactSigmoid μ ν)) 0 ∧
      (β < δ → IsLocallyExponentiallyStable
        (actSISField β δ τ (fun x => 1 - contactSigmoid μ ν x)) 0) := by
  have hc := continuousAt_sigmoid hμ hν (left_mem_Icc.mpr zero_le_one)
  have hz := (contactSigmoid_calibration hμ hν).2.1
  exact ⟨diseaseFree_stable hc hτ (by simpa [hz] using hδ), fun h =>
    diseaseFree_stable (continuousAt_const.sub hc) hτ (by simpa [hz] using h)⟩

/-- **Endemic linearization matrix for actSIS.** For real rates $β,δ$, filter time $τ$,
contact law $α$ and prevalence $p$, the rows are $(-δp/(1-p),β α'(p)(1-p)p)$ and
$(1/τ,-1/τ)$. This formula uses zero for division by zero and for an undefined derivative;
it represents the Jacobian at a differentiable interior endemic equilibrium. -/
def endemicJacobian (β δ τ : ℝ) (α : ℝ → ℝ) (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(δ * p / (1 - p)), β * deriv α p * (1 - p) * p; τ⁻¹, -τ⁻¹]

/-- **Jacobian at an actSIS endemic state.** For $β≠0$, $0<p<1$, $α$ differentiable at $p$
and $α(p)(1-p)=δ/β$, the derivative of the vector field at $(p,p)$ is the endemic
linearization matrix, derived here. This includes the zero filter-time convention. -/
theorem hasFDerivAt_actSISField (hβ : β ≠ 0) (hp : p ∈ Ioo (0 : ℝ) 1)
    (ha : DifferentiableAt ℝ α p) (he : α p * (1 - p) = δ / β) (τ : ℝ) :
    HasFDerivAt (actSISField β δ τ α)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (endemicJacobian β δ τ α p))) ![p, p] := by
  have hx := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) (![p, p] : Fin 2 → ℝ)
  have hy := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (![p, p] : Fin 2 → ℝ)
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · have hc : HasFDerivAt (fun z : Fin 2 → ℝ => α (z 1)) _ (![p, p] : Fin 2 → ℝ) :=
      ha.hasDerivAt.comp_hasFDerivAt (![p, p] : Fin 2 → ℝ) hy
    change HasFDerivAt (fun z : Fin 2 → ℝ => β * α (z 1) * (1 - z 0) * z 0 - δ * z 0) _ _
    convert (((hc.const_mul β).fun_mul (hx.const_sub 1)).fun_mul hx).fun_sub (hx.const_mul δ)
      using 1
    ext v
    have ht := sub_pos.mpr hp.2
    rw [← (eq_div_iff hβ).1 he]
    simp [endemicJacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    field_simp
    ring
  · change HasFDerivAt (fun z : Fin 2 → ℝ => (z 0 - z 1) / τ) _ _
    convert filter_derivative ![p, p] τ using 1
    ext v
    simp [endemicJacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    ring

/-- **Endemic stability test for actSIS.** Let $β,δ,τ>0$ and $0<p<1$, with $α$ differentiable
at $p$ and $α(p)(1-p)=δ/β$. The Jacobian is Hurwitz exactly when $α'(p)(1-p)^2<δ/β$.
Under this inequality all forward solutions starting sufficiently close to $(p,p)$ converge
exponentially to it, with a common rate and prefactor. Existence is not asserted. This general
form of the contact-slope test is derived here. -/
theorem endemic_stability_test (hβ : 0 < β) (hδ : 0 < δ) (hτ : 0 < τ)
    (hp : p ∈ Ioo (0 : ℝ) 1) (ha : DifferentiableAt ℝ α p) (he : α p * (1 - p) = δ / β) :
    ((endemicJacobian β δ τ α p).IsHurwitz ↔ deriv α p * (1 - p) ^ 2 < δ / β) ∧
      (deriv α p * (1 - p) ^ 2 < δ / β →
        IsLocallyExponentiallyStable (actSISField β δ τ α) ![p, p]) := by
  have hx := hp.1
  have ht := sub_pos.mpr hp.2
  have hi : (endemicJacobian β δ τ α p).IsHurwitz ↔ deriv α p * (1 - p) ^ 2 < δ / β := by
    rw [isHurwitz_iff_trace_neg_and_det_pos, endemicJacobian, Matrix.trace_fin_two_of,
      Matrix.det_fin_two_of, and_iff_right (add_neg (neg_neg_of_pos (by positivity))
        (neg_neg_of_pos (inv_pos.mpr hτ)))]
    rw [sub_pos]
    field_simp
  exact ⟨hi, fun h => LinearizedStability.globalSolution_decay_of_hasFDerivAt
    ((actSISField_eq_zero_iff hβ.ne' hτ.ne').2 ⟨rfl, Or.inr he⟩)
    (hasFDerivAt_actSISField hβ.ne' hp ha he τ) (hi.2 h)⟩

/-- **Risk-tolerator stability and saddle tests.** For $β,δ,τ>0$, $0<μ,p<1$ and real $ν$,
suppose $φ(p)(1-p)=δ/β$. If $φ'(p)(1-p)^2<δ/β$, nearby forward solutions decay exponentially
to $(p,p)$, conditional on forward existence. The reverse strict inequality holds exactly
when the linearization is a saddle. These slope criteria are derived here. -/
theorem tolerator_endemic_stability (hμ : μ ∈ Ioo (0 : ℝ) 1) (hβ : 0 < β) (hδ : 0 < δ)
    (hτ : 0 < τ) (hp : p ∈ Ioo (0 : ℝ) 1) (he : contactSigmoid μ ν p * (1 - p) = δ / β) :
    let J := endemicJacobian β δ τ (contactSigmoid μ ν) p
    (deriv (contactSigmoid μ ν) p * (1 - p) ^ 2 < δ / β →
      IsLocallyExponentiallyStable (actSISField β δ τ (contactSigmoid μ ν)) ![p, p]) ∧
    (linearType J.trace J.det = .saddle ↔ δ / β < deriv (contactSigmoid μ ν) p * (1 - p) ^ 2) := by
  intro J
  refine ⟨(endemic_stability_test hβ hδ hτ hp
    (hasDerivAt_contactSigmoid hμ hp ν).differentiableAt he).2, ?_⟩
  have hx := hp.1
  have ht := sub_pos.mpr hp.2
  unfold J
  rw [linearType_eq_saddle_iff, endemicJacobian, Matrix.det_fin_two_of, sub_neg]
  field_simp

/-- **Risk-averter stability and the linear focus criterion.** For $β,δ,τ,ν>0$, $0<μ,p<1$
and $(1-φ(p))(1-p)=δ/β$, all nearby forward solutions for $α=1-φ$ decay exponentially to
$(p,p)$, conditional on forward existence. Put $a=δp/(1-p)$, $b=(1-p)φ'(p)/(1-φ(p))$ and
$c=1/τ$. The linearization is a stable focus exactly when $b>(a-c)^2/(4ac)$. This classifies
the linearization, without asserting overshoot for nonlinear trajectories.

Source: Y. Zhou, S. A. Levin and N. E. Leonard, *Active Control and Sustained Oscillations in
actSIS Epidemic Dynamics*, arXiv:2007.01424 (2020), §3, Theorem 3.2 (not read; unverified). -/
theorem averter_endemic_stability (hμ : μ ∈ Ioo (0 : ℝ) 1) (hν : 0 < ν)
    (hβ : 0 < β) (hδ : 0 < δ) (hτ : 0 < τ) (hp : p ∈ Ioo (0 : ℝ) 1)
    (he : (1 - contactSigmoid μ ν p) * (1 - p) = δ / β) :
    let α := fun x => 1 - contactSigmoid μ ν x
    let J := endemicJacobian β δ τ α p
    let a := δ * p / (1 - p)
    let b := (1 - p) / (1 - contactSigmoid μ ν p) * deriv (contactSigmoid μ ν) p
    let c := τ⁻¹
    IsLocallyExponentiallyStable (actSISField β δ τ α) ![p, p] ∧
      (linearType J.trace J.det = .stableFocus ↔ (a - c) ^ 2 / (4 * a * c) < b) := by
  intro α J a b c
  have hx := hp.1
  have ht := sub_pos.mpr hp.2
  have hs := sigmoid_mem hμ hp ν
  have hk := sub_pos.mpr hs.2
  have hd := hasDerivAt_contactSigmoid hμ hp ν
  have ha : HasDerivAt α (0 - deriv (contactSigmoid μ ν) p) p := by
    rw [hd.deriv]
    simpa using hd.const_sub 1
  have hneg : deriv α p < 0 := by
    rw [ha.deriv, hd.deriv, sub_neg]
    exact div_pos (mul_pos (mul_pos hν hs.1) hk) (mul_pos hx ht)
  have hlt := (mul_neg_of_neg_of_pos hneg (pow_pos ht 2)).trans (div_pos hδ hβ)
  have hr := endemic_stability_test hβ hδ hτ hp ha.differentiableAt he
  refine ⟨hr.2 hlt, ?_⟩
  have hi : J.trace < 0 ∧ 0 < J.det := (isHurwitz_iff_trace_neg_and_det_pos J).1 (hr.1.2 hlt)
  have htr : J.trace = -a - c := by rw [Matrix.trace_fin_two]; rfl
  have hdet : J.det = a * c * (1 + b) := by
    dsimp [J, endemicJacobian, a, b, c]
    rw [Matrix.det_fin_two_of, ha.deriv, ← (eq_div_iff hβ.ne').1 he]
    field_simp
    ring
  rw [linearType_eq_stableFocus_iff, and_iff_right hi.2, and_iff_right hi.1, htr, hdet,
    div_lt_iff₀ (show 0 < 4 * a * c by dsimp [a, c]; positivity)]
  constructor <;> intro h <;> linarith

end MathlibExt.Biology.Epidemiology.ActSIS
