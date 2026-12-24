/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import MathlibExt.Analysis.ODE.SteadyCableTransfer

/-!
# The Stole–Zwiebel wage equation and its Cobb–Douglas solution

A firm bargains with each of its workers over the marginal surplus, as in Stole and Zwiebel's
intra-firm bargaining. Elsby and Michaels write the bargained wage schedule as the solution of a
differential equation in employment, with a boundary condition on the wage bill. This module
defines that equation and, for Cobb–Douglas production $F(n) = n^\alpha$ with $\alpha \in (0, 1]$,
gives its solution in closed form and proves that it is the only one.

## Main definitions

* `MathlibExt.Economics.StoleZwiebelWageWanted.stoleZwiebelWageEquation`: the Stole–Zwiebel wage
  equation with its boundary condition.

## Main results

* `Domains.Economics.StoleZwiebelWage.stoleZwiebelWage_cobbDouglas`: with $F(n) = n^\alpha$, the
  closed-form schedule solves the equation and satisfies the boundary condition, and every
  differentiable solution with the boundary condition equals it.

## References

* M. W. L. Elsby and R. Michaels, "Marginal jobs, heterogeneous firms, and unemployment flows",
  *American Economic Journal: Macroeconomics* 5(1):1–48, 2013,
  <https://doi.org/10.1257/mac.5.1.1>, read in the peer-reviewed version in the University of
  Edinburgh repository: Section I.B, equations (9) and (10) and footnote 16.
-/

@[expose] public section

namespace MathlibExt.Economics.StoleZwiebelWageWanted

open Filter
open scoped Topology

/-- Notation for the firm's output `p * x * F n` at employment `n`: the aggregate
state `p` times idiosyncratic productivity `x` times the production function `F`. -/
def firmOutput (p x : ℝ) (F : ℝ → ℝ) (n : ℝ) : ℝ :=
  p * x * F n

/-- The wage-bill boundary condition: the wage bill `w n * n` tends to `0` as
employment `n` tends to `0` from above. This is the second conjunct of the
characterization in `stoleZwiebelWageEquation`. -/
def satisfiesWageBillBoundary (w : ℝ → ℝ) : Prop :=
  Tendsto (fun n => w n * n) (𝓝[>] 0) (𝓝 0)

/-- **Stole–Zwiebel wage equation.** A firm with `n > 0` workers, aggregate state `p > 0`
and idiosyncratic productivity `x > 0` produces `p * x * F n`, where the production
function `F` is twice differentiable with `F' > 0` and `F'' ≤ 0`. Vacancies cost `c ≥ 0`
each and are filled with probability `q ∈ (0, 1)`; unemployed workers find a job with
probability `f ∈ [0, 1]` and have flow value `b`; the discount factor is `β ∈ (0, 1)`
and workers' bargaining power is `η ∈ (0, 1]`. A differentiable wage schedule `w`, for
given `(p, x)`, solves the equation when
`w n = η * (p * x * F' n - w' n * n + β * f * c / q) + (1 - η) * b` for all `n > 0`
together with the wage-bill boundary condition `lim_{n → 0+} w n * n = 0`.

`F` and `w` are total functions on `ℝ` with every regularity and sign condition imposed
on `(0, ∞)`; under the differentiability hypotheses `deriv` is the ordinary derivative
there, and `q > 0` makes `c / q` ordinary division.

Source: M. W. L. Elsby and R. Michaels, "Marginal jobs, heterogeneous firms, and
unemployment flows", American Economic Journal: Macroeconomics 5(1):1–48, 2013,
https://doi.org/10.1257/mac.5.1.1 (version read: the peer-reviewed version in the
University of Edinburgh repository,
https://www.pure.ed.ac.uk/ws/portalfiles/portal/8518753/ELSBY_2013_Marginal_jobs_heterogeneous_firms_and_unemployment_flows.pdf):
Section I (the firm's problem and Stole–Zwiebel bargaining), equation (9) and footnote 16
(the boundary condition). The source derives equation (9) from the bargaining problem in
its Proposition 1, under its Assumption 1 on the class of wage bargains and using its
Proposition 2, whose proof is in an online appendix; that derivation is not stated here. -/
def stoleZwiebelWageEquation
    (p x c q f b β η : ℝ) (F w : ℝ → ℝ)
    (hp : 0 < p) (hx : 0 < x)
    (hF_diff : DifferentiableOn ℝ F (Set.Ioi 0) ∧
      DifferentiableOn ℝ (deriv F) (Set.Ioi 0))
    (hF_pos : ∀ n ∈ Set.Ioi 0, 0 < deriv F n)
    (hF_conc : ∀ n ∈ Set.Ioi 0, deriv (deriv F) n ≤ 0)
    (hc : 0 ≤ c) (hq : q ∈ Set.Ioo 0 1) (hf : f ∈ Set.Icc 0 1)
    (hβ : β ∈ Set.Ioo 0 1) (hη : η ∈ Set.Ioc 0 1)
    (hw : DifferentiableOn ℝ w (Set.Ioi 0)) :
    { solves : Prop // solves ↔
      (∀ n ∈ Set.Ioi 0,
        w n = η * (p * x * deriv F n - deriv w n * n + β * f * c / q) +
          (1 - η) * b) ∧ satisfiesWageBillBoundary w } :=
  have _ := hp
  have _ := hx
  have _ := hF_diff
  have _ := hF_pos
  have _ := hF_conc
  have _ := hc
  have _ := hq
  have _ := hf
  have _ := hβ
  have _ := hη
  have _ := hw
  ⟨_, Iff.rfl⟩
end MathlibExt.Economics.StoleZwiebelWageWanted

namespace Domains.Economics.StoleZwiebelWage

open Filter Set
open scoped Topology
open MathlibExt.Economics.StoleZwiebelWageWanted

-- The power function `n ↦ n ^ r` has derivative `r * n ^ (r - 1)` at every `n > 0`.
private lemma hasDerivAt_rpow {r n : ℝ} (hn : 0 < n) :
    HasDerivAt (fun m : ℝ => m ^ r) (r * n ^ (r - 1)) n :=
  Real.hasDerivAt_rpow_const (Or.inl hn.ne')

-- `n ^ (r - 1) * n = n ^ r` for `n > 0`.
private lemma rpow_sub_one_mul {r n : ℝ} (hn : 0 < n) : n ^ (r - 1) * n = n ^ r := by
  rw [Real.rpow_sub_one hn.ne', div_mul_cancel₀ _ hn.ne']

/-- **Closed-form Stole–Zwiebel wage with Cobb–Douglas production.** Take the Stole–Zwiebel wage
equation for aggregate state $p > 0$, idiosyncratic productivity $x > 0$, vacancy cost $c \ge 0$,
vacancy-filling probability $q \in (0, 1)$, job-finding probability $f \in [0, 1]$, flow value of
unemployment $b$, discount factor $\beta \in (0, 1)$ and workers' bargaining power
$\eta \in (0, 1]$, with the Cobb–Douglas production function $F(n) = n^\alpha$,
$\alpha \in (0, 1]$. Then $F$ is twice differentiable on $(0, \infty)$ with $F' > 0$ and
$F'' \le 0$ there, and the wage schedule
$w^*(n) = \eta\,\bigl(p x \alpha\, n^{\alpha - 1}/(1 - \eta (1 - \alpha)) + \beta f c/q\bigr)
+ (1 - \eta)\, b$
is differentiable on $(0, \infty)$, solves the equation and satisfies the boundary condition
$\lim_{n \to 0^+} w^*(n)\, n = 0$. Every wage schedule $w$ that is differentiable on
$(0, \infty)$, solves the equation and satisfies the boundary condition equals $w^*$ on
$(0, \infty)$.

Source: M. W. L. Elsby and R. Michaels, "Marginal jobs, heterogeneous firms, and unemployment
flows", American Economic Journal: Macroeconomics 5(1):1–48, 2013,
https://doi.org/10.1257/mac.5.1.1, in the numbering of the peer-reviewed version in the
University of Edinburgh repository (the version read): equation (10), p. 10, the solution of
the wage equation (9) for $F(n) = n^\alpha$ with $\alpha \le 1$, with footnote 16, p. 10, which
fixes the constant of integration by the boundary condition (Section I.B). The conditions on
$F$, the check that the schedule solves the equation and the uniqueness argument are derived
here. -/
theorem stoleZwiebelWage_cobbDouglas (p x c q f b β η α : ℝ) (hp : 0 < p) (hx : 0 < x)
    (hc : 0 ≤ c) (hq : q ∈ Ioo 0 1) (hf : f ∈ Icc 0 1) (hβ : β ∈ Ioo 0 1)
    (hη : η ∈ Ioc 0 1) (hα : α ∈ Ioc 0 1) :
    let F : ℝ → ℝ := fun n => n ^ α
    let wstar : ℝ → ℝ := fun n =>
      η * (p * x * α * n ^ (α - 1) / (1 - η * (1 - α)) + β * f * c / q) + (1 - η) * b
    ∃ (hF_diff : DifferentiableOn ℝ F (Ioi 0) ∧ DifferentiableOn ℝ (deriv F) (Ioi 0))
      (hF_pos : ∀ n ∈ Ioi 0, 0 < deriv F n) (hF_conc : ∀ n ∈ Ioi 0, deriv (deriv F) n ≤ 0)
      (hwstar : DifferentiableOn ℝ wstar (Ioi 0)),
      (stoleZwiebelWageEquation p x c q f b β η F wstar hp hx hF_diff hF_pos hF_conc hc hq hf
        hβ hη hwstar).1 ∧
      ∀ (w : ℝ → ℝ) (hw : DifferentiableOn ℝ w (Ioi 0)),
        (stoleZwiebelWageEquation p x c q f b β η F w hp hx hF_diff hF_pos hF_conc hc hq hf
          hβ hη hw).1 → EqOn w wstar (Ioi 0) := by
  intro F wstar
  obtain ⟨hα0, hα1⟩ := hα
  obtain ⟨hη0, hη1⟩ := id hη
  have hD : 0 < 1 - η * (1 - α) := by nlinarith
  have hD' : 1 - η * (1 - α) ≠ 0 := hD.ne'
  have hq0 : q ≠ 0 := hq.1.ne'
  -- Derivatives of `F` and of its derivative on `(0, ∞)`.
  have hFd : ∀ n ∈ Ioi (0 : ℝ), HasDerivAt F (α * n ^ (α - 1)) n := fun n hn => hasDerivAt_rpow hn
  have hderivF : ∀ n ∈ Ioi (0 : ℝ), deriv F n = α * n ^ (α - 1) := fun n hn => (hFd n hn).deriv
  have hderivF_ev : ∀ n ∈ Ioi (0 : ℝ), deriv F =ᶠ[𝓝 n] fun m => α * m ^ (α - 1) := fun n hn =>
    eventually_of_mem (Ioi_mem_nhds hn) fun m hm => hderivF m hm
  have hF'd : ∀ n ∈ Ioi (0 : ℝ),
      HasDerivAt (fun m : ℝ => α * m ^ (α - 1)) (α * ((α - 1) * n ^ (α - 1 - 1))) n :=
    fun n hn => (hasDerivAt_rpow hn).const_mul α
  -- The derivative of the candidate schedule.
  have hwd : ∀ n ∈ Ioi (0 : ℝ), HasDerivAt wstar
      (η * (p * x * α * ((α - 1) * n ^ (α - 1 - 1)) / (1 - η * (1 - α)))) n := by
    intro n hn
    exact ((((hasDerivAt_rpow (r := α - 1) hn).const_mul (p * x * α)).div_const
      (1 - η * (1 - α))).add_const (β * f * c / q)).const_mul η |>.add_const ((1 - η) * b)
  have hF_diff : DifferentiableOn ℝ F (Ioi 0) ∧ DifferentiableOn ℝ (deriv F) (Ioi 0) :=
    ⟨fun n hn => (hFd n hn).differentiableAt.differentiableWithinAt, fun n hn =>
      ((hF'd n hn).differentiableAt.congr_of_eventuallyEq (hderivF_ev n hn)).differentiableWithinAt⟩
  have hF_pos : ∀ n ∈ Ioi (0 : ℝ), 0 < deriv F n := fun n hn => by
    rw [hderivF n hn]
    exact mul_pos hα0 (Real.rpow_pos_of_pos hn _)
  have hF_conc : ∀ n ∈ Ioi (0 : ℝ), deriv (deriv F) n ≤ 0 := fun n hn => by
    rw [(hderivF_ev n hn).deriv_eq, (hF'd n hn).deriv]
    have := Real.rpow_pos_of_pos (show (0 : ℝ) < n from hn) (α - 1 - 1)
    have : (α - 1) * n ^ (α - 1 - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) this.le
    exact mul_nonpos_of_nonneg_of_nonpos hα0.le this
  have hwstar : DifferentiableOn ℝ wstar (Ioi 0) := fun n hn =>
    (hwd n hn).differentiableAt.differentiableWithinAt
  -- The candidate solves the equation.
  have hsolve : ∀ n ∈ Ioi (0 : ℝ), wstar n =
      η * (p * x * deriv F n - deriv wstar n * n + β * f * c / q) + (1 - η) * b := by
    intro n hn
    rw [hderivF n hn, (hwd n hn).deriv]
    have hn' : (0 : ℝ) < n := hn
    have hpow : n ^ (α - 1 - 1) * n = n ^ (α - 1) := rpow_sub_one_mul hn'
    simp only [wstar]
    have key : η * (p * x * α * ((α - 1) * n ^ (α - 1 - 1)) / (1 - η * (1 - α))) * n =
        η * p * x * α * (α - 1) * n ^ (α - 1) / (1 - η * (1 - α)) := by
      rw [← hpow]; ring
    rw [key]
    field_simp
    ring
  -- The candidate satisfies the boundary condition.
  have hbound : satisfiesWageBillBoundary wstar := by
    have hcont : ContinuousAt (fun n : ℝ =>
        η * p * x * α / (1 - η * (1 - α)) * n ^ α + (η * (β * f * c / q) + (1 - η) * b) * n) 0 :=
      ((continuousAt_const.mul (Real.continuousAt_rpow_const 0 α (Or.inr hα0.le))).add
        (continuousAt_const.mul continuousAt_id))
    have hlim : Tendsto (fun n : ℝ =>
        η * p * x * α / (1 - η * (1 - α)) * n ^ α + (η * (β * f * c / q) + (1 - η) * b) * n)
        (𝓝[>] 0) (𝓝 0) := by
      have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [Real.zero_rpow hα0.ne'] using this
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with n hn
    have hpow : n ^ (α - 1) * n = n ^ α := rpow_sub_one_mul hn
    simp only [wstar]
    rw [← hpow]
    field_simp
    ring
  refine ⟨hF_diff, hF_pos, hF_conc, hwstar, ?_, ?_⟩
  · exact (stoleZwiebelWageEquation p x c q f b β η F wstar hp hx hF_diff hF_pos hF_conc hc hq hf
      hβ hη hwstar).2.mpr ⟨hsolve, hbound⟩
  · intro w hw hsol
    obtain ⟨hweq, hwb⟩ := (stoleZwiebelWageEquation p x c q f b β η F w hp hx hF_diff hF_pos
      hF_conc hc hq hf hβ hη hw).2.mp hsol
    -- The difference `d = w - wstar` satisfies `d n + η n d' n = 0` on `(0, ∞)`.
    set d : ℝ → ℝ := fun n => w n - wstar n with hd_def
    have hdd : ∀ n ∈ Ioi (0 : ℝ), HasDerivAt d (deriv w n - deriv wstar n) n := fun n hn =>
      ((hw.differentiableAt (Ioi_mem_nhds hn)).hasDerivAt).sub
        (hwstar.differentiableAt (Ioi_mem_nhds hn)).hasDerivAt
    have hode : ∀ n ∈ Ioi (0 : ℝ), d n + η * n * (deriv w n - deriv wstar n) = 0 := by
      intro n hn
      have h1 := hweq n hn
      have h2 := hsolve n hn
      simp only [hd_def]
      linear_combination h1 - h2
    -- So `g n = n ^ (1 / η) * d n` has derivative `0` on `(0, ∞)`.
    set g : ℝ → ℝ := fun n => n ^ (1 / η) * d n with hg_def
    have hgd : ∀ n ∈ Ioi (0 : ℝ), HasDerivAt g 0 n := by
      intro n hn
      have hn' : (0 : ℝ) < n := hn
      have h := (hasDerivAt_rpow (r := 1 / η) hn').mul (hdd n hn)
      convert h using 1
      have hpow : n ^ (1 / η - 1) * n = n ^ (1 / η) := rpow_sub_one_mul hn'
      rw [← hpow]
      have hode' := hode n hn
      generalize n ^ (1 / η - 1) = t
      generalize d n = dn at hode' ⊢
      generalize deriv w n - deriv wstar n = dw at hode' ⊢
      have hdn : dn = -(η * n * dw) := by linarith
      rw [hdn]
      field_simp
      ring
    -- `g` is constant on `(0, ∞)`.
    have hgconst : ∀ n ∈ Ioi (0 : ℝ), g n = g 1 := by
      intro n hn
      have hn' : (0 : ℝ) < n := hn
      have hmin : 0 < min n 1 := lt_min hn' one_pos
      have hderiv : ∀ y ∈ Icc (min n 1) (max n 1),
          HasDerivWithinAt g 0 (Icc (min n 1) (max n 1)) y :=
        fun y hy => (hgd y (lt_of_lt_of_le hmin hy.1)).hasDerivWithinAt
      have h1 := MathlibExt.Biology.Biophysics.MembraneCable.eq_of_hasDerivWithinAt_zero hderiv n
        ⟨min_le_left _ _, le_max_left _ _⟩
      have h2 := MathlibExt.Biology.Biophysics.MembraneCable.eq_of_hasDerivWithinAt_zero hderiv 1
        ⟨min_le_right _ _, le_max_right _ _⟩
      rw [h1, h2]
    -- The wage bill of `d` tends to `0`, but is at least `|g 1|` in absolute value near `0`.
    have hdlim : Tendsto (fun n => |d n * n|) (𝓝[>] 0) (𝓝 0) := by
      have h := hwb.sub hbound
      simp only [sub_zero] at h
      have h' : Tendsto (fun n => d n * n) (𝓝[>] 0) (𝓝 0) := by
        refine h.congr' (Eventually.of_forall fun n => ?_)
        simp only [hd_def]
        ring
      simpa using h'.abs
    have hK : |g 1| ≤ 0 := by
      refine ge_of_tendsto hdlim ?_
      filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with n hn
      obtain ⟨hn0, hn1⟩ := hn
      have hg := hgconst n hn0
      have hpow_pos : 0 < n ^ (1 / η) := Real.rpow_pos_of_pos hn0 _
      have hle : n ^ (1 / η) ≤ n := Real.rpow_le_self_of_le_one hn0.le hn1
        (by rw [le_div_iff₀ hη0]; linarith)
      have : |g 1| = n ^ (1 / η) * |d n| := by
        rw [← hg]; simp only [hg_def, abs_mul, abs_of_pos hpow_pos]
      rw [this, abs_mul, abs_of_pos hn0]
      calc n ^ (1 / η) * |d n| ≤ n * |d n| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        _ = |d n| * n := mul_comm _ _
    have hK0 : g 1 = 0 := abs_nonpos_iff.mp hK
    intro n hn
    have hn' : (0 : ℝ) < n := hn
    have hg := hgconst n hn
    rw [hK0] at hg
    have hpow_pos : 0 < n ^ (1 / η) := Real.rpow_pos_of_pos hn' _
    have hdn : d n = 0 := by
      have : n ^ (1 / η) * d n = 0 := hg
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hpow_pos.ne'
      · exact h
    simpa [hd_def, sub_eq_zero] using hdn

end Domains.Economics.StoleZwiebelWage
