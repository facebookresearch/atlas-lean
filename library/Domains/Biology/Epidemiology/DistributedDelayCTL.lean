/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.DistributedDelayLinear
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equilibria of the distributed-delay CTL model

The two reproduction numbers are strictly ordered. The infection-free state is always a
constant solution. The two infected states have their indicated positive components exactly
above their respective thresholds. These are the equilibrium assertions only, not positivity
or ultimate boundedness for general histories.

Source: [Yukihiko Nakata, *Global dynamics of cell mediated immunity in viral infection models
with distributed delays* (Section 2) (not read; unverified)][nakata2010distributed].
-/

public section

open Set
open MathlibExt.Analysis.ODE.DistributedDelayLinear (IsDelayKernel)

namespace Domains.Biology.Epidemiology.DistributedDelayCTL

/-- **Parameters of the distributed-delay CTL model.** The positive real rates are recruitment
$s$, target-cell loss $d$, infection $k$, effective infection $k_d \le k$, infected-cell loss
$\delta$, CTL killing $p$, virus clearance $\mu$, CTL proliferation $q$ and CTL loss $b$.
The burst size $N$ and effective burst size $N_d \le N$ are positive. For infection and virus
production respectively, the horizons $h_1,h_2$ are positive and each kernel $f_i$ is
nonnegative and integrable on $[0,h_i]$ with integral one.

Source: [Yukihiko Nakata, *Global dynamics of cell mediated immunity in viral infection models
with distributed delays* (Section 2) (not read; unverified)][nakata2010distributed]. -/
structure CTLParameters where
  /-- Recruitment rate of uninfected cells. -/
  s : ℝ
  /-- Loss rate of uninfected cells. -/
  d : ℝ
  /-- Infection rate before accounting for the delay. -/
  k : ℝ
  /-- Effective infection rate after the delay. -/
  kd : ℝ
  /-- Loss rate of infected cells in the absence of CTLs. -/
  δ : ℝ
  /-- CTL killing coefficient. -/
  p : ℝ
  /-- Burst size before accounting for the delay. -/
  N : ℝ
  /-- Effective burst size after the delay. -/
  Nd : ℝ
  /-- Virus clearance rate. -/
  μ : ℝ
  /-- CTL proliferation coefficient. -/
  q : ℝ
  /-- CTL loss rate. -/
  b : ℝ
  /-- Infection delay horizon. -/
  h₁ : ℝ
  /-- Production delay horizon. -/
  h₂ : ℝ
  /-- Infection delay density. -/
  f₁ : ℝ → ℝ
  /-- Production delay density. -/
  f₂ : ℝ → ℝ
  s_pos : 0 < s
  d_pos : 0 < d
  k_pos : 0 < k
  kd_pos : 0 < kd
  kd_le : kd ≤ k
  δ_pos : 0 < δ
  p_pos : 0 < p
  N_pos : 0 < N
  Nd_pos : 0 < Nd
  Nd_le : Nd ≤ N
  μ_pos : 0 < μ
  q_pos : 0 < q
  b_pos : 0 < b
  h₁_pos : 0 < h₁
  h₂_pos : 0 < h₂
  infection : IsDelayKernel h₁ f₁
  production : IsDelayKernel h₂ f₂

namespace CTLParameters

variable (P : CTLParameters)

/-- **Solutions of the distributed-delay CTL model.** Write $u=(x,y,v,z)$ for uninfected and
infected cells, virus and CTLs. The path is continuous from $-\max(h_1,h_2)$ onwards and
nonnegative up to time zero on this interval. Only $z(0)$ matters for the CTL history, which
can be extended constantly to negative times. With the positive model parameters and normalized
kernels, for $t\ge 0$ (right derivative at zero) the equations are

$$
\begin{aligned}
x' &= s-dx-kxv,\\
y' &= k_d\int_0^{h_1} f_1(a)x(t-a)v(t-a)\,da-\delta y-pyz,\\
v' &= N_d\delta\int_0^{h_2} f_2(a)y(t-a)\,da-\mu v,\\
z' &= qyz-bz.
\end{aligned}
$$

Source: [Yukihiko Nakata, *Global dynamics of cell mediated immunity in viral infection models
with distributed delays* (Section 2) (not read; unverified)][nakata2010distributed]. -/
def IsCTLSolution (u : ℝ → ℝ × ℝ × ℝ × ℝ) : Prop :=
  ContinuousOn u (Ici (-max P.h₁ P.h₂)) ∧
  (∀ t ∈ Icc (-max P.h₁ P.h₂) 0, 0 ≤ u t) ∧
  ∀ t ≥ 0, HasDerivWithinAt u
    (P.s - P.d * (u t).1 - P.k * (u t).1 * (u t).2.2.1,
     P.kd * (∫ a in 0..P.h₁, P.f₁ a * ((u (t - a)).1 * (u (t - a)).2.2.1)) -
       P.δ * (u t).2.1 - P.p * (u t).2.1 * (u t).2.2.2,
     P.Nd * P.δ * (∫ a in 0..P.h₂, P.f₂ a * (u (t - a)).2.1) - P.μ * (u t).2.2.1,
     P.q * (u t).2.1 * (u t).2.2.2 - P.b * (u t).2.2.2) (Ici 0) t

/-- **Constant solutions and CTL balance equations.** For positive model parameters and
normalized delay kernels, a real quadruple $(x,y,v,z)$ gives a constant solution exactly when
all four entries are nonnegative and $s=dx+kxv$, $k_dxv=\delta y+pyz$, $N_d\delta y=\mu v$
and $qyz=bz$. Derived here. -/
theorem constantSolution_iff (x y v z : ℝ) :
    P.IsCTLSolution (fun _ => (x, y, v, z)) ↔
      (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ v ∧ 0 ≤ z) ∧
      P.s - P.d * x - P.k * x * v = 0 ∧ P.kd * (x * v) - P.δ * y - P.p * y * z = 0 ∧
      P.Nd * P.δ * y - P.μ * v = 0 ∧ P.q * y * z - P.b * z = 0 := by
  simp only [IsCTLSolution, intervalIntegral.integral_mul_const, P.infection.integral_eq_one,
    P.production.integral_eq_one, one_mul]
  constructor
  · rintro ⟨_, h, hd⟩
    have h₀ : -max P.h₁ P.h₂ ≤ 0 := neg_nonpos.mpr (P.h₁_pos.le.trans (le_max_left ..))
    refine ⟨h 0 ⟨h₀, le_rfl⟩, ?_⟩
    have he := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (hd 0 le_rfl)
      (hasDerivWithinAt_const _ _ (x, y, v, z))
    simpa [Prod.ext_iff] using he
  · rintro ⟨h, hx, hy, hv, hz⟩
    refine ⟨continuousOn_const, fun _ _ => h, fun t _ => ?_⟩
    rw [hx, hy, hv, hz]
    exact hasDerivWithinAt_const _ _ _

/-- **Viral reproduction number with distributed delays.** For positive model parameters,
$R_0=s k_d N_d/(d\mu)$.

Source: [Yukihiko Nakata, *Global dynamics of cell mediated immunity in viral infection models
with distributed delays* (Section 2) (not read; unverified)][nakata2010distributed]. -/
noncomputable def viralNumber : ℝ := P.s * P.kd * P.Nd / (P.d * P.μ)

/-- **CTL reproduction number with distributed delays.** For positive model parameters,
$R_1=s/(d\mu/(k_d N_d)+(k/k_d)(\delta b/q))$.

Source: [Yukihiko Nakata, *Global dynamics of cell mediated immunity in viral infection models
with distributed delays* (Section 2) (not read; unverified)][nakata2010distributed]. -/
noncomputable def responseNumber : ℝ :=
  P.s / (P.d * P.μ / (P.kd * P.Nd) + P.k / P.kd * (P.δ * P.b / P.q))

private theorem viral_eq_div : P.viralNumber = P.s / (P.d * P.μ / (P.kd * P.Nd)) := by
  rw [viralNumber, div_div_eq_mul_div, mul_assoc]

/-- **Strict order of the CTL and viral thresholds.** For every choice of the positive
model parameters, the CTL reproduction number $R_1$ is below the viral reproduction number
$R_0$.

Source: [Yukihiko Nakata, *Global dynamics of cell mediated immunity in viral infection models
with distributed delays* (Section 2) (not read; unverified)][nakata2010distributed]. -/
theorem responseNumber_lt_viralNumber : P.responseNumber < P.viralNumber := by
  rw [responseNumber, viral_eq_div]
  exact div_lt_div_of_pos_left P.s_pos (div_pos (mul_pos P.d_pos P.μ_pos)
    (mul_pos P.kd_pos P.Nd_pos)) (lt_add_of_pos_right _ (mul_pos (div_pos P.k_pos P.kd_pos)
      (div_pos (mul_pos P.δ_pos P.b_pos) P.q_pos)))

/-- **Uninfected equilibrium of the distributed-delay CTL model.** For all positive model
parameters and normalized kernels, $(s/d,0,0,0)$ is a constant solution.

Source: [Yukihiko Nakata, *Global dynamics of cell mediated immunity in viral infection models
with distributed delays* (Section 2) (not read; unverified)][nakata2010distributed]. -/
theorem uninfected_solution : P.IsCTLSolution (fun _ => (P.s / P.d, 0, 0, 0)) := by
  rw [constantSolution_iff]
  simp [P.d_pos.ne', (div_pos P.s_pos P.d_pos).le, mul_div_cancel₀]

/-- **Infected equilibrium without CTLs.** For positive parameters and normalized kernels,
put $A=s-d\mu/(k_dN_d)$. The state
$(\mu/(k_dN_d), k_d A/(k\delta), k_d N_d A/(k\mu),0)$ is a constant solution with
positive infected-cell and virus concentrations if and only if $R_0>1$.

Source: [Yukihiko Nakata, *Global dynamics of cell mediated immunity in viral infection models
with distributed delays* (Section 2) (not read; unverified)][nakata2010distributed]. -/
theorem immuneFree_solution_iff :
    let A := P.s - P.d * P.μ / (P.kd * P.Nd)
    let y := P.kd / (P.k * P.δ) * A
    let v := P.kd * P.Nd / (P.k * P.μ) * A
    P.IsCTLSolution (fun _ => (P.μ / (P.kd * P.Nd), y, v, 0)) ∧ 0 < y ∧ 0 < v ↔
      1 < P.viralNumber := by
  have hk := P.k_pos
  have hkd := P.kd_pos
  have hN := P.Nd_pos
  have hδ := P.δ_pos
  have hμ := P.μ_pos
  have hD := div_pos (mul_pos P.d_pos hμ) (mul_pos hkd hN)
  have hA : 1 < P.viralNumber ↔ 0 < P.s - P.d * P.μ / (P.kd * P.Nd) := by
    rw [viral_eq_div, lt_div_iff₀ hD, one_mul, sub_pos]
  dsimp only
  rw [hA]
  constructor
  · exact fun h => pos_of_mul_pos_right h.2.1 (div_pos hkd (mul_pos hk hδ)).le
  · intro hpos
    rw [constantSolution_iff]
    refine ⟨⟨⟨by positivity, by positivity, by positivity, le_rfl⟩, ?_, ?_, ?_, ?_⟩,
      by positivity, by positivity⟩
    all_goals field_simp; ring

/-- **CTL activation at the immune-free state.** For positive parameters the infected-cell
coordinate $k_d(s-d\mu/(k_dN_d))/(k\delta)$ exceeds $b/q$ exactly when $R_1>1$.

Source: [Yukihiko Nakata, *Global dynamics of cell mediated immunity in viral infection models
with distributed delays* (Section 2) (not read; unverified)][nakata2010distributed]. -/
theorem activation_iff :
    P.b / P.q < P.kd / (P.k * P.δ) * (P.s - P.d * P.μ / (P.kd * P.Nd)) ↔
      1 < P.responseNumber := by
  have hd := P.d_pos
  have hk := P.k_pos
  have hkd := P.kd_pos
  have hN := P.Nd_pos
  have hδ := P.δ_pos
  have hμ := P.μ_pos
  have hq := P.q_pos
  have hb := P.b_pos
  rw [responseNumber, lt_div_iff₀ (by positivity), one_mul, add_comm, ← lt_sub_iff_add_lt,
    ← div_lt_iff₀' (div_pos hkd (mul_pos hk hδ))]
  field_simp

/-- **Infected equilibrium with CTLs.** For positive parameters and normalized kernels,
put $y=b/q$, $v=(N_d\delta/\mu)y$, $x=s/(d+kv)$ and
$z=(\delta/p)(k_dN_dx/\mu-1)$. Then $(x,y,v,z)$ is a strictly positive constant solution
exactly when $R_1>1$.

Source: [Yukihiko Nakata, *Global dynamics of cell mediated immunity in viral infection models
with distributed delays* (Section 2) (not read; unverified)][nakata2010distributed]. -/
theorem immuneActive_solution_iff :
    let y := P.b / P.q
    let v := P.Nd * P.δ / P.μ * y
    let x := P.s / (P.d + P.k * v)
    let z := P.δ / P.p * (P.kd * P.Nd * x / P.μ - 1)
    P.IsCTLSolution (fun _ => (x, y, v, z)) ∧ 0 < x ∧ 0 < y ∧ 0 < v ∧ 0 < z ↔
      1 < P.responseNumber := by
  have hs := P.s_pos
  have hd := P.d_pos
  have hk := P.k_pos
  have hkd := P.kd_pos
  have hN := P.Nd_pos
  have hδ := P.δ_pos
  have hp := P.p_pos
  have hμ := P.μ_pos
  have hq := P.q_pos
  have hb := P.b_pos
  intro y v x z
  have hy : 0 < y := div_pos hb hq
  have hv : 0 < v := mul_pos (div_pos (mul_pos hN hδ) hμ) hy
  have hx : 0 < x := div_pos hs (add_pos hd (mul_pos hk hv))
  have hR : P.kd * P.Nd * x / P.μ = P.responseNumber := by
    unfold x v y responseNumber
    field_simp
  have hz : 0 < z ↔ 1 < P.responseNumber := by
    unfold z
    rw [hR, mul_pos_iff_of_pos_left (div_pos hδ hp), sub_pos]
  refine ⟨fun h => hz.mp h.2.2.2.2, fun h => ⟨?_, hx, hy, hv, hz.mpr h⟩⟩
  rw [constantSolution_iff]
  refine ⟨⟨hx.le, hy.le, hv.le, (hz.mpr h).le⟩, ?_, ?_, ?_, ?_⟩
  · unfold x
    field_simp
    ring
  · unfold z v
    field_simp
    ring
  · unfold v
    field_simp
    ring
  · unfold y
    field_simp
    ring

end CTLParameters

end Domains.Biology.Epidemiology.DistributedDelayCTL
