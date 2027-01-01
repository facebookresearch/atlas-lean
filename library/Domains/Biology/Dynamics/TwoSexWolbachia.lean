/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Two-sex Wolbachia dynamics and the ratio of egg numbers

The eight coupled equations determine the input to a ninth equation for sterile females.
The ratio of the infected to the uninfected egg number has a closed form independent of
carrying capacity, development, sex ratio and aquatic mortality.
-/

public section

namespace Domains.Biology.Dynamics.TwoSexWolbachia

/-- **Parameters of the two-sex Wolbachia model.** All parameters are real. The female fraction
$b_f$ lies strictly between zero and one, the male fraction is $1-b_f$, and the maternal
transmission probability $v_w$ lies in $[0,1]$. The aquatic capacity $K_a$, development rate
$\psi$, mating rate $\sigma$, egg-laying rates $\phi_u,\phi_w$ and mortalities
$\mu_a,\mu_{fu},\mu_{fw},\mu_{mu},\mu_{mw}$ are positive. Subscripts $u,w$ distinguish
uninfected and infected mosquitoes; $a,f,m$ denote aquatic stages, females and males.

Source: [Z. Qu, L. Xue and J. M. Hyman, *Modeling the transmission of Wolbachia in mosquitoes
for controlling mosquito-borne diseases*, arXiv (2017) (Section 2, Table 2.1)][qu2017wolbachia]. -/
structure WolbachiaParameters where
  /-- **Female fraction.** Probability that a newly emerged adult is female. -/
  bf : ℝ
  /-- **Maternal transmission.** Fraction infected among offspring of infected females. -/
  vw : ℝ
  /-- **Aquatic capacity.** Shared carrying capacity of the two aquatic classes. -/
  Ka : ℝ
  /-- **Mosquito development rate.** Per-capita transition rate from aquatic stage to adult. -/
  ψ : ℝ
  /-- **Mosquito mating rate.** Per-capita rate at which unmated females mate. -/
  σ : ℝ
  /-- **Uninfected egg-laying rate.** Eggs per unit time per fertile uninfected female at low
  aquatic density. -/
  φu : ℝ
  /-- **Infected egg-laying rate.** Eggs per unit time per infected mated female at low aquatic
  density, before partitioning the eggs by infection status. -/
  φw : ℝ
  /-- **Aquatic mortality.** Common death rate for the two aquatic classes. -/
  μa : ℝ
  /-- **Uninfected female mortality.** Death rate for uninfected unmated and fertile females. -/
  μfu : ℝ
  /-- **Infected female mortality.** Death rate for infected females, also used for the sterile
  mated class in the ninth equation. -/
  μfw : ℝ
  /-- **Uninfected male mortality.** Death rate of males without Wolbachia. -/
  μmu : ℝ
  /-- **Infected male mortality.** Death rate of males carrying Wolbachia. -/
  μmw : ℝ
  bf_pos : 0 < bf
  bf_lt_one : bf < 1
  vw_nonneg : 0 ≤ vw
  vw_le_one : vw ≤ 1
  Ka_pos : 0 < Ka
  ψ_pos : 0 < ψ
  σ_pos : 0 < σ
  φu_pos : 0 < φu
  φw_pos : 0 < φw
  μa_pos : 0 < μa
  μfu_pos : 0 < μfu
  μfw_pos : 0 < μfw
  μmu_pos : 0 < μmu
  μmw_pos : 0 < μmw

namespace WolbachiaParameters

variable (p : WolbachiaParameters)

/-- **Uninfected egg number in the two-sex model.** With the Wolbachia model parameters,
the number of uninfected eggs per uninfected egg over one life cycle is
$G_u=b_f\psi\sigma\phi_u/((\mu_a+\psi)(\sigma+\mu_{fu})\mu_{fu})$.

Source: [Z. Qu, L. Xue and J. M. Hyman, *Modeling the transmission of Wolbachia in mosquitoes
for controlling mosquito-borne diseases*, arXiv (2017) (Eq. 3.2)][qu2017wolbachia]. -/
noncomputable def uninfectedEggNumber : ℝ :=
  p.bf * p.ψ * p.σ * p.φu / ((p.μa + p.ψ) * (p.σ + p.μfu) * p.μfu)

/-- **Infected egg number in the two-sex model.** With the Wolbachia model parameters,
the number of infected eggs per infected egg over one life cycle is
$G_w=v_w b_f\psi\sigma\phi_w/((\mu_a+\psi)(\sigma+\mu_{fw})\mu_{fw})$.

Source: [Z. Qu, L. Xue and J. M. Hyman, *Modeling the transmission of Wolbachia in mosquitoes
for controlling mosquito-borne diseases*, arXiv (2017) (Eq. 3.4)][qu2017wolbachia]. -/
noncomputable def infectedEggNumber : ℝ :=
  p.vw * p.bf * p.ψ * p.σ * p.φw / ((p.μa + p.ψ) * (p.σ + p.μfw) * p.μfw)

/-- **Ratio of Wolbachia egg numbers.** For every choice of two-sex model parameters,
including $v_w=0$, the infected and uninfected egg numbers satisfy

$$
\frac{G_w}{G_u}=v_w\frac{\mu_{fu}\phi_w(\sigma+\mu_{fu})}{\mu_{fw}\phi_u(\sigma+\mu_{fw})}.
$$

Source: [Z. Qu, L. Xue and J. M. Hyman, *Modeling the transmission of Wolbachia in mosquitoes
for controlling mosquito-borne diseases*, arXiv (2017) (Section 3.3, Eq. 3.5 and the following
ratio)][qu2017wolbachia]. -/
theorem eggNumberRatio_eq :
    p.infectedEggNumber / p.uninfectedEggNumber =
      p.vw * (p.μfu * p.φw * (p.σ + p.μfu)) / (p.μfw * p.φu * (p.σ + p.μfw)) := by
  unfold infectedEggNumber uninfectedEggNumber
  field_simp [p.bf_pos.ne', p.ψ_pos.ne', p.σ_pos.ne', p.μfu_pos.ne', p.μfw_pos.ne',
    p.φu_pos.ne', (add_pos p.μa_pos p.ψ_pos).ne', (add_pos p.σ_pos p.μfu_pos).ne',
    (add_pos p.σ_pos p.μfw_pos).ne']

/-- **Eight coupled equations of the two-sex Wolbachia model.** The real state is
$(A_u,A_w,F_u,F_w,F_{pu},F_{pw},M_u,M_w)$: aquatic stages, unmated females, fertile mated
females and males, each uninfected then infected. Set $c=1-(A_u+A_w)/K_a$ and
$m=M_u/(M_u+M_w)$. The model uses positive male totals; division by zero gives zero in the
extension to all real states. The derivatives in this order are

$$
\begin{aligned}
 &c(\phi_u F_{pu}+(1-v_w)\phi_w F_{pw})-(\mu_a+\psi)A_u,\quad
 c v_w\phi_w F_{pw}-(\mu_a+\psi)A_w,\\
 &b_f\psi A_u-(\sigma+\mu_{fu})F_u,\quad b_f\psi A_w-(\sigma+\mu_{fw})F_w,\\
 &\sigma m F_u-\mu_{fu}F_{pu},\quad \sigma F_w-\mu_{fw}F_{pw},\\
 &(1-b_f)\psi A_u-\mu_{mu}M_u,\quad (1-b_f)\psi A_w-\mu_{mw}M_w.
\end{aligned}
$$

Source: [Z. Qu, L. Xue and J. M. Hyman, *Modeling the transmission of Wolbachia in mosquitoes
for controlling mosquito-borne diseases*, arXiv (2017) (Eqs. 2.1 and 2.2a–h)][qu2017wolbachia]. -/
noncomputable def twoSexCoupledField (x : Fin 8 → ℝ) : Fin 8 → ℝ :=
  let c := 1 - (x 0 + x 1) / p.Ka
  let m := x 6 / (x 6 + x 7)
  ![c * (p.φu * x 4 + (1 - p.vw) * p.φw * x 5) - (p.μa + p.ψ) * x 0,
    c * p.vw * p.φw * x 5 - (p.μa + p.ψ) * x 1,
    p.bf * p.ψ * x 0 - (p.σ + p.μfu) * x 2,
    p.bf * p.ψ * x 1 - (p.σ + p.μfw) * x 3,
    p.σ * m * x 2 - p.μfu * x 4,
    p.σ * x 3 - p.μfw * x 5,
    (1 - p.bf) * p.ψ * x 0 - p.μmu * x 6,
    (1 - p.bf) * p.ψ * x 1 - p.μmw * x 7]

/-- **Two-sex Wolbachia field including sterile females.** Append the sterile mated female
population $F_{ps}$ to the eight coupled real coordinates. Its derivative is
$\sigma(1-M_u/(M_u+M_w))F_u-\mu_{fw}F_{ps}$, with $F_u$ the uninfected unmated females and
$M_u,M_w$ the uninfected and infected males. The first eight derivatives are unchanged.
As in the coupled field, the quotient is set to zero at zero total males outside the model.

Source: [Z. Qu, L. Xue and J. M. Hyman, *Modeling the transmission of Wolbachia in mosquitoes
for controlling mosquito-borne diseases*, arXiv (2017) (Eqs. 2.2a–i)][qu2017wolbachia]. -/
noncomputable def twoSexFieldWithSterile (x : Fin 9 → ℝ) : Fin 9 → ℝ :=
  Fin.snoc (α := fun _ : Fin 9 => ℝ) (p.twoSexCoupledField (fun i => x i.castSucc))
    (p.σ * (1 - x 6 / (x 6 + x 7)) * x 2 - p.μfw * x 8)

/-- **Adult balance in the two-sex Wolbachia model.** For real aquatic coordinates $a,b$
(uninfected and infected), form the eight-component state in the coupled field's order.
For $i=u,w$ put $A_u=a$, $A_w=b$, $F_i=b_f\psi A_i/(\sigma+\mu_{fi})$ and
$M_i=(1-b_f)\psi A_i/\mu_{mi}$. The fertile female coordinates are
$F_{pu}=\sigma (M_u/(M_u+M_w)) F_u/\mu_{fu}$ and $F_{pw}=\sigma F_w/\mu_{fw}$.
The male fraction is set to zero if the male total vanishes.

Source: [Z. Qu, L. Xue and J. M. Hyman, *Modeling the transmission of Wolbachia in mosquitoes
for controlling mosquito-borne diseases*, arXiv (2017) (Eqs. 2.2c–h and Sections 3.1, 3.2,
3.4)][qu2017wolbachia]. -/
noncomputable def adultBalance (a b : ℝ) : Fin 8 → ℝ :=
  let fu := p.bf * p.ψ * a / (p.σ + p.μfu)
  let fw := p.bf * p.ψ * b / (p.σ + p.μfw)
  let mu := (1 - p.bf) * p.ψ * a / p.μmu
  let mw := (1 - p.bf) * p.ψ * b / p.μmw
  ![a, b, fu, fw, p.σ * (mu / (mu + mw)) * fu / p.μfu, p.σ * fw / p.μfw, mu, mw]

end WolbachiaParameters

end Domains.Biology.Dynamics.TwoSexWolbachia
